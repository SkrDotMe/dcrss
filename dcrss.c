/*
 * dcrss - a lightweight RSS and Atom reader for the terminal
 * SPDX-License-Identifier: MIT
 *
 * The reader is a single thread that sleeps in ppoll() until a key is pressed
 * or the feeds are due. Feeds are downloaded and parsed in a short-lived child
 * process, so the memory of TLS and XML is given back after every update, a
 * slow name server never blocks the keyboard, and data from the network is
 * parsed outside the process that owns the terminal.
 *
 * Each feed is one file, which is mapped to memory: opening the reader costs a
 * few page faults, article texts are read from the disk only when shown, and
 * marking an article as read changes one word in the file.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <iconv.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/ssl.h>

#define VERSION       "1.4.0"
#define MAX_ROWS      300
#define MAX_COLS      600
#define MAX_RESPONSE  (8u << 20)   /* bytes, also after decompression */
#define MAX_STORE     (64u << 20)  /* size of one feed file */
#define MAX_BODY      (512u << 10) /* text of one article */
#define MAX_ITEMS     1000         /* articles read from one feed */
#define MAX_LINKS     200          /* numbered links in one article */
#define MAX_URL       2048
#define MAX_FEEDS     2000
#define MAX_REDIRECTS 5
#define SUMMARY       1500         /* a text with fewer visible characters is a summary */
#define WORKERS       6            /* parallel downloads */
#define IO_TIMEOUT    10           /* s, without any data */
#define HTTP_TIMEOUT  30           /* s, one request */
#define UPDATE_LIMIT  900          /* s, a whole update */
#define PAGE_LIMIT    60           /* s, loading the page of an article */
#define MAX_NODES     200000       /* elements of a web page */

#define LEN(a) (sizeof (a) / sizeof *(a))

/* Article texts use control characters as markup. Text from the network never
 * contains any, because put_utf8() and the decoders drop them. */
enum {
	M_PLAIN = 1, M_BOLD, M_EM, M_CODE, M_LINK, M_NUMBER, /* text styles */
	/* 9 and 10 are a tab and a newline; a newline ends a block. */
	B_QUOTE = 16, B_BULLET, B_PRE, B_HEADING, B_INDENT,  /* start a block */
	B_URL, B_DIM, B_SELF,
};

/* ---------------------------------------------------------------- settings */

static int interval = 30;  /* minutes, 0 = only by hand */
static int keep = 200;     /* articles per feed */
static int text_width = 80;
static int hyperlinks = 1;
static int only_unread;
static int ascii, use_color = 1;
static int mouse = 1;
static int load_pages = 1;  /* when an article with only a summary is opened */
static char *browser;

static char config_dir[512], data_dir[512];

/* ----------------------------------------------------------------- helpers */

static void die(const char *fmt, ...) __attribute__((format(printf, 1, 2), noreturn));
static void die(const char *fmt, ...)
{
	va_list ap;
	fputs("dcrss: ", stderr);
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	fputc('\n', stderr);
	exit(2);
}

static uint64_t hash_bytes(const void *data, size_t n) /* FNV-1a */
{
	const unsigned char *p = data;
	uint64_t h = 14695981039346656037u;
	while (n--)
		h = (h ^ *p++) * 1099511628211u;
	return h;
}

static int64_t mono_ms(void)
{
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static int64_t mono_s(void)
{
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return ts.tv_sec;
}

/* A growing byte buffer. After a failure it stays empty-handed but safe, so
 * only the final result has to be checked. */
struct sb {
	char *p;
	size_t len, cap;
	int failed;
};

static int sb_reserve(struct sb *b, size_t more)
{
	size_t cap = b->cap ? b->cap : 256;
	char *p;

	if (b->failed || b->len + more + 1 > MAX_STORE) {
		b->failed = 1;
		return 0;
	}
	if (b->len + more + 1 <= b->cap)
		return 1;
	while (cap < b->len + more + 1)
		cap *= 2;
	p = realloc(b->p, cap);
	if (!p) {
		b->failed = 1;
		return 0;
	}
	b->p = p;
	b->cap = cap;
	return 1;
}

static void sb_add(struct sb *b, const void *s, size_t n)
{
	if (!sb_reserve(b, n))
		return;
	if (n)
		memcpy(b->p + b->len, s, n);
	b->len += n;
	b->p[b->len] = 0;
}

static void sb_str(struct sb *b, const char *s)
{
	sb_add(b, s, strlen(s));
}

static void sb_char(struct sb *b, char c)
{
	sb_add(b, &c, 1);
}

static const char *sb_text(const struct sb *b)
{
	return b->p && !b->failed ? b->p : "";
}

static void sb_free(struct sb *b)
{
	free(b->p);
	memset(b, 0, sizeof *b);
}

static int is_space(int c)
{
	return c == ' ' || (c >= 9 && c <= 13);
}

static int lower(int c)
{
	return c >= 'A' && c <= 'Z' ? c + 32 : c;
}

static char *trim(char *s)
{
	size_t n;
	s += strspn(s, " \t\r\n");
	n = strlen(s);
	while (n && is_space(s[n - 1]))
		s[--n] = 0;
	return s;
}

/* ------------------------------------------------------------------- UTF-8 */

/* Decode one character and move past it. Invalid bytes become U+FFFD. */
static uint32_t next_char(const char **s, const char *end)
{
	const unsigned char *p = (const unsigned char *)*s;
	size_t left = (size_t)(end - *s), n, i;
	uint32_t c = *p;
	static const uint32_t least[] = { 0, 0, 0x80, 0x800, 0x10000 };

	(*s)++;
	if (c < 0x80)
		return c;
	n = c >= 0xF0 && c < 0xF8 ? 4 : c >= 0xE0 && c < 0xF0 ? 3 :
	    c >= 0xC0 && c < 0xE0 ? 2 : 0;
	if (!n || n > left)
		return 0xFFFD;
	c &= 0x7Fu >> n;
	for (i = 1; i < n; i++) {
		if ((p[i] & 0xC0) != 0x80)
			return 0xFFFD;
		c = c << 6 | (p[i] & 0x3F);
	}
	if (c < least[n] || c > 0x10FFFF || (c >= 0xD800 && c < 0xE000))
		return 0xFFFD;
	*s += n - 1;
	return c;
}

struct span16 { uint32_t from, to; };

static int in_spans(uint32_t c, const struct span16 *t, size_t n)
{
	size_t lo = 0;
	while (lo < n) {
		size_t mid = (lo + n) / 2;
		if (c > t[mid].to)
			lo = mid + 1;
		else if (c < t[mid].from)
			n = mid;
		else
			return 1;
	}
	return 0;
}

/* Control characters, and invisible ones that could reorder text or that
 * terminals disagree about. None of these are ever sent to the terminal. */
static int is_hidden(uint32_t c)
{
	return c < 32 || (c >= 0x7F && c < 0xA0) || c == 0xAD || c == 0x61C ||
	       (c >= 0x200B && c <= 0x200F) || (c >= 0x2028 && c <= 0x202E) ||
	       (c >= 0x2060 && c <= 0x206F) || (c >= 0xFE00 && c <= 0xFE0F) ||
	       c == 0xFEFF || (c >= 0xFFF0 && c <= 0xFFFB) || c >= 0xE0000;
}

static int char_width(uint32_t c)
{
	static const struct span16 zero[] = {
		{ 0x300, 0x36F }, { 0x483, 0x489 }, { 0x591, 0x5BD },
		{ 0x5BF, 0x5BF }, { 0x5C1, 0x5C2 }, { 0x5C4, 0x5C5 },
		{ 0x610, 0x61A }, { 0x64B, 0x65F }, { 0x670, 0x670 },
		{ 0x6D6, 0x6DC }, { 0x6DF, 0x6E4 }, { 0x93C, 0x93C },
		{ 0x941, 0x948 }, { 0x94D, 0x94D }, { 0xE31, 0xE31 },
		{ 0xE34, 0xE3A }, { 0xE47, 0xE4E }, { 0x1AB0, 0x1AFF },
		{ 0x1DC0, 0x1DFF }, { 0x20D0, 0x20FF }, { 0x302A, 0x302D },
		{ 0x3099, 0x309A }, { 0xFE20, 0xFE2F },
	};
	static const struct span16 wide[] = {
		{ 0x1100, 0x115F }, { 0x231A, 0x231B }, { 0x23E9, 0x23EC },
		{ 0x23F0, 0x23F0 }, { 0x23F3, 0x23F3 }, { 0x25FD, 0x25FE },
		{ 0x2614, 0x2615 }, { 0x2648, 0x2653 }, { 0x267F, 0x267F },
		{ 0x2693, 0x2693 }, { 0x26A1, 0x26A1 }, { 0x26AA, 0x26AB },
		{ 0x26BD, 0x26BE }, { 0x26C4, 0x26C5 }, { 0x26CE, 0x26CE },
		{ 0x26D4, 0x26D4 }, { 0x26EA, 0x26EA }, { 0x26F2, 0x26F3 },
		{ 0x26F5, 0x26F5 }, { 0x26FA, 0x26FA }, { 0x26FD, 0x26FD },
		{ 0x2705, 0x2705 }, { 0x270A, 0x270B }, { 0x2728, 0x2728 },
		{ 0x274C, 0x274C }, { 0x274E, 0x274E }, { 0x2753, 0x2755 },
		{ 0x2757, 0x2757 }, { 0x2795, 0x2797 }, { 0x27B0, 0x27B0 },
		{ 0x27BF, 0x27BF }, { 0x2B1B, 0x2B1C }, { 0x2B50, 0x2B50 },
		{ 0x2B55, 0x2B55 }, { 0x2E80, 0x303E }, { 0x3041, 0x4DBF },
		{ 0x4E00, 0xA4CF }, { 0xA960, 0xA97F }, { 0xAC00, 0xD7A3 },
		{ 0xF900, 0xFAFF }, { 0xFE30, 0xFE6F }, { 0xFF00, 0xFF60 },
		{ 0xFFE0, 0xFFE6 }, { 0x1F004, 0x1F004 }, { 0x1F0CF, 0x1F0CF },
		{ 0x1F18E, 0x1F18E }, { 0x1F191, 0x1F19A }, { 0x1F1E6, 0x1F202 },
		{ 0x1F210, 0x1F23B }, { 0x1F240, 0x1F248 }, { 0x1F250, 0x1F251 },
		{ 0x1F300, 0x1F320 }, { 0x1F32D, 0x1F335 }, { 0x1F337, 0x1F37C },
		{ 0x1F37E, 0x1F393 }, { 0x1F3A0, 0x1F3CA }, { 0x1F3CF, 0x1F3D3 },
		{ 0x1F3E0, 0x1F3F0 }, { 0x1F3F4, 0x1F3F4 }, { 0x1F3F8, 0x1F43E },
		{ 0x1F440, 0x1F440 }, { 0x1F442, 0x1F4FC }, { 0x1F4FF, 0x1F53D },
		{ 0x1F54B, 0x1F54E }, { 0x1F550, 0x1F567 }, { 0x1F57A, 0x1F57A },
		{ 0x1F595, 0x1F596 }, { 0x1F5A4, 0x1F5A4 }, { 0x1F5FB, 0x1F64F },
		{ 0x1F680, 0x1F6C5 }, { 0x1F6CC, 0x1F6CC }, { 0x1F6D0, 0x1F6D2 },
		{ 0x1F6D5, 0x1F6D7 }, { 0x1F6DC, 0x1F6DF }, { 0x1F6EB, 0x1F6EC },
		{ 0x1F6F4, 0x1F6FC }, { 0x1F7E0, 0x1F7EB }, { 0x1F90C, 0x1F93A },
		{ 0x1F93C, 0x1F945 }, { 0x1F947, 0x1F9FF }, { 0x1FA70, 0x1FAFF },
		{ 0x20000, 0x3FFFD },
	};
	if (c < 0x300)
		return 1;
	if (in_spans(c, zero, LEN(zero)))
		return 0;
	return 1 + in_spans(c, wide, LEN(wide));
}

static void put_utf8(struct sb *b, uint32_t c)
{
	char s[4];
	size_t n;
	if (is_hidden(c))
		return;
	if (c < 0x80) {
		s[0] = (char)c;
		n = 1;
	} else if (c < 0x800) {
		s[0] = (char)(0xC0 | c >> 6);
		n = 2;
	} else if (c < 0x10000) {
		s[0] = (char)(0xE0 | c >> 12);
		s[1] = (char)(0x80 | (c >> 6 & 0x3F));
		n = 3;
	} else {
		s[0] = (char)(0xF0 | c >> 18);
		s[1] = (char)(0x80 | (c >> 12 & 0x3F));
		s[2] = (char)(0x80 | (c >> 6 & 0x3F));
		n = 4;
	}
	if (n > 1)
		s[n - 1] = (char)(0x80 | (c & 0x3F));
	sb_add(b, s, n);
}

/* Lower case for ASCII and for Latin letters such as \u00c4 and \u00d6. */
static unsigned char fold(const char *s, size_t i)
{
	unsigned char c = (unsigned char)s[i];
	if (i && (unsigned char)s[i - 1] == 0xC3 && c >= 0x80 && c <= 0x9E && c != 0x97)
		return c + 0x20;
	return (unsigned char)lower(c);
}

static int in_word(char c)
{
	return (c & 0x80) || (c >= '0' && c <= '9') || (lower(c) >= 'a' && lower(c) <= 'z');
}

/* Find words in a text, optionally only as whole words. */
static int find_words(const char *s, const char *words, int whole)
{
	size_t i, k;
	unsigned char first = fold(words, 0);
	for (i = 0; s[i]; i++) {
		if (fold(s, i) != first || (whole && i && in_word(s[i - 1])))
			continue;
		for (k = 1; words[k] && s[i + k] && fold(s, i + k) == fold(words, k); k++)
			;
		if (!words[k] && !(whole && in_word(s[i + k])))
			return 1;
	}
	return 0;
}

static int contains(const char *s, const char *words)
{
	return find_words(s, words, 0);
}

/* -------------------------------------------------------------------- URLs */

static int is_http(const char *s)
{
	return !strncasecmp(s, "http://", 7) || !strncasecmp(s, "https://", 8);
}

/* Copy a URL so that it has only printable ASCII and no quotes or spaces. */
static int clean_url(char *out, size_t size, const char *s, size_t n)
{
	size_t len = 0;
	while (n && is_space(*s))
		s++, n--;
	while (n && is_space(s[n - 1]))
		n--;
	for (; n; s++, n--) {
		unsigned char c = (unsigned char)*s;
		if (c == '\n' || c == '\r' || c == '\t')
			continue;
		if (len + 4 > size)
			return 0;
		if (c <= 32 || c >= 127 || strchr("\"<>\\^`{|}", c))
			len += (size_t)sprintf(out + len, "%%%02X", c);
		else
			out[len++] = (char)c;
	}
	out[len] = 0;
	return len > 0;
}

/* Make ref absolute. Fails if the result is not a http or https URL. */
static int resolve_url(char *out, size_t size, const char *base,
                       const char *ref, size_t n)
{
	char tmp[MAX_URL], joined[2 * MAX_URL];
	const char *path, *end, *r = tmp;
	size_t i, root;

	if (!clean_url(tmp, sizeof tmp, ref, n) || tmp[0] == '#')
		return 0;
	if (is_http(tmp)) {
		if (strlen(tmp) >= size)
			return 0;
		strcpy(out, tmp);
		return 1;
	}
	for (i = 0; (lower(tmp[i]) >= 'a' && lower(tmp[i]) <= 'z') ||
	            (i && strchr("0123456789+-.", tmp[i]) && tmp[i]); i++)
		;
	if (tmp[i] == ':' || !base || !is_http(base)) /* mailto:, javascript: */
		return 0;

	path = strstr(base, "://") + 3;
	path += strcspn(path, "/?#");
	root = (size_t)(path - base);
	end = path + strcspn(path, "?#");
	if (!strncmp(r, "//", 2)) {
		end = strchr(base, ':') + 1;
	} else if (*r == '/') {
		end = path;
	} else if (*r != '?') {
		while (end > path && end[-1] != '/')
			end--;
		for (;;) {
			if (!strncmp(r, "./", 2)) {
				r += 2;
			} else if (!strncmp(r, "../", 3)) {
				r += 3;
				if (end > path + 1)
					for (end--; end > path && end[-1] != '/'; end--)
						;
			} else {
				break;
			}
		}
	}
	i = (size_t)snprintf(joined, sizeof joined, "%.*s%s%s", (int)(end - base),
	                     base, end == base + root && *r != '/' ? "/" : "", r);
	if (i >= size)
		return 0;
	strcpy(out, joined);
	return 1;
}

static const char *url_host(const char *url)
{
	static char host[128];
	const char *p = strstr(url, "://");
	p = p ? p + 3 : url;
	if (!strncmp(p, "www.", 4))
		p += 4;
	snprintf(host, sizeof host, "%.*s", (int)strcspn(p, "/?#"), p);
	return host;
}

/* ------------------------------------------------------------- feed storage */

#define F_READ 1u
#define F_STAR 2u
#define F_HIDE 4u  /* by a rule */
#define F_FULL 8u  /* the text of the web page follows that of the feed */
#define F_SKIP 16u /* marked as read without opening it */
#define F_TRIED 32u /* the web page has nothing more, so it is not loaded again */

/* A feed file is a head, a table of articles from the newest to the oldest,
 * and strings. Titles come before texts, so that listing a feed touches few
 * pages. All string fields are offsets from the start of the file. */
struct rec {
	uint64_t id;
	int64_t time;
	uint32_t flags, title, link, author, body;
	uint32_t rules;      /* the rules that F_HIDE is based on */
};

struct head {
	char magic[8];
	uint32_t order, count;
	int64_t checked;     /* time of the last attempt */
	int64_t retry;       /* the server asked not to come back before this */
	uint64_t hash;       /* of the last response, to skip parsing it again */
	uint32_t title, site, url, source, etag, modified;
	char error[80];      /* why the last attempt failed */
	int64_t since, good; /* first and last success; 0 = not known, as in the
	                        files of old versions, where error was longer */
};

static const char store_magic[8] = "dcrss 1";
#define STORE_ORDER 0x01020304u

struct store {
	struct head *h;      /* NULL = the feed has no file yet */
	size_t size;
	dev_t dev;
	ino_t ino;
};

static struct rec *recs(const struct store *s)
{
	return (struct rec *)(s->h + 1);
}

static const char *str(const struct store *s, uint32_t offset)
{
	return (const char *)s->h + offset;
}

/* The text of the web page of an article, or NULL if it was not loaded. */
static const char *full_text(const struct store *s, const struct rec *r)
{
	size_t at;
	if (!(r->flags & F_FULL))
		return NULL;
	at = r->body + strlen(str(s, r->body)) + 1;
	return at < s->size ? str(s, (uint32_t)at) : NULL;
}

/* A star, also one given by a rule, wins over hiding. */
static int is_hidden_item(uint32_t flags)
{
	return (flags & (F_HIDE | F_STAR)) == F_HIDE;
}

static int is_unread(uint32_t flags)
{
	return !(flags & F_READ) && !is_hidden_item(flags);
}

static void store_path(char *out, size_t size, uint64_t key, const char *ext)
{
	snprintf(out, size, "%s/%016llx.%s", data_dir, (unsigned long long)key, ext);
}

static void store_close(struct store *s)
{
	if (s->h)
		munmap(s->h, s->size);
	memset(s, 0, sizeof *s);
}

static int store_valid(const struct head *h, size_t size)
{
	const struct rec *r = (const struct rec *)(h + 1);
	uint32_t i;

	if (memcmp(h->magic, store_magic, 8) || h->order != STORE_ORDER ||
	    h->count > (size - sizeof *h) / sizeof *r ||
	    size <= sizeof *h + h->count * sizeof *r || ((const char *)h)[size - 1] ||
	    !memchr(h->error, 0, sizeof h->error) ||
	    h->title >= size || h->site >= size || h->url >= size ||
	    h->source >= size || h->etag >= size || h->modified >= size)
		return 0;
	for (i = 0; i < h->count; i++)
		if (r[i].title >= size || r[i].link >= size ||
		    r[i].author >= size || r[i].body >= size)
			return 0;
	return 1;
}

/* Map the current file of a feed. Returns 1 if it is not the one that was
 * mapped before. A file that is mapped keeps its inode, so an equal inode
 * number always means the same file. */
static int store_sync(struct store *s, uint64_t key)
{
	char path[600];
	struct stat st;
	void *p;
	int fd;

	store_path(path, sizeof path, key, "feed");
	if (s->h && !stat(path, &st) && st.st_ino == s->ino && st.st_dev == s->dev)
		return 0;
	fd = open(path, O_RDWR | O_CLOEXEC);
	if (fd < 0)
		return 0;
	if (fstat(fd, &st) || st.st_size < (off_t)(sizeof(struct head) + 1) ||
	    st.st_size > (off_t)MAX_STORE) {
		close(fd);
		return 0;
	}
	p = mmap(NULL, (size_t)st.st_size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	close(fd);
	if (p == MAP_FAILED)
		return 0;
	if (!store_valid(p, (size_t)st.st_size)) {
		munmap(p, (size_t)st.st_size);
		return 0;
	}
	store_close(s);
	s->h = p;
	s->size = (size_t)st.st_size;
	s->dev = st.st_dev;
	s->ino = st.st_ino;
	return 1;
}

/* Every change to a feed file happens under this lock, so several readers and
 * "dcrss --update" can run at the same time. */
static int lock_stores(void)
{
	char path[600];
	int fd;
	snprintf(path, sizeof path, "%s/lock", data_dir);
	fd = open(path, O_RDWR | O_CREAT | O_CLOEXEC, 0600);
	if (fd >= 0)
		while (flock(fd, LOCK_EX) && errno == EINTR)
			;
	return fd;
}

static void unlock_stores(int fd)
{
	if (fd >= 0)
		close(fd);
}

static int find_item(const struct store *s, uint64_t id)
{
	uint32_t i, n = s->h ? s->h->count : 0;
	const struct rec *r = n ? recs(s) : NULL;
	for (i = 0; i < n; i++)
		if (r[i].id == id)
			return (int)i;
	return -1;
}

/* Replace a file in one step. There is no fsync(): it would wake the disk for
 * data that can be downloaded again. */
static int write_file(const char *path, const char *tmp, const void *data, size_t n)
{
	const char *p = data;
	int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
	if (fd < 0)
		return 0;
	while (n) {
		ssize_t w = write(fd, p, n);
		if (w < 0 && errno == EINTR)
			continue;
		if (w <= 0)
			break;
		p += w;
		n -= (size_t)w;
	}
	if (close(fd) || n || rename(tmp, path)) {
		unlink(tmp);
		return 0;
	}
	return 1;
}

/* An article or a feed on its way to a file. */
struct item {
	uint64_t id;
	int64_t time;
	uint32_t flags, rules, seq;
	const char *title, *link, *author, *body;
	const char *full;    /* text of the web page or NULL */
};

struct meta {
	const char *title, *site, *url, *source, *etag, *modified, *error;
	int64_t checked, retry, since, good;
	uint64_t hash;
};

static struct item stored_item(const struct store *s, const struct rec *r, uint32_t seq)
{
	return (struct item){
		.id = r->id, .time = r->time, .flags = r->flags, .rules = r->rules,
		.seq = seq, .title = str(s, r->title), .link = str(s, r->link),
		.author = str(s, r->author), .body = str(s, r->body),
		.full = full_text(s, r),
	};
}

static uint32_t add_string(struct sb *b, uint32_t empty, const char *s)
{
	uint32_t at = (uint32_t)b->len;
	if (!s || !*s)
		return empty;
	sb_add(b, s, strlen(s) + 1);
	return at;
}

/* Write a feed file, unless only the head differs from the old one. */
static int store_write(uint64_t key, struct store *old, const struct meta *m,
                       const struct item *items, uint32_t n)
{
	char path[600], tmp[600];
	struct head h = { .order = STORE_ORDER, .count = n, .checked = m->checked,
	                  .retry = m->retry, .hash = m->hash, .since = m->since,
	                  .good = m->good };
	struct sb b = { 0 };
	struct rec *r = calloc(n ? n : 1, sizeof *r);
	uint32_t i, empty;
	int ok;

	if (!r)
		return 0;
	memcpy(h.magic, store_magic, 8);
	snprintf(h.error, sizeof h.error, "%s", m->error ? m->error : "");
	sb_add(&b, &h, sizeof h);
	sb_add(&b, r, n * sizeof *r);
	empty = (uint32_t)b.len;
	sb_add(&b, "", 1);
	h.title = add_string(&b, empty, m->title);
	h.site = add_string(&b, empty, m->site);
	h.url = add_string(&b, empty, m->url);
	h.source = add_string(&b, empty, m->source);
	h.etag = add_string(&b, empty, m->etag);
	h.modified = add_string(&b, empty, m->modified);
	for (i = 0; i < n; i++) {
		r[i].id = items[i].id;
		r[i].time = items[i].time;
		r[i].flags = (items[i].flags & ~F_FULL) | (items[i].full ? F_FULL : 0);
		r[i].rules = items[i].rules;
		r[i].title = add_string(&b, empty, items[i].title);
	}
	for (i = 0; i < n; i++) {
		r[i].author = add_string(&b, empty, items[i].author);
		r[i].link = add_string(&b, empty, items[i].link);
	}
	for (i = 0; i < n; i++) {
		if (!items[i].full) {
			r[i].body = add_string(&b, empty, items[i].body);
			continue;
		}
		r[i].body = (uint32_t)b.len;
		sb_add(&b, items[i].body, strlen(items[i].body) + 1);
		sb_add(&b, items[i].full, strlen(items[i].full) + 1);
	}
	if (b.failed) {
		free(r);
		sb_free(&b);
		return 0;
	}
	memcpy(b.p, &h, sizeof h);
	memcpy(b.p + sizeof h, r, n * sizeof *r);
	free(r);
	if (old->h && old->size == b.len &&
	    !memcmp(old->h + 1, b.p + sizeof h, b.len - sizeof h)) {
		memcpy(old->h, &h, sizeof h);
		ok = 1;
	} else {
		store_path(path, sizeof path, key, "feed");
		store_path(tmp, sizeof tmp, key, "new");
		ok = write_file(path, tmp, b.p, b.len);
	}
	sb_free(&b);
	return ok;
}

/* ------------------------------------------------------------ subscriptions */

struct feed {
	char *url, *name; /* name is NULL unless the user gave one */
	uint64_t key;
	struct store s;
	int unread;
	int folder;       /* index or -1 */
	int every;        /* minutes between updates, 0 = only by hand, -1 = default */
	int wanted, busy; /* waiting for the child, in the child's hands */
	int64_t tried;
};

static struct feed *feeds;
static int nfeeds;

/* Folders are in the order of the feeds file. One that has no feeds is not
 * shown. */
static struct folder {
	char *name;
	int every;        /* for its feeds that have none */
	int folded;
} *folders;
static int nfolders;

static const char *folder_name(const struct feed *f)
{
	return f->folder < 0 ? "" : folders[f->folder].name;
}

/* Find a folder, or make it. Returns -1 for the empty name. */
static int get_folder(const char *name)
{
	struct folder *p;
	int i;

	if (!*name)
		return -1;
	for (i = 0; i < nfolders; i++)
		if (!strcasecmp(folders[i].name, name))
			return i;
	p = realloc(folders, (size_t)(nfolders + 1) * sizeof *p);
	if (!p)
		die("out of memory");
	folders = p;
	folders[nfolders] = (struct folder){ .name = strdup(name), .every = -1 };
	if (!folders[nfolders].name)
		die("out of memory");
	return nfolders++;
}

/* The minutes between the updates of a feed if it has a time of its own,
 * otherwise -1. */
static int own_time(const struct feed *f)
{
	return f->every >= 0 ? f->every : f->folder >= 0 ? folders[f->folder].every : -1;
}

/* Read a time such as 90, 30m, 6h or 1d. Returns minutes, or -1 if it is
 * something else or not from 5 minutes to 30 days. 0 is fine too. */
static int parse_time(const char *s, size_t n)
{
	int v = 0;
	size_t i;

	for (i = 0; i < n && s[i] >= '0' && s[i] <= '9' && v < 100000; i++)
		v = v * 10 + s[i] - '0';
	if (!i)
		return -1;
	if (i < n) {
		int unit = lower(s[i++]);
		v *= unit == 'm' ? 1 : unit == 'h' ? 60 : unit == 'd' ? 1440 : 0;
		if (!strchr("mhd", unit) || !unit)
			return -1;
	}
	return i == n && (!v || (v >= 5 && v <= 43200)) ? v : -1;
}

static const char *format_time(int minutes, char *out, size_t size)
{
	if (minutes && minutes % 1440 == 0)
		snprintf(out, size, "%dd", minutes / 1440);
	else if (minutes && minutes % 60 == 0)
		snprintf(out, size, "%dh", minutes / 60);
	else
		snprintf(out, size, minutes ? "%dm" : "%d", minutes);
	return out;
}

/* Read "every=TIME" if it is next. Returns 0 if the time is not valid. */
static int take_every(const char **s, int *every)
{
	size_t n;

	*every = -1;
	*s += strspn(*s, " \t\r\n");
	if (strncasecmp(*s, "every=", 6))
		return 1;
	*s += 6;
	n = strcspn(*s, " \t\r\n");
	*every = parse_time(*s, n);
	*s += n;
	*s += strspn(*s, " \t\r\n");
	return *every >= 0;
}

/* Read a line such as "[News] every=1h". Returns 1, or 0 if it is something
 * else, or -1 if there is a mistake. "[]" ends a folder. */
static int parse_folder_line(const char *line, char *name, size_t size, int *every)
{
	const char *end;
	size_t n;

	*name = 0;
	*every = -1;
	line += strspn(line, " \t\r\n");
	if (*line != '[')
		return 0;
	line++;
	line += strspn(line, " \t");
	end = strchr(line, ']');
	if (!end)
		return -1;
	for (n = (size_t)(end - line); n && is_space(line[n - 1]); n--)
		;
	snprintf(name, size, "%.*s", (int)n, line);
	line = end + 1;
	return take_every(&line, every) && !*line ? 1 : -1;
}

static struct feed *add_feed(const char *url, const char *name)
{
	struct feed *f;
	uint64_t key = hash_bytes(url, strlen(url));
	int i;

	for (i = 0; i < nfeeds; i++)
		if (feeds[i].key == key)
			return NULL;
	if (nfeeds == MAX_FEEDS)
		return NULL;
	if (nfeeds % 32 == 0) {
		f = realloc(feeds, (size_t)(nfeeds + 32) * sizeof *f);
		if (!f)
			die("out of memory");
		feeds = f;
	}
	f = &feeds[nfeeds++];
	memset(f, 0, sizeof *f);
	f->key = key;
	f->folder = f->every = -1;
	f->url = strdup(url);
	f->name = name && *name ? strdup(name) : NULL;
	if (!f->url)
		die("out of memory");
	return f;
}

static void feeds_path(char *out, size_t size)
{
	snprintf(out, size, "%s/feeds", config_dir);
}

/* Split a line of the feeds file: "URL [every=TIME] [NAME]". Returns 1, or 0 if
 * it has no feed, or -1 if the time is not valid. */
static int parse_feed_line(const char *line, char *url, size_t size,
                           char *name, size_t namesize, int *every)
{
	int ok;
	size_t n, len;
	line += strspn(line, " \t\r\n");
	if (!*line || *line == '#' || *line == '[')
		return 0;
	n = strcspn(line, " \t\r\n");
	if (is_http(line)) {
		if (!clean_url(url, size, line, n))
			return 0;
	} else if (n + 9 > size || memmem(line, n, "://", 3) ||
	           snprintf(url, size, "https://%.*s", (int)n, line) < 0) {
		return 0;
	}
	line += n;
	ok = take_every(&line, every);
	len = strlen(line);
	while (len && is_space(line[len - 1]))
		len--;
	snprintf(name, namesize, "%.*s", (int)len, line);
	return ok ? 1 : -1;
}

static void read_feeds(void)
{
	char path[600], *line = NULL;
	size_t cap = 0;
	int number = 0, folder = -1;
	FILE *f;

	feeds_path(path, sizeof path);
	f = fopen(path, "re");
	if (!f)
		return;
	while (getline(&line, &cap, f) > 0) {
		char url[MAX_URL], name[256];
		int every, kind = parse_folder_line(line, name, sizeof name, &every);
		number++;
		if (kind > 0) {
			folder = get_folder(name);
			if (folder >= 0 && every >= 0)
				folders[folder].every = every;
		} else if (!kind) {
			struct feed *feed;
			kind = parse_feed_line(line, url, sizeof url, name, sizeof name, &every);
			feed = kind > 0 ? add_feed(url, name) : NULL;
			if (feed) {
				feed->folder = folder;
				feed->every = every;
			}
		}
		if (kind < 0)
			die("%s:%d: expected \"[FOLDER] every=TIME\" or \"URL every=TIME NAME\", "
			    "where the time is like 30m, 6h or 1d", path, number);
	}
	free(line);
	fclose(f);
}

static void feed_line(struct sb *out, const struct feed *f)
{
	char time[16];

	sb_str(out, f->url);
	if (f->every >= 0) {
		sb_str(out, " every=");
		sb_str(out, format_time(f->every, time, sizeof time));
	}
	if (f->name) {
		sb_char(out, ' ');
		sb_str(out, f->name);
	}
	sb_char(out, '\n');
}

static void header_line(struct sb *out, const char *name, int every)
{
	char time[16];

	sb_char(out, '[');
	sb_str(out, name);
	sb_char(out, ']');
	if (every >= 0) {
		sb_str(out, " every=");
		sb_str(out, format_time(every, time, sizeof time));
	}
	sb_char(out, '\n');
}

/* A change to the feeds file. The rest of the file, such as comments, stays as
 * it is. */
struct change {
	uint64_t key;         /* the feed whose line is removed or replaced */
	const char *line;     /* the new line of a feed, or NULL */
	const char *folder;   /* where the line goes, NULL = where the old one was */
	const char *header;   /* the folder whose heading is replaced, or NULL */
	const char *heading;  /* the new heading */
};

static int change_feeds(const struct change *c)
{
	char path[600], real[PATH_MAX], tmp[PATH_MAX + 8], *line = NULL;
	char url[MAX_URL], name[256], cur[256] = "";
	const size_t none = SIZE_MAX;
	size_t cap = 0, at = none, first = none, note = none;
	struct sb b = { 0 }, out = { 0 };
	FILE *file;
	int lock, ok, every;

	feeds_path(path, sizeof path);
	if (!realpath(path, real)) /* a link to the file stays a link */
		snprintf(real, sizeof real, "%s", path);
	snprintf(tmp, sizeof tmp, "%s.new", real);
	lock = lock_stores();
	file = fopen(real, "re");
	if (!file && errno != ENOENT) {
		unlock_stores(lock);
		return 0;
	}
	while (file && getline(&line, &cap, file) > 0) {
		const char *s = line + strspn(line, " \t\r\n");
		size_t start = b.len;
		int header = parse_folder_line(line, name, sizeof name, &every) != 0;
		if (header) {
			if (first == none)
				first = note != none ? note : start;
			strcpy(cur, name);
			if (c->header && !strcasecmp(name, c->header))
				sb_str(&b, c->heading);
			else
				sb_str(&b, line);
		} else if (parse_feed_line(line, url, sizeof url, name, sizeof name, &every) &&
		           hash_bytes(url, strlen(url)) == c->key) {
			if (c->line && !c->folder)
				sb_str(&b, c->line);
		} else {
			sb_str(&b, line);
			header = *s && *s != '#'; /* or a feed */
		}
		if (b.len > start && b.p[b.len - 1] != '\n')
			sb_char(&b, '\n');
		if (header && c->folder && !strcasecmp(cur, c->folder))
			at = b.len;
		if (*s != '#') /* comments before a heading belong to it */
			note = none;
		else if (note == none)
			note = start;
	}
	ok = !file || !ferror(file);
	if (file)
		fclose(file);
	free(line);
	if (c->line && c->folder) {
		if (at == none && !*c->folder && first != none)
			at = first;
		if (at == none)
			at = b.len;
		sb_add(&out, sb_text(&b), at);
		if (*c->folder && at == b.len && get_folder(c->folder) >= 0) {
			/* A new folder, unless the last line was in it. */
			if (strcasecmp(cur, c->folder)) {
				if (out.len)
					sb_char(&out, '\n');
				header_line(&out, c->folder, -1);
			}
		}
		sb_str(&out, c->line);
		sb_str(&out, sb_text(&b) + at);
	} else {
		sb_str(&out, sb_text(&b));
	}
	ok = ok && !b.failed && !out.failed && write_file(real, tmp, sb_text(&out), out.len);
	sb_free(&b);
	sb_free(&out);
	unlock_stores(lock);
	return ok;
}

/* Returns NULL or an error message. */
static const char *subscribe(const char *text, const char *name, const char *folder,
                             struct feed **out)
{
	char url[MAX_URL], rest[256];
	struct sb line = { 0 };
	struct feed *f;
	int every, ok;

	ok = parse_feed_line(text, url, sizeof url, rest, sizeof rest, &every);
	if (ok < 0)
		return "The time must be like every=30m, every=6h or every=1d";
	if (!ok)
		return "That is not a http or https address";
	if (!name || !*name)
		name = rest;
	f = add_feed(url, name);
	if (!f)
		return nfeeds == MAX_FEEDS ? "Too many feeds" : "Already on the list";
	f->every = every;
	f->folder = get_folder(folder);
	feed_line(&line, f);
	ok = !line.failed && change_feeds(&(struct change){ .line = line.p, .folder = folder });
	sb_free(&line);
	if (!ok) {
		nfeeds--;
		return "Cannot write the feeds file";
	}
	if (out)
		*out = f;
	return NULL;
}

static int unsubscribe(int index)
{
	char path[600];
	struct feed *f = &feeds[index];

	if (!change_feeds(&(struct change){ .key = f->key }))
		return 0;
	store_path(path, sizeof path, f->key, "feed");
	unlink(path);
	store_close(&f->s);
	free(f->url);
	free(f->name);
	memmove(f, f + 1, (size_t)(nfeeds - index - 1) * sizeof *f);
	nfeeds--;
	return 1;
}

/* Move a feed to the end of a folder, which is made if needed. */
static int move_feed(int index, const char *folder)
{
	struct feed f = feeds[index];
	struct sb line = { 0 };
	int ok;

	feed_line(&line, &f);
	ok = !line.failed && change_feeds(&(struct change){
		.key = f.key, .line = line.p, .folder = folder });
	sb_free(&line);
	if (!ok)
		return 0;
	f.folder = get_folder(folder);
	memmove(&feeds[index], &feeds[index + 1], (size_t)(nfeeds - index - 1) * sizeof f);
	feeds[nfeeds - 1] = f;
	return 1;
}

static int set_feed_time(struct feed *f, int every)
{
	struct sb line = { 0 };
	int ok, old = f->every;

	f->every = every;
	feed_line(&line, f);
	ok = !line.failed && change_feeds(&(struct change){ .key = f->key, .line = line.p });
	sb_free(&line);
	if (!ok)
		f->every = old;
	return ok;
}

/* Change the name or the time of a folder. Returns its index, which is another
 * one if there already is a folder with the new name, or -1. */
static int change_folder(int index, const char *name, int every)
{
	struct sb line = { 0 };
	char *copy = strdup(name);
	int ok, i, to;

	header_line(&line, name, every);
	ok = copy && !line.failed && change_feeds(&(struct change){
		.header = folders[index].name, .heading = line.p });
	sb_free(&line);
	if (!ok) {
		free(copy);
		return -1;
	}
	for (to = 0; to < nfolders; to++)
		if (to != index && !strcasecmp(folders[to].name, name))
			break;
	if (to < nfolders) {
		free(copy);
		for (i = 0; i < nfeeds; i++)
			if (feeds[i].folder == index)
				feeds[i].folder = to;
		if (every >= 0)
			folders[to].every = every;
		return to;
	}
	free(folders[index].name);
	folders[index].name = copy;
	folders[index].every = every;
	return index;
}

/* Returns 1 if the file had changed. */
static int sync_feed(struct feed *f)
{
	uint32_t i;
	if (!store_sync(&f->s, f->key))
		return 0;
	f->unread = 0;
	for (i = 0; i < f->s.h->count; i++)
		f->unread += is_unread(recs(&f->s)[i].flags);
	return 1;
}

static const char *feed_name(const struct feed *f)
{
	if (f->name)
		return f->name;
	if (f->s.h && *str(&f->s, f->s.h->title))
		return str(&f->s, f->s.h->title);
	return url_host(f->url);
}

/* ------------------------------------------------------------------- rules */

/* Every article has a note of the rules that it was judged by, so a change of
 * the rules reaches the stored articles exactly once, without a separate file
 * for the results. */
static struct rule {
	uint32_t action;      /* flags for the article */
	enum { R_TITLE, R_AUTHOR, R_TEXT, R_LINK, R_ANY } field;
	int whole;            /* only whole words */
	char *words, *feed;   /* feed is NULL for all feeds */
} *rules;
static int nrules;
static uint32_t rules_id;     /* 0 = there are no rules */
static char rules_error[200]; /* the first mistake in the file */

static void rules_path(char *out, size_t size)
{
	snprintf(out, size, "%s/rules", config_dir);
}

/* Read one line. Returns an error message or NULL. */
static const char *add_rule(char *s, char **feed)
{
	static const struct { const char *name; uint32_t action; } actions[] = {
		{ "hide", F_HIDE }, { "read", F_READ | F_SKIP }, { "star", F_STAR },
	};
	static const char *const fields[] = { "title:", "author:", "text:", "link:", "any:" };
	struct rule r = { 0 }, *p;
	size_t n, i;

	s += strspn(s, " \t\r\n");
	for (n = strlen(s); n && is_space(s[n - 1]); n--)
		s[n - 1] = 0;
	if (!*s || *s == '#')
		return NULL;
	if (*s == '[') {
		if (n < 3 || s[n - 1] != ']')
			return "expected [part of the name, folder or address of a feed]";
		s[n - 1] = 0;
		free(*feed);
		*feed = strcmp(s + 1, "*") ? strdup(s + 1) : NULL;
		return NULL;
	}
	n = strcspn(s, " \t");
	for (i = 0; i < LEN(actions); i++)
		if (strlen(actions[i].name) == n && !strncasecmp(s, actions[i].name, n))
			r.action = actions[i].action;
	if (!r.action)
		return "a rule starts with hide, read or star";
	s += n;
	s += strspn(s, " \t");
	for (i = 0; i < LEN(fields); i++)
		if (!strncasecmp(s, fields[i], strlen(fields[i]))) {
			r.field = i;
			s += strlen(fields[i]);
			s += strspn(s, " \t");
			break;
		}
	n = strlen(s);
	if (n > 2 && *s == '"' && s[n - 1] == '"') {
		r.whole = 1;
		s[n - 1] = 0;
		s++;
	}
	if (!*s)
		return "the words to look for are missing";
	p = realloc(rules, (size_t)(nrules + 1) * sizeof *rules);
	if (!p)
		return "out of memory";
	rules = p;
	r.words = strdup(s);
	r.feed = *feed ? strdup(*feed) : NULL;
	if (!r.words || (*feed && !r.feed))
		return "out of memory";
	rules[nrules++] = r;
	return NULL;
}

/* Read the rules if the file has changed. Returns 1 if it had. */
static int load_rules(void)
{
	static struct stat seen;
	char path[600], *line = NULL, *feed = NULL;
	struct stat st = { 0 };
	struct sb all = { 0 };
	size_t cap = 0;
	int number = 0;
	FILE *f;

	rules_path(path, sizeof path);
	if (stat(path, &st))
		memset(&st, 0, sizeof st);
	if (st.st_ino == seen.st_ino && st.st_size == seen.st_size &&
	    st.st_mtim.tv_sec == seen.st_mtim.tv_sec &&
	    st.st_mtim.tv_nsec == seen.st_mtim.tv_nsec)
		return 0;
	seen = st;
	while (nrules) {
		nrules--;
		free(rules[nrules].words);
		free(rules[nrules].feed);
	}
	rules_error[0] = 0;
	f = fopen(path, "re");
	while (f && getline(&line, &cap, f) > 0) {
		const char *error;
		number++;
		sb_str(&all, line);
		error = add_rule(line, &feed);
		if (error && !*rules_error)
			snprintf(rules_error, sizeof rules_error, "rules, line %d: %s",
			         number, error);
	}
	if (f)
		fclose(f);
	free(line);
	free(feed);
	rules_id = nrules ? (uint32_t)hash_bytes(sb_text(&all), all.len) | 1 : 0;
	sb_free(&all);
	return 1;
}

/* Identifies the rules of a feed. Its folder counts too, since a rule can name
 * the folder. */
static uint32_t rules_of(const struct feed *f)
{
	const char *folder = folder_name(f);
	if (!rules_id || !*folder)
		return rules_id;
	return (rules_id ^ (uint32_t)hash_bytes(folder, strlen(folder))) | 1;
}

/* What the rules say about an article. feed_title may be NULL. */
static uint32_t judge(const struct feed *f, const char *feed_title, const struct item *it)
{
	uint32_t result = 0;
	int i;

	for (i = 0; i < nrules; i++) {
		const struct rule *r = &rules[i];
		const char *w = r->words;
		if (r->feed && !contains(f->url, r->feed) &&
		    !contains(folder_name(f), r->feed) &&
		    !(f->name && contains(f->name, r->feed)) &&
		    !(feed_title && contains(feed_title, r->feed)))
			continue;
		if (((r->field == R_TITLE || r->field == R_ANY) &&
		     find_words(it->title, w, r->whole)) ||
		    ((r->field == R_AUTHOR || r->field == R_ANY) &&
		     find_words(it->author, w, r->whole)) ||
		    (r->field == R_LINK && find_words(it->link, w, r->whole)) ||
		    ((r->field == R_TEXT || r->field == R_ANY) &&
		     find_words(it->body, w, r->whole)))
			result |= r->action;
	}
	return result;
}

/* Bring the hidden articles up to date after the rules have changed. Stars and
 * read marks are given only to new articles: the user may have changed them. */
static void apply_rules(void)
{
	int i, lock = -1;
	uint32_t k;

	for (i = 0; i < nfeeds; i++) {
		struct feed *f = &feeds[i];
		uint32_t id = rules_of(f);
		for (k = 0; f->s.h && k < f->s.h->count; k++)
			if (recs(&f->s)[k].rules != id)
				break;
		if (!f->s.h || k == f->s.h->count)
			continue;
		if (lock < 0)
			lock = lock_stores();
		sync_feed(f);
		f->unread = 0;
		for (k = 0; k < f->s.h->count; k++) {
			struct rec *r = &recs(&f->s)[k];
			if (r->rules != id) {
				struct item it = stored_item(&f->s, r, 0);
				uint32_t hide = judge(f, str(&f->s, f->s.h->title), &it) & F_HIDE;
				r->flags = (r->flags & ~F_HIDE) | hide;
				r->rules = id;
			}
			f->unread += is_unread(r->flags);
		}
	}
	unlock_stores(lock);
}

/* ------------------------------------------------------------------- gzip */

struct inflate {
	const unsigned char *p, *end;
	uint64_t bits;
	unsigned n;      /* number of valid bits */
	struct sb *out;
	int bad;
};

struct huffman {
	uint16_t fast[512];       /* symbol << 4 | length, 0 = longer than 9 bits */
	uint16_t count[16], symbol[288];
};

/* The gzip trailer follows the data, so running out of bytes is an error. */
static void need_bits(struct inflate *z, unsigned n)
{
	while (z->n < n) {
		if (z->p == z->end) {
			z->bad = 1;
			z->bits = 0;
			z->n = n;
			return;
		}
		z->bits |= (uint64_t)*z->p++ << z->n;
		z->n += 8;
	}
}

static unsigned get_bits(struct inflate *z, unsigned n)
{
	unsigned v;
	need_bits(z, n);
	v = (unsigned)(z->bits & ((1u << n) - 1));
	z->bits >>= n;
	z->n -= n;
	return v;
}

static int build_huffman(struct huffman *h, const unsigned char *len, int n)
{
	uint16_t offset[16], code = 0, next[16];
	int i, left = 1;

	memset(h, 0, sizeof *h);
	for (i = 0; i < n; i++)
		h->count[len[i]]++;
	h->count[0] = 0;
	offset[1] = 0;
	for (i = 1; i < 16; i++) {
		left = left * 2 - h->count[i];
		if (left < 0)
			return 0; /* more codes than fit */
		code = (uint16_t)((code + h->count[i - 1]) << 1);
		next[i] = code;
		if (i < 15)
			offset[i + 1] = (uint16_t)(offset[i] + h->count[i]);
	}
	for (i = 0; i < n; i++) {
		int l = len[i], k;
		unsigned c, rev = 0;
		if (!l)
			continue;
		h->symbol[offset[l]++] = (uint16_t)i;
		c = next[l]++;
		if (l > 9)
			continue;
		for (k = 0; k < l; k++)
			rev |= (c >> k & 1) << (l - 1 - k);
		for (; rev < 512; rev += 1u << l)
			h->fast[rev] = (uint16_t)(i << 4 | l);
	}
	return 1;
}

static int get_symbol(struct inflate *z, const struct huffman *h)
{
	int code = 0, first = 0, index = 0, len;
	unsigned e;

	need_bits(z, 15);
	e = h->fast[z->bits & 511];
	if (e) {
		z->bits >>= e & 15;
		z->n -= e & 15;
		return (int)(e >> 4);
	}
	for (len = 1; len < 16; len++) {
		int count = h->count[len];
		code |= (int)(z->bits & 1);
		z->bits >>= 1;
		z->n--;
		if (code - count < first)
			return h->symbol[index + (code - first)];
		index += count;
		first = (first + count) << 1;
		code <<= 1;
	}
	z->bad = 1;
	return -1;
}

static void inflate_codes(struct inflate *z, const struct huffman *lit,
                          const struct huffman *dist)
{
	static const uint16_t lbase[] = { 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17,
		19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258 };
	static const uint8_t lextra[] = { 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2,
		2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0 };
	static const uint16_t dbase[] = { 1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49,
		65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097,
		6145, 8193, 12289, 16385, 24577 };
	struct sb *o = z->out;

	while (!z->bad) {
		int s = get_symbol(z, lit);
		size_t len, d, i;
		if (s == 256 || z->bad)
			return;
		if (o->len + 300 > o->cap && !sb_reserve(o, o->cap + 300))
			break;
		if (o->len > MAX_RESPONSE)
			break;
		if (s < 256) {
			o->p[o->len++] = (char)s;
			continue;
		}
		s -= 257;
		if (s >= (int)LEN(lbase))
			break;
		len = lbase[s] + get_bits(z, lextra[s]);
		s = get_symbol(z, dist);
		if (s < 0 || s >= (int)LEN(dbase))
			break;
		d = dbase[s] + get_bits(z, s < 4 ? 0 : (unsigned)s / 2 - 1);
		if (d > o->len)
			break;
		for (i = 0; i < len; i++, o->len++) /* may overlap */
			o->p[o->len] = o->p[o->len - d];
	}
	z->bad = 1;
}

static int read_tables(struct inflate *z, struct huffman *lit, struct huffman *dist)
{
	static const uint8_t order[] = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4,
		12, 3, 13, 2, 14, 1, 15 };
	unsigned char len[320] = { 0 };
	int nlit = (int)get_bits(z, 5) + 257, ndist = (int)get_bits(z, 5) + 1;
	int ncode = (int)get_bits(z, 4) + 4, i;

	for (i = 0; i < ncode; i++)
		len[order[i]] = (unsigned char)get_bits(z, 3);
	if (nlit > 286 || !build_huffman(lit, len, 19))
		return 0;
	memset(len, 0, sizeof len);
	for (i = 0; i < nlit + ndist;) {
		int s = get_symbol(z, lit), times, value = 0;
		if (z->bad)
			return 0;
		if (s < 16) {
			len[i++] = (unsigned char)s;
			continue;
		}
		if (s == 16) {
			if (!i)
				return 0;
			value = len[i - 1];
			times = 3 + (int)get_bits(z, 2);
		} else {
			times = s == 17 ? 3 + (int)get_bits(z, 3) : 11 + (int)get_bits(z, 7);
		}
		if (i + times > nlit + ndist)
			return 0;
		while (times--)
			len[i++] = (unsigned char)value;
	}
	return build_huffman(dist, len + nlit, ndist) && build_huffman(lit, len, nlit);
}

static int gunzip(struct sb *out, const void *data, size_t n)
{
	struct inflate z = { .p = data, .end = (const unsigned char *)data + n,
	                     .out = out };
	struct { struct huffman lit, dist; } *t;
	unsigned flags, last;

	if (n < 18 || z.p[0] != 0x1F || z.p[1] != 0x8B || z.p[2] != 8)
		return 0;
	flags = z.p[3];
	z.p += 10;
	if (flags & 4) {
		size_t extra = z.p[0] | (size_t)z.p[1] << 8;
		if (extra + 2 > (size_t)(z.end - z.p))
			return 0;
		z.p += extra + 2;
	}
	for (last = 8; last <= 16; last <<= 1) /* file name, comment */
		if (flags & last) {
			const unsigned char *e = memchr(z.p, 0, (size_t)(z.end - z.p));
			if (!e)
				return 0;
			z.p = e + 1;
		}
	if (flags & 2)
		z.p += z.end - z.p >= 2 ? 2 : 0;
	t = malloc(sizeof *t);
	if (!t || !sb_reserve(out, n * 4)) {
		free(t);
		return 0;
	}
	do {
		unsigned type;
		last = get_bits(&z, 1);
		type = get_bits(&z, 2);
		if (type == 0) {
			size_t len;
			get_bits(&z, z.n & 7);
			len = get_bits(&z, 16);
			if (get_bits(&z, 16) != (len ^ 0xFFFF))
				z.bad = 1;
			for (; len && !z.bad; len--)
				sb_char(out, (char)get_bits(&z, 8));
		} else if (type == 1) {
			unsigned char len[288];
			memset(len, 8, 144);
			memset(len + 144, 9, 112);
			memset(len + 256, 7, 24);
			memset(len + 280, 8, 8);
			build_huffman(&t->lit, len, 288);
			memset(len, 5, 30);
			build_huffman(&t->dist, len, 30);
			inflate_codes(&z, &t->lit, &t->dist);
		} else if (type == 2 && read_tables(&z, &t->lit, &t->dist)) {
			inflate_codes(&z, &t->lit, &t->dist);
		} else {
			z.bad = 1;
		}
	} while (!last && !z.bad && !out->failed && out->len <= MAX_RESPONSE);
	free(t);
	if (z.bad || out->failed || out->len > MAX_RESPONSE)
		return 0;
	out->p[out->len] = 0;
	return 1;
}

/* ------------------------------------------------------------- HTTP client */

static SSL_CTX *tls;

struct http {
	int fd;
	SSL *ssl;
	int64_t deadline;
	struct sb b;         /* the whole response */
	size_t body;         /* where the body starts */
	int status;
	int page;            /* a web page is wanted, not a feed */
	char error[96];
};

static int tls_init(void)
{
	tls = SSL_CTX_new(TLS_client_method());
	if (!tls || !SSL_CTX_set_default_verify_paths(tls))
		return 0;
	SSL_CTX_set_min_proto_version(tls, TLS1_2_VERSION);
	SSL_CTX_set_verify(tls, SSL_VERIFY_PEER, NULL);
	SSL_CTX_set_session_cache_mode(tls, SSL_SESS_CACHE_OFF);
	SSL_CTX_set_options(tls, SSL_OP_IGNORE_UNEXPECTED_EOF);
	return 1;
}

static void http_close(struct http *c)
{
	ERR_clear_error();
	if (c->ssl)
		SSL_free(c->ssl);
	if (c->fd >= 0)
		close(c->fd);
	c->ssl = NULL;
	c->fd = -1;
}

static int http_fail(struct http *c, const char *error)
{
	snprintf(c->error, sizeof c->error, "%s",
	         mono_s() >= c->deadline ? "the server is too slow" : error);
	return 0;
}

static int http_connect(struct http *c, const char *host, const char *port, int https)
{
	struct addrinfo hints = { .ai_flags = AI_ADDRCONFIG,
	                          .ai_socktype = SOCK_STREAM };
	struct addrinfo *list, *ai;
	struct timeval tv = { .tv_sec = IO_TIMEOUT };
	int r;

	if (!host[strspn(host, "0123456789.")] || strchr(host, ':'))
		hints.ai_flags = AI_NUMERICHOST;
	if (getaddrinfo(host, port, &hints, &list))
		return http_fail(c, "cannot find the server");
	for (ai = list; ai && mono_s() < c->deadline; ai = ai->ai_next) {
		c->fd = socket(ai->ai_family, SOCK_STREAM | SOCK_CLOEXEC, 0);
		if (c->fd < 0)
			continue;
		setsockopt(c->fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
		setsockopt(c->fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
		if (!connect(c->fd, ai->ai_addr, ai->ai_addrlen))
			break;
		close(c->fd);
		c->fd = -1;
	}
	freeaddrinfo(list);
	if (c->fd < 0)
		return http_fail(c, "cannot connect to the server");
	if (!https)
		return 1;
	ERR_clear_error();
	c->ssl = SSL_new(tls);
	if (!c->ssl || !SSL_set_tlsext_host_name(c->ssl, host) ||
	    !SSL_set1_host(c->ssl, host) || !SSL_set_fd(c->ssl, c->fd))
		return http_fail(c, "TLS setup failed");
	r = SSL_connect(c->ssl);
	if (r == 1)
		return 1;
	return http_fail(c, SSL_get_verify_result(c->ssl) != X509_V_OK ?
	                 "the certificate is not valid" : "TLS handshake failed");
}

/* Returns 1 on data, 0 at the end, -1 on an error. */
static int http_read(struct http *c)
{
	ssize_t n;
	size_t room;

	if (c->b.len > MAX_RESPONSE || mono_s() >= c->deadline ||
	    (c->b.cap - c->b.len < 4096 && !sb_reserve(&c->b, 16384)))
		return -1;
	room = c->b.cap - c->b.len - 1;
	if (c->ssl) {
		ERR_clear_error();
		n = SSL_read(c->ssl, c->b.p + c->b.len, (int)room);
		if (n <= 0)
			return SSL_get_error(c->ssl, (int)n) == SSL_ERROR_ZERO_RETURN ? 0 : -1;
	} else {
		while ((n = read(c->fd, c->b.p + c->b.len, room)) < 0 && errno == EINTR)
			;
		if (n <= 0)
			return (int)n;
	}
	c->b.len += (size_t)n;
	c->b.p[c->b.len] = 0;
	return 1;
}

static int http_write(struct http *c, const char *s, size_t n)
{
	while (n) {
		ssize_t w;
		ERR_clear_error();
		w = c->ssl ? SSL_write(c->ssl, s, (int)n) : write(c->fd, s, n);
		if (w <= 0)
			return 0;
		s += w;
		n -= (size_t)w;
	}
	return 1;
}

/* Copies a header to out. Works only after the header block was cut off. */
static int http_header(const struct http *c, const char *name, char *out, size_t size)
{
	char key[64];
	const char *p;
	size_t n;

	snprintf(key, sizeof key, "\r\n%s:", name);
	p = strcasestr(c->b.p, key);
	*out = 0;
	if (!p)
		return 0;
	p += strlen(key);
	p += strspn(p, " \t");
	n = strcspn(p, "\r\n");
	if (n >= size)
		return 0;
	memcpy(out, p, n);
	out[n] = 0;
	return 1;
}

/* Decode a chunked body in place, reading more as needed. */
static int read_chunked(struct http *c)
{
	struct sb *b = &c->b;
	size_t in = c->body, out = c->body;

	for (;;) {
		char *eol, *end;
		unsigned long size;
		size_t data;
		while (!(eol = memmem(b->p + in, b->len - in, "\r\n", 2)))
			if (http_read(c) <= 0)
				return 0;
		size = strtoul(b->p + in, &end, 16);
		if (end == b->p + in || size > MAX_RESPONSE)
			return 0;
		data = (size_t)(eol - b->p) + 2;
		if (!size)
			break;
		while (b->len < data + size + 2)
			if (http_read(c) <= 0)
				return 0;
		memmove(b->p + out, b->p + data, size);
		out += size;
		in = data + size + 2;
	}
	b->len = out;
	b->p[out] = 0;
	return 1;
}

static int read_response(struct http *c)
{
	char value[64], *eoh;
	int r;

	do {
		if (http_read(c) <= 0)
			return 0;
	} while (!(eoh = memmem(c->b.p, c->b.len, "\r\n\r\n", 4)));
	if (sscanf(c->b.p, "HTTP/1.%*c %d", &c->status) != 1)
		return 0;
	c->body = (size_t)(eoh - c->b.p) + 4;
	if (memchr(c->b.p, 0, (size_t)(eoh - c->b.p)))
		return 0;
	eoh[2] = 0; /* header lookups stop here */
	if (c->status != 200) {
		c->b.len = c->body;
		return 1; /* the body is not needed */
	}
	if (http_header(c, "Transfer-Encoding", value, sizeof value) &&
	    strcasestr(value, "chunked"))
		return read_chunked(c);
	if (http_header(c, "Content-Length", value, sizeof value)) {
		size_t len = strtoul(value, NULL, 10);
		if (len > MAX_RESPONSE) {
			c->b.len = MAX_RESPONSE + 1; /* for the error message */
			return 0;
		}
		while (c->b.len < c->body + len)
			if (http_read(c) <= 0)
				return 0;
		c->b.len = c->body + len;
		c->b.p[c->b.len] = 0;
		return 1;
	}
	while ((r = http_read(c)) > 0)
		;
	return !r;
}

/* One request. Returns 0 and sets c->error if there is no usable response. */
static int http_get(struct http *c, const char *url, const char *etag,
                    const char *modified)
{
	char host[256], port[8], request[MAX_URL + 1600];
	const char *p = strstr(url, "://") + 3, *path, *colon;
	int https = lower(url[4]) == 's', n, ok;
	size_t len = strcspn(p, "/?#");

	sb_free(&c->b);
	c->fd = -1;
	c->ssl = NULL;
	c->status = 0;
	c->deadline = mono_s() + HTTP_TIMEOUT;
	path = p + len;
	if (memchr(p, '@', len))
		return http_fail(c, "user names in addresses are not supported");
	colon = *p == '[' ? memchr(p, ']', len) : p;
	colon = colon ? memchr(colon, ':', len - (size_t)(colon - p)) : NULL;
	if (colon)
		snprintf(port, sizeof port, "%.*s", (int)(p + len - colon - 1), colon + 1);
	else
		strcpy(port, https ? "443" : "80");
	n = (int)(colon ? (size_t)(colon - p) : len);
	if (!n || n >= (int)sizeof host)
		return http_fail(c, "the address is not valid");
	if (*p == '[' && n > 2) /* IPv6 */
		snprintf(host, sizeof host, "%.*s", n - 2, p + 1);
	else
		snprintf(host, sizeof host, "%.*s", n, p);

	n = snprintf(request, sizeof request,
		"GET %s%.*s HTTP/1.1\r\nHost: %.*s\r\n"
		"User-Agent: dcrss/" VERSION " (feed reader)\r\n"
		"Accept: %s\r\n"
		"Accept-Encoding: gzip\r\nConnection: close\r\n%s%s%s%s%s%s\r\n",
		*path == '/' ? "" : "/", (int)strcspn(path, "#"), path, (int)len, p,
		c->page ? "text/html, application/xhtml+xml, text/plain;q=0.8, */*;q=0.1" :
		"application/atom+xml, application/rss+xml, "
		"application/xml;q=0.9, text/xml;q=0.9, */*;q=0.5",
		*etag ? "If-None-Match: " : "", etag, *etag ? "\r\n" : "",
		*modified ? "If-Modified-Since: " : "", modified,
		*modified ? "\r\n" : "");
	if (n >= (int)sizeof request)
		return http_fail(c, "the address is too long");
	ok = http_connect(c, host, port, https);
	if (ok && (!http_write(c, request, (size_t)n) || !read_response(c)))
		ok = http_fail(c, c->b.len > MAX_RESPONSE ? c->page ?
		               "the page is too large" : "the feed is too large" :
		               "the connection was lost");
	http_close(c);
	return ok;
}

/* ---------------------------------------------------------------- entities */

static const struct { char name[8]; uint16_t c; } entities[] = {
	{ "amp", '&' }, { "lt", '<' }, { "gt", '>' }, { "quot", '"' },
	{ "apos", '\'' }, /* XML has only these five */
	{ "nbsp", 160 }, { "iexcl", 161 }, { "cent", 162 }, { "pound", 163 },
	{ "curren", 164 }, { "yen", 165 }, { "brvbar", 166 }, { "sect", 167 },
	{ "uml", 168 }, { "copy", 169 }, { "ordf", 170 }, { "laquo", 171 },
	{ "not", 172 }, { "shy", 173 }, { "reg", 174 }, { "macr", 175 },
	{ "deg", 176 }, { "plusmn", 177 }, { "sup2", 178 }, { "sup3", 179 },
	{ "acute", 180 }, { "micro", 181 }, { "para", 182 }, { "middot", 183 },
	{ "cedil", 184 }, { "sup1", 185 }, { "ordm", 186 }, { "raquo", 187 },
	{ "frac14", 188 }, { "frac12", 189 }, { "frac34", 190 }, { "iquest", 191 },
	{ "Agrave", 192 }, { "Aacute", 193 }, { "Acirc", 194 }, { "Atilde", 195 },
	{ "Auml", 196 }, { "Aring", 197 }, { "AElig", 198 }, { "Ccedil", 199 },
	{ "Egrave", 200 }, { "Eacute", 201 }, { "Ecirc", 202 }, { "Euml", 203 },
	{ "Igrave", 204 }, { "Iacute", 205 }, { "Icirc", 206 }, { "Iuml", 207 },
	{ "ETH", 208 }, { "Ntilde", 209 }, { "Ograve", 210 }, { "Oacute", 211 },
	{ "Ocirc", 212 }, { "Otilde", 213 }, { "Ouml", 214 }, { "times", 215 },
	{ "Oslash", 216 }, { "Ugrave", 217 }, { "Uacute", 218 }, { "Ucirc", 219 },
	{ "Uuml", 220 }, { "Yacute", 221 }, { "THORN", 222 }, { "szlig", 223 },
	{ "agrave", 224 }, { "aacute", 225 }, { "acirc", 226 }, { "atilde", 227 },
	{ "auml", 228 }, { "aring", 229 }, { "aelig", 230 }, { "ccedil", 231 },
	{ "egrave", 232 }, { "eacute", 233 }, { "ecirc", 234 }, { "euml", 235 },
	{ "igrave", 236 }, { "iacute", 237 }, { "icirc", 238 }, { "iuml", 239 },
	{ "eth", 240 }, { "ntilde", 241 }, { "ograve", 242 }, { "oacute", 243 },
	{ "ocirc", 244 }, { "otilde", 245 }, { "ouml", 246 }, { "divide", 247 },
	{ "oslash", 248 }, { "ugrave", 249 }, { "uacute", 250 }, { "ucirc", 251 },
	{ "uuml", 252 }, { "yacute", 253 }, { "thorn", 254 }, { "yuml", 255 },
	{ "OElig", 338 }, { "oelig", 339 }, { "Scaron", 352 }, { "scaron", 353 },
	{ "circ", 710 }, { "tilde", 732 }, { "ensp", 0x2002 }, { "emsp", 0x2003 },
	{ "thinsp", 0x2009 }, { "zwnj", 0x200C }, { "zwj", 0x200D },
	{ "ndash", 0x2013 }, { "mdash", 0x2014 }, { "lsquo", 0x2018 },
	{ "rsquo", 0x2019 }, { "sbquo", 0x201A }, { "ldquo", 0x201C },
	{ "rdquo", 0x201D }, { "bdquo", 0x201E }, { "dagger", 0x2020 },
	{ "Dagger", 0x2021 }, { "bull", 0x2022 }, { "hellip", 0x2026 },
	{ "permil", 0x2030 }, { "prime", 0x2032 }, { "Prime", 0x2033 },
	{ "lsaquo", 0x2039 }, { "rsaquo", 0x203A }, { "euro", 0x20AC },
	{ "trade", 0x2122 }, { "larr", 0x2190 }, { "uarr", 0x2191 },
	{ "rarr", 0x2192 }, { "darr", 0x2193 }, { "harr", 0x2194 },
	{ "minus", 0x2212 }, { "infin", 0x221E }, { "asymp", 0x2248 },
	{ "ne", 0x2260 }, { "le", 0x2264 }, { "ge", 0x2265 },
	{ "hearts", 0x2665 }, { "check", 0x2713 },
};

static uint32_t from_cp1252(uint32_t c)
{
	static const uint16_t map[32] = {
		0x20AC, 0, 0x201A, 0x192, 0x201E, 0x2026, 0x2020, 0x2021, 0x2C6,
		0x2030, 0x160, 0x2039, 0x152, 0, 0x17D, 0, 0, 0x2018, 0x2019, 0x201C,
		0x201D, 0x2022, 0x2013, 0x2014, 0x2DC, 0x2122, 0x161, 0x203A, 0x153,
		0, 0x17E, 0x178,
	};
	return c >= 128 && c < 160 ? map[c - 128] : c;
}

/* Decode the entity at *s, which points to '&'. Returns 0 and moves nothing if
 * it is not one. Looks for the first n names of the table. */
static uint32_t entity(const char **s, const char *end, size_t names)
{
	const char *p = *s + 1;
	uint32_t c = 0;
	size_t n = 0, i;

	if (p < end && *p == '#') {
		int hex = p + 1 < end && lower(p[1]) == 'x', digits = 0;
		for (p += 1 + hex; p < end && digits < 9; p++, digits++) {
			int d = lower(*p);
			if (d >= '0' && d <= '9')
				d -= '0';
			else if (hex && d >= 'a' && d <= 'f')
				d -= 'a' - 10;
			else
				break;
			c = c > 0x10FFFF ? c : c * (hex ? 16 : 10) + (uint32_t)d;
		}
		if (!digits)
			return 0;
		*s = p + (p < end && *p == ';');
		c = from_cp1252(c);
		return !c || c > 0x10FFFF || (c >= 0xD800 && c < 0xE000) ? 0xFFFD : c;
	}
	while (n < 7 && p + n < end && p[n] != ';' && p[n] != '&')
		n++;
	if (p + n >= end || p[n] != ';')
		return 0;
	for (i = 0; i < names; i++)
		if (!strncmp(entities[i].name, p, n) && !entities[i].name[n]) {
			*s = p + n + 1;
			return entities[i].c;
		}
	return 0;
}

/* -------------------------------------------------------------------- tags */

/* The end of the tag that starts at p, after its '>'. */
static const char *tag_end(const char *p, const char *end)
{
	const char *q = p;
	char quote = 0;

	for (; q < end && q - p < 16384; q++) {
		if (quote) {
			if (*q == quote)
				quote = 0;
		} else if (q > p && (*q == '"' || *q == '\'') && q[-1] == '=') {
			quote = *q;
		} else if (*q == '>') {
			return q + 1;
		}
	}
	q = memchr(p, '>', (size_t)(end - p)); /* a quote was left open */
	return q ? q + 1 : end;
}

static size_t tag_name(const char *p, const char *end)
{
	const char *q = p;
	while (q < end && !is_space(*q) && *q != '>' && *q != '/')
		q++;
	return (size_t)(q - p);
}

/* Copy an attribute of the tag p..end with its entities decoded. */
static int attribute(const char *p, const char *end, const char *name,
                     char *out, size_t size)
{
	size_t want = strlen(name), len = 0;

	*out = 0;
	p += 1 + tag_name(p + 1, end);
	while (p < end) {
		const char *key, *v, *vend;
		size_t n;
		while (p < end && (is_space(*p) || *p == '/'))
			p++;
		key = p;
		while (p < end && !is_space(*p) && *p != '=' && *p != '>' && *p != '/')
			p++;
		n = (size_t)(p - key);
		while (p < end && is_space(*p))
			p++;
		if (p >= end || *p == '>')
			return 0;
		if (*p != '=')
			continue;
		for (p++; p < end && is_space(*p); p++)
			;
		if (p < end && (*p == '"' || *p == '\'')) {
			v = p + 1;
			vend = memchr(v, *p, (size_t)(end - v));
			if (!vend)
				vend = end;
			p = vend < end ? vend + 1 : end;
		} else {
			v = p;
			while (p < end && !is_space(*p) && *p != '>')
				p++;
			vend = p;
		}
		if (n != want || strncasecmp(key, name, n))
			continue;
		while (v < vend && len + 5 < size) {
			uint32_t c = *v == '&' ? entity(&v, vend, LEN(entities)) : 0;
			if (c) {
				struct sb one = { 0 };
				put_utf8(&one, c);
				memcpy(out + len, sb_text(&one), one.len);
				len += one.len;
				sb_free(&one);
			} else {
				out[len++] = *v++;
			}
		}
		out[len] = 0;
		return v >= vend;
	}
	return 0;
}

/* ------------------------------------------------------------ HTML to text */

enum tag {
	T_UNKNOWN, T_INLINE, T_P, T_BLOCK, T_BR, T_HR, T_HEADING, T_UL, T_OL,
	T_LI, T_QUOTE, T_PRE, T_BOLD, T_EM, T_CODE, T_A, T_IMG, T_CELL,
	T_IFRAME, T_SKIP,
};

static const struct { char name[12]; unsigned char tag; } html_tags[] = {
	{ "p", T_P }, { "a", T_A }, { "br", T_BR }, { "div", T_BLOCK },
	{ "span", T_INLINE }, { "strong", T_BOLD }, { "b", T_BOLD }, { "em", T_EM },
	{ "i", T_EM }, { "li", T_LI }, { "img", T_IMG }, { "code", T_CODE },
	{ "ul", T_UL }, { "ol", T_OL }, { "pre", T_PRE }, { "h1", T_HEADING },
	{ "h2", T_HEADING }, { "h3", T_HEADING }, { "h4", T_HEADING },
	{ "h5", T_HEADING }, { "h6", T_HEADING }, { "blockquote", T_QUOTE },
	{ "hr", T_HR }, { "cite", T_EM }, { "dfn", T_EM }, { "var", T_EM },
	{ "tt", T_CODE }, { "kbd", T_CODE }, { "samp", T_CODE }, { "tr", T_BLOCK },
	{ "td", T_CELL }, { "th", T_CELL }, { "table", T_P },
	{ "figure", T_BLOCK }, { "figcaption", T_BLOCK }, { "section", T_BLOCK },
	{ "article", T_BLOCK }, { "header", T_BLOCK }, { "footer", T_BLOCK },
	{ "aside", T_BLOCK }, { "center", T_BLOCK }, { "dl", T_P },
	{ "dt", T_BLOCK }, { "dd", T_BLOCK }, { "details", T_BLOCK },
	{ "summary", T_BLOCK }, { "address", T_BLOCK }, { "caption", T_BLOCK },
	{ "iframe", T_IFRAME }, { "script", T_SKIP }, { "style", T_SKIP },
	{ "svg", T_SKIP }, { "template", T_SKIP }, { "title", T_SKIP },
	{ "u", T_INLINE }, { "s", T_INLINE }, { "font", T_INLINE },
	{ "small", T_INLINE }, { "big", T_INLINE }, { "sub", T_INLINE },
	{ "sup", T_INLINE }, { "del", T_INLINE }, { "ins", T_INLINE },
	{ "mark", T_INLINE }, { "abbr", T_INLINE }, { "q", T_INLINE },
	{ "time", T_INLINE }, { "nobr", T_INLINE }, { "wbr", T_INLINE },
};

static enum tag find_tag(const char *p, size_t n)
{
	size_t i;
	for (i = 0; n && n < 12 && i < LEN(html_tags); i++)
		if (lower(*p) == html_tags[i].name[0] &&
		    !strncasecmp(p, html_tags[i].name, n) && !html_tags[i].name[n])
			return (enum tag)html_tags[i].tag;
	return T_UNKNOWN;
}

struct html {
	struct sb *out, links;
	size_t start;          /* where this text starts in out */
	const char *base;
	int nlinks;
	int breaks, space;     /* waiting for the next visible character */
	int bullet, quote, depth, pre, bold, em, code, heading, cells;
	int number[8];         /* of the next list item, 0 in <ul> */
	int in_link;           /* 1: opened, 2: it has text */
	int style;
	char url[MAX_URL];
};

static void html_break(struct html *h, int n)
{
	h->space = h->cells = 0;
	if (h->bullet) /* a block right after <li> stays on the same line */
		return;
	if (n > 1 && h->depth)
		n = 1;
	if (h->breaks < n)
		h->breaks = n;
}

static void html_newline(struct html *h)
{
	char tmp[24];
	int i;

	if (h->out->len > h->start)
		for (i = 0; i < h->breaks; i++)
			sb_char(h->out, '\n');
	h->breaks = 0;
	for (i = 0; i < h->quote && i < 6; i++)
		sb_char(h->out, B_QUOTE);
	for (i = 1; i < h->depth && i < 6; i++)
		sb_char(h->out, B_INDENT);
	if (h->bullet) {
		int *no = &h->number[h->depth < 8 ? h->depth : 7];
		if (h->depth && *no)
			snprintf(tmp, sizeof tmp, "%c%d. %c", B_BULLET, (*no)++, B_BULLET);
		else
			snprintf(tmp, sizeof tmp, "%c\u2022 %c", B_BULLET, B_BULLET);
		sb_str(h->out, tmp);
		h->bullet = 0;
	} else if (h->depth) {
		sb_char(h->out, B_INDENT);
	}
	if (h->pre)
		sb_char(h->out, B_PRE);
	else if (h->heading)
		sb_char(h->out, B_HEADING);
}

/* Add one visible character, after the line breaks and styles due before it. */
static void html_char(struct html *h, uint32_t c)
{
	int style;

	if (h->out->len - h->start > MAX_BODY || is_hidden(c))
		return;
	if (h->breaks || h->bullet || h->out->len == h->start) {
		html_newline(h);
		h->space = 0;
	}
	if (h->space) {
		sb_char(h->out, ' ');
		h->space = 0;
	}
	if (h->in_link == 1) {
		h->in_link = 2;
		h->nlinks++;
		sb_char(&h->links, '\n');
		sb_char(&h->links, B_URL);
		sb_str(&h->links, h->url);
	}
	style = h->in_link ? M_LINK : h->code || h->pre ? M_CODE :
	        h->bold ? M_BOLD : h->em ? M_EM : M_PLAIN;
	if (style != h->style) {
		sb_char(h->out, (char)style);
		h->style = style;
	}
	put_utf8(h->out, c);
}

static void html_string(struct html *h, const char *s)
{
	const char *end = s + strlen(s);
	while (s < end) {
		uint32_t c = next_char(&s, end);
		if (is_space((int)c))
			h->space = 1;
		else
			html_char(h, c);
	}
}

static void html_end_link(struct html *h)
{
	if (h->in_link == 2) {
		char tmp[16];
		snprintf(tmp, sizeof tmp, "%c[%d]", M_NUMBER, h->nlinks);
		sb_str(h->out, tmp);
		h->style = M_NUMBER;
	}
	h->in_link = 0;
}

static void html_start_link(struct html *h, const char *url)
{
	html_end_link(h);
	if (h->nlinks < MAX_LINKS &&
	    resolve_url(h->url, sizeof h->url, h->base, url, strlen(url)))
		h->in_link = 1;
}

static void html_link(struct html *h, const char *url, const char *text)
{
	html_start_link(h, url);
	if (h->in_link)
		html_string(h, text);
	html_end_link(h);
}

/* End the markup that was left open. */
static void html_close(struct html *h)
{
	html_end_link(h);
	h->bullet = h->depth = h->quote = h->pre = h->heading = 0;
	h->code = h->bold = h->em = 0;
}

/* Add the numbered links after the text. */
static void html_finish(struct html *h)
{
	if (h->links.len && !h->links.failed)
		sb_add(h->out, h->links.p, h->links.len); /* starts with a newline */
	sb_free(&h->links);
}

/* Skip an element whose contents are never shown. */
static const char *skip_element(const char *p, const char *end, const char *name, size_t n)
{
	while ((p = memchr(p, '<', (size_t)(end - p)))) {
		if ((size_t)(end - p) > n + 2 && p[1] == '/' && !strncasecmp(p + 2, name, n))
			return tag_end(p, end);
		p++;
	}
	return end;
}

static void nest(int *depth, int closing)
{
	if (!closing)
		++*depth;
	else if (*depth > 0)
		--*depth;
}

static const char *html_tag(struct html *h, const char *p, const char *end)
{
	const char *e = tag_end(p, end);
	int closing = p[1] == '/', i;
	const char *name = p + 1 + closing;
	size_t n = tag_name(name, e);
	enum tag tag = find_tag(name, n);
	char value[MAX_URL];

	switch (tag) {
	case T_P:
		html_break(h, 2);
		break;
	case T_BLOCK:
		html_break(h, 1);
		break;
	case T_BR:
		h->space = 0;
		if (h->breaks < 2)
			h->breaks++;
		break;
	case T_HR:
		html_break(h, 2);
		for (i = 0; i < 3; i++) {
			html_char(h, '*');
			h->space = i < 2;
		}
		html_break(h, 2);
		break;
	case T_HEADING:
		html_break(h, 2);
		h->heading = !closing;
		break;
	case T_UL:
	case T_OL:
		html_break(h, 2);
		nest(&h->depth, closing);
		if (!closing && h->depth < 8)
			h->number[h->depth] = tag == T_OL;
		h->bullet = 0;
		html_break(h, h->depth ? 1 : 2);
		break;
	case T_LI:
		h->bullet = 0;
		html_break(h, 1);
		h->bullet = !closing;
		break;
	case T_QUOTE:
		html_break(h, 2);
		nest(&h->quote, closing);
		break;
	case T_PRE:
		html_break(h, 2);
		nest(&h->pre, closing);
		break;
	case T_BOLD:
		nest(&h->bold, closing);
		break;
	case T_EM:
		nest(&h->em, closing);
		break;
	case T_CODE:
		nest(&h->code, closing);
		break;
	case T_A:
		if (closing)
			html_end_link(h);
		else if (attribute(p, e, "href", value, sizeof value))
			html_start_link(h, value);
		break;
	case T_IMG:
		if (!closing && attribute(p, e, "alt", value, sizeof value) && *value) {
			h->em++;
			html_string(h, "[image: ");
			html_string(h, value);
			html_char(h, ']');
			h->em--;
		}
		break;
	case T_IFRAME:
		if (!closing && attribute(p, e, "src", value, sizeof value)) {
			html_break(h, 2);
			html_link(h, value, "Embedded page");
			html_break(h, 2);
		}
		break;
	case T_CELL:
		if (!closing && h->cells++) {
			h->space = 1;
			html_char(h, '|');
			h->space = 1;
		}
		break;
	case T_SKIP:
		if (!closing && e[-2] != '/')
			e = skip_element(e, end, name, n);
		break;
	case T_INLINE:
	case T_UNKNOWN:
		break;
	}
	return e;
}

static int starts_tag(const char *p, const char *end)
{
	int c = p + 1 < end ? lower(p[1]) : 0;
	return (c >= 'a' && c <= 'z') || c == '/' || c == '!' || c == '?';
}

/* Convert the text of an article. Plain text keeps its line breaks. */
static void html_text(struct html *h, const char *p, const char *end, int plain)
{
	while (p < end) {
		uint32_t c;
		if (*p == '<' && !plain && starts_tag(p, end)) {
			if (end - p > 4 && !memcmp(p, "<!--", 4)) {
				p = memmem(p, (size_t)(end - p), "-->", 3);
				p = p ? p + 3 : end;
			} else {
				p = html_tag(h, p, end);
			}
			continue;
		}
		c = *p == '&' && !plain ? entity(&p, end, LEN(entities)) : 0;
		if (!c)
			c = next_char(&p, end);
		if (c == '\n' && (h->pre || plain)) {
			h->space = 0;
			if (h->breaks < 2)
				h->breaks++;
		} else if (h->pre && (c == ' ' || c == '\t')) {
			int n = c == ' ' ? 1 : 4;
			while (n--)
				html_char(h, ' ');
		} else if (is_space((int)c)) {
			h->space = 1;
		} else {
			html_char(h, c);
		}
	}
}

/* Convert a title or a name to one line without markup. Only tags that exist
 * are removed, so that "vector<int>" survives. */
static void line_text(struct sb *out, const char *p, const char *end, int plain)
{
	size_t start = out->len;
	int space = 0;

	while (p < end && out->len - start < 1000) {
		uint32_t c;
		if (*p == '<' && !plain && starts_tag(p, end)) {
			const char *name = p + 1 + (p[1] == '/');
			const char *e = tag_end(p, end);
			if (find_tag(name, tag_name(name, e))) {
				p = e;
				continue;
			}
		}
		c = *p == '&' && !plain ? entity(&p, end, LEN(entities)) : 0;
		if (!c)
			c = next_char(&p, end);
		if (is_space((int)c) || c == 0xA0) {
			space = 1;
		} else if (!is_hidden(c)) {
			if (space && out->len > start)
				sb_char(out, ' ');
			space = 0;
			put_utf8(out, c);
		}
	}
}

/* ------------------------------------------------------------------- dates */

static int64_t make_time(int y, int mon, int d, int h, int m, int s, int offset)
{
	struct tm tm = { .tm_year = y - 1900, .tm_mon = mon - 1, .tm_mday = d,
	                 .tm_hour = h, .tm_min = m, .tm_sec = s };
	if (y < 1970 || y > 2200 || mon < 1 || mon > 12 || d < 1 || d > 31 ||
	    h < 0 || h > 24 || m < 0 || m > 59 || s < 0 || s > 60)
		return 0;
	return (int64_t)timegm(&tm) - offset * 60;
}

static int parse_zone(const char *s) /* minutes east of UTC */
{
	static const struct { char name[5]; signed char hours; } zones[] = {
		{ "EST", -5 }, { "EDT", -4 }, { "CST", -6 }, { "CDT", -5 },
		{ "MST", -7 }, { "MDT", -6 }, { "PST", -8 }, { "PDT", -7 },
		{ "BST", 1 }, { "CET", 1 }, { "CEST", 2 }, { "EET", 2 },
		{ "EEST", 3 }, { "JST", 9 },
	};
	int h = 0, m = 0;
	size_t i;

	s += strspn(s, " ");
	if (*s == '+' || *s == '-') {
		if (sscanf(s + 1, "%2d:%2d", &h, &m) < 2 &&
		    sscanf(s + 1, "%2d%2d", &h, &m) < 1)
			return 0;
		return (*s == '-' ? -1 : 1) * (h * 60 + m);
	}
	for (i = 0; i < LEN(zones); i++)
		if (!strncmp(s, zones[i].name, strlen(zones[i].name)))
			return zones[i].hours * 60;
	return 0;
}

/* RFC 822 and ISO 8601 dates. Returns 0 if the date makes no sense. */
static int64_t parse_date(const char *s)
{
	static const char months[] = "janfebmaraprmayjunjulaugsepoctnovdec";
	char name[16];
	const char *comma, *p;
	int y, mon, d, h = 0, m = 0, sec = 0, n = 0;

	s += strspn(s, " \t\r\n");
	if (sscanf(s, "%4d-%2d-%2d%n", &y, &mon, &d, &n) == 3) {
		s += n;
		if (*s == 'T' || *s == 't' || *s == ' ') {
			n = 0;
			if (sscanf(s + 1, "%2d:%2d%n:%2d%n", &h, &m, &n, &sec, &n) < 2)
				return make_time(y, mon, d, 0, 0, 0, 0);
			s += 1 + n;
			if (*s == '.')
				s += 1 + strspn(s + 1, "0123456789");
		}
		return make_time(y, mon, d, h, m, sec, parse_zone(s));
	}
	comma = strchr(s, ',');
	if (comma)
		s = comma + 1;
	else if (*s < '0' || *s > '9') /* "Fri 18 Dec" */
		s += strcspn(s, " ");
	if (sscanf(s, " %2d%*[ -]%15[A-Za-z]%*[ -]%4d%n", &d, name, &y, &n) < 3 ||
	    strlen(name) < 3)
		return 0;
	name[0] = (char)lower(name[0]);
	name[1] = (char)lower(name[1]);
	name[2] = (char)lower(name[2]);
	name[3] = 0;
	p = strstr(months, name);
	if (!p || (p - months) % 3)
		return 0;
	if (y < 100)
		y += y < 70 ? 2000 : 1900;
	s += n;
	n = 0;
	if (sscanf(s, " %2d:%2d%n:%2d%n", &h, &m, &n, &sec, &n) >= 2)
		s += n;
	return make_time(y, (int)(p - months) / 3 + 1, d, h, m, sec, parse_zone(s));
}

/* ------------------------------------------------------------- feed parser */

/* The parser looks only for the elements that it knows and copies their
 * contents, so it does not mind about broken markup between them. */

struct text { /* the contents of an element */
	const char *p, *end;
	enum { X_NONE, X_AUTO, X_PLAIN, X_HTML, X_XHTML } type;
};

struct raw_item {
	struct text title, id, author, date, updated, summary, content, comments;
	char link[MAX_URL], enclosure[MAX_URL], enclosure_type[64];
};

struct parsed {
	uint64_t id;
	int64_t time;
	uint32_t title, link, author, body; /* offsets in doc.text */
};

struct doc {
	struct sb text;        /* NUL-terminated strings */
	struct parsed *items;
	int n;
	int atom;
	uint32_t title, site;
	const char *base;      /* the address of the feed */
};

/* Copy element contents without CDATA marks and, unless it is XHTML, with one
 * level of entities decoded. */
static void xml_text(struct sb *out, const struct text *t)
{
	const char *p = t->p, *end = t->end;

	while (p < end) {
		if (*p == '<' && end - p >= 12 && !memcmp(p, "<![CDATA[", 9)) {
			const char *e = memmem(p, (size_t)(end - p), "]]>", 3);
			sb_add(out, p + 9, (size_t)((e ? e : end) - p) - 9);
			p = e ? e + 3 : end;
		} else if (*p == '&' && t->type != X_XHTML) {
			uint32_t c = entity(&p, end, 5);
			if (c == '\n' || c == '\r' || c == '\t')
				sb_char(out, (char)c);
			else if (c)
				put_utf8(out, c);
			else
				sb_char(out, *p++);
		} else {
			const char *e = p + 1;
			while (e < end && *e != '<' && *e != '&')
				e++;
			sb_add(out, p, (size_t)(e - p));
			p = e;
		}
	}
}

/* Find the end tag of an element. p is after the start tag. */
static const char *element_end(const char *p, const char *end, const char *name,
                               size_t n, const char **after)
{
	while ((p = memchr(p, '<', (size_t)(end - p)))) {
		size_t left = (size_t)(end - p);
		if (left > 9 && !memcmp(p, "<![CDATA[", 9)) {
			p = memmem(p, left, "]]>", 3);
			if (!p)
				break;
		} else if (left > 4 && !memcmp(p, "<!--", 4)) {
			p = memmem(p, left, "-->", 3);
			if (!p)
				break;
		} else if (left > n + 2 && p[1] == '/' && !memcmp(p + 2, name, n) &&
		           (p[n + 2] == '>' || is_space(p[n + 2]))) {
			*after = tag_end(p, end);
			return p;
		}
		p++;
	}
	*after = end;
	return end;
}

static uint32_t doc_string(struct doc *d, const char *s)
{
	uint32_t at = (uint32_t)d->text.len;
	sb_add(&d->text, s, strlen(s) + 1);
	return at;
}

static uint32_t doc_line(struct doc *d, const struct text *t, int plain)
{
	struct sb raw = { 0 }, line = { 0 };
	const char *s, *open;
	uint32_t at;

	xml_text(&raw, t);
	line_text(&line, sb_text(&raw), sb_text(&raw) + raw.len, plain);
	s = sb_text(&line);
	/* "name@example.com (Real Name)" */
	open = strchr(s, '(');
	if (open && memchr(s, '@', (size_t)(open - s)) && s[line.len - 1] == ')') {
		line.p[line.len - 1] = 0;
		s = open + 1;
	}
	at = doc_string(d, s);
	sb_free(&raw);
	sb_free(&line);
	return at;
}

static int looks_like_html(const char *s)
{
	return strstr(s, "</") || strstr(s, "/>") || strcasestr(s, "<p") ||
	       strcasestr(s, "<br");
}

static uint32_t doc_body(struct doc *d, struct raw_item *r)
{
	struct html h = { .out = &d->text, .start = d->text.len, .style = M_PLAIN,
	                  .base = *r->link ? r->link : d->base };
	const struct text *t = r->content.type ? &r->content : &r->summary;
	struct sb raw = { 0 };
	uint32_t at = (uint32_t)d->text.len;
	char url[MAX_URL];

	xml_text(&raw, t);
	html_text(&h, sb_text(&raw), sb_text(&raw) + raw.len,
	          t->type == X_PLAIN || (t->type == X_AUTO && d->atom &&
	                                 !looks_like_html(sb_text(&raw))));
	sb_free(&raw);
	html_close(&h);
	if (*r->enclosure) {
		html_break(&h, 2);
		html_link(&h, r->enclosure, "Attachment");
		h.space = 1;
		html_string(&h, r->enclosure_type);
	}
	if (r->comments.type) {
		xml_text(&raw, &r->comments);
		if (resolve_url(url, sizeof url, d->base, sb_text(&raw), raw.len) &&
		    strcmp(url, r->link)) {
			html_break(&h, 2);
			html_link(&h, url, "Comments");
		}
		sb_free(&raw);
	}
	html_finish(&h);
	sb_char(&d->text, 0);
	return at;
}

/* Make a title from the first words of the text. */
static uint32_t title_from_body(struct doc *d, uint32_t body)
{
	char first[128];
	const char *s = sb_text(&d->text) + body;
	size_t n = 0, word = 0, i;

	while (s[n] && s[n] != '\n' && n < sizeof first - 8) {
		if (s[n] == ' ')
			word = n;
		n++;
	}
	if (s[n] && s[n] != '\n' && word)
		n = word;
	while (n && (s[n] & 0xC0) == 0x80)
		n--;
	for (i = 0; i < n; i++)
		first[i] = (unsigned char)s[i] < 32 ? ' ' : s[i];
	for (i = 0; i < n && first[i] == ' '; i++)
		;
	if (s[n] && n)
		strcpy(first + n, "\u2026");
	else
		first[n] = 0;
	return doc_string(d, first + i);
}

static void finish_item(struct doc *d, struct raw_item *r)
{
	struct sb id = { 0 }, date = { 0 };
	struct parsed *it;
	const char *s;
	int i;

	if (d->n >= MAX_ITEMS)
		return;
	if (d->n % 64 == 0) {
		void *p = realloc(d->items, (size_t)(d->n + 64) * sizeof *d->items);
		if (!p)
			return;
		d->items = p;
	}
	it = &d->items[d->n];
	xml_text(&id, &r->id);
	while (id.len && is_space(id.p[id.len - 1]))
		id.p[--id.len] = 0;
	if (!*r->link && is_http(sb_text(&id))) /* the guid is often the link */
		resolve_url(r->link, sizeof r->link, d->base, id.p, id.len);
	it->link = doc_string(d, r->link);
	it->title = doc_line(d, &r->title, r->title.type == X_PLAIN ||
	                     (r->title.type == X_AUTO && d->atom));
	it->author = doc_line(d, &r->author, 0);
	it->body = doc_body(d, r);
	if (!d->text.failed && !d->text.p[it->title])
		it->title = title_from_body(d, it->body);
	xml_text(&date, r->date.type ? &r->date : &r->updated);
	it->time = parse_date(sb_text(&date));
	sb_free(&date);

	s = id.len ? sb_text(&id) : *r->link ? r->link :
	    d->text.failed ? "" : d->text.p + it->title;
	it->id = hash_bytes(s, strlen(s));
	sb_free(&id);
	for (i = 0; i < d->n; i++)
		if (d->items[i].id == it->id)
			return; /* listed twice */
	d->n++;
}

static int name_is(const char *p, size_t n, const char *names)
{
	const char *s = names;
	while (*s) { /* space separated */
		size_t len = strcspn(s, " ");
		if (len == n && !memcmp(s, p, n))
			return 1;
		s += len + (s[len] == ' ');
	}
	return 0;
}

static void feed_link(const char *p, const char *e, const struct text *t,
                      const char *base, char *link, struct raw_item *r)
{
	char href[MAX_URL], rel[32];

	if (attribute(p, e, "href", href, sizeof href)) {
		attribute(p, e, "rel", rel, sizeof rel);
		if (r && !strcmp(rel, "enclosure")) {
			if (!*r->enclosure &&
			    resolve_url(r->enclosure, MAX_URL, base, href, strlen(href)))
				attribute(p, e, "type", r->enclosure_type,
				          sizeof r->enclosure_type);
		} else if (!*rel || (!strcmp(rel, "alternate") && !*link)) {
			resolve_url(link, MAX_URL, base, href, strlen(href));
		}
	} else if (t->type) {
		struct sb raw = { 0 };
		xml_text(&raw, t);
		resolve_url(link, MAX_URL, base, sb_text(&raw), raw.len);
		sb_free(&raw);
	}
}

#define ITEM_NAMES "item entry atom:entry rss:item"
#define KNOWN_NAMES \
	"title link guid id description summary content content:encoded pubDate " \
	"dc:date published updated author dc:creator enclosure comments image " \
	"source textInput textinput media:description dc:title atom:title " \
	"atom:link atom:id atom:summary atom:content atom:published atom:updated " \
	"atom:author"

/* Returns 1 if the data is a feed. */
static int parse_feed(struct doc *d, const char *p, size_t size)
{
	const char *end = p + size;
	struct raw_item *r = calloc(1, sizeof *r);
	struct text title = { 0 };
	char site[MAX_URL] = "", type[32], url[MAX_URL];
	int in_item = 0, found = 0;

	if (!r)
		return 0;
	while (p < end && (p = memchr(p, '<', (size_t)(end - p)))) {
		const char *e, *name = p + 1, *after;
		size_t n, left = (size_t)(end - p);
		struct text t = { 0 };

		if (left > 9 && (!memcmp(p, "<!--", 4) || !memcmp(p, "<![CDATA[", 9))) {
			e = memmem(p, left, p[2] == '-' ? "-->" : "]]>", 3);
			p = e ? e + 3 : end;
			continue;
		}
		e = p;
		p = after = tag_end(p, end);
		if (left < 3 || *name == '!' || *name == '?')
			continue;
		if (*name == '/') {
			n = tag_name(name + 1, p);
			if (in_item && name_is(name + 1, n, ITEM_NAMES)) {
				finish_item(d, r);
				in_item = 0;
			}
			continue;
		}
		n = tag_name(name, p);
		if (!found) {
			d->atom = name_is(name, n, "feed atom:feed");
			found = d->atom || name_is(name, n, "rss rdf:RDF channel");
			if (!found && find_tag(name, n)) /* a web page */
				break;
			continue;
		}
		if (name_is(name, n, ITEM_NAMES)) {
			if (in_item)
				finish_item(d, r);
			memset(r, 0, sizeof *r);
			in_item = 1;
			continue;
		}
		if (!name_is(name, n, KNOWN_NAMES))
			continue;

		/* Now e is the start of the tag and p the end of it. */
		if (p[-2] != '/') {
			t.p = p;
			t.end = element_end(p, end, name, n, &after);
			attribute(e, p, "type", type, sizeof type);
			t.type = t.p == t.end ? X_NONE : !strcmp(type, "text") ? X_PLAIN :
			         !strcmp(type, "xhtml") ? X_XHTML :
			         strstr(type, "html") ? X_HTML : X_AUTO;
		}
		if (n > 5 && !memcmp(name, "atom:", 5)) {
			name += 5;
			n -= 5;
		}
		if (!in_item) {
			if (name_is(name, n, "title") && !title.type)
				title = t;
			else if (name_is(name, n, "link"))
				feed_link(e, p, &t, d->base, site, NULL);
		} else if (name_is(name, n, "title") ||
		           (name_is(name, n, "dc:title") && !r->title.type)) {
			r->title = t;
		} else if (name_is(name, n, "link")) {
			feed_link(e, p, &t, *site ? site : d->base, r->link, r);
		} else if (name_is(name, n, "guid id")) {
			r->id = t;
		} else if (name_is(name, n, "content content:encoded")) {
			if (t.type)
				r->content = t;
		} else if (name_is(name, n, "description summary") ||
		           (name_is(name, n, "media:description") && !r->summary.type)) {
			r->summary = t;
		} else if (name_is(name, n, "pubDate published dc:date")) {
			r->date = t;
		} else if (name_is(name, n, "updated")) {
			r->updated = t;
		} else if (name_is(name, n, "author dc:creator")) {
			const char *open = t.type ?
				memmem(t.p, (size_t)(t.end - t.p), "name>", 5) : NULL;
			if (open && open > t.p && (open[-1] == '<' || open[-1] == ':')) {
				const char *stop = memchr(open, '<', (size_t)(t.end - open));
				t.p = open + 5; /* <author><name>...</name></author> */
				t.end = stop ? stop : t.end;
			}
			if (!r->author.type)
				r->author = t;
		} else if (name_is(name, n, "comments")) {
			r->comments = t;
		} else if (name_is(name, n, "enclosure") && !*r->enclosure) {
			if (attribute(e, p, "url", url, sizeof url) &&
			    resolve_url(r->enclosure, MAX_URL, d->base, url, strlen(url)))
				attribute(e, p, "type", r->enclosure_type,
				          sizeof r->enclosure_type);
		}
		p = after;
	}
	if (in_item)
		finish_item(d, r);
	free(r);
	if (!found)
		return 0;
	d->title = doc_line(d, &title, title.type == X_PLAIN);
	d->site = doc_string(d, site);
	return !d->text.failed;
}

/* Look for <link rel="alternate" type="application/rss+xml"> on a web page. */
static int discover_feed(char *out, const char *base, const char *p, size_t size)
{
	const char *end = p + size;
	while (p < end && (p = memchr(p, '<', (size_t)(end - p)))) {
		const char *e = tag_end(p, end);
		char type[64], rel[64], href[MAX_URL];
		if (end - p > 5 && !strncasecmp(p + 1, "link", 4) && is_space(p[5]) &&
		    attribute(p, e, "type", type, sizeof type) &&
		    (strcasestr(type, "rss+xml") || strcasestr(type, "atom+xml")) &&
		    attribute(p, e, "rel", rel, sizeof rel) &&
		    strcasestr(rel, "alternate") &&
		    attribute(p, e, "href", href, sizeof href) &&
		    resolve_url(out, MAX_URL, base, href, strlen(href)))
			return 1;
		p = e;
	}
	return 0;
}

/* Convert a document to UTF-8 if it is in another encoding. */
static int to_utf8(struct sb *out, const char *p, size_t n, const char *content_type)
{
	char charset[32] = "UTF-8", buf[4096], *in = (char *)(uintptr_t)p;
	const char *c, *decl;
	iconv_t cd;

	if (n > 1 && (!memcmp(p, "\xFF\xFE", 2) || !memcmp(p, "\xFE\xFF", 2))) {
		strcpy(charset, "UTF-16");
	} else if (n > 2 && !memcmp(p, "\xEF\xBB\xBF", 3)) {
		sb_add(out, p + 3, n - 3);
		return !out->failed;
	} else {
		decl = memmem(p, n < 200 ? n : 200, "?>", 2);
		c = decl ? memmem(p, (size_t)(decl - p), "encoding=", 9) : NULL;
		if (c) {
			snprintf(charset, sizeof charset, "%.*s",
			         (int)strcspn(c + 10, "\"' ?>"), c + 10);
		} else if ((c = strcasestr(content_type, "charset="))) {
			c += 8 + strspn(c + 8, "\"' ");
			snprintf(charset, sizeof charset, "%.*s", (int)strcspn(c, "\"'; "), c);
		}
	}
	/* What is called Latin 1 is almost always Windows-1252 on the web. */
	if (!strcasecmp(charset, "iso-8859-1") || !strcasecmp(charset, "us-ascii"))
		strcpy(charset, "WINDOWS-1252");
	cd = !strcasecmp(charset, "utf-8") || !strcasecmp(charset, "utf8") ?
	     (iconv_t)-1 : iconv_open("UTF-8", charset);
	if (cd == (iconv_t)-1) {
		sb_add(out, p, n);
		return !out->failed;
	}
	while (n && !out->failed) {
		char *o = buf;
		size_t room = sizeof buf;
		size_t r = iconv(cd, &in, &n, &o, &room);
		int error = errno;
		sb_add(out, buf, (size_t)(o - buf));
		if (r == (size_t)-1 && error != E2BIG) {
			if (error == EINVAL || !n) /* cut in the middle of a character */
				break;
			sb_char(out, '?');
			in++;
			n--;
		}
	}
	iconv_close(cd);
	return !out->failed;
}

/* --------------------------------------------------------------- web pages */

/* Finds the article on a web page. Every block gets points for its own text
 * unless it is mostly links, and the article is the innermost element that has
 * nearly all the points. Menus, comments and the like are left out by their
 * element or class names. */

struct node {
	const char *tag, *start, *end; /* its tag, contents, after the end tag */
	uint32_t parent, best;         /* best = the child with most points */
	uint32_t text, linked, links;  /* characters, those in links, links */
	uint32_t points;
	unsigned char kind, hint;
	unsigned char drop;            /* 1 = by its element, 2 = by a guess */
	unsigned char outside;         /* it or a parent of it is dropped */
};

enum { H_NONE, H_MAIN, H_ARTICLE, H_BODY };

struct page {
	struct node *nodes;
	uint32_t n, cap;
	const char *title;
	int guess;                     /* leave things out by class names */
};

static int word_in(const char *word, const char *list)
{
	return *word && name_is(word, strlen(word), list);
}

/* Guess from class names if an element is something else than the article.
 * The kind of a thing is the first or the last word of its name, as in
 * "comment-list" and "article__related". */
static int names_junk(const char *s)
{
	static const char junk[] =
		"ad ads advert adverts advertisement advertising banner breadcrumb "
		"breadcrumbs comment comments cookie cookies disqus footer menu modal "
		"nav navbar navigation newsletter pager pagination popup promo promos "
		"promotion recirculation recommended recommendations related replies "
		"respond share sharing sharedaddy shares sidebar social sponsor "
		"sponsored subscribe subscription tags toolbar trending";
	static const char not_junk[] = "has no with without is js show hide not";

	while (*s) {
		char first[20] = "", last[20] = "";
		size_t n = 0;
		int words = 0;
		while (*s && is_space(*s))
			s++;
		for (; *s && !is_space(*s); s++) {
			int letter = lower(*s) >= 'a' && lower(*s) <= 'z';
			int upper = letter && lower(*s) != *s;
			if (!letter || (upper && n && lower(s[-1]) == s[-1])) {
				if (n && !words++)
					strcpy(first, last);
				n = 0;
			}
			if (letter) {
				if (n < sizeof last - 1)
					last[n++] = (char)lower(*s);
				last[n] = 0;
			}
		}
		if (!words)
			strcpy(first, last);
		if (!word_in(first, not_junk) && (word_in(first, junk) || word_in(last, junk)))
			return 1;
	}
	return 0;
}

/* Does a heading repeat the title that is already shown? */
static int repeats_title(const char *p, const char *end, const char *title)
{
	struct sb line = { 0 };
	const char *s;
	int same;

	line_text(&line, p, end, 0);
	s = sb_text(&line);
	same = *s && *title && (contains(title, s) || (strlen(title) > 10 && contains(s, title)));
	sb_free(&line);
	return same;
}

static uint32_t close_node(struct page *g, uint32_t i, const char *at)
{
	g->nodes[i].end = at;
	return g->nodes[i].parent;
}

/* Add an element as a child of "parent". Returns its number. */
static uint32_t open_node(struct page *g, const char *p, const char *e, const char *end,
                          enum tag kind, uint32_t parent)
{
	struct node *t;
	const char *name = p + 1;
	size_t n = tag_name(name, e), i;
	char low[16] = "", value[512];

	if (g->n == g->cap) {
		uint32_t cap = g->cap ? g->cap * 2 : 1024;
		if (cap > MAX_NODES || !(t = realloc(g->nodes, cap * sizeof *t)))
			return parent;
		g->nodes = t;
		g->cap = cap;
	}
	t = &g->nodes[g->n];
	memset(t, 0, sizeof *t);
	t->tag = p;
	t->start = e;
	t->end = end;
	t->parent = parent;
	t->kind = (unsigned char)kind;
	for (i = 0; i < n && i < sizeof low - 1; i++)
		low[i] = (char)lower(name[i]);
	low[i] = 0;
	if (word_in(low, "nav footer aside button select textarea label noscript dialog "
	                 "menu object video audio canvas"))
		t->drop = 1;
	if (!strcmp(low, "h1")) {
		const char *stop = end - e > 2000 ? e + 2000 : end;
		stop = element_end(e, stop, name, n, &name);
		t->drop = (unsigned char)repeats_title(e, stop, g->title);
	}
	if (!strcmp(low, "article"))
		t->hint = H_ARTICLE;
	else if (!strcmp(low, "main"))
		t->hint = H_MAIN;
	if (e - p > (ptrdiff_t)n + 5) { /* it has attributes */
		if (attribute(p, e, "itemprop", value, sizeof value) &&
		    !strcasecmp(value, "articleBody"))
			t->hint = H_BODY;
		if (attribute(p, e, "role", value, sizeof value)) {
			if (!strcmp(value, "main"))
				t->hint = H_MAIN;
			else if (word_in(value, "navigation complementary contentinfo search "
			                        "dialog alert banner"))
				t->drop = 1;
		}
		if (attribute(p, e, "aria-hidden", value, sizeof value) && !strcmp(value, "true"))
			t->drop = 1;
		if (g->guess && !t->drop && strcmp(low, "body") &&
		    ((attribute(p, e, "class", value, sizeof value) && names_junk(value)) ||
		     (attribute(p, e, "id", value, sizeof value) && names_junk(value)) ||
		     (attribute(p, e, "style", value, sizeof value) &&
		      (strcasestr(value, "display:none") || strcasestr(value, "display: none")))))
			t->drop = 2;
	}
	return g->n++;
}

static int has_name(const struct node *t, const char *name, size_t n)
{
	return !strncasecmp(t->tag + 1, name, n) && tag_name(t->tag + 1, t->start) == n;
}

/* Is this element a block whose text is measured? */
static int is_block(enum tag tag, const char *name, size_t n)
{
	switch (tag) {
	case T_P: case T_BLOCK: case T_HEADING: case T_UL: case T_OL: case T_LI:
	case T_QUOTE: case T_PRE: case T_CELL:
		return 1;
	case T_UNKNOWN:
		return n > 2 && lower(*name) >= 'a' && lower(*name) <= 'z' &&
		       (memchr(name, '-', n) || /* a custom element */
		        (n == 4 && !strncasecmp(name, "main", n)) ||
		        (n == 3 && !strncasecmp(name, "nav", n)) ||
		        (n == 4 && !strncasecmp(name, "menu", n)) ||
		        (n == 5 && !strncasecmp(name, "label", n)) ||
		        (n == 5 && !strncasecmp(name, "video", n)) ||
		        (n == 5 && !strncasecmp(name, "audio", n)) ||
		        (n == 6 && !strncasecmp(name, "button", n)) ||
		        (n == 6 && !strncasecmp(name, "select", n)) ||
		        (n == 6 && !strncasecmp(name, "dialog", n)) ||
		        (n == 6 && !strncasecmp(name, "object", n)) ||
		        (n == 6 && !strncasecmp(name, "canvas", n)) ||
		        (n == 8 && !strncasecmp(name, "textarea", n)) ||
		        (n == 8 && !strncasecmp(name, "noscript", n)));
	default:
		return 0;
	}
}

/* Find the blocks of a page and measure the text that is directly in them. */
static int scan_page(struct page *g, const char *p, const char *end)
{
	uint32_t cur, i;
	int in_link = 0;

	g->n = 0;
	cur = open_node(g, "<html>", "<html>" + 6, end, T_BLOCK, 0);
	if (!g->n)
		return 0;
	g->nodes[0].tag = g->nodes[0].start = p;
	while (p < end) {
		const char *e, *name;
		size_t n;
		enum tag tag;
		int closing, up;

		if (*p != '<' || !starts_tag(p, end)) {
			if (!is_space(*p) && (*p & 0xC0) != 0x80) {
				g->nodes[cur].text++;
				g->nodes[cur].linked += (uint32_t)in_link;
			}
			p++;
			continue;
		}
		if (end - p > 4 && !memcmp(p, "<!--", 4)) {
			p = memmem(p, (size_t)(end - p), "-->", 3);
			p = p ? p + 3 : end;
			continue;
		}
		e = tag_end(p, end);
		closing = p[1] == '/';
		name = p + 1 + closing;
		n = tag_name(name, e);
		tag = find_tag(name, n);
		if (tag == T_SKIP) {
			if (!closing && e[-2] != '/')
				e = skip_element(e, end, name, n);
		} else if (tag == T_A) {
			in_link = !closing;
			g->nodes[cur].links += (uint32_t)!closing;
		} else if (is_block(tag, name, n)) {
			if (closing) { /* ignored unless it was opened */
				for (i = cur, up = 0; i && up < 200; i = g->nodes[i].parent, up++)
					if (has_name(&g->nodes[i], name, n))
						break;
				if (i && up < 200) {
					for (; cur != i; cur = g->nodes[cur].parent)
						g->nodes[cur].end = p;
					cur = close_node(g, cur, e);
				}
			} else {
				if (tag != T_UNKNOWN && g->nodes[cur].kind == T_P &&
				    has_name(&g->nodes[cur], "p", 1))
					cur = close_node(g, cur, p);
				if ((tag == T_LI || tag == T_CELL) && g->nodes[cur].kind == tag)
					cur = close_node(g, cur, p);
				cur = open_node(g, p, e, end, tag, cur);
			}
		}
		p = e;
	}
	return 1;
}

/* Returns the number of the element that has the article. */
static uint32_t choose_node(struct page *g)
{
	struct node *t = g->nodes;
	uint32_t i, at = 0, total, found[4] = { 0 };
	int hint;

	for (i = 1; i < g->n; i++) /* a guess must not hide the article itself */
		if (t[i].hint == H_BODY || t[i].hint == H_MAIN) {
			uint32_t up = i;
			int steps;
			for (steps = 0; up && steps < 200; up = t[up].parent, steps++)
				if (t[up].drop == 2)
					t[up].drop = 0;
		}
	for (i = 0; i < g->n; i++) {
		t[i].outside = t[i].drop || (i && t[t[i].parent].outside);
		if (t[i].text >= 40 && t[i].linked * 2 < t[i].text)
			t[i].points = t[i].text - t[i].linked;
	}
	for (i = g->n - 1; i; i--) { /* children come after their parents */
		struct node *up = &t[t[i].parent];
		if (t[i].drop)
			continue;
		up->text += t[i].text;
		up->linked += t[i].linked;
		up->links += t[i].links;
		up->points += t[i].points;
		if (!up->best || t[i].points >= t[up->best].points)
			up->best = i;
	}
	total = t[0].points;
	for (i = 1; i < g->n; i++)
		if (t[i].hint && !t[i].outside &&
		    (!found[t[i].hint] || t[i].points > t[found[t[i].hint]].points))
			found[t[i].hint] = i;
	for (hint = H_BODY; hint && !at; hint--)
		if (found[hint] && t[found[hint]].points > total / 4)
			at = found[hint];
	while (t[at].best && t[t[at].best].points >= t[at].points / 100 * 85 &&
	       t[t[at].best].points && t[t[at].best].kind != T_P &&
	       t[t[at].best].kind != T_LI && t[t[at].best].kind != T_QUOTE &&
	       t[t[at].best].kind != T_PRE && t[t[at].best].kind != T_HEADING)
		at = t[at].best;
	return at;
}

/* Remove headings and lines from the end: what they were for was left out. */
static void trim_end(struct sb *out, size_t start)
{
	while (!out->failed && out->len > start) {
		const char *from = out->p + start, *nl = memrchr(from, '\n', out->len - start);
		const char *p = nl ? nl + 1 : from;
		while ((unsigned char)*p < 32 && *p && *p != B_HEADING)
			p++;
		if (*p && *p != B_HEADING && strcmp(p, "* * *"))
			return;
		out->len = nl ? (size_t)(nl - out->p) : start;
		out->p[out->len] = 0;
	}
}

/* Convert the article of a web page. Returns the length of its text or 0. */
static uint32_t page_article(struct sb *out, const char *p, size_t size, const char *url,
                             const char *title)
{
	struct page g = { .title = title, .guess = 1 };
	const char *end = p + size, *pos;
	const struct node *t;
	struct html h = { .out = out, .start = out->len, .style = M_PLAIN, .base = url };
	uint32_t i, at, size_found = 0;

	for (; g.guess >= 0; g.guess--) {
		if (!scan_page(&g, p, end))
			break;
		at = choose_node(&g);
		t = g.nodes;
		size_found = t[at].points;
		if (size_found >= 250 || (!g.guess && size_found >= 120))
			break;
		size_found = 0;
	}
	if (!size_found) {
		free(g.nodes);
		return 0;
	}
	pos = t[at].start;
	for (i = at + 1; i < g.n && t[i].tag < t[at].end; i++) {
		int menu = t[i].links > 2 && t[i].linked > t[i].text / 10 * 8 &&
		           (t[i].kind == T_UL || t[i].kind == T_OL || t[i].kind == T_BLOCK);
		if ((!t[i].drop && !menu) || t[i].tag < pos)
			continue;
		html_text(&h, pos, t[i].tag, 0);
		html_break(&h, 1);
		pos = t[i].end;
	}
	if (pos < t[at].end)
		html_text(&h, pos, t[at].end, 0);
	free(g.nodes);
	html_close(&h);
	trim_end(out, h.start);
	html_finish(&h);
	return out->failed ? 0 : size_found;
}

static const char *status_text(int status, char *buf, size_t size)
{
	switch (status) {
	case 403: return "the server refused (403)";
	case 404: return "not found (404)";
	case 410: return "the feed is gone for good (410)";
	case 429: return "the server wants fewer requests (429)";
	}
	snprintf(buf, size, "the server answered %d", status);
	return buf;
}

/* Load a page and follow redirects. Returns NULL or an error message. */
static const char *load_page(struct http *c, char *url, struct sb *text, int *plain)
{
	char value[MAX_URL], next[MAX_URL], type[200];
	struct sb raw = { 0 };
	int hops;

	for (hops = 0; ; hops++) {
		if (!http_get(c, url, "", ""))
			return c->error;
		if (c->status < 301 || c->status > 308 ||
		    !http_header(c, "Location", value, sizeof value))
			break;
		if (hops == MAX_REDIRECTS ||
		    !resolve_url(next, sizeof next, url, value, strlen(value)))
			return "the page has moved to a bad address";
		if (lower(url[4]) == 's' && lower(next[4]) != 's')
			return "refused to go from https to http";
		strcpy(url, next);
	}
	if (c->status != 200) {
		const char *s = status_text(c->status, value, sizeof value);
		snprintf(c->error, sizeof c->error, "%s", s);
		return c->error;
	}
	http_header(c, "Content-Type", type, sizeof type - 60);
	*plain = !strncasecmp(type, "text/plain", 10);
	if (*type && !*plain && !strcasestr(type, "html"))
		return "the link does not lead to a web page";
	http_header(c, "Content-Encoding", value, sizeof value);
	if (!strcasestr(value, "gzip"))
		sb_add(&raw, c->b.p + c->body, c->b.len - c->body);
	else if (!gunzip(&raw, c->b.p + c->body, c->b.len - c->body)) {
		sb_free(&raw);
		return "the compressed data is damaged";
	}
	if (!strcasestr(type, "charset=")) { /* it may be in a <meta> element */
		const char *p = sb_text(&raw), *end = p + (raw.len < 4096 ? raw.len : 4096);
		while ((p = memmem(p, (size_t)(end - p), "<meta", 5))) {
			const char *e = tag_end(p, end);
			const char *set = memmem(p, (size_t)(e - p), "charset=", 8);
			if (set) {
				set += 8 + strspn(set + 8, "\"' ");
				sprintf(type + strlen(type), "; charset=%.*s",
				        (int)(strcspn(set, "\"' />;") < 30 ?
				              strcspn(set, "\"' />;") : 0), set);
				break;
			}
			p = e;
		}
	}
	to_utf8(text, sb_text(&raw), raw.len, type);
	sb_free(&raw);
	return text->failed ? "out of memory" : NULL;
}

/* Put the text of a web page after that of the feed. */
static int save_page(uint64_t key, uint64_t id, const char *text)
{
	struct store s = { 0 };
	struct item *items = NULL;
	struct meta m;
	uint32_t i;
	int lock = lock_stores(), at, ok = 0;

	store_sync(&s, key);
	at = find_item(&s, id);
	if (at >= 0 && (items = calloc(s.h->count, sizeof *items))) {
		for (i = 0; i < s.h->count; i++)
			items[i] = stored_item(&s, &recs(&s)[i], i);
		items[at].full = text;
		m = (struct meta){
			.title = str(&s, s.h->title), .site = str(&s, s.h->site),
			.url = str(&s, s.h->url), .source = str(&s, s.h->source),
			.etag = str(&s, s.h->etag), .modified = str(&s, s.h->modified),
			.error = s.h->error, .checked = s.h->checked,
			.retry = s.h->retry, .hash = s.h->hash,
			.since = s.h->since, .good = s.h->good,
		};
		ok = store_write(key, &s, &m, items, s.h->count);
	}
	free(items);
	store_close(&s);
	unlock_stores(lock);
	return ok;
}

/* The length of a text without markup and links. */
static uint32_t text_length(const char *s)
{
	uint32_t n = 0;
	for (; *s && *s != B_URL; s++)
		n += (unsigned char)*s > 32 && (*s & 0xC0) != 0x80;
	return n;
}

/* Load the web page of an article and store its text. Returns NULL or an
 * error message. */
static const char *load_article(struct http *c, uint64_t key, uint64_t id, char *url,
                                const char *title, const char *feed_text)
{
	struct sb text = { 0 }, out = { 0 };
	const char *error;
	int plain = 0, found = 0;

	if (!tls && !tls_init())
		return "cannot set up TLS";
	error = load_page(c, url, &text, &plain);
	if (!error) {
		if (plain) {
			struct html h = { .out = &out, .style = M_PLAIN, .base = url };
			html_text(&h, sb_text(&text), sb_text(&text) + text.len, 1);
			found = out.len > 0;
		} else {
			found = page_article(&out, sb_text(&text), text.len, url, title) > 0;
		}
		if (!found)
			error = "found no article on the page";
		else if (text_length(sb_text(&out)) <= text_length(feed_text))
			error = "the page has no more text than the feed";
		else if (!save_page(key, id, sb_text(&out)))
			error = "cannot save the article";
	}
	sb_free(&text);
	sb_free(&out);
	return error;
}

/* ------------------------------------------------------------------ update */

struct report { /* from the child process, one for each finished feed */
	uint64_t key;
	int32_t fresh;  /* new articles, -1 = the update failed */
	int32_t unused;
};

static struct {
	struct feed **list;
	struct report *reports;
	int n, next, fd;
} job;

static int by_time(const void *a, const void *b)
{
	const struct item *x = a, *y = b;
	if (x->time != y->time)
		return x->time < y->time ? 1 : -1;
	return x->seq < y->seq ? -1 : x->seq > y->seq;
}

/* Keep the articles as they are and only note the outcome of the attempt. */
static void note_attempt(const struct feed *f, const char *error, int64_t retry,
                         int forget)
{
	struct store s = { 0 };
	struct meta m = { .url = f->url, .error = error, .retry = retry,
	                  .checked = time(NULL) };
	int lock = lock_stores();

	store_sync(&s, f->key);
	if (s.h) {
		if (!error)
			s.h->good = m.checked;
		else if (!s.h->good && !*s.h->error) /* from an old version */
			s.h->good = s.h->checked;
		if (!s.h->since)
			s.h->since = s.h->good;
		s.h->checked = m.checked;
		s.h->retry = retry;
		if (forget) { /* start from the given address next time */
			s.h->hash = 0;
			s.h->source = s.h->etag = s.h->modified = (uint32_t)
				(sizeof(struct head) + s.h->count * sizeof(struct rec));
		}
		snprintf(s.h->error, sizeof s.h->error, "%s", error ? error : "");
	} else {
		store_write(f->key, &s, &m, NULL, 0);
	}
	store_close(&s);
	unlock_stores(lock);
}

/* Merge a parsed feed with the stored articles. Returns the number of new
 * ones or -1. Every article that the feed still lists is kept, so one that was
 * read cannot come back as unread. */
static int merge(const struct feed *f, const struct doc *d, struct meta *m)
{
	struct store old = { 0 };
	struct item *items;
	char *seen;
	int lock = lock_stores(), fresh = 0, result = -1, i, n = 0, oldn;

	store_sync(&old, f->key);
	oldn = old.h ? (int)old.h->count : 0;
	m->since = old.h && old.h->since ? old.h->since : m->checked;
	m->good = m->checked;
	items = calloc((size_t)(d->n + oldn + 1), sizeof *items);
	seen = calloc((size_t)oldn + 1, 1);
	for (i = 0; items && seen && i < d->n; i++) {
		const struct parsed *p = &d->items[i];
		struct item *it = &items[n];
		const struct rec *r;
		int was = find_item(&old, p->id);
		uint32_t verdict;
		it->id = p->id;
		it->time = p->time;
		it->title = d->text.p + p->title;
		it->link = d->text.p + p->link;
		it->author = d->text.p + p->author;
		it->body = d->text.p + p->body;
		it->rules = rules_of(f);
		verdict = judge(f, m->title, it);
		if (was >= 0) {
			r = &recs(&old)[was];
			seen[was] = 1;
			it->flags = (r->flags & ~F_HIDE) | (verdict & F_HIDE);
			it->full = full_text(&old, r);
			if (!it->time)
				it->time = r->time;
		} else {
			it->flags = verdict;
			fresh += is_unread(verdict);
		}
		if (!it->time)
			it->time = m->checked - i;
		if (it->time > m->checked + 86400) /* keep typos off the top */
			it->time = was >= 0 ? recs(&old)[was].time : m->checked;
		it->seq = (uint32_t)n++;
	}
	for (i = 0; items && seen && i < oldn; i++) {
		const struct rec *r = &recs(&old)[i];
		struct item *it = &items[n];
		if (seen[i] || (n >= keep && !(r->flags & F_STAR)))
			continue;
		*it = stored_item(&old, r, (uint32_t)n++);
		if (it->rules != rules_of(f)) {
			it->flags = (it->flags & ~F_HIDE) | (judge(f, m->title, it) & F_HIDE);
			it->rules = rules_of(f);
		}
	}
	if (items && seen) {
		qsort(items, (size_t)n, sizeof *items, by_time);
		if (store_write(f->key, &old, m, items, (uint32_t)n))
			result = fresh;
	}
	free(items);
	free(seen);
	store_close(&old);
	unlock_stores(lock);
	return result;
}

static int update_feed(const struct feed *f)
{
	struct store s = { 0 };
	struct http c = { .fd = -1 };
	struct sb raw = { 0 }, text = { 0 };
	struct doc d = { 0 };
	struct meta m = { .url = f->url, .checked = time(NULL) };
	char url[MAX_URL], source[MAX_URL], next[MAX_URL];
	char etag[512] = "", modified[64] = "", value[MAX_URL], error[96];
	int hops = 0, permanent = 1, discovered = 0, stored, result = -1;
	uint64_t hash = 0;

	snprintf(url, sizeof url, "%s", f->url);
	store_sync(&s, f->key);
	if (s.h) {
		if (s.h->retry > m.checked && s.h->retry < m.checked + 40 * 86400) {
			store_close(&s);
			return 0;
		}
		if (is_http(str(&s, s.h->source)))
			snprintf(url, sizeof url, "%s", str(&s, s.h->source));
		snprintf(etag, sizeof etag, "%s", str(&s, s.h->etag));
		snprintf(modified, sizeof modified, "%s", str(&s, s.h->modified));
		hash = s.h->hash;
	}
	store_close(&s);
	stored = strcmp(url, f->url) != 0;
	strcpy(source, url);

again:
	if (!http_get(&c, url, etag, modified)) {
		note_attempt(f, c.error, 0, 0);
		goto out;
	}
	if (c.status >= 301 && c.status <= 308 && c.status != 304 &&
	    http_header(&c, "Location", value, sizeof value)) {
		if (++hops > MAX_REDIRECTS ||
		    !resolve_url(next, sizeof next, url, value, strlen(value))) {
			note_attempt(f, "the feed has moved to a bad address", 0, stored);
			goto out;
		}
		if (lower(url[4]) == 's' && lower(next[4]) != 's') {
			note_attempt(f, "refused to go from https to http", 0, stored);
			goto out;
		}
		if (c.status != 301 && c.status != 308)
			permanent = 0;
		strcpy(url, next);
		if (permanent)
			strcpy(source, url);
		goto again;
	}
	if (c.status == 304) {
		note_attempt(f, NULL, 0, 0);
		result = 0;
		goto out;
	}
	if (c.status != 200) {
		int64_t wait = 0;
		if (c.status == 410) {
			wait = 30 * 86400;
		} else if (c.status == 429 || c.status == 503) {
			http_header(&c, "Retry-After", value, sizeof value);
			wait = atoll(value);
			wait = wait < 0 ? 0 : wait > 86400 ? 86400 : wait;
		}
		note_attempt(f, status_text(c.status, error, sizeof error),
		             wait ? m.checked + wait : 0,
		             stored && (c.status == 404 || c.status == 410));
		goto out;
	}

	m.hash = hash_bytes(c.b.p + c.body, c.b.len - c.body);
	http_header(&c, "ETag", etag, sizeof etag);
	http_header(&c, "Last-Modified", modified, sizeof modified);
	if (m.hash == hash && !discovered) {
		note_attempt(f, NULL, 0, 0);
		result = 0;
		goto out;
	}
	http_header(&c, "Content-Encoding", value, sizeof value);
	if (!strcasestr(value, "gzip")) {
		sb_add(&raw, c.b.p + c.body, c.b.len - c.body);
	} else if (!gunzip(&raw, c.b.p + c.body, c.b.len - c.body)) {
		note_attempt(f, "the compressed data is damaged", 0, 0);
		goto out;
	}
	http_header(&c, "Content-Type", value, sizeof value);
	d.base = url;
	if (!to_utf8(&text, sb_text(&raw), raw.len, value) ||
	    !parse_feed(&d, sb_text(&text), text.len)) {
		if (!discovered && discover_feed(next, url, sb_text(&text), text.len)) {
			strcpy(url, next);
			strcpy(source, url);
			etag[0] = modified[0] = 0;
			discovered = permanent = 1;
			sb_free(&raw);
			sb_free(&text);
			sb_free(&d.text);
			free(d.items);
			memset(&d, 0, sizeof d);
			goto again;
		}
		note_attempt(f, "there is no feed at this address", 0, stored);
		goto out;
	}
	m.title = d.text.p + d.title;
	m.site = d.text.p + d.site;
	m.source = strcmp(source, f->url) ? source : "";
	m.etag = etag;
	m.modified = modified;
	result = merge(f, &d, &m);
	if (result < 0)
		note_attempt(f, "cannot save the articles", 0, 0);
out:
	sb_free(&c.b);
	sb_free(&raw);
	sb_free(&text);
	sb_free(&d.text);
	free(d.items);
	return result;
}

static void *worker(void *arg)
{
	(void)arg;
	for (;;) {
		int i = __atomic_fetch_add(&job.next, 1, __ATOMIC_RELAXED);
		struct report r = { 0 };
		if (i >= job.n)
			return NULL;
		r.key = job.list[i]->key;
		r.fresh = update_feed(job.list[i]);
		job.reports[i] = r;
		if (job.fd >= 0 && write(job.fd, &r, sizeof r) < 0)
			return NULL;
	}
}

/* Update the given feeds. Writes a report of each to fd unless it is -1. */
static int run_update(struct feed **list, int n, int fd)
{
	pthread_t threads[WORKERS];
	int i, started = 0;

	job.list = list;
	job.n = n;
	job.next = 0;
	job.fd = fd;
	job.reports = calloc((size_t)n + 1, sizeof *job.reports);
	if (!job.reports || (!tls && !tls_init()))
		return 0;
	signal(SIGPIPE, SIG_IGN);
	for (i = 1; i < WORKERS && i < n; i++)
		started += !pthread_create(&threads[started], NULL, worker, NULL);
	worker(NULL);
	for (i = 0; i < started; i++)
		pthread_join(threads[i], NULL);
	return 1;
}

/* ------------------------------------------------------------------ themes */

/* The strings are SGR parameters. A theme with a background sets it in "base",
 * which every cell gets; the others keep the background of the terminal. */
static const struct theme {
	const char *name, *about, *base;
	const char *bar, *title, *dim, *unread, *read, *source, *select, *passive;
	const char *warn, *star, *link, *code, *quote, *strong, *em;
} themes[] = {
	{ "default", "the 16 standard colors of your terminal", NULL,
	  .bar = "7", .title = "1;36", .dim = "90", .unread = "1", .read = NULL,
	  .source = "36", .select = "7", .passive = "1;4", .warn = "31",
	  .star = "33", .link = "36", .code = "32", .quote = "95", .strong = "1",
	  .em = "3" },
	{ "dark", "soft grey on almost black", "38;5;250;48;5;234",
	  .bar = "38;5;252;48;5;238", .title = "1;38;5;117", .dim = "38;5;242",
	  .unread = "1;38;5;255", .read = "38;5;245", .source = "38;5;109",
	  .select = "1;38;5;231;48;5;25", .passive = "38;5;255;48;5;237",
	  .warn = "38;5;209", .star = "38;5;221", .link = "38;5;111",
	  .code = "38;5;150", .quote = "38;5;146", .strong = "1;38;5;255",
	  .em = "3;38;5;252" },
	{ "light", "black on white", "38;5;237;48;5;231",
	  .bar = "38;5;231;48;5;25", .title = "1;38;5;25", .dim = "38;5;245",
	  .unread = "1;38;5;16", .read = "38;5;242", .source = "38;5;30",
	  .select = "1;38;5;231;48;5;32", .passive = "38;5;16;48;5;254",
	  .warn = "38;5;160", .star = "38;5;172", .link = "38;5;26",
	  .code = "38;5;28", .quote = "38;5;96", .strong = "1;38;5;16",
	  .em = "3;38;5;16" },
	{ "paper", "dark ink on warm paper, easy on the eyes", "38;5;238;48;5;230",
	  .bar = "38;5;230;48;5;95", .title = "1;38;5;88", .dim = "38;5;138",
	  .unread = "1;38;5;234", .read = "38;5;243", .source = "38;5;94",
	  .select = "1;38;5;230;48;5;131", .passive = "38;5;234;48;5;223",
	  .warn = "38;5;160", .star = "38;5;166", .link = "38;5;24",
	  .code = "38;5;64", .quote = "38;5;96", .strong = "1;38;5;234",
	  .em = "3;38;5;234" },
	{ "nord", "cold blue", "38;5;253;48;5;236",
	  .bar = "38;5;254;48;5;60", .title = "1;38;5;110", .dim = "38;5;103",
	  .unread = "1;38;5;255", .read = "38;5;247", .source = "38;5;108",
	  .select = "1;38;5;236;48;5;110", .passive = "38;5;255;48;5;239",
	  .warn = "38;5;174", .star = "38;5;222", .link = "38;5;116",
	  .code = "38;5;150", .quote = "38;5;139", .strong = "1;38;5;255",
	  .em = "3;38;5;255" },
	{ "dracula", "purple and pink", "38;5;253;48;5;236",
	  .bar = "38;5;255;48;5;61", .title = "1;38;5;212", .dim = "38;5;103",
	  .unread = "1;38;5;231", .read = "38;5;247", .source = "38;5;141",
	  .select = "1;38;5;236;48;5;141", .passive = "38;5;231;48;5;239",
	  .warn = "38;5;203", .star = "38;5;228", .link = "38;5;117",
	  .code = "38;5;84", .quote = "38;5;228", .strong = "1;38;5;215",
	  .em = "3;38;5;228" },
	{ "gruvbox", "retro orange and brown", "38;5;223;48;5;235",
	  .bar = "38;5;235;48;5;214", .title = "1;38;5;208", .dim = "38;5;245",
	  .unread = "1;38;5;230", .read = "38;5;248", .source = "38;5;109",
	  .select = "1;38;5;235;48;5;142", .passive = "38;5;230;48;5;239",
	  .warn = "38;5;167", .star = "38;5;214", .link = "38;5;109",
	  .code = "38;5;142", .quote = "38;5;175", .strong = "1;38;5;230",
	  .em = "3;38;5;230" },
	{ "solarized", "the dark variant of the well-known palette",
	  "38;5;246;48;5;234",
	  .bar = "38;5;230;48;5;240", .title = "1;38;5;33", .dim = "38;5;241",
	  .unread = "1;38;5;254", .read = "38;5;244", .source = "38;5;37",
	  .select = "1;38;5;230;48;5;33", .passive = "38;5;254;48;5;236",
	  .warn = "38;5;160", .star = "38;5;136", .link = "38;5;37",
	  .code = "38;5;64", .quote = "38;5;61", .strong = "1;38;5;254",
	  .em = "3;38;5;254" },
	{ "teletext", "bright primary colors on black, like on an old TV",
	  "38;5;231;48;5;16",
	  .bar = "1;38;5;226;48;5;21", .title = "1;38;5;226", .dim = "38;5;51",
	  .unread = "1;38;5;231", .read = "38;5;46", .source = "38;5;201",
	  .select = "1;38;5;16;48;5;226", .passive = "1;38;5;16;48;5;51",
	  .warn = "38;5;196", .star = "38;5;226", .link = "38;5;51",
	  .code = "38;5;46", .quote = "38;5;201", .strong = "1;38;5;226",
	  .em = "38;5;46" },
	{ "green", "an old green monitor", "38;5;40;48;5;16",
	  .bar = "38;5;16;48;5;34", .title = "1;38;5;46", .dim = "38;5;28",
	  .unread = "1;38;5;46", .read = "38;5;34", .source = "38;5;34",
	  .select = "1;38;5;16;48;5;46", .passive = "38;5;46;48;5;22",
	  .warn = "1;38;5;154", .star = "38;5;154", .link = "4;38;5;40",
	  .code = "38;5;77", .quote = "38;5;34", .strong = "1;38;5;46",
	  .em = "38;5;77" },
	{ "amber", "an old amber monitor", "38;5;214;48;5;16",
	  .bar = "38;5;16;48;5;172", .title = "1;38;5;220", .dim = "38;5;130",
	  .unread = "1;38;5;220", .read = "38;5;172", .source = "38;5;172",
	  .select = "1;38;5;16;48;5;220", .passive = "38;5;220;48;5;94",
	  .warn = "1;38;5;229", .star = "38;5;229", .link = "4;38;5;214",
	  .code = "38;5;179", .quote = "38;5;172", .strong = "1;38;5;220",
	  .em = "38;5;179" },
	{ "mono", "no colors, only bold, dim and inverse text", NULL,
	  .bar = "7", .title = "1", .dim = "2", .unread = "1", .read = NULL,
	  .source = "2", .select = "7", .passive = "1;4", .warn = "1", .star = "1",
	  .link = "4", .code = NULL, .quote = NULL, .strong = "1", .em = NULL },
};
enum { NTHEMES = LEN(themes) };
static const struct theme *theme = themes;

static const struct theme *find_theme(const char *name)
{
	int i;
	for (i = 0; i < NTHEMES; i++)
		if (!strcmp(themes[i].name, name))
			return &themes[i];
	return NULL;
}

/* ------------------------------------------------------------------ output */

static char frame[512 << 10]; /* pages are only touched when needed */
static size_t flen;
static uint64_t row_hash[MAX_ROWS];
static int rows = 24, cols = 80;
static int row, col, clip;    /* nothing is drawn from column "clip" on */
static size_t row_start, row_text;
static const char *sgr;
static const char unset[] = "";

static volatile sig_atomic_t quit, resized = 1;
static int dirty = 1;

static void emit(const char *s, size_t n)
{
	if (flen + n <= sizeof frame) {
		memcpy(frame + flen, s, n);
		flen += n;
	}
}

static void emits(const char *s)
{
	emit(s, strlen(s));
}

static void set_sgr(const char *code)
{
	if (sgr == code)
		return;
	sgr = code;
	emits("\033[0");
	if (theme->base) {
		emits(";");
		emits(theme->base);
	}
	if (code) {
		emits(";");
		emits(code);
	}
	emits("m");
}

/* The closest ASCII text for a character. */
static const char *to_ascii(uint32_t c)
{
	static const char latin[] =
		"AAAAAAACEEEEIIIIDNOOOOOxOUUUUYTsaaaaaaaceeeeiiiidnooooo/ouuuuyty"
		"AaAaAaCcCcCcCcDdDdEeEeEeEeEeGgGgGgGgHhHhIiIiIiIiIiIiJjKkkLlLlLlLlLl"
		"NnNnNnnNnOoOoOoOoRrRrRrSsSsSsSsTtTtTtUuUuUuUuUuUuWwYyYZzZzZzs";
	static const struct { uint16_t c; char s[4]; } marks[] = {
		{ 0xA0, " " }, { 0xA3, "GBP" }, { 0xA7, "S" }, { 0xA9, "(c)" },
		{ 0xAB, "\"" }, { 0xAE, "(r)" }, { 0xB0, "o" }, { 0xB1, "+-" },
		{ 0xB5, "u" }, { 0xB7, "-" }, { 0xBB, "\"" }, { 0x2002, " " },
		{ 0x2003, " " }, { 0x2009, " " }, { 0x2010, "-" }, { 0x2011, "-" },
		{ 0x2012, "-" }, { 0x2013, "-" }, { 0x2014, "--" }, { 0x2015, "-" },
		{ 0x2018, "'" }, { 0x2019, "'" }, { 0x201A, "," }, { 0x201C, "\"" },
		{ 0x201D, "\"" }, { 0x201E, "\"" }, { 0x2022, "*" }, { 0x2026, "..." },
		{ 0x202F, " " }, { 0x2032, "'" }, { 0x2033, "\"" }, { 0x2039, "<" },
		{ 0x203A, ">" }, { 0x20AC, "EUR" }, { 0x2122, "TM" }, { 0x2190, "<-" },
		{ 0x2192, "->" }, { 0x2212, "-" }, { 0x2500, "-" }, { 0x2502, "|" },
		{ 0x2605, "+" }, { 0x25CF, "*" }, { 0x25B8, "+" }, { 0x25BE, "-" },
	};
	static char one[2];
	size_t i;

	_Static_assert(sizeof latin == 64 + 128 + 1, "one letter for each character");
	if (c < 0x80)
		one[0] = (char)c;
	else if (c >= 0xC0 && c < 0x180)
		one[0] = latin[c - 0xC0];
	else
		one[0] = '?';
	for (i = 0; c >= 0x80 && i < LEN(marks); i++)
		if (marks[i].c == c)
			return marks[i].s;
	return one;
}

/* Everything that is drawn comes through here, so no control character can
 * reach the terminal. */
static void put_char(uint32_t c)
{
	struct sb b = { 0 };
	int w;

	if (is_hidden(c))
		return;
	if (ascii && c >= 0x80) {
		const char *s = char_width(c) ? to_ascii(c) : "";
		for (; *s && col < clip; s++, col++)
			emit(s, 1);
		return;
	}
	if (c < 0x80) {
		char ch = (char)c;
		if (col < clip) {
			emit(&ch, 1);
			col++;
		}
		return;
	}
	w = char_width(c);
	if (col + w > clip) {
		col = clip; /* half a character does not fit, nor anything after it */
		return;
	}
	put_utf8(&b, c);
	emit(sb_text(&b), b.len);
	sb_free(&b);
	col += w;
}

static int ascii_width(uint32_t c)
{
	if (is_hidden(c))
		return 0;
	if (!ascii || c < 0x80)
		return char_width(c);
	return char_width(c) ? (int)strlen(to_ascii(c)) : 0;
}

static void put(const char *code, const char *s)
{
	const char *end = s + strlen(s);
	set_sgr(code);
	while (s < end && col < clip)
		put_char(next_char(&s, end));
}

static int width_of(const char *s)
{
	const char *end = s + strlen(s);
	int w = 0;
	while (s < end)
		w += ascii_width(next_char(&s, end));
	return w;
}

static void pad(const char *code, int to)
{
	set_sgr(code);
	while (col < to && col < clip)
		put_char(' ');
}

/* Draw text into a field of w columns and shorten it if needed. */
static void put_field(const char *code, const char *s, int w)
{
	const char *end = s + strlen(s);
	int to = col + w, dots = ascii ? 3 : 1;

	if (to > clip)
		to = clip;
	set_sgr(code);
	if (width_of(s) <= to - col) {
		put(code, s);
	} else {
		while (s < end) {
			const char *next = s;
			uint32_t c = next_char(&next, end);
			if (col + ascii_width(c) > to - dots)
				break;
			put_char(c);
			s = next;
		}
		if (col + dots <= to)
			put_char(0x2026);
	}
	pad(code, to);
}

static void begin_row(void)
{
	char tmp[16];
	row_start = flen;
	snprintf(tmp, sizeof tmp, "\033[%dH", row + 1);
	emits(tmp);
	row_text = flen;
	col = 0;
	clip = cols;
	sgr = unset;
}

/* Finish a row, dropping it again if the terminal already shows the same. */
static void end_row(void)
{
	uint64_t h;

	clip = cols;
	if (theme->base) {
		pad(NULL, cols);
	} else {
		set_sgr(NULL);
		if (col < cols)
			emits("\033[K");
	}
	h = hash_bytes(frame + row_text, flen - row_text);
	if (h == row_hash[row])
		flen = row_start;
	row_hash[row++] = h;
}

static void write_all(const char *p, size_t n)
{
	while (n) {
		ssize_t w = write(STDOUT_FILENO, p, n);
		if (w < 0) {
			if (errno == EINTR)
				continue;
			quit = 1;
			return;
		}
		p += w;
		n -= (size_t)w;
	}
}

static const char month_names[][4] = { "Jan", "Feb", "Mar", "Apr", "May", "Jun",
	"Jul", "Aug", "Sep", "Oct", "Nov", "Dec" };

static const char *short_date(int64_t when, char *out, size_t size)
{
	time_t t = (time_t)when, now = time(NULL);
	struct tm tm, today;

	localtime_r(&t, &tm);
	localtime_r(&now, &today);
	if (tm.tm_year != today.tm_year)
		snprintf(out, size, "%6d", tm.tm_year + 1900);
	else if (tm.tm_yday != today.tm_yday)
		snprintf(out, size, "%2d %s", tm.tm_mday, month_names[tm.tm_mon]);
	else
		snprintf(out, size, " %02d:%02d", tm.tm_hour, tm.tm_min);
	return out;
}

static const char *long_date(int64_t when, char *out, size_t size)
{
	static const char days[][4] = { "Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat" };
	time_t t = (time_t)when;
	struct tm tm;

	localtime_r(&t, &tm);
	snprintf(out, size, "%s %d %s %d %02d:%02d", days[tm.tm_wday], tm.tm_mday,
	         month_names[tm.tm_mon], tm.tm_year + 1900, tm.tm_hour, tm.tm_min);
	return out;
}

/* ------------------------------------------------------------ article list */

/* The first two rows of the feed list are collections of all feeds. After them
 * come the feeds without a folder, and then each folder and its feeds. */
enum { V_UNREAD, V_STARRED, V_FIRST };

static struct row {
	int folder, feed; /* feed is -1 on the row of a folder */
} *views;
static int nviews;

struct ref {
	int64_t time;
	uint64_t id;
	int feed, item;
};

static enum { S_FEEDS, S_ITEMS, S_ARTICLE, S_HEALTH } screen;
static int help;
static int view, view_top;            /* selected row of the feed list */
static int view_follow = 1;           /* scroll the list to that row */
static struct ref *list;
static int nlist, list_cap, sel, list_top;
static uint64_t current_feed, current_id; /* the selected article */
static int stale = 1;                 /* the list must be rebuilt */
static char search[128];
static char message[200];
static int message_warns;
static int show_hidden;

/* Make the rows of the feed list again after feeds or folders have changed. */
static void build_views(void)
{
	struct row *p = realloc(views, (size_t)(V_FIRST + nfeeds + nfolders) * sizeof *p);
	int i, k;

	if (!p)
		die("out of memory");
	views = p;
	views[V_UNREAD] = views[V_STARRED] = (struct row){ -1, -1 };
	nviews = V_FIRST;
	for (k = -1; k < nfolders; k++) {
		int head = k < 0;
		for (i = 0; i < nfeeds; i++) {
			if (feeds[i].folder != k)
				continue;
			if (!head)
				views[nviews++] = (struct row){ k, -1 };
			head = 1;
			if (k >= 0 && folders[k].folded)
				break;
			views[nviews++] = (struct row){ k, i };
		}
	}
}

/* The selected feed or folder, or -1. */
static int view_feed(void)
{
	return view < V_FIRST ? -1 : views[view].feed;
}

static int view_folder(void)
{
	return view < V_FIRST || views[view].feed >= 0 ? -1 : views[view].folder;
}

/* Does a feed belong to the selected row? */
static int in_view(int feed)
{
	return view < V_FIRST || (view_feed() >= 0 ? view_feed() == feed :
	                          view_folder() == feeds[feed].folder);
}

/* Which folders are closed is remembered in a file of its own. */
static void folded_path(char *out, size_t size)
{
	snprintf(out, size, "%s/folded", data_dir);
}

static void load_folded(void)
{
	char path[600], line[300];
	FILE *f;
	int i;

	folded_path(path, sizeof path);
	f = fopen(path, "re");
	while (f && fgets(line, sizeof line, f)) {
		line[strcspn(line, "\n")] = 0;
		for (i = 0; i < nfolders; i++)
			folders[i].folded |= !strcmp(folders[i].name, line);
	}
	if (f)
		fclose(f);
}

static void save_folded(void)
{
	char path[600], tmp[620];
	struct sb b = { 0 };
	int i;

	for (i = 0; i < nfolders; i++)
		if (folders[i].folded) {
			sb_str(&b, folders[i].name);
			sb_char(&b, '\n');
		}
	folded_path(path, sizeof path);
	snprintf(tmp, sizeof tmp, "%s.new", path);
	if (!b.failed)
		write_file(path, tmp, sb_text(&b), b.len);
	sb_free(&b);
}

static void say(int warns, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
static void say(int warns, const char *fmt, ...)
{
	va_list ap;
	va_start(ap, fmt);
	vsnprintf(message, sizeof message, fmt, ap);
	va_end(ap);
	message_warns = warns;
	dirty = 1;
}

static int matches(const struct store *s, const struct rec *r)
{
	const char *full;
	return !*search || contains(str(s, r->title), search) ||
	       contains(str(s, r->author), search) || contains(str(s, r->body), search) ||
	       ((full = full_text(s, r)) && contains(full, search));
}

static int by_ref_time(const void *a, const void *b)
{
	const struct ref *x = a, *y = b;
	if (x->time != y->time)
		return x->time < y->time ? 1 : -1;
	if (x->feed != y->feed)
		return x->feed < y->feed ? -1 : 1;
	return x->item < y->item ? -1 : x->item > y->item;
}

static void select_item(int i)
{
	if (i >= nlist)
		i = nlist - 1;
	if (i < 0)
		i = 0;
	sel = i;
	current_feed = nlist ? feeds[list[i].feed].key : 0;
	current_id = nlist ? list[i].id : 0;
	dirty = 1;
}

/* Collect the articles of the selected view. The selected article stays on the
 * list even if it does not belong there any more. */
static void build_list(void)
{
	int f, i, at = -1;

	stale = 0;
	dirty = 1;
	nlist = 0;
	for (f = 0; f < nfeeds; f++) {
		const struct store *s = &feeds[f].s;
		const struct rec *r;
		if (!in_view(f) || !s->h)
			continue;
		if (view == V_UNREAD && !feeds[f].unread && !show_hidden &&
		    feeds[f].key != current_feed)
			continue;
		r = recs(s);
		for (i = 0; i < (int)s->h->count; i++) {
			int current = screen != S_FEEDS && r[i].id == current_id &&
			              feeds[f].key == current_feed;
			int shown = view == V_STARRED ? (r[i].flags & F_STAR) != 0 :
			            view == V_UNREAD || only_unread ? !(r[i].flags & F_READ) : 1;
			if (is_hidden_item(r[i].flags) && !show_hidden)
				shown = 0;
			if (!current && (!shown || !matches(s, &r[i])))
				continue;
			if (nlist == list_cap) {
				int cap = list_cap ? list_cap * 2 : 256;
				struct ref *p = realloc(list, (size_t)cap * sizeof *p);
				if (!p)
					return;
				list = p;
				list_cap = cap;
			}
			list[nlist++] = (struct ref){ r[i].time, r[i].id, f, i };
		}
	}
	if (view_feed() < 0 && nlist)
		qsort(list, (size_t)nlist, sizeof *list, by_ref_time);
	for (i = 0; i < nlist && at < 0; i++)
		if (list[i].id == current_id && feeds[list[i].feed].key == current_feed)
			at = i;
	select_item(at >= 0 ? at : sel);
}

static void select_view(int v)
{
	if (v >= nviews)
		v = nviews - 1;
	if (v < 0)
		v = 0;
	if (v != view)
		sel = list_top = 0;
	view = v;
	view_follow = 1;
	current_id = current_feed = 0;
	search[0] = 0;
	build_list();
}

/* Select a feed, or a folder if feed is -1, after the rows have changed. */
static void select_row(int folder, int feed)
{
	int i, v = V_UNREAD;

	if (feed >= 0) {
		folder = feeds[feed].folder;
		if (folder >= 0)
			folders[folder].folded = 0;
	}
	build_views();
	for (i = V_FIRST; i < nviews; i++)
		if (views[i].feed == feed && views[i].folder == folder)
			v = i;
	select_view(v);
}

/* Open or close a folder, also from one of its feeds. */
static void toggle_folder(void)
{
	int k = view < V_FIRST ? -1 : views[view].folder;

	if (k < 0) {
		say(0, "This is not in a folder. Press f on a feed to put it in one.");
		return;
	}
	folders[k].folded = !folders[k].folded;
	save_folded();
	select_row(k, -1);
}

static struct rec *rec_of(const struct ref *r)
{
	return &recs(&feeds[r->feed].s)[r->item];
}

/* Change flags of articles of the list. Another program may have replaced a
 * feed file, so the articles are looked up again if needed. */
static void set_flag(const struct ref *r, int n, uint32_t flag, int on)
{
	int lock = lock_stores(), i, synced = -1;

	for (i = 0; i < n; i++) {
		struct feed *f = &feeds[r[i].feed];
		struct rec *rec;
		uint32_t flags;
		int item = r[i].item;
		if (synced != r[i].feed && sync_feed(f))
			stale = 1;
		synced = r[i].feed;
		if (!f->s.h || item >= (int)f->s.h->count || recs(&f->s)[item].id != r[i].id)
			item = find_item(&f->s, r[i].id);
		if (item < 0)
			continue;
		rec = &recs(&f->s)[item];
		flags = on ? rec->flags | flag : rec->flags & ~flag;
		if (flags == rec->flags || (on && flag & F_SKIP && rec->flags & F_READ))
			continue; /* what was read already is not skipped */
		f->unread -= is_unread(rec->flags);
		rec->flags = flags;
		f->unread += is_unread(rec->flags);
	}
	unlock_stores(lock);
	dirty = 1;
}

/* ----------------------------------------------------------------- article */

struct line {
	uint32_t from, to;    /* in article.text */
	uint16_t link;        /* number of links before this line */
	uint8_t style, kind, quote, indent, hang;
	uint8_t label;        /* 1 = the first line of a numbered URL */
};

static struct {
	struct sb text;
	struct line *lines;
	int n, cap, top, width;
	uint32_t links[MAX_LINKS + 1]; /* offsets of URLs, 0 = the article itself */
	int nlinks;
	int picked;           /* link number typed by the user */
	int feed_text;        /* show the text of the feed, not of the page */
} article;

static void add_line(struct line l)
{
	if (article.n == article.cap) {
		int cap = article.cap ? article.cap * 2 : 128;
		struct line *p = realloc(article.lines, (size_t)cap * sizeof *p);
		if (!p)
			return;
		article.lines = p;
		article.cap = cap;
	}
	article.lines[article.n++] = l;
}

/* Break one block of text into lines. */
static void wrap_block(const char *base, const char *p, const char *end,
                       int *style, int *link)
{
	struct line l = { 0 };
	const char *start, *brk = NULL, *after = NULL;
	int w = 0, room, bullet = 0, brk_style = 0, brk_link = 0;

	for (; p < end; p++) {
		if (*p == B_QUOTE)
			l.quote++;
		else if (*p == B_INDENT)
			l.indent++;
		else if (*p >= B_PRE && *p <= B_SELF)
			l.kind = (uint8_t)*p;
		else
			break;
	}
	if (l.kind == B_URL) {
		if (*link == 0 || article.lines[article.n - 1].kind != B_URL)
			add_line((struct line){ 0 });
		*link = 0x7FFF; /* the body is over */
		l.link = (uint16_t)++article.nlinks;
		l.label = 1;
		l.indent = 3;
		article.links[l.link] = (uint32_t)(p - base);
	} else {
		l.link = (uint16_t)*link;
	}
	room = article.width - 2 * l.quote - 2 * l.indent;
	if (room < 10)
		room = 10;
	l.style = (uint8_t)*style;
	start = p;
	while (p < end) {
		const char *next = p;
		uint32_t c = next_char(&next, end);
		int cw;
		if (c < 32) {
			if (c == B_BULLET && bullet++ == 1 && w < room - 10)
				l.hang = (uint8_t)w;
			if (c >= M_PLAIN && c <= M_NUMBER) {
				*style = (int)c;
				*link += c == M_LINK;
			}
			p = next;
			continue;
		}
		cw = ascii_width(c);
		if (w + cw > room && w > 0) {
			const char *cut = p;
			int hang = l.hang;
			if (c == ' ' && l.kind != B_PRE) {
				p = next;
			} else if (brk) {
				cut = brk;
				p = after;
				*style = brk_style;
				*link = brk_link;
			}
			l.from = (uint32_t)(start - base);
			l.to = (uint32_t)(cut - base);
			add_line(l);
			if (hang && bullet) {
				room -= hang;
				bullet = 0;
			}
			l.label = 0;
			if (l.kind != B_URL)
				l.link = (uint16_t)*link;
			l.style = (uint8_t)*style;
			/* Only the lines after the first are moved by the hang. */
			l.indent |= hang ? 0x80 : 0;
			start = p;
			brk = NULL;
			w = 0;
			continue;
		}
		if (c == ' ' && l.kind != B_PRE && w > 0) {
			brk = p;
			after = next;
			brk_style = *style;
			brk_link = *link;
		}
		w += cw;
		p = next;
	}
	l.from = (uint32_t)(start - base);
	l.to = (uint32_t)(end - base);
	add_line(l);
}

static void layout_article(void)
{
	const char *base = sb_text(&article.text), *p = base;
	int style = M_PLAIN, link = 0;

	article.width = cols - 4 < text_width ? cols - 4 : text_width;
	if (article.width < 10)
		article.width = 10;
	article.n = 0;
	article.nlinks = 0;
	for (;;) {
		const char *end = strchrnul(p, '\n');
		wrap_block(base, p, end, &style, &link);
		if (!*end)
			break;
		p = end + 1;
	}
}

/* Copy the URL of a link, 0 being the article. Only clean ones are used. */
static int link_url(int n, char *out, size_t size)
{
	const char *s;
	size_t len, i;

	*out = 0;
	if (n < 0 || n > article.nlinks || !article.text.p)
		return 0;
	s = article.text.p + article.links[n];
	len = strcspn(s, "\n");
	if (!is_http(s) || len >= size)
		return 0;
	for (i = 0; i < len; i++)
		if (s[i] <= 32 || s[i] >= 127)
			return 0;
	memcpy(out, s, len);
	out[len] = 0;
	return 1;
}

/* Build the text of the selected article and show it from the start. */
static void show_article(void)
{
	const struct store *s;
	const struct rec *r;
	struct sb *b = &article.text;
	const char *body;
	char date[40];

	if (!nlist)
		return;
	s = &feeds[list[sel].feed].s;
	r = rec_of(&list[sel]);
	b->len = 0;
	b->failed = 0;
	sb_char(b, B_HEADING);
	sb_str(b, *str(s, r->title) ? str(s, r->title) : "(no title)");
	sb_char(b, '\n');
	sb_char(b, B_DIM);
	sb_str(b, feed_name(&feeds[list[sel].feed]));
	sb_str(b, " \u00b7 ");
	sb_str(b, long_date(r->time, date, sizeof date));
	if (*str(s, r->author)) {
		sb_str(b, " \u00b7 ");
		sb_str(b, str(s, r->author));
	}
	if (*str(s, r->link)) {
		sb_char(b, '\n');
		sb_char(b, B_SELF);
		article.links[0] = (uint32_t)b->len;
		sb_str(b, str(s, r->link));
	} else {
		article.links[0] = (uint32_t)b->len; /* points to the newline */
	}
	sb_str(b, "\n\n");
	body = article.feed_text ? NULL : full_text(s, r);
	if (!body)
		body = str(s, r->body);
	if (*body) {
		sb_str(b, body);
	} else {
		sb_char(b, B_DIM);
		sb_str(b, "The feed has no text for this article. Press f to load the web page.");
	}
	article.top = 0;
	article.picked = -1;
	screen = S_ARTICLE;
	layout_article();
	dirty = 1;
}

static void start_load(int automatic);

/* Does the open article have only a summary, so that its page is loaded? */
static int wants_page(void)
{
	const struct store *s = &feeds[list[sel].feed].s;
	const struct rec *r = rec_of(&list[sel]);

	return load_pages && !full_text(s, r) && !(r->flags & F_TRIED) &&
	       is_http(str(s, r->link)) && text_length(str(s, r->body)) < SUMMARY;
}

static void open_article(void)
{
	if (!nlist)
		return;
	if (rec_of(&list[sel])->flags & F_SKIP)
		set_flag(&list[sel], 1, F_SKIP, 0);
	set_flag(&list[sel], 1, F_READ, 1);
	if (stale)
		build_list();
	article.feed_text = 0;
	show_article();
	if (wants_page())
		start_load(1);
}

/* ------------------------------------------------------------- feed health */

#define DAY 86400

/* The states of a feed, from the one that needs the most attention. */
enum { FAILING, QUIET, NOT_READ, WAITING, FINE };

static struct health {
	int feed, state;
	int count, opened;    /* articles, without the hidden ones */
	int64_t newest;       /* time of the latest article, 0 = there is none */
	int64_t gap;          /* usual time between articles, 0 = not known */
	int64_t order;        /* within the same state */
} *health;
static int nhealth, health_sel, health_top;
static uint64_t health_key;   /* the selected feed */
static int health_from;       /* the screen to go back to */

static struct health examine_feed(int feed, int64_t now)
{
	const struct store *s = &feeds[feed].s;
	struct health d = { .feed = feed, .state = FINE, .order = feed };
	const struct head *h = s->h;
	int64_t oldest = 0, silent;
	int i, n;

	if (!h) {
		d.state = WAITING;
		return d;
	}
	n = (int)h->count;
	for (i = 0; i < n; i++) {
		const struct rec *r = &recs(s)[i];
		if (!i)
			d.newest = r->time;
		if (i <= 20)
			oldest = r->time;
		if (is_hidden_item(r->flags))
			continue;
		d.count++;
		d.opened += (r->flags & (F_READ | F_SKIP)) == F_READ;
	}
	if (n > 1)
		d.gap = (d.newest - oldest) / (n > 20 ? 20 : n - 1);
	if (d.gap < 60) /* the feed has no dates */
		d.gap = 0;
	silent = now - d.newest;
	if (*h->error) {
		d.state = FAILING;
		d.order = h->good;
	} else if (silent > 365 * DAY || silent > (d.gap ? 30 : 180) * DAY + 3 * d.gap) {
		d.state = QUIET;
		d.order = d.newest;
	} else if (d.count >= 5 && !d.opened && h->since && now - h->since >= 14 * DAY) {
		d.state = NOT_READ;
		d.order = -d.count;
	}
	return d;
}

static int by_state(const void *a, const void *b)
{
	const struct health *x = a, *y = b;
	if (x->state != y->state)
		return x->state - y->state;
	if (x->order != y->order)
		return x->order < y->order ? -1 : 1;
	return x->feed - y->feed;
}

static void select_health(int i)
{
	if (i >= nhealth)
		i = nhealth - 1;
	if (i < 0)
		i = 0;
	health_sel = i;
	health_key = nhealth ? feeds[health[i].feed].key : 0;
	dirty = 1;
}

/* Examine all feeds. The same feed stays selected if it is still there. */
static void build_health(void)
{
	struct health *p = realloc(health, (size_t)(nfeeds + 1) * sizeof *p);
	int64_t now = time(NULL);
	int i;

	if (!p)
		die("out of memory");
	health = p;
	nhealth = nfeeds;
	for (i = 0; i < nfeeds; i++)
		health[i] = examine_feed(i, now);
	qsort(health, (size_t)nhealth, sizeof *health, by_state);
	for (i = 0; i < nhealth && feeds[health[i].feed].key != health_key; i++)
		;
	select_health(i < nhealth ? i : health_sel);
}

/* The feed that keys such as d and r act on, or -1. */
static int target_feed(void)
{
	return screen != S_HEALTH ? view_feed() : nhealth ? health[health_sel].feed : -1;
}

static const char *format_rate(int64_t gap, char *out, size_t size)
{
	static const struct { int seconds; const char *name; } units[] = {
		{ DAY, "day" }, { 7 * DAY, "week" }, { 30 * DAY, "month" }, { 365 * DAY, "year" },
	};
	size_t i = 0;
	int64_t n;

	if (!gap)
		return "-";
	while (i < LEN(units) - 1 && gap > units[i].seconds)
		i++;
	n = (units[i].seconds + gap / 2) / gap;
	snprintf(out, size, "%d/%s", n ? (int)n : 1, units[i].name);
	return out;
}

/* --------------------------------------------------------- child processes */

static pid_t updater;
static int update_fd = -1;
static int update_total, update_done, update_fresh, update_failed;
static int update_loud; /* tell the outcome: the user asked for the update */
static sigset_t wait_mask; /* signal mask that is active only while sleeping */

static void default_signals(void)
{
	static const int sigs[] = { SIGINT, SIGTERM, SIGHUP, SIGWINCH, SIGPIPE };
	size_t i;
	for (i = 0; i < LEN(sigs); i++)
		signal(sigs[i], SIG_DFL);
	sigprocmask(SIG_SETMASK, &wait_mask, NULL);
}

static void use_new_rules(void)
{
	apply_rules();
	stale = 1;
	if (*rules_error)
		say(1, "Mistake in %s", rules_error);
}

/* Update the feeds marked as wanted in a child process. */
static void start_update(void)
{
	struct feed **wanted;
	int i, n = 0, fds[2];

	if (updater)
		return; /* they get their turn when this update is over */
	if (load_rules()) /* edited elsewhere; the child gets a copy of them */
		use_new_rules();
	wanted = malloc((size_t)(nfeeds + 1) * sizeof *wanted);
	for (i = 0; wanted && i < nfeeds; i++)
		if (feeds[i].wanted) {
			feeds[i].wanted = 0;
			feeds[i].tried = time(NULL);
			feeds[i].busy = 1;
			wanted[n++] = &feeds[i];
		}
	if (!n || pipe2(fds, O_CLOEXEC)) {
		free(wanted);
		return;
	}
	updater = fork();
	if (updater == 0) {
		int null = open("/dev/null", O_RDWR);
		prctl(PR_SET_PDEATHSIG, SIGTERM);
		default_signals();
		for (i = 0; i < 3; i++)
			dup2(null, i);
		alarm(UPDATE_LIMIT);
		if (nice(5) < 0)
			errno = 0;
		_exit(!run_update(wanted, n, fds[1]));
	}
	free(wanted);
	close(fds[1]);
	if (updater < 0) {
		updater = 0;
		close(fds[0]);
		say(1, "Cannot start the update: %s", strerror(errno));
		return;
	}
	update_fd = fds[0];
	update_total = n;
	update_done = update_fresh = update_failed = 0;
	dirty = 1;
}

static void end_update(void)
{
	int i;

	close(update_fd);
	update_fd = -1;
	while (waitpid(updater, NULL, 0) < 0 && errno == EINTR)
		;
	updater = 0;
	update_failed += update_total - update_done;
	for (i = 0; i < nfeeds; i++)
		feeds[i].busy = 0;
	if (update_loud) {
		char failed[64] = "";
		if (update_failed)
			snprintf(failed, sizeof failed, ", %d feed%s failed", update_failed,
			         update_failed == 1 ? "" : "s");
		if (update_fresh)
			say(update_failed, "%d new article%s%s", update_fresh,
			    update_fresh == 1 ? "" : "s", failed);
		else
			say(update_failed, "No new articles%s", failed);
	}
	update_loud = 0;
	dirty = 1;
	start_update();
}

static void read_reports(void)
{
	struct report r[64];
	ssize_t n = read(update_fd, r, sizeof r);
	int i, k;

	if (n < 0 && errno == EINTR)
		return;
	if (n <= 0) {
		end_update();
		return;
	}
	for (i = 0; i < (int)(n / (ssize_t)sizeof *r); i++) {
		update_done++;
		update_fresh += r[i].fresh > 0 ? r[i].fresh : 0;
		update_failed += r[i].fresh < 0;
		for (k = 0; k < nfeeds && feeds[k].key != r[i].key; k++)
			;
		if (k == nfeeds) { /* removed while it was updated */
			char path[600];
			store_path(path, sizeof path, r[i].key, "feed");
			unlink(path);
			continue;
		}
		feeds[k].busy = 0;
		if (sync_feed(&feeds[k]))
			stale = 1;
	}
	if (screen == S_HEALTH)
		build_health();
	dirty = 1;
}

static pid_t loader;     /* loads the web page of one article */
static int load_fd = -1;
static uint64_t load_feed, load_id;
static int load_auto;    /* not asked for with f */

static int is_loading(void)
{
	return loader && load_feed == current_feed && load_id == current_id;
}

static void end_load(void)
{
	close(load_fd);
	load_fd = -1;
	while (waitpid(loader, NULL, 0) < 0 && errno == EINTR)
		;
	loader = 0;
	dirty = 1;
}

static void start_load(int automatic)
{
	char url[MAX_URL];
	const struct store *s;
	const struct rec *r;
	int fds[2];

	if (!nlist)
		return;
	if (is_loading()) {
		load_auto &= automatic; /* f was pressed while the page was loading */
		return;
	}
	s = &feeds[list[sel].feed].s;
	r = rec_of(&list[sel]);
	if (!resolve_url(url, sizeof url, NULL, str(s, r->link), strlen(str(s, r->link)))) {
		say(1, "The article has no link to a web page");
		return;
	}
	if (loader) { /* only the latest one matters */
		kill(loader, SIGTERM);
		end_load();
	}
	if (pipe2(fds, O_CLOEXEC)) {
		say(1, "Cannot load the page: %s", strerror(errno));
		return;
	}
	load_feed = current_feed;
	load_id = current_id;
	load_auto = automatic;
	loader = fork();
	if (loader == 0) {
		struct http c = { .fd = -1, .page = 1 };
		const char *error;
		int null = open("/dev/null", O_RDWR), i;
		prctl(PR_SET_PDEATHSIG, SIGTERM);
		default_signals();
		signal(SIGPIPE, SIG_IGN);
		for (i = 0; i < 3; i++)
			dup2(null, i);
		alarm(PAGE_LIMIT);
		error = load_article(&c, load_feed, load_id, url, str(s, r->title),
		                     str(s, r->body));
		error = error ? error : "";
		_exit(write(fds[1], error, strlen(error) + 1) < 0);
	}
	close(fds[1]);
	if (loader < 0) {
		loader = 0;
		close(fds[0]);
		say(1, "Cannot load the page: %s", strerror(errno));
		return;
	}
	load_fd = fds[0];
	dirty = 1;
}

/* Is it no use to try again? */
static int is_final(const char *error)
{
	static const char *const errors[] = { "found no article on the page",
		"the page has no more text than the feed", "the link does not lead to a web page",
		"not found (404)", "the server refused (403)" };
	size_t i;

	for (i = 0; i < LEN(errors); i++)
		if (!strcmp(error, errors[i]))
			return 1;
	return 0;
}

/* The page has been stored, or there is an error message. */
static void read_load(void)
{
	char error[128];
	ssize_t n = read(load_fd, error, sizeof error - 1);
	int k, here = is_loading();

	if (n < 0 && errno == EINTR)
		return;
	error[n > 0 ? n : 0] = 0;
	end_load();
	for (k = 0; k < nfeeds && feeds[k].key != load_feed; k++)
		;
	if (k == nfeeds) { /* the feed was removed in the meantime */
		char path[600];
		store_path(path, sizeof path, load_feed, "feed");
		unlink(path);
		return;
	}
	if (sync_feed(&feeds[k]))
		build_list();
	if (n > 0 && is_final(error)) {
		struct ref r = { .feed = k, .id = load_id }; /* set_flag() finds the item */
		set_flag(&r, 1, F_TRIED, 1);
	}
	if (!here)
		return;
	if (n <= 0)
		say(!load_auto, "Cannot load the page: it took too long");
	else if (*error)
		say(!load_auto, "%s: %s", load_auto ? "The text of the feed, as the page could not "
		    "be used" : "Cannot load the page", error);
	else if (screen == S_ARTICLE && nlist && load_auto && article.feed_text) {
		say(0, "The text of the web page is ready. Press f to see it.");
	} else if (screen == S_ARTICLE && nlist) {
		article.feed_text = 0;
		show_article();
	}
}

static int64_t due_at(const struct feed *f, int64_t now)
{
	int64_t last = f->s.h ? f->s.h->checked : 0, t;
	int own = own_time(f), minutes = own >= 0 ? own : interval;

	if (last > now) /* the clock was wrong */
		last = 0;
	if (f->tried > last && f->tried <= now)
		last = f->tried;
	if (!minutes)
		return last ? INT64_MAX : 0;
	t = last + minutes * 60;
	if (f->s.h && f->s.h->retry > t && f->s.h->retry < now + 40 * 86400)
		t = f->s.h->retry;
	return t;
}

/* Feeds that are nearly due come along with others, so that one wakeup or one
 * run of cron serves them all. */
static int nearly_due(const struct feed *f, int64_t now)
{
	int own = own_time(f), slack = (own >= 0 ? own : interval) * 15;
	return due_at(f, now) <= now + (slack < 1800 ? slack : 1800);
}

/* Start an update if it is time. Returns the milliseconds to the next one or
 * -1. */
static int64_t check_due(void)
{
	int64_t now = time(NULL), next = INT64_MAX;
	int i, n = 0;

	if (!interval || !nfeeds || updater)
		return -1;
	for (i = 0; i < nfeeds; i++)
		if (due_at(&feeds[i], now) <= now)
			n++;
	if (n) {
		for (i = 0; i < nfeeds; i++) /* someone else may have done it */
			if (sync_feed(&feeds[i]))
				stale = 1;
		for (i = n = 0; i < nfeeds; i++)
			n += due_at(&feeds[i], now) <= now;
		for (i = 0; n && i < nfeeds; i++)
			feeds[i].wanted |= nearly_due(&feeds[i], now);
		start_update();
		if (updater)
			return -1;
	}
	for (i = 0; i < nfeeds; i++)
		if (due_at(&feeds[i], now) < next)
			next = due_at(&feeds[i], now);
	return next == INT64_MAX ? -1 : next <= now ? 60000 : (next - now) * 1000;
}

/* ----------------------------------------------------------------- drawing */

static enum { P_NONE, P_ADD, P_SEARCH, P_FOLDER, P_TIME, P_REMOVE, P_READ } prompt;
static char input[MAX_URL];

static int is_wide(void)
{
	return cols >= 76;
}

static int side_width(void)
{
	int w = cols / 4;
	return !is_wide() ? cols : w < 22 ? 22 : w > 36 ? 36 : w;
}

static int body_rows(void)
{
	return rows > 2 ? rows - 2 : 1;
}

static const char *view_name(void)
{
	return screen == S_HEALTH ? "Feed health" : view == V_UNREAD ? "Unread" : view == V_STARRED ? "Starred" :
	       view_feed() >= 0 ? feed_name(&feeds[view_feed()]) :
	       folders[view_folder()].name;
}

static int total_unread(void)
{
	int i, n = 0;
	for (i = 0; i < nfeeds; i++)
		n += feeds[i].unread;
	return n;
}

static void draw_top(void)
{
	char right[96] = "";
	int64_t last = 0;
	int i, w;

	for (i = 0; i < nfeeds; i++)
		if (feeds[i].s.h && feeds[i].s.h->checked > last)
			last = feeds[i].s.h->checked;
	if (updater) {
		snprintf(right, sizeof right, "updating %d/%d", update_done, update_total);
	} else if (last) {
		char date[16];
		const char *s = short_date(last, date, sizeof date);
		snprintf(right, sizeof right, "%d unread \u00b7 updated %s",
		         total_unread(), s + strspn(s, " "));
	}
	if (screen == S_HEALTH && !updater) {
		int n[FINE + 1] = { 0 };
		for (i = 0; i < nhealth; i++)
			n[health[i].state]++;
		snprintf(right, sizeof right, "%d failing \u00b7 %d quiet \u00b7 %d not read",
		         n[FAILING], n[QUIET], n[NOT_READ]);
	}
	if (screen == S_ARTICLE) {
		int max = article.n - body_rows();
		snprintf(right, sizeof right, "%s%d/%d \u00b7 %d%%",
		         is_loading() ? "loading the page \u00b7 " : "", sel + 1, nlist,
		         max <= 0 || article.top >= max ? 100 : article.top * 100 / max);
	}
	begin_row();
	put(theme->bar, is_wide() ? " dcrss \u2502 " : " ");
	w = width_of(right);
	put_field(theme->bar, screen == S_FEEDS && !is_wide() ? "dcrss" : view_name(),
	          cols - col - w - 2 > 0 ? cols - col - w - 2 : 0);
	if (cols - col >= w) {
		pad(theme->bar, cols - w - 1);
		put(theme->bar, right);
	}
	pad(theme->bar, cols);
	end_row();
}

/* Draw the key hints that fit. They are separated by two spaces. */
static void put_hints(const char *s)
{
	char hint[64];
	while (*s) {
		const char *end = strstr(s + 1, "  ");
		int n = end ? (int)(end - s) : (int)strlen(s);
		if (col + n > cols)
			break;
		snprintf(hint, sizeof hint, "%.*s", n, s);
		put(theme->dim, hint);
		s += n;
	}
}

/* Tell what is wrong with the selected feed. */
static void draw_diagnosis(void)
{
	const struct health *d = &health[health_sel];
	const struct head *h = feeds[d->feed].s.h;
	int64_t when = d->state == FAILING ? h->good : d->newest;
	time_t t = (time_t)when;
	char tmp[200] = "", date[40], rate[24];
	struct tm tm;

	localtime_r(&t, &tm);
	snprintf(date, sizeof date, "%d %s %d", tm.tm_mday, month_names[tm.tm_mon],
	         tm.tm_year + 1900);
	if (d->state == FAILING)
		snprintf(tmp, sizeof tmp, " Update failed: %s. %s%s", h->error,
		         when ? "It last worked on " : h->count ? "" : "It has never worked.",
		         when ? date : "");
	else if (d->state == QUIET && !when)
		strcpy(tmp, " The feed has no articles.");
	else if (d->state == QUIET)
		snprintf(tmp, sizeof tmp, " Nothing new since %s%s%s.", date,
		         d->gap ? ", before that " : "",
		         d->gap ? format_rate(d->gap, rate, sizeof rate) : "");
	else if (d->state == NOT_READ)
		snprintf(tmp, sizeof tmp, " You have not opened any of the %d articles.", d->count);
	else if (d->state == WAITING)
		strcpy(tmp, " Not updated yet.");
	put(d->state == FAILING ? theme->warn : theme->title, tmp);
	put_hints(*tmp ? "  Enter articles  d remove  r update  i interval  Esc back" :
	          " ? help  Enter articles  d remove  r update  R update all  i interval  Esc back");
}

static void draw_bottom(void)
{
	const struct feed *f = target_feed() >= 0 ? &feeds[target_feed()] : NULL;
	char tmp[MAX_URL + 64];
	int cursor = -1;

	begin_row();
	if (prompt) {
		const char *s = input;
		const char *label =
			prompt == P_ADD ? " Address of a feed or a site: " :
			prompt == P_SEARCH ? " Search: " :
			prompt == P_FOLDER ? f ? " Folder of this feed: " :
			                         " New name of the folder: " :
			prompt == P_TIME ? " Update every (30m 6h 1d, 0 = by hand, empty = default): " :
			prompt == P_REMOVE ? " Remove this feed and its articles? y/n " :
			                     " Mark all these articles as read? y/n ";
		put(theme->title, label);
		if (prompt < P_REMOVE) {
			while (width_of(s) > cols - col - 2 && *s)
				s++;
			put(NULL, s);
			cursor = col;
		}
	} else if (*message) {
		put(NULL, " ");
		put(message_warns ? theme->warn : theme->title, message);
	} else if (screen == S_ARTICLE && article.picked >= 0) {
		char url[MAX_URL];
		if (link_url(article.picked, url, sizeof url))
			snprintf(tmp, sizeof tmp, " Link %d: o open  y copy  %s",
			         article.picked, url);
		else
			snprintf(tmp, sizeof tmp, " Link %d: there is no such link",
			         article.picked);
		put(theme->title, tmp);
	} else if (screen == S_HEALTH && f) {
		draw_diagnosis();
	} else if (screen != S_ARTICLE && f && f->s.h && *f->s.h->error) {
		put(theme->warn, " Update failed: ");
		put(theme->warn, f->s.h->error);
	} else if (screen != S_ARTICLE && *search) {
		put(theme->title, " Search: ");
		put(NULL, search);
		put(theme->dim, "  Esc clear");
	} else {
		put_hints(screen == S_ARTICLE ?
		          " ? help  Space next  Esc back  n/p article  f full text  s star  o open  "
		          "y copy link  m unread" : screen == S_ITEMS ?
		          " ? help  Enter read  Esc feeds  m read/unread  s star  "
		          "/ search  A all read" :
		          view_folder() >= 0 ?
		          " ? help  Enter articles  c open/close  r update  f rename  "
		          "i interval  a add feed  H health  q quit" :
		          " ? help  Enter articles  a add feed  r update  d remove  "
		          "f folder  i interval  H health  q quit");
	}
	end_row();
	if (cursor >= 0) {
		snprintf(tmp, sizeof tmp, "\033[%d;%dH\033[?25h", row, cursor + 1);
		emits(tmp);
	} else {
		emits("\033[?25l");
	}
}

/* The feed list has a line between the collections and the feeds. */
static int view_line(int v)
{
	return v < V_FIRST ? v : v + 1;
}

static void draw_feed(int y, int w)
{
	int at = view_top + y, v = at < V_FIRST ? at : at - 1, n = 0, i;
	int busy = 0, failed = 0;
	const char *code = NULL, *count_code = theme->dim, *name = "";
	const struct feed *f = NULL;
	char tmp[24] = "";

	if (at == V_FIRST) {
		set_sgr(theme->dim);
		while (col < w)
			put_char(0x2500);
		return;
	}
	if (v >= nviews)
		return;
	if (v == V_UNREAD) {
		name = "Unread";
		n = total_unread();
	} else if (v == V_STARRED) {
		name = "Starred";
	} else if (views[v].feed >= 0) {
		f = &feeds[views[v].feed];
		name = feed_name(f);
		n = f->unread;
		busy = f->busy;
		failed = f->s.h && *f->s.h->error;
	} else {
		const struct folder *d = &folders[views[v].folder];
		name = d->name;
		for (i = 0; i < nfeeds; i++)
			if (feeds[i].folder == views[v].folder) {
				n += feeds[i].unread;
				busy |= d->folded && feeds[i].busy;
				failed |= d->folded && feeds[i].s.h && *feeds[i].s.h->error;
			}
	}
	if (n) {
		code = theme->unread;
		count_code = theme->source;
	} else if (f) {
		code = theme->read;
	}
	if (v == view)
		code = count_code = screen == S_FEEDS ? theme->select : theme->passive;
	if (busy)
		strcpy(tmp, "\u2026 ");
	else if (failed)
		strcpy(tmp, "! ");
	else if (n)
		snprintf(tmp, sizeof tmp, "%d ", n);
	i = width_of(tmp);
	put(code, " ");
	if (v >= V_FIRST && views[v].folder >= 0)
		put(code, f ? "  " : folders[views[v].folder].folded ? "\u25b8 " : "\u25be ");
	put_field(code, name, w - col - i - 1);
	pad(code, w - i);
	put(*tmp == '!' && v != view ? theme->warn : count_code, tmp);
	pad(code, w);
}

static void draw_item(int y)
{
	static const char *const welcome[] = {
		"", "No feeds yet.", "",
		"Press a and type the address of a feed or a site,",
		"for example lwn.net. The feed of most sites is found",
		"without knowing its exact address.", "",
		"Press ? to see all the keys.",
	};
	int i = list_top + y, source = view_feed() < 0 && cols - col >= 60 ? 18 : 0;
	const struct store *s;
	const struct rec *r;
	const char *code, *other;
	char date[16];

	if (i >= nlist) {
		if (!nfeeds && y < (int)LEN(welcome)) {
			put(NULL, "  ");
			put(y == 1 ? theme->title : NULL, welcome[y]);
		} else if (!nlist && nfeeds && y == 1) {
			put(theme->dim, *search ? "  Nothing found." :
			    view == V_STARRED ? "  No stars yet. Press s on an article to add one." :
			    view == V_UNREAD || only_unread ? "  Nothing unread." :
			    "  No articles.");
		}
		return;
	}
	s = &feeds[list[i].feed].s;
	r = rec_of(&list[i]);
	code = r->flags & F_READ ? theme->read : theme->unread;
	other = NULL;
	if (i == sel && screen != S_FEEDS)
		code = other = theme->select;
	put(other ? other : theme->title, is_hidden_item(r->flags) ? " - " :
	    r->flags & F_READ ? "   " : " \u25cf ");
	put(other ? other : theme->dim, short_date(r->time, date, sizeof date));
	put(other ? other : theme->star, r->flags & F_STAR ? " \u2605 " : "   ");
	put_field(code, *str(s, r->title) ? str(s, r->title) : "(no title)",
	          cols - col - source - 1);
	if (source) {
		put(code, "  ");
		put_field(other ? other : theme->source, feed_name(&feeds[list[i].feed]),
		          source - 2);
	}
	pad(code, cols);
}

/* Draw a row of the health view. The first one has the titles of the columns. */
static void draw_health(int y)
{
	static const char *const states[] = { "failing", "quiet", "not read", "waiting", "ok" };
	static const struct { const char *title; int width, from; } columns[] = {
		{ "Posts", 11, 64 }, { "Newest", 8, 40 }, { "Opened", 10, 52 }, { "Updated", 9, 76 },
	}; /* "from" is the width of the terminal where the column is shown */
	const char *const colors[] = { theme->warn, theme->star, theme->source, theme->dim,
	                               theme->dim };
	int i = health_top + y - 1, name = cols - 12, to;
	const struct health *d = y && i < nhealth ? &health[i] : NULL;
	const struct feed *f = d ? &feeds[d->feed] : NULL;
	const char *code = theme->dim, *dim = theme->dim;
	char tmp[32];
	size_t k;

	if (y && !d)
		return;
	for (k = 0; k < LEN(columns); k++)
		name -= cols >= columns[k].from ? columns[k].width : 0;
	if (d) {
		code = d->state < WAITING ? theme->unread : theme->read;
		if (i == health_sel)
			code = dim = theme->select;
	}
	put(code, " ");
	put_field(d && i != health_sel ? colors[d->state] : code,
	          !d ? "State" : f->busy ? "updating" : states[d->state], 10);
	put_field(code, d ? feed_name(f) : "Feed", name > 0 ? name : 0);
	for (k = 0; k < LEN(columns); k++) {
		const char *s = columns[k].title;
		if (cols < columns[k].from)
			continue;
		if (d && k == 0)
			s = format_rate(d->gap, tmp, sizeof tmp);
		else if (d && k == 1)
			s = d->newest ? short_date(d->newest, tmp, sizeof tmp) : "-";
		else if (d && k == 2)
			snprintf(tmp, sizeof tmp, "%d/%d", d->opened, d->count), s = tmp;
		else if (d)
			s = f->s.h ? short_date(f->s.h->checked, tmp, sizeof tmp) : "-";
		to = col + columns[k].width;
		pad(dim, to - width_of(s));
		put(dim, s);
	}
	pad(code, cols);
}

static void open_hyperlink(int n)
{
	char url[MAX_URL];
	if (!hyperlinks || !link_url(n, url, sizeof url))
		return;
	emits("\033]8;;");
	emits(url);
	emits("\033\\");
}

static int probe_x = -1, probe_link; /* see link_at() */

static void draw_line(int y)
{
	int i = article.top + y, margin = (cols - article.width) / 2, k, in_link = 0;
	const char *p, *end, *plain;
	const struct line *l;
	int style, link;

	if (i >= article.n)
		return;
	l = &article.lines[i];
	p = article.text.p + l->from;
	end = article.text.p + l->to;
	style = l->style;
	link = l->link;
	pad(NULL, margin);
	for (k = 0; k < l->quote; k++)
		put(theme->quote, "\u2502 ");
	pad(NULL, col + 2 * (l->indent & 0x7F) + (l->indent & 0x80 ? l->hang : 0));
	if (l->label) {
		char tmp[16];
		snprintf(tmp, sizeof tmp, "[%d]", link);
		col = margin; /* the label goes before the URL */
		emits("\r");
		pad(NULL, margin);
		put(link == article.picked ? theme->select : theme->dim, tmp);
		pad(NULL, margin + 6);
	}
	plain = l->kind == B_HEADING ? theme->title : l->kind == B_DIM ? theme->dim :
	        l->kind == B_PRE ? theme->code : l->quote ? theme->quote : NULL;
	if (l->kind == B_URL || l->kind == B_SELF) {
		set_sgr(theme->link);
		open_hyperlink(l->kind == B_SELF ? 0 : link);
		while (p < end)
			put_char(next_char(&p, end));
		if (hyperlinks)
			emits("\033]8;;\033\\");
		if (probe_x >= margin && probe_x < col)
			probe_link = l->kind == B_SELF ? 0 : link;
		return;
	}
	if (style == M_LINK) {
		in_link = hyperlinks;
		open_hyperlink(link);
	}
	while (p < end) {
		uint32_t c = next_char(&p, end);
		int from = col;
		if (c >= M_PLAIN && c <= M_NUMBER) {
			if (in_link)
				emits("\033]8;;\033\\");
			style = (int)c;
			in_link = style == M_LINK && hyperlinks;
			link += style == M_LINK;
			if (in_link)
				open_hyperlink(link);
			continue;
		}
		set_sgr(style == M_LINK ? theme->link : style == M_NUMBER ? theme->dim :
		        style == M_CODE ? theme->code : l->kind == B_HEADING ? plain :
		        style == M_BOLD ? theme->strong : style == M_EM ? theme->em : plain);
		put_char(c);
		if (probe_x >= from && probe_x < col && (style == M_LINK || style == M_NUMBER))
			probe_link = link;
	}
	if (in_link)
		emits("\033]8;;\033\\");
}

/* The number of the link at a place of the article, or -1. The line is drawn
 * once more without sending it, so this always agrees with the screen. */
static int link_at(int x, int y)
{
	size_t was = flen;

	probe_x = x;
	probe_link = -1;
	begin_row();
	draw_line(y);
	probe_x = -1;
	flen = was;
	return probe_link;
}

static const char *const help_text[] = {
	"Everywhere",
	"  Up Down k j        move, or scroll an article",
	"  PgUp PgDn b Space  move by a page",
	"  Home End g G       go to the start or the end",
	"  Enter Right l      open",
	"  Esc Left h         back",
	"  r / R              update this feed / all feeds",
	"  e                  edit the rules that hide, star or mark articles",
	"  H                  feed health: which feeds fail, are quiet or not read",
	"  t                  next color theme",
	"  ?                  this help",
	"  q                  back from an article or feed health, otherwise quit",
	"",
	"Feeds",
	"  a                  add a feed",
	"  d                  remove the selected feed",
	"  f                  put the feed in a folder, or rename the folder",
	"  i                  time between updates of the feed or the folder",
	"  c                  open or close the folder",
	"  u                  show only unread articles, or all",
	"  x                  show also the articles hidden by the rules",
	"",
	"Articles",
	"  m                  mark as read or unread",
	"  s                  add or remove a star",
	"  A                  mark all articles of the list as read",
	"  /                  search titles, authors and texts",
	"  f                  load the full text from the web page, or switch",
	"                     between it and the text of the feed",
	"  F                  load the web page again",
	"  o                  open the link in a browser",
	"  y                  copy the link to the clipboard of your terminal",
	"  n p                next and previous article",
	"  Space              next page, and at the end the next unread article",
	"  1 2 3...           pick a numbered link for o and y",
	"",
	"Mouse",
	"  Click              select, or pick a link; click again to open",
	"  Right click        back",
	"  Wheel              scroll",
	"  Shift and drag     select text (Option in iTerm2)",
};
static int help_top;

static int mouse_on; /* the terminal sends clicks */

static void set_mouse(int on)
{
	if (mouse_on != on)
		emits(on ? "\033[?1000h\033[?1006h" : "\033[?1006l\033[?1000l");
	mouse_on = on;
}

static void render(void)
{
	int y, h = body_rows(), side = side_width(), at;

	/* While text is typed, the mouse belongs to the terminal, for pasting. */
	set_mouse(mouse && (!prompt || prompt >= P_REMOVE));
	if (resized) {
		struct winsize ws;
		resized = 0;
		if (!ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) && ws.ws_col && ws.ws_row) {
			rows = ws.ws_row < MAX_ROWS ? ws.ws_row : MAX_ROWS;
			cols = ws.ws_col < MAX_COLS ? ws.ws_col : MAX_COLS;
		}
		h = body_rows();
		side = side_width();
		view_follow = 1;
		memset(row_hash, 0, sizeof row_hash);
		emits("\033[0m\033[2J");
		if (screen == S_ARTICLE) {
			int where = article.n ? article.top * 1000 / article.n : 0;
			layout_article();
			article.top = where * article.n / 1000;
		}
	}
	if (stale) {
		build_list();
		if (screen == S_HEALTH)
			build_health();
	}
	at = view_line(view);
	if (view_follow && at < view_top)
		view_top = at;
	if (view_follow && at >= view_top + h)
		view_top = at - h + 1;
	view_follow = 0;
	if (health_sel < health_top)
		health_top = health_sel;
	if (health_sel > health_top + h - 2)
		health_top = h > 1 ? health_sel - h + 2 : health_sel;
	if (sel < list_top)
		list_top = sel;
	if (sel >= list_top + h)
		list_top = sel - h + 1;
	if (list_top > 0 && list_top > nlist - h)
		list_top = nlist - h > 0 ? nlist - h : 0;
	if (article.top > article.n - h)
		article.top = article.n - h;
	if (article.top < 0)
		article.top = 0;
	if (help_top > (int)LEN(help_text) - h)
		help_top = (int)LEN(help_text) - h;
	if (help_top < 0)
		help_top = 0;

	row = 0;
	draw_top();
	for (y = 0; y < h && row < rows - 1; y++) {
		begin_row();
		if (help) {
			const char *s = help_top + y < (int)LEN(help_text) ?
			                help_text[help_top + y] : "";
			put(*s == ' ' ? NULL : theme->title, "  ");
			put(*s == ' ' ? NULL : theme->title, s);
		} else if (screen == S_HEALTH) {
			draw_health(y);
		} else if (screen == S_ARTICLE) {
			draw_line(y);
		} else {
			if (is_wide() || screen == S_FEEDS) {
				char tmp[16];
				clip = side;
				draw_feed(y, side);
				pad(NULL, side);
				clip = cols;
				if (is_wide()) {
					/* Terminals disagree about the width of some characters. */
					snprintf(tmp, sizeof tmp, "\033[%dG", side + 1);
					emits(tmp);
					put(theme->dim, "\u2502");
				}
			}
			if (is_wide() || screen == S_ITEMS || !nfeeds)
				draw_item(y);
		}
		end_row();
	}
	if (rows > 1)
		draw_bottom();
	emits("\033[0m");
	write_all(frame, flen);
	flen = 0;
	dirty = 0;
}

/* ---------------------------------------------------------------- terminal */

static struct termios saved_tio;
static int in_tui;

static void tui_leave(void)
{
	static const char s[] = "\033[0m\033[?25h\033[?1049l";
	if (!in_tui)
		return;
	in_tui = 0;
	set_mouse(0);
	write_all(frame, flen);
	flen = 0;
	if (write(STDOUT_FILENO, s, sizeof s - 1) < 0)
		return;
	tcsetattr(STDIN_FILENO, TCSAFLUSH, &saved_tio);
}

static void tui_enter(void)
{
	static const char s[] = "\033[?1049h\033[?25l";
	struct termios t;
	tcgetattr(STDIN_FILENO, &saved_tio);
	t = saved_tio;
	t.c_lflag &= ~(tcflag_t)(ICANON | ECHO | ISIG | IEXTEN);
	t.c_iflag &= ~(tcflag_t)(IXON | ICRNL);
	t.c_cc[VMIN] = 1;
	t.c_cc[VTIME] = 0;
	tcsetattr(STDIN_FILENO, TCSANOW, &t);
	write_all(s, sizeof s - 1);
	in_tui = 1;
	resized = dirty = 1;
}

static void on_signal(int sig)
{
	if (sig == SIGWINCH)
		resized = 1;
	else
		quit = 1;
}

static void setup_signals(void)
{
	static const int sigs[] = { SIGINT, SIGTERM, SIGHUP, SIGWINCH };
	struct sigaction sa = { .sa_handler = on_signal };
	sigset_t block;
	size_t i;

	sigemptyset(&block);
	for (i = 0; i < LEN(sigs); i++) {
		sigaction(sigs[i], &sa, NULL);
		sigaddset(&block, sigs[i]);
	}
	/* Delivered only inside ppoll(), so no wakeup can be lost. */
	sigprocmask(SIG_BLOCK, &block, &wait_mask);
	for (i = 0; i < LEN(sigs); i++)
		sigdelset(&wait_mask, sigs[i]);
	signal(SIGPIPE, SIG_IGN);
}

/* ----------------------------------------------------------------- actions */

/* Leave the output of a command on the screen until a key is pressed. */
static void wait_for_key(void)
{
	static const char text[] = "Press any key to go back to dcrss. ";
	struct termios t = saved_tio;
	char c;

	t.c_lflag &= ~(tcflag_t)(ICANON | ECHO | ISIG);
	t.c_cc[VMIN] = 1;
	t.c_cc[VTIME] = 0;
	tcsetattr(STDIN_FILENO, TCSAFLUSH, &t);
	write_all(text, sizeof text - 1);
	while (read(STDIN_FILENO, &c, 1) < 0 && errno == EINTR)
		;
	tcsetattr(STDIN_FILENO, TCSAFLUSH, &saved_tio);
	write_all("\n", 1);
}

/* Tell if a command failed. If it did so at once, the reason is probably on the
 * screen, which would otherwise vanish before anyone can read it. */
static void check_command(const char *name, int status, int64_t ms)
{
	char how[40];

	if (WIFSIGNALED(status) && WTERMSIG(status) == SIGINT)
		return;
	if (WIFSIGNALED(status))
		snprintf(how, sizeof how, "was killed by signal %d", WTERMSIG(status));
	else
		snprintf(how, sizeof how, "ended with exit status %d", WEXITSTATUS(status));
	if (status && (ms < 3000 || WIFSIGNALED(status))) {
		printf("\n%s %s.\n", name, how);
		fflush(stdout);
		wait_for_key();
	}
	if (status)
		say(1, "%s %s", name, how);
	else if (ms < 300)
		say(0, "%s ended at once, without an error", name);
}

/* Run a command in the terminal and wait for it. There is no shell in between.
 * The argument goes to the place of %url% or to the end. */
static int run_command(const char *cmd, const char *what)
{
	char *copy, *save = NULL, *arg, *argv[32];
	int n = 0, placed = 0, status = 0;
	int64_t start;
	pid_t pid;

	copy = strdup(cmd);
	if (!copy)
		return 0;
	for (arg = strtok_r(copy, " ", &save); arg && n < 30; arg = strtok_r(NULL, " ", &save)) {
		int here = !strcmp(arg, "%url%") || !strcmp(arg, "%s");
		placed |= here;
		argv[n++] = here ? (char *)(uintptr_t)what : arg;
	}
	if (!n) {
		free(copy);
		return 0;
	}
	if (!placed)
		argv[n++] = (char *)(uintptr_t)what;
	argv[n] = NULL;

	tui_leave();
	signal(SIGINT, SIG_IGN);
	start = mono_ms();
	pid = fork();
	if (pid == 0) {
		default_signals();
		execvp(argv[0], argv);
		_exit(127);
	}
	while (pid > 0 && waitpid(pid, &status, 0) < 0 && errno == EINTR)
		;
	n = pid > 0 && !(WIFEXITED(status) && WEXITSTATUS(status) == 127);
	if (n)
		check_command(argv[0], status, mono_ms() - start);
	{
		struct sigaction sa = { .sa_handler = on_signal };
		sigaction(SIGINT, &sa, NULL);
	}
	tui_enter();
	if (!n)
		say(1, "Cannot run %s", argv[0]);
	free(copy);
	return n;
}

/* The command that opens links, or NULL. */
static const char *find_browser(void)
{
	const char *cmd = browser ? browser : getenv("BROWSER");

	if (cmd && *cmd)
		return cmd;
	return getenv("DISPLAY") || getenv("WAYLAND_DISPLAY") ? "xdg-open" : NULL;
}

static void edit_rules(void)
{
	static const char start[] =
		"# Rules for articles, one on each line:\n"
		"#\n"
		"#   hide WORDS   do not show articles that have the words in the title\n"
		"#   read WORDS   mark new ones as read\n"
		"#   star WORDS   add a star to new ones; these are never hidden\n"
		"#\n"
		"# The case of letters does not matter. \"Words in quotes\" match only whole\n"
		"# words. To look elsewhere than in titles, put author: text: link: or any:\n"
		"# before the words.\n"
		"#\n"
		"# Rules after a line such as [bbc] are only for the feeds that have the text\n"
		"# in their name, folder or address, until the next such line. [*] is all\n"
		"# feeds.\n"
		"#\n"
		"# hide sponsored\n"
		"# star \"linux\"\n"
		"#\n"
		"# [bbc]\n"
		"# hide any: football\n\n";
	const char *cmd = getenv("VISUAL");
	char path[600], tmp[620];
	uint32_t k;
	int i, hidden = 0;

	rules_path(path, sizeof path);
	snprintf(tmp, sizeof tmp, "%s.new", path);
	if (access(path, F_OK) && !write_file(path, tmp, start, sizeof start - 1)) {
		say(1, "Cannot write the rules file");
		return;
	}
	if (!cmd || !*cmd)
		cmd = getenv("EDITOR");
	if (!run_command(cmd && *cmd ? cmd : "vi", path) || !load_rules())
		return;
	use_new_rules();
	if (*rules_error)
		return;
	for (i = 0; i < nfeeds; i++)
		for (k = 0; feeds[i].s.h && k < feeds[i].s.h->count; k++)
			hidden += is_hidden_item(recs(&feeds[i].s)[k].flags);
	say(0, "%d rule%s in use, %d article%s hidden", nrules, nrules == 1 ? "" : "s",
	    hidden, hidden == 1 ? "" : "s");
}

/* Ask the terminal to copy text (OSC 52). This works over SSH. */
static void copy_text(const char *s)
{
	unsigned char b64[MAX_URL * 4 / 3 + 8];
	EVP_EncodeBlock(b64, (const unsigned char *)s, (int)strlen(s));
	emits("\033]52;c;");
	emits((const char *)b64);
	emits("\a");
	say(0, "Sent to the clipboard of your terminal: %s", s);
}

/* The link that o and y act on: the picked one or that of the article. */
static int target_url(char *url, size_t size)
{
	int ok;
	if (screen == S_ARTICLE) {
		ok = link_url(article.picked > 0 ? article.picked : 0, url, size);
		article.picked = -1;
	} else {
		ok = nlist && resolve_url(url, size, NULL,
			str(&feeds[list[sel].feed].s, rec_of(&list[sel])->link),
			strlen(str(&feeds[list[sel].feed].s, rec_of(&list[sel])->link)));
	}
	if (!ok)
		say(1, "There is no link");
	return ok;
}

static void request_update(int all)
{
	int i, n = 0;
	for (i = 0; i < nfeeds; i++)
		if (all || (screen == S_HEALTH ? i == target_feed() : in_view(i))) {
			feeds[i].wanted = !feeds[i].busy;
			n++;
		}
	if (n) {
		update_loud = 1;
		start_update();
	}
}

static void finish_folder(void)
{
	char *name = trim(input);
	int feed = view_feed(), folder = view_folder();

	if (strlen(name) > 100 || strpbrk(name, "[]")) {
		say(1, "The name of a folder must be shorter and without brackets");
	} else if (feed >= 0) {
		if (!strcmp(folder_name(&feeds[feed]), name))
			return;
		if (!move_feed(feed, name)) {
			say(1, "Cannot write the feeds file");
			return;
		}
		apply_rules();
		select_row(-1, nfeeds - 1);
	} else if (!*name) {
		say(1, "The folder needs a name. It goes away when you move its feeds elsewhere.");
	} else {
		folder = change_folder(folder, name, folders[folder].every);
		if (folder < 0) {
			say(1, "Cannot write the feeds file");
			return;
		}
		save_folded();
		apply_rules();
		select_row(folder, -1);
	}
}

static void finish_time(void)
{
	char *s = trim(input), time[16];
	int every = *s ? parse_time(s, strlen(s)) : -1, feed = target_feed(), k = view_folder();
	int ok;

	if (*s && every < 0) {
		say(1, "Write the time like 30m, 6h or 1d. It is at least 5m, or 0.");
		return;
	}
	ok = feed >= 0 ? set_feed_time(&feeds[feed], every) :
	     change_folder(k, folders[k].name, every) >= 0;
	if (!ok) {
		say(1, "Cannot write the feeds file");
		return;
	}
	if (every < 0)
		every = feed >= 0 && own_time(&feeds[feed]) >= 0 ? own_time(&feeds[feed]) : interval;
	if (!every)
		say(0, "Updated only by hand");
	else
		say(0, "Updated every %s%s", format_time(every, time, sizeof time),
		    interval ? "" : ", but only by dcrss --update since interval is 0");
}

static void finish_prompt(int yes)
{
	int was = prompt;
	struct feed *f = NULL;
	const char *error;

	prompt = P_NONE;
	dirty = 1;
	if (!yes)
		return;
	switch (was) {
	case P_ADD:
		if (!*input)
			return;
		error = subscribe(input, NULL, view < V_FIRST || views[view].folder < 0 ? "" :
		                  folders[views[view].folder].name, &f);
		if (error) {
			say(1, "%s", error);
			return;
		}
		f->wanted = 1;
		update_loud = 1;
		select_row(-1, nfeeds - 1);
		screen = S_FEEDS;
		start_update();
		break;
	case P_SEARCH:
		input[sizeof search - 1] = 0;
		strcpy(search, input);
		current_id = 0;
		sel = list_top = 0;
		screen = S_ITEMS;
		stale = 1;
		break;
	case P_REMOVE:
		if (target_feed() >= 0 && !unsubscribe(target_feed()))
			say(1, "Cannot write the feeds file");
		build_views();
		select_view(view);
		if (screen == S_HEALTH) {
			health_from = S_FEEDS;
			build_health();
		}
		break;
	case P_FOLDER:
		finish_folder();
		break;
	case P_TIME:
		finish_time();
		break;
	case P_READ:
		set_flag(list, nlist, F_READ | F_SKIP, 1);
		current_id = 0;
		stale = 1;
		break;
	}
}

static void ask(int what)
{
	int feed = target_feed(), every;

	prompt = what;
	input[0] = 0;
	dirty = 1;
	if (what == P_FOLDER) {
		snprintf(input, sizeof input, "%s", feed >= 0 ? folder_name(&feeds[feed]) :
		         folders[view_folder()].name);
	} else if (what == P_TIME) {
		every = feed >= 0 ? feeds[feed].every : folders[view_folder()].every;
		if (every >= 0)
			format_time(every, input, sizeof input);
	}
}

/* -------------------------------------------------------------------- keys */

enum {
	K_ESC = 27, K_UP = 256, K_DOWN, K_LEFT, K_RIGHT, K_HOME, K_END, K_PGUP,
	K_PGDN, K_MOUSE, K_OTHER,
};

static unsigned char keys[256];
static size_t nkeys;
static struct { int button, x, y, up; } pointer; /* of K_MOUSE; counted from 1 */

/* Take a mouse report, "ESC [ < button ; x ; y M" or the older "ESC [ M" and
 * three bytes. "up" is set if a button was released. */
static int take_mouse(void)
{
	int v[3] = { 0 }, i = 0, k = K_MOUSE, up;
	size_t n = 3;

	if (keys[2] == 'M') {
		if (nkeys < 6)
			return -1;
		for (; n < 6; n++)
			v[n - 3] = keys[n] - 32;
		up = v[0] == 3;
	} else {
		for (; n < nkeys && (keys[n] < 0x40 || keys[n] > 0x7E); n++)
			if (keys[n] == ';')
				i++;
			else if (keys[n] >= '0' && keys[n] <= '9' && i < 3)
				v[i] = (v[i] * 10 + keys[n] - '0') % 10000;
		if (n == nkeys)
			return -1;
		if (keys[n] != 'M' && keys[n] != 'm')
			k = K_OTHER;
		up = keys[n++] == 'm';
	}
	pointer.button = v[0];
	pointer.x = v[1];
	pointer.y = v[2];
	pointer.up = up;
	nkeys -= n;
	memmove(keys, keys + n, nkeys);
	return k;
}

/* Take one key from the buffer. Returns -1 if an escape sequence is cut. */
static int take_key(void)
{
	size_t n = 1;
	int k = keys[0], number = 0;

	if (k == 27 && nkeys > 2 && keys[1] == '[' && (keys[2] == '<' || keys[2] == 'M'))
		return take_mouse();
	if (k == 27 && nkeys > 1 && (keys[1] == '[' || keys[1] == 'O')) {
		for (n = 2; n < nkeys && (keys[n] < 0x40 || keys[n] > 0x7E); n++)
			if (keys[n] >= '0' && keys[n] <= '9')
				number = number * 10 % 1000 + keys[n] - '0';
			else if (keys[n] == ';')
				break;
		while (n < nkeys && (keys[n] < 0x40 || keys[n] > 0x7E))
			n++;
		if (n == nkeys)
			return -1;
		switch (keys[n++]) {
		case 'A': k = K_UP; break;
		case 'B': k = K_DOWN; break;
		case 'C': k = K_RIGHT; break;
		case 'D': k = K_LEFT; break;
		case 'H': k = K_HOME; break;
		case 'F': k = K_END; break;
		case 'M': k = '\r'; break;
		case '~':
			k = number == 1 || number == 7 ? K_HOME :
			    number == 4 || number == 8 ? K_END :
			    number == 5 ? K_PGUP : number == 6 ? K_PGDN : K_OTHER;
			break;
		default: k = K_OTHER;
		}
	} else if (k == 27 && nkeys > 1 && keys[1] != 27) {
		n = 2; /* Alt and a key */
		k = K_OTHER;
	}
	nkeys -= n;
	memmove(keys, keys + n, nkeys);
	return k;
}

static void prompt_key(int k)
{
	size_t n = strlen(input);

	dirty = 1;
	if (k == K_ESC || k == 3) {
		finish_prompt(0);
	} else if (prompt >= P_REMOVE) {
		finish_prompt(k == 'y' || k == 'Y');
	} else if (k == '\r' || k == '\n') {
		finish_prompt(1);
	} else if (k == 127 || k == 8) {
		while (n && (input[n - 1] & 0xC0) == 0x80)
			n--;
		input[n ? n - 1 : 0] = 0;
	} else if (k == 21) {
		input[0] = 0;
	} else if (k >= 32 && k < 256 && n + 1 < sizeof input) {
		input[n] = (char)k;
		input[n + 1] = 0;
	}
}

static void move_by(int d)
{
	if (help)
		help_top += d;
	else if (screen == S_ARTICLE)
		article.top += d;
	else if (screen == S_ITEMS)
		select_item(sel + d);
	else if (screen == S_HEALTH)
		select_health(health_sel + d);
	else
		select_view(view + d);
	if (article.top < 0)
		article.top = 0;
	dirty = 1;
}

static void go_back(void)
{
	if (screen == S_HEALTH) {
		screen = health_from;
	} else if (screen == S_ARTICLE) {
		screen = S_ITEMS;
		stale = 1;
	} else if (*search) {
		search[0] = 0;
		stale = 1;
	} else {
		screen = S_FEEDS;
		current_id = 0;
		stale = 1;
	}
	dirty = 1;
}

static void step_article(int d)
{
	if (sel + d < 0 || sel + d >= nlist) {
		say(0, d > 0 ? "This is the last article" : "This is the first article");
		return;
	}
	select_item(sel + d);
	open_article();
}

/* Switch between the text of the feed and that of the web page, which is
 * loaded if it is not there yet or if "again" is set. */
static void full_article(int again)
{
	const struct rec *r;

	if (screen != S_ARTICLE)
		open_article();
	else if (nlist && !again && full_text(&feeds[list[sel].feed].s, rec_of(&list[sel]))) {
		article.feed_text = !article.feed_text;
		show_article();
		say(0, article.feed_text ? "The text of the feed" : "The text of the web page");
		return;
	}
	if (!nlist)
		return;
	r = rec_of(&list[sel]);
	if (again || !full_text(&feeds[list[sel].feed].s, r))
		start_load(0);
}

static void page_or_next(void)
{
	int i, h = body_rows();

	if (article.top + h < article.n) {
		move_by(h - 1);
		return;
	}
	for (i = sel + 1; i < nlist; i++)
		if (!(rec_of(&list[i])->flags & F_READ)) {
			select_item(i);
			open_article();
			return;
		}
	say(0, "No more unread articles below");
}

static void suspend(void)
{
	tui_leave();
	raise(SIGSTOP);
	tui_enter();
}

static void handle_key(int k)
{
	int h = body_rows();
	char url[MAX_URL];

	if (*message) {
		message[0] = 0;
		dirty = 1;
	}
	if (k == 3 && !prompt) {
		quit = 1;
		return;
	}
	if (prompt) {
		prompt_key(k);
		return;
	}
	if (screen == S_ARTICLE && article.picked >= 0 && (k < '0' || k > '9') &&
	    k != 'o' && k != 'y') {
		article.picked = -1;
		dirty = 1;
		if (k == K_ESC)
			return;
	}
	if (help && (k == K_ESC || k == 'q' || k == '?' || k == '\r' || k == K_LEFT)) {
		help = 0;
		dirty = 1;
		return;
	}
	switch (k) {
	case K_UP: case 'k':
		move_by(-1);
		return;
	case K_DOWN: case 'j':
		move_by(1);
		return;
	case K_PGUP: case 'b':
		move_by(1 - h);
		return;
	case K_PGDN:
		move_by(h - 1);
		return;
	case K_HOME: case 'g':
		move_by(-(1 << 24));
		return;
	case K_END: case 'G':
		move_by(1 << 24);
		return;
	case 't':
		theme = themes + (theme - themes + 1) % NTHEMES;
		if (use_color)
			say(0, "Theme: %s", theme->name);
		else
			theme = find_theme("mono");
		return;
	case 12: /* Ctrl-L */
		resized = 1;
		return;
	case 26:
		suspend();
		return;
	}
	if (help)
		return;
	switch (k) {
	case '?':
		help = dirty = 1;
		help_top = 0;
		return;
	case 'q':
		if (screen >= S_ARTICLE)
			go_back();
		else
			quit = 1;
		return;
	case K_ESC: case K_LEFT: case 'h': case 127: case 8:
		if (screen != S_FEEDS || *search)
			go_back();
		return;
	case 'r': case 'R':
		request_update(k == 'R');
		return;
	case 'e':
		edit_rules();
		return;
	}

	if (screen == S_HEALTH) {
		int feed = target_feed();
		if (k == 'H') {
			go_back();
		} else if (feed >= 0 && (k == 'd' || k == 'i')) {
			ask(k == 'd' ? P_REMOVE : P_TIME);
		} else if (feed >= 0 && (k == '\r' || k == '\n' || k == K_RIGHT || k == 'l')) {
			select_row(-1, feed);
			screen = nlist ? S_ITEMS : S_FEEDS;
			select_item(sel);
		}
		return;
	}
	if (k == 'H' && screen != S_ARTICLE) {
		health_from = screen;
		screen = S_HEALTH;
		health_key = 0;
		health_sel = health_top = 0;
		build_health();
		return;
	}
	if (screen == S_ARTICLE) {
		if (k == ' ') {
			page_or_next();
		} else if (k == 'n' || k == 'p') {
			step_article(k == 'n' ? 1 : -1);
		} else if (k >= '0' && k <= '9') {
			int n = (article.picked > 0 ? article.picked * 10 : 0) + k - '0';
			article.picked = n <= MAX_LINKS ? n : k - '0';
			dirty = 1;
		}
	} else if (k == 'a') {
		ask(P_ADD);
	} else if (k == '/') {
		ask(P_SEARCH);
	} else if (k == 'u') {
		only_unread = !only_unread;
		current_id = 0;
		stale = 1;
		say(0, only_unread ? "Showing only unread articles" : "Showing all articles");
	} else if (k == 'x') {
		show_hidden = !show_hidden;
		current_id = 0;
		stale = 1;
		say(0, show_hidden ? "Showing also the articles hidden by the rules" :
		    "Not showing the articles hidden by the rules");
	} else if (k == 'A' && nlist) {
		ask(P_READ);
	} else if (screen == S_FEEDS) {
		if ((k == '\r' || k == '\n' || k == K_RIGHT || k == 'l' || k == ' ' ||
		     k == '\t') && nlist) {
			screen = S_ITEMS;
			select_item(sel);
		} else if (k == 'd' && view_feed() >= 0) {
			ask(P_REMOVE);
		} else if (k == 'd' && view >= V_FIRST) {
			say(1, "Only feeds can be removed. To get rid of a folder, move its feeds with f.");
		} else if (k == 'c') {
			toggle_folder();
		} else if ((k == 'f' || k == 'i') && view >= V_FIRST) {
			ask(k == 'f' ? P_FOLDER : P_TIME);
		} else if (k == 'f' || k == 'i') {
			say(0, "Select a feed or a folder first");
		}
		return;
	} else if (k == '\r' || k == '\n' || k == K_RIGHT || k == 'l' || k == ' ') {
		open_article();
	} else if (k == '\t') {
		screen = S_FEEDS;
		current_id = 0;
		stale = 1;
	}

	if (screen == S_FEEDS || !nlist)
		return;
	if (k == 'f' || k == 'F') {
		full_article(k == 'F');
	} else if (k == 'm' || k == 's') { /* on the list, go on to the next article */
		uint32_t flag = k == 'm' ? F_READ : F_STAR;
		int on = !(rec_of(&list[sel])->flags & flag);
		if (k == 'm' && (screen == S_ITEMS || !on))
			flag |= F_SKIP;
		set_flag(&list[sel], 1, flag, on);
		if (stale)
			build_list();
		if (screen == S_ITEMS && k == 'm')
			select_item(sel + 1);
		else if (screen == S_ARTICLE && nlist)
			say(0, k == 's' ? rec_of(&list[sel])->flags & F_STAR ? "Starred" :
			    "Star removed" : rec_of(&list[sel])->flags & F_READ ?
			    "Marked as read" : "Marked as unread");
	} else if (k == 'o' && !find_browser()) {
		say(1, "No browser is set here. Press y to copy the link instead.");
	} else if ((k == 'o' || k == 'y') && target_url(url, sizeof url)) {
		if (k == 'o')
			run_command(find_browser(), url);
		else
			copy_text(url);
	}
}

/* ------------------------------------------------------------------- mouse */

/* Is a column of the screen in the feed list? */
static int in_feeds(int x)
{
	return is_wide() ? x < side_width() : screen == S_FEEDS;
}

static int clamp(int v, int max)
{
	return v > max && max > 0 ? max : v < 0 || max <= 0 ? 0 : v;
}

/* Scroll what is under the pointer. The selected article comes along so that it
 * stays in sight, but the feed does not, as that would change the articles. */
static void turn_wheel(int x, int d)
{
	int h = body_rows();

	if (help || screen == S_ARTICLE) {
		move_by(d);
	} else if (screen == S_HEALTH) {
		health_top = clamp(health_top + d, nhealth - h + 1);
		if (health_sel < health_top)
			select_health(health_top);
		else if (health_sel > health_top + h - 2)
			select_health(health_top + h - 2);
	} else if (in_feeds(x)) {
		view_top = clamp(view_top + d, view_line(nviews - 1) - h + 1);
	} else if (nlist) {
		list_top = clamp(list_top + d, nlist - h);
		if (sel < list_top)
			select_item(list_top);
		else if (sel >= list_top + h)
			select_item(list_top + h - 1);
	}
	dirty = 1;
}

/* Returns 1 if the click did more than select. */
static int click_feed(int x, int y)
{
	int at = view_top + y, v = at < V_FIRST ? at : at - 1, again, folder;

	if (at == V_FIRST || v >= nviews)
		return 0;
	again = v == view && screen == S_FEEDS;
	folder = v >= V_FIRST && views[v].feed < 0;
	screen = S_FEEDS;
	current_id = 0;
	stale = 1;
	if (v != view)
		select_view(v);
	if (folder && (x < 3 || (again && is_wide())))
		toggle_folder();
	else if (again && !is_wide())
		handle_key('\r');
	else
		return 0;
	return 1;
}

static int click(int x, int y)
{
	int i;

	if (screen == S_ARTICLE) {
		i = link_at(x, y);
		if (i >= 0 && i == article.picked) {
			handle_key(find_browser() ? 'o' : 'y');
			return 1;
		}
		article.picked = i;
		return 0;
	}
	if (screen == S_HEALTH) {
		i = health_top + y - 1;
		if (y < 1 || i >= nhealth)
			return 0;
		if (i == health_sel) {
			handle_key('\r');
			return 1;
		}
		select_health(i);
		return 0;
	}
	if (in_feeds(x))
		return click_feed(x, y);
	i = list_top + y;
	if (i >= nlist || (is_wide() && x == side_width()))
		return 0;
	if (screen == S_ITEMS && i == sel) {
		handle_key('\r');
		return 1;
	}
	screen = S_ITEMS;
	select_item(i);
	return 0;
}

/* Clicks count when the button comes up. Otherwise the report of that could end
 * up in the browser that a click on a link opens. */
static void handle_mouse(void)
{
	static int down = -1, down_x, down_y;
	static int64_t last;      /* the second click of a double click must not */
	static int last_x, last_y; /* hit what the first one opened */
	int x = pointer.x - 1, y = pointer.y - 2, b = pointer.button;
	int64_t ms;

	if (pointer.up) {
		b = x == down_x && y == down_y ? down : -1;
		down = -1;
	} else if (b < 64) {
		down = b;
		down_x = x;
		down_y = y;
		return;
	}
	if (prompt || (b != 0 && b != 2 && b != 64 && b != 65))
		return; /* also when a key such as Shift is held */
	if (b == 2) {
		handle_key(K_ESC);
		return;
	}
	if (*message) {
		message[0] = 0;
		dirty = 1;
	}
	if (b) {
		turn_wheel(x, b == 64 ? -3 : 3);
		return;
	}
	ms = mono_ms();
	if (help || x < 0 || x >= cols || y < 0 || y >= body_rows() ||
	    (last && ms - last < 400 && x == last_x && y == last_y))
		return;
	dirty = 1;
	last = click(x, y) ? ms : 0;
	last_x = x;
	last_y = y;
}

static void read_keys(void)
{
	ssize_t n = read(STDIN_FILENO, keys + nkeys, sizeof keys - nkeys);

	if (n <= 0) { /* the terminal is gone, e.g. the SSH session dropped */
		if (n == 0 || (errno != EINTR && errno != EAGAIN))
			quit = 1;
		return;
	}
	nkeys += (size_t)n;
	while (nkeys && !quit) {
		int k;
		if (keys[0] == 27 && nkeys < 3) {
			/* Over a slow line the rest of an arrow key may come later. */
			struct pollfd p = { STDIN_FILENO, POLLIN, 0 };
			if (poll(&p, 1, 50) > 0) {
				n = read(STDIN_FILENO, keys + nkeys, sizeof keys - nkeys);
				if (n > 0)
					nkeys += (size_t)n;
			}
		}
		k = take_key();
		if (k < 0) {
			if (nkeys == sizeof keys)
				nkeys = 0;
			return; /* wait for the rest */
		}
		if (stale)
			build_list();
		if (k == K_MOUSE)
			handle_mouse();
		else
			handle_key(k);
	}
}

static void run_reader(void)
{
	if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO))
		die("not a terminal; see --list and --update for use in scripts");
	load_folded();
	build_views();
	setup_signals();
	tui_enter();
	if (*rules_error)
		say(1, "Mistake in %s", rules_error);
	while (!quit) {
		struct pollfd p[3] = { { STDIN_FILENO, POLLIN, 0 }, { -1, POLLIN, 0 },
		                       { -1, POLLIN, 0 } };
		int64_t ms = check_due();
		struct timespec ts = { ms / 1000, ms % 1000 * 1000000 };
		if (dirty || resized || stale)
			render();
		p[1].fd = update_fd;
		p[2].fd = load_fd;
		if (ppoll(p, 3, ms < 0 ? NULL : &ts, &wait_mask) <= 0)
			continue;
		if (p[1].revents)
			read_reports();
		if (p[2].revents)
			read_load();
		if (p[0].revents)
			read_keys();
	}
	if (updater)
		kill(updater, SIGTERM);
	if (loader)
		kill(loader, SIGTERM);
	tui_leave();
}

/* ----------------------------------------------------------- configuration */

static void make_dir(char *path)
{
	char *p;
	for (p = path + 1; (p = strchr(p, '/')); p++) {
		*p = 0;
		mkdir(path, 0777);
		*p = '/';
	}
	if (mkdir(path, 0700) && errno != EEXIST)
		die("cannot create %s: %s", path, strerror(errno));
}

static void find_dirs(void)
{
	const struct { const char *var, *rest; char *out; } dirs[] = {
		{ "XDG_CONFIG_HOME", ".config", config_dir },
		{ "XDG_DATA_HOME", ".local/share", data_dir },
	};
	const char *home = getenv("HOME");
	size_t i;

	for (i = 0; i < LEN(dirs); i++) {
		const char *dir = getenv(dirs[i].var);
		int n;
		if (dir && *dir == '/')
			n = snprintf(dirs[i].out, sizeof config_dir, "%s/dcrss", dir);
		else if (home && *home)
			n = snprintf(dirs[i].out, sizeof config_dir, "%s/%s/dcrss", home,
			             dirs[i].rest);
		else
			die("HOME is not set");
		if (n >= (int)sizeof config_dir)
			die("the path of the home directory is too long");
		make_dir(dirs[i].out);
	}
}

static int parse_number(const char *s, int min, int max, const char *what)
{
	char *end;
	long v = strtol(s, &end, 10);
	if (end == s || *end || v < min || v > max)
		die("%s must be from %d to %d, not \"%s\"", what, min, max, s);
	return (int)v;
}

static int parse_switch(const char *s, const char *what)
{
	if (!strcmp(s, "yes") || !strcmp(s, "true") || !strcmp(s, "on"))
		return 1;
	if (!strcmp(s, "no") || !strcmp(s, "false") || !strcmp(s, "off"))
		return 0;
	die("%s must be yes or no, not \"%s\"", what, s);
}

static void set_interval(const char *s)
{
	interval = parse_time(s, strlen(s));
	if (interval < 0)
		die("interval must be at least 5 minutes, such as 30, 6h or 1d, or 0 to "
		    "update only by hand, not \"%s\"", s);
}

static void set_theme(const char *name)
{
	theme = find_theme(name);
	if (!theme)
		die("no theme \"%s\"; dcrss --help lists them", name);
}

static int set_option(const char *key, const char *value)
{
	if (!strcmp(key, "theme"))
		set_theme(value);
	else if (!strcmp(key, "interval"))
		set_interval(value);
	else if (!strcmp(key, "keep"))
		keep = parse_number(value, 10, 5000, "keep");
	else if (!strcmp(key, "width"))
		text_width = parse_number(value, 30, 500, "width");
	else if (!strcmp(key, "unread_only"))
		only_unread = parse_switch(value, key);
	else if (!strcmp(key, "hyperlinks"))
		hyperlinks = parse_switch(value, key);
	else if (!strcmp(key, "ascii"))
		ascii = parse_switch(value, key);
	else if (!strcmp(key, "mouse"))
		mouse = parse_switch(value, key);
	else if (!strcmp(key, "load_pages"))
		load_pages = parse_switch(value, key);
	else if (!strcmp(key, "browser"))
		browser = strdup(value);
	else
		return 0;
	return 1;
}

static void read_config(void)
{
	char path[600], line[1024];
	int number = 0;
	FILE *f;

	snprintf(path, sizeof path, "%s/config", config_dir);
	f = fopen(path, "re");
	if (!f)
		return;
	while (fgets(line, sizeof line, f)) {
		char *key = trim(line), *value = strchr(key, '=');
		number++;
		if (!*key || *key == '#')
			continue;
		if (!value)
			die("%s:%d: expected \"name = value\"", path, number);
		*value++ = 0;
		if (!set_option(trim(key), trim(value)))
			die("%s:%d: unknown setting \"%s\"", path, number, trim(key));
	}
	fclose(f);
}

/* ------------------------------------------------------------ command line */

static void usage(FILE *f)
{
	int i;
	fputs("Usage: dcrss [OPTION]...\n"
	      "Read RSS and Atom feeds in the terminal.\n\n"
	      "  -t, --theme NAME      color theme\n"
	      "  -i, --interval TIME   time between updates, such as 30m, 6h or 1d;\n"
	      "                        0 = only by hand\n"
	      "      --ascii           use only ASCII characters\n"
	      "      --no-color        use no colors, like the NO_COLOR variable\n"
	      "\nWithout opening the reader:\n"
	      "  -a, --add URL [NAME]  add a feed and update it\n"
	      "  -u, --update          update all feeds, for example from cron\n"
	      "  -l, --list            print unread articles, separated by tabs\n"
	      "  -c, --count           print the number of unread articles\n"
	      "      --import FILE     add the feeds of an OPML file\n"
	      "      --export          print the feeds as OPML\n"
	      "  -h, --help            show this help\n"
	      "  -V, --version         show the version\n"
	      "\nThemes:\n", f);
	for (i = 0; i < NTHEMES; i++)
		fprintf(f, "  %-10s %s\n", themes[i].name, themes[i].about);
}

static void sync_all(void)
{
	int i;
	for (i = 0; i < nfeeds; i++)
		sync_feed(&feeds[i]);
}

/* Update feeds from the one at "first" to the last, except those that have a
 * time of their own and are not due. Returns an exit status. */
static int update_now(int first)
{
	struct feed **all = calloc((size_t)nfeeds + 1, sizeof *all);
	int64_t now = time(NULL);
	int i, n = 0, failed = 0;

	if (!all)
		die("out of memory");
	for (i = first; i < nfeeds; i++)
		if (own_time(&feeds[i]) < 0 || nearly_due(&feeds[i], now))
			all[n++] = &feeds[i];
	if (!run_update(all, n, -1))
		die("cannot set up TLS");
	for (i = 0; i < n; i++) {
		sync_feed(all[i]);
		if (job.reports[i].fresh < 0) {
			failed = 1;
			fprintf(stderr, "%s: %s\n", feed_name(all[i]),
			        all[i]->s.h ? all[i]->s.h->error : "cannot save the articles");
		} else if (job.reports[i].fresh) {
			printf("%s: %d new\n", feed_name(all[i]), job.reports[i].fresh);
		}
	}
	free(all);
	return failed;
}

static void print_list(void)
{
	int i;
	char date[40];

	view = V_UNREAD;
	build_list();
	for (i = 0; i < nlist; i++) {
		const struct store *s = &feeds[list[i].feed].s;
		const struct rec *r = rec_of(&list[i]);
		time_t t = (time_t)r->time;
		struct tm tm;
		strftime(date, sizeof date, "%Y-%m-%d %H:%M", localtime_r(&t, &tm));
		printf("%s\t%s\t%s\t%s\n", date, feed_name(&feeds[list[i].feed]),
		       str(s, r->title), str(s, r->link));
	}
}

static void print_xml(const char *s)
{
	for (; *s; s++)
		if (*s == '&')
			fputs("&amp;", stdout);
		else if (*s == '<')
			fputs("&lt;", stdout);
		else if (*s == '"')
			fputs("&quot;", stdout);
		else
			putchar(*s);
}

static void export_feed(const struct feed *f)
{
	const struct store *s = &f->s;
	fputs("<outline type=\"rss\" text=\"", stdout);
	print_xml(feed_name(f));
	fputs("\" xmlUrl=\"", stdout);
	print_xml(s->h && is_http(str(s, s->h->source)) ? str(s, s->h->source) : f->url);
	puts("\"/>");
}

static void export_opml(void)
{
	int i;
	puts("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<opml version=\"2.0\">\n"
	     "<head><title>dcrss</title></head>\n<body>");
	build_views(); /* no folder is closed */
	for (i = V_FIRST; i < nviews; i++) {
		if (views[i].feed >= 0) {
			export_feed(&feeds[views[i].feed]);
		} else {
			fputs("<outline text=\"", stdout);
			print_xml(folders[views[i].folder].name);
			puts("\">");
		}
		if (views[i].folder >= 0 && (i + 1 == nviews || views[i + 1].feed < 0))
			puts("</outline>");
	}
	puts("</body>\n</opml>");
}

/* The name of an outline, without anything that the feeds file cannot have. */
static void outline_name(const char *p, const char *e, char *out, size_t size)
{
	char name[256];
	struct sb line = { 0 };
	char *s;

	if (!attribute(p, e, "title", name, sizeof name) || !*name)
		attribute(p, e, "text", name, sizeof name);
	line_text(&line, name, name + strlen(name), 1);
	snprintf(out, size, "%s", sb_text(&line));
	sb_free(&line);
	for (s = out; *s; s++)
		if (*s == '[' || *s == ']')
			*s = *s == '[' ? '(' : ')';
}

static void import_opml(const char *path)
{
	struct sb b = { 0 };
	char url[MAX_URL], name[100], inside[16][100], buf[4096];
	const char *p, *end;
	int added = 0, known = 0, depth = 0, deeper = 0;
	size_t n;
	FILE *f = strcmp(path, "-") ? fopen(path, "re") : stdin;

	if (!f)
		die("cannot open %s: %s", path, strerror(errno));
	while ((n = fread(buf, 1, sizeof buf, f)) > 0)
		sb_add(&b, buf, n);
	if (b.failed)
		die("%s is too large", path);
	p = sb_text(&b);
	end = p + b.len;
	while (p < end && (p = memchr(p, '<', (size_t)(end - p)))) {
		const char *e, *folder = depth ? inside[depth - 1] : "";
		if (end - p > 9 && !memcmp(p, "</outline", 9) && depth + deeper) {
			if (deeper)
				deeper--;
			else
				depth--;
		}
		if (end - p < 9 || memcmp(p, "<outline", 8)) {
			p++;
			continue;
		}
		e = tag_end(p, end);
		outline_name(p, e, name, sizeof name);
		if (attribute(p, e, "xmlUrl", url, sizeof url)) {
			if (subscribe(url, name, folder, NULL))
				known++;
			else
				added++;
			strcpy(name, folder);
		}
		if (e[-2] == '/') { /* nothing inside */
		} else if (depth == (int)LEN(inside)) {
			deeper++;
		} else { /* of nested folders, the innermost is used */
			snprintf(inside[depth], sizeof *inside, "%s", *name ? name : folder);
			depth++;
		}
		p = e;
	}
	sb_free(&b);
	printf("Added %d feeds", added);
	if (known)
		printf(", skipped %d that are known or not valid", known);
	putchar('\n');
}

static int is_option(const char *arg, const char *brief, const char *full)
{
	return !strcmp(arg, full) || (brief && !strcmp(arg, brief));
}

/* Most servers have no locale set for SSH sessions although the terminal at
 * the other end uses UTF-8, so ASCII is used only if the locale names some
 * other character set. */
static void check_terminal(void)
{
	const char *v = getenv("LC_ALL"), *term = getenv("TERM"), *none = getenv("NO_COLOR");

	if (!v || !*v)
		v = getenv("LC_CTYPE");
	if (!v || !*v)
		v = getenv("LANG");
	if (v && strchr(v, '.') && !strcasestr(v, "utf-8") && !strcasestr(v, "utf8"))
		ascii = 1;
	if (none && *none)
		use_color = 0;
	if (term && !strcmp(term, "linux"))
		hyperlinks = 0;
}

int main(int argc, char **argv)
{
	const char *action = NULL, *file = NULL, *name = NULL;
	int i;

	for (i = 1; i < argc; i++) { /* these work even if the files are broken */
		if (is_option(argv[i], "-h", "--help")) {
			usage(stdout);
			return 0;
		}
		if (is_option(argv[i], "-V", "--version")) {
			puts("dcrss " VERSION);
			return 0;
		}
	}
	check_terminal();
	find_dirs();
	read_config();
	for (i = 1; i < argc; i++) {
		const char *arg = argv[i], *value = i + 1 < argc ? argv[i + 1] : NULL;
		if (is_option(arg, NULL, "--ascii")) {
			ascii = 1;
		} else if (is_option(arg, NULL, "--no-color")) {
			use_color = 0;
		} else if (is_option(arg, "-u", "--update") || is_option(arg, "-l", "--list") ||
		           is_option(arg, "-c", "--count") || is_option(arg, NULL, "--export")) {
			action = arg + strspn(arg, "-");
		} else if (!is_option(arg, "-t", "--theme") && !is_option(arg, "-a", "--add") &&
		           !is_option(arg, "-i", "--interval") &&
		           !is_option(arg, NULL, "--import")) {
			die("unknown option %s; see dcrss --help", arg);
		} else if (!value) {
			die("%s needs a value", arg);
		} else {
			i++;
			if (is_option(arg, "-t", "--theme")) {
				set_theme(value);
			} else if (is_option(arg, "-i", "--interval")) {
				set_interval(value);
			} else {
				action = arg + strspn(arg, "-");
				file = value;
				if (*action == 'a' && i + 1 < argc && argv[i + 1][0] != '-')
					name = argv[++i];
			}
		}
	}
	if (!use_color)
		theme = find_theme("mono");
	umask(077);
	read_feeds();
	load_rules();
	if (*rules_error && action)
		fprintf(stderr, "dcrss: %s\n", rules_error);
	if (action && *action == 'i') {
		import_opml(file);
		return 0;
	}
	if (action && *action == 'a') {
		const char *error = subscribe(file, name, "", NULL);
		if (error)
			die("%s: %s", file, error);
		return update_now(nfeeds - 1);
	}
	sync_all();
	if (action && *action == 'u')
		return update_now(0);
	apply_rules();
	if (!action)
		run_reader();
	else if (*action == 'l')
		print_list();
	else if (*action == 'c')
		printf("%d\n", total_unread());
	else
		export_opml();
	return 0;
}
