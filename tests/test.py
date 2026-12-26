#!/usr/bin/env python3
"""Runs dcrss against a local web server, also in a pseudo terminal.

usage: test.py PROGRAM

Best used with "make debug", which adds the address and undefined behaviour
sanitizers. The terminal emulator below is strict: it fails on anything that
dcrss is not supposed to send, and on writing outside the screen.
"""
import base64
import email.utils
import fcntl
import gzip
import http.server
import os
import pty
import re
import select
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time
import unicodedata
import zlib

PROGRAM = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else ""
THEMES = ["default", "midnight", "nord", "gruvbox", "dracula", "solarized", "ember",
          "paper", "green", "snow", "amber", "contrast", "colorblind", "mono", "terminal",
          "aurora", "forest", "candy", "lagoon", "neon", "fjord", "harvest",
          "tokyo-night", "catppuccin", "rose-pine", "slate", "teletext"]
failures = 0


def check(name, good, details=""):
    global failures
    failures += not good
    print("ok  " if good else "FAIL", name, "" if good else details, flush=True)


# ------------------------------------------------------------------- feeds

def rss(items, title="Test feed", head='<?xml version="1.0"?>'):
    return (f'{head}<rss version="2.0"><channel><title>{title}</title>'
            f'<link>http://example.com/</link><image><title>WRONG</title>'
            f'<link>http://wrong/</link></image>{items}</channel></rss>')


def item(n, title=None, body="", extra=""):
    return (f"<item><title>{title or f'Article {n}'}</title>"
            f"<link>http://example.com/{n}</link><guid>id-{n}</guid>"
            f"<pubDate>Mon, {n % 28 + 1:02} Jun 2026 10:{n % 60:02}:00 +0300"
            f"</pubDate><description>{body}</description>{extra}</item>")


ATOM = """<?xml version="1.0" encoding="utf-8"?>
<feed xmlns="http://www.w3.org/2005/Atom"><title type="html">At&amp;amp;om</title>
<link rel="self" href="/atom"/><link href="/site/"/>
<entry><title>Uses vector&lt;int&gt; &amp; co</title><id>urn:1</id>
<link rel="alternate" href="posts/1"/><link rel="enclosure" href="/a.mp3" type="audio/mpeg"/>
<author><name>J\u00f6rg M\u00fcller</name><email>x@example.com</email></author>
<published>2026-03-04T05:06:07.123+02:00</published><updated>2026-03-05T00:00:00Z</updated>
<content type="xhtml"><div xmlns="http://www.w3.org/1999/xhtml"><p>One &lt;two&gt;
<b>three</b></p><ul><li>first</li><li><p>second</p></li></ul></div></content></entry>
<entry><title>Plain</title><id>urn:2</id><updated>2026-03-03T00:00:00Z</updated>
<summary>5 &lt; 6 and
a second line</summary><source><title>WRONG</title></source></entry></feed>"""

RDF = """<?xml version="1.0" encoding="ISO-8859-1"?>
<rdf:RDF xmlns:rdf="r" xmlns="p" xmlns:dc="d"><channel rdf:about="x">
<title>Vanha sy\u00f6te</title></channel><item rdf:about="y"><title>\u00c4iti \x93sanoi\x94</title>
<link>http://example.com/rdf</link><dc:creator>Pekka</dc:creator>
<dc:date>2026-01-02T03:04:05Z</dc:date></item></rdf:RDF>"""

RICH = """<![CDATA[<h2>A heading</h2><p>Some <b>bold</b>, <i>italic</i> and
<code>code</code> text with a <a href="/rel?a=1&amp;b=2">relative link</a> and
<a href="javascript:alert(1)">a bad one</a>.</p>
<blockquote><p>A quote that is long enough to need more than one line, because
the reader should draw a bar in front of each of its lines.</p></blockquote>
<ol><li>one</li><li>two<ul><li>nested</li></ul></li></ol>
<pre>  if (x)
      y();</pre><script>evil()</script><img src="x.png" alt="A cat">
<table><tr><td>a</td><td>b</td></tr></table>&#8364; &euro; &nosuch; &#150;]]>"""

EVIL = ("\x1b]0;owned\x07 \x1b[31mred \u202eabc\u202c \x9b5m "
        "&#27;[2J &#x1b;]52;c;eA==&#7; &amp;#27;[2J \x00end")

PAGE = """<!doctype html><html><head><title>Site</title>
<link rel="stylesheet" href="x.css"><link rel=alternate type="application/rss+xml"
title="x" href="feeds/main.xml"></head><body>Hello</body></html>"""


class Server(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    pages = {}
    log = []

    def log_message(self, *args):
        pass

    def do_GET(self):
        Server.log.append((self.path, dict(self.headers)))
        page = Server.pages.get(self.path)
        if page is None:
            page = (404, {}, b"")
        if callable(page):
            page = page(self)
            if page is None:
                return
        status, headers, body = page
        if isinstance(body, str):
            body = body.encode()
        self.send_response(status)
        for key, value in headers.items():
            self.send_header(key, value)
        if "Transfer-Encoding" in headers:
            self.end_headers()
            for at in range(0, len(body), 100):
                part = body[at:at + 100]
                self.wfile.write(b"%x;ext=1\r\n%s\r\n" % (len(part), part))
            self.wfile.write(b"0\r\nTrailer: x\r\n\r\n")
        else:
            if "Content-Length" not in headers:
                self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)


def serve():
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Server)
    server.handle_error = lambda *args: None  # dcrss hung up on purpose
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return f"http://127.0.0.1:{server.server_port}"


# ---------------------------------------------------------------- terminal

class Session:
    """dcrss in a terminal of the given size."""

    def __init__(self, home, args=(), size=(100, 30), env=None):
        self.cols, self.rows = size
        self.raw = self.left = b""
        self.cells = {}
        self.x = self.y = 0
        self.sgr = "0"
        self.url = ""
        self.clipboard = None
        self.status = None
        self.alternate = False
        self.modes = set()
        self.pid, self.fd = pty.fork()
        if self.pid == 0:
            time.sleep(0.05)  # until the size is set
            os.execve(PROGRAM, ["dcrss", *args], home.env(env))
        self.resize(*size)
        self.read(0.5)

    def resize(self, cols, rows):
        self.cols, self.rows = cols, rows
        fcntl.ioctl(self.fd, termios.TIOCSWINSZ,
                    struct.pack("HHHH", rows, cols, 0, 0))

    def read(self, seconds=0.25):
        end = time.time() + seconds
        while time.time() < end:
            if select.select([self.fd], [], [], 0.02)[0]:
                try:
                    data = os.read(self.fd, 1 << 16)
                except OSError:
                    break
                self.raw += data
                self.parse(data)
        return self

    def wait(self, text, seconds=8):
        end = time.time() + seconds
        while time.time() < end and text not in self.text():
            self.read(0.05)
        return text in self.text()

    def keys(self, keys, seconds=0.25):
        os.write(self.fd, keys.encode())
        return self.read(seconds)

    def mouse(self, x, y, button=0, seconds=0.25):
        """Press and release at a cell, counted from 0 like the lines."""
        assert self.modes == {"?1000", "?1006"}, self.modes
        place = f"{button};{x + 1};{y + 1}"
        return self.keys(f"\x1b[<{place}M" + (f"\x1b[<{place}m" if button < 64 else ""), seconds)

    def find(self, text):
        for y in range(self.rows):
            row = [self.cells.get((x, y), " ")[0] or "\0" for x in range(self.cols)]
            at = "".join(row).find(text)
            if at >= 0:
                return at, y
        raise AssertionError(f"{text!r} is not in\n{self.text()}")

    def parse(self, data):
        data = self.left + data
        while data:
            if data[0] == 27:
                csi = re.match(rb"\x1b\[([?0-9;]*)([A-Za-z])", data)
                osc = re.match(rb"\x1b\](8;;|52;c;)([!-~]*?)(\x1b\\|\x07)", data)
                if csi:
                    self.csi(csi[1].decode(), csi[2].decode())
                elif osc and osc[1] == b"8;;":
                    self.url = osc[2].decode()
                elif osc:
                    self.clipboard = base64.b64decode(osc[2], validate=True).decode()
                elif len(data) < 5000:
                    break  # the rest has not arrived
                else:
                    raise AssertionError(data[:60])
                data = data[(csi or osc).end():]
                continue
            if not self.alternate:  # the output of another program
                data = data[1:]
                continue
            if data[0] == 13:
                self.x = 0
                data = data[1:]
                continue
            assert data[0] >= 32 and data[0] != 127, data[:40]
            size = 1 if data[0] < 128 else 2 if data[0] < 0xE0 else 3 if data[0] < 0xF0 else 4
            if len(data) < size:
                break
            self.char(data[:size].decode())
            data = data[size:]
        self.left = data

    def csi(self, args, final):
        numbers = [int(n) for n in args.strip("?").split(";") if n]
        if final == "H":
            self.y = numbers[0] - 1
            self.x = numbers[1] - 1 if len(numbers) > 1 else 0
        elif final == "G":
            self.x = numbers[0] - 1
        elif final == "m":
            self.sgr = args
        elif final == "K" and not args:
            for x in range(self.x, self.cols):
                self.cells.pop((x, self.y), None)
        elif final == "J" and args == "2":
            self.cells = {}
        elif final in "hl" and args in ("?25", "?1049"):
            if args == "?1049":
                self.alternate = final == "h"
        elif final in "hl" and args in ("?1000", "?1006"):
            (self.modes.add if final == "h" else self.modes.discard)(args)
        else:
            raise AssertionError(f"unexpected CSI {args}{final}")

    def char(self, c):
        assert unicodedata.category(c) not in ("Cc", "Cf"), repr(c)
        width = 2 if unicodedata.east_asian_width(c) in "WF" else \
            0 if unicodedata.combining(c) else 1
        if not width:
            return
        assert 0 <= self.y < self.rows and self.x + width <= self.cols, \
            f"{c!r} at {self.x},{self.y}"
        self.cells[self.x, self.y] = (c, self.sgr, self.url)
        if width == 2:
            self.cells[self.x + 1, self.y] = ("", self.sgr, self.url)
        self.x += width

    def line(self, y):
        return "".join(self.cells.get((x, y), " ")[0]
                       for x in range(self.cols)).rstrip()

    def text(self):
        return "\n".join(self.line(y) for y in range(self.rows))

    def urls(self):
        return {cell[2] for cell in self.cells.values()} - {""}

    def close(self, keys="\x03"):
        if self.status is None:
            if keys:
                os.write(self.fd, keys.encode())
            end = time.time() + 5
            while time.time() < end:
                self.read(0.05)
                pid, status = os.waitpid(self.pid, os.WNOHANG)
                if pid:
                    self.status = status
                    break
            else:
                os.kill(self.pid, signal.SIGKILL)
                self.status = os.waitpid(self.pid, 0)[1]
        os.close(self.fd)
        return self.status


class Home:
    """Configuration and data in a temporary directory."""

    def __init__(self, feeds="", config="interval = 0\n"):
        self.dir = tempfile.mkdtemp(prefix="dcrss-test-")
        os.makedirs(f"{self.dir}/.config/dcrss")
        self.write("feeds", feeds)
        self.write("config", config)

    def write(self, name, text):
        if name == "config" and "load_pages" not in text:
            text += "load_pages = no\n"  # the links of the tests lead to the internet
        with open(f"{self.dir}/.config/dcrss/{name}", "w") as f:
            f.write(text)

    def read(self, name="feeds"):
        with open(f"{self.dir}/.config/dcrss/{name}") as f:
            return f.read()

    def env(self, more=None):
        return {"HOME": self.dir, "TERM": "xterm-256color", "LANG": "C.UTF-8",
                "TZ": "UTC", "PATH": os.environ["PATH"], **(more or {})}

    def run(self, *args, env=None, **options):
        return subprocess.run([PROGRAM, *args], env=self.env(env), text=True,
                              capture_output=True, timeout=60, **options)

    def list(self):
        return [line.split("\t") for line in self.run("--list").stdout.splitlines()]

    def feeds_files(self):
        return sorted(os.listdir(f"{self.dir}/.config/dcrss"))

    def files(self):
        path = f"{self.dir}/.local/share/dcrss"
        return [f"{path}/{name}" for name in sorted(os.listdir(path))
                if name.endswith(".feed")]


# ------------------------------------------------------------------- tests

def test_formats(url):
    Server.pages["/rss"] = (200, {}, rss(item(1, "T\u00e4m\u00e4 &amp;amp; tuo") + item(2)))
    Server.pages["/atom"] = (200, {}, ATOM)
    Server.pages["/rdf"] = (200, {}, RDF.encode("latin-1"))
    Server.pages["/utf16"] = (200, {}, rss(item(1, "\u20ac16")).encode("utf-16"))
    home = Home(f"{url}/rss\n# a comment\n{url}/atom  My atom feed\n{url}/rdf\n{url}/utf16\n")
    run = home.run("-u")
    check("formats: exit status", run.returncode == 0 and not run.stderr, run)
    rows = {row[2]: row for row in home.list()}
    check("formats: RSS", rows.get("T\u00e4m\u00e4 & tuo", [])[:2] ==
          ["2026-06-02 07:01", "Test feed"], rows)
    check("formats: Atom", rows.get("Uses vector<int> & co") ==
          ["2026-03-04 03:06", "My atom feed", "Uses vector<int> & co",
           f"{url}/site/posts/1"], rows)
    check("formats: RDF in Windows-1252", rows.get("\u00c4iti \u201csanoi\u201d", [])[:2] ==
          ["2026-01-02 03:04", "Vanha sy\u00f6te"], rows)
    check("formats: UTF-16", "\u20ac16" in rows, rows)
    check("formats: count", home.run("-c").stdout == "6\n")

    t = Session(home)
    t.keys("jjj\r\r")
    text = t.text()
    check("atom: author", "J\u00f6rg M\u00fcller" in text, text)
    check("atom: XHTML", "One <two> three" in text and "\u2022 second" in text, text)
    check("atom: enclosure", "Attachment[1] audio/mpeg" in text and
          f"{url}/a.mp3" in t.urls(), text)
    t.keys("n")
    check("atom: plain text", "5 < 6 and\n" in re.sub(" +", " ", t.text()).replace("\n ", "\n"),
          t.text())
    check("formats: quit", t.close() == 0)


def test_http(url):
    body = rss("".join(item(n, body="Lorem ipsum dolor " * n) for n in range(60)))
    zipped = gzip.compress(body.encode())
    stored = zlib.compressobj(0, zlib.DEFLATED, 31)
    fixed = zlib.compressobj(9, zlib.DEFLATED, 31, 9, zlib.Z_FIXED)
    Server.pages.update({
        "/gzip": (200, {"Content-Encoding": "gzip"}, zipped),
        "/stored": (200, {"Content-Encoding": "gzip"},
                    stored.compress(body.encode()) + stored.flush()),
        "/fixed": (200, {"Content-Encoding": "gzip"},
                   fixed.compress(body.encode()) + fixed.flush()),
        "/chunked": (200, {"Transfer-Encoding": "chunked"}, body),
        "/moved": (301, {"Location": "/hop"}, ""),
        "/hop": (302, {"Location": "gzip"}, ""),
    })
    names = ["gzip", "stored", "fixed", "chunked", "moved"]
    home = Home("".join(f"{url}/{name} {name}\n" for name in names))
    run = home.run("-u")
    for name in names:
        check(f"http: {name}", f"{name}: 60 new\n" in run.stdout, run)

    Server.pages.update({
        "/cut": (200, {"Content-Encoding": "gzip"}, zipped[:-400]),
        "/bomb": (200, {"Content-Encoding": "gzip"}, gzip.compress(bytes(50 << 20))),
        "/short": (200, {"Content-Length": "99999", "Connection": "close"}, body),
        "/huge": (200, {"Content-Length": "999999999"}, ""),
        "/loop": (302, {"Location": "/loop"}, ""),
        "/away": (302, {"Location": "file:///etc/passwd"}, ""),
        "/html": (200, {}, "<html><body><p>no feed</p></body></html>"),
        "/error": (500, {}, ""),
        "/busy": (429, {"Retry-After": "3600"}, ""),
    })

    def drop(handler):
        handler.close_connection = True

    def short(handler):
        handler.close_connection = True
        return 200, {"Content-Length": "99999"}, body
    Server.pages["/drop"] = drop
    Server.pages["/short"] = short
    expected = {
        "cut": "the compressed data is damaged", "bomb": "the compressed data is damaged",
        "short": "the connection was lost", "huge": "the feed is too large",
        "loop": "the feed has moved to a bad address",
        "away": "the feed has moved to a bad address",
        "html": "there is no feed at this address", "error": "the server answered 500",
        "busy": "the server wants fewer requests (429)", "missing": "not found (404)",
        "drop": "the connection was lost",
    }
    home = Home("".join(f"{url}/{name} {name}\n" for name in expected) +
                "http://127.0.0.1:1/ closed\n")
    run = home.run("-u")
    for name, error in {**expected, "closed": "cannot connect to the server"}.items():
        check(f"http error: {name}", f"{name}: {error}\n" in run.stderr, run.stderr)
    check("http error: exit status", run.returncode == 1)
    Server.log.clear()
    home.run("-u")
    paths = [path for path, _ in Server.log]
    check("http: Retry-After is respected", "/busy" not in paths and "/error" in paths, paths)


def test_update(url):
    Server.pages["/feed"] = (200, {"ETag": '"v1"', "Last-Modified": "yesterday"},
                             rss(item(1) + item(2)))
    home = Home(f"{url}/feed Feed\n")
    check("update: first", home.run("-u").stdout == "Feed: 2 new\n")
    t = Session(home)
    t.keys("\r\r").close()  # reads article 2, the newest
    check("update: read state", [row[2] for row in home.list()] == ["Article 1"], home.list())

    def unchanged(handler):
        good = handler.headers["If-None-Match"] == '"v1"' and \
            handler.headers["If-Modified-Since"] == "yesterday" and \
            handler.headers["Accept-Encoding"] == "gzip"
        return (304, {}, "") if good else (500, {}, "")
    Server.pages["/feed"] = unchanged
    before = os.stat(home.files()[0]).st_ino
    run = home.run("-u")
    check("update: conditional request", run.returncode == 0 and not run.stdout, run)
    check("update: 304 does not rewrite", os.stat(home.files()[0]).st_ino == before)

    Server.pages["/feed"] = (200, {}, rss(item(3) + item(2, "Renamed")) + "<!-- changed -->")
    check("update: one new", home.run("-u").stdout == "Feed: 1 new\n")
    check("update: merged", [row[2] for row in home.list()] == ["Article 3", "Article 1"],
          home.list())
    inode = os.stat(home.files()[0]).st_ino
    Server.pages["/feed"] = (200, {}, rss(item(3) + item(2, "Renamed")) + "<!-- again -->")
    home.run("-u")
    check("update: same articles are not written again",
          os.stat(home.files()[0]).st_ino == inode)

    home.write("config", "keep = 10\ninterval = 0\n")
    Server.pages["/feed"] = (200, {}, rss("".join(item(n) for n in range(10, 22))))
    home.run("-u")
    check("update: old articles are dropped", len(home.list()) == 12, home.list())
    Server.pages["/feed"] = (404, {}, "")
    home.run("-u")
    check("update: an error keeps the articles", len(home.list()) == 12)

    for damage in (b"", b"dcrss 1\0", b"\xff" * 5000):
        with open(home.files()[0], "wb") as f:
            f.write(damage)
        run = home.run("-l")
        check(f"update: damaged file of {len(damage)} bytes",
              run.returncode == 0 and not run.stderr and not run.stdout, run)
    Server.pages["/feed"] = (200, {}, rss(item(1)))
    check("update: recovers from it", home.run("-u").stdout == "Feed: 1 new\n")


def test_subscriptions(url):
    Server.pages["/blog/"] = (200, {}, PAGE)
    Server.pages["/blog/feeds/main.xml"] = (200, {}, rss(item(1), "Blog"))
    home = Home()
    run = home.run("--add", f"{url}/blog/")
    check("add: finds the feed of a page", run.stdout == "Blog: 1 new\n", run)
    Server.log.clear()
    home.run("-u")
    check("add: remembers it", [p for p, _ in Server.log] == ["/blog/feeds/main.xml"],
          Server.log)
    run = home.run("--add", f"{url}/blog/")
    check("add: twice", run.returncode == 2 and "Already" in run.stderr, run)
    for bad in ("ftp://example.com/x", "file:///etc/passwd"):
        check(f"add: {bad}", home.run("--add", bad).returncode == 2)

    with open(f"{home.dir}/in.opml", "w") as f:
        f.write('<opml><body><outline text="Group"><outline type="rss" text="A &amp;amp; B" '
                'xmlUrl="http://a.invalid/?x=1&amp;y=2"/>\n<outline title="C" '
                'xmlUrl="https://c.invalid/"/></outline></body></opml>')
    run = home.run("--import", f"{home.dir}/in.opml")
    check("opml: import", run.stdout == "Added 2 feeds\n", run)
    check("opml: feeds file", "http://a.invalid/?x=1&y=2 A & B" in home.read() or
          "http://a.invalid/?x=1&y=2 A &amp; B" in home.read(), home.read())
    out = home.run("--export").stdout
    other = Home()
    run = other.run("--import", "-", input=out)
    check("opml: round trip", run.stdout == "Added 3 feeds\n" and
          "http://a.invalid/?x=1&y=2" in other.read() and " Blog\n" in other.read(), out)


def test_reader(url):
    Server.pages["/a"] = (200, {}, rss("".join(
        item(n, body=f"Body {n} " + "word " * 900) for n in range(1, 26)), "Feed A"))
    Server.pages["/b"] = (200, {}, rss(item(1, "\u00c4\u00e4kk\u00f6set \u65e5\u672c\u8a9e \U0001f600 title",
                                            RICH, "<comments>http://example.com/c</comments>"),
                                       "Feed B"))
    home = Home(f"{url}/a\n# keep this\n{url}/b\n")
    home.run("-u")
    t = Session(home, size=(100, 30))
    text = t.text()
    check("reader: feeds and articles", "Feed A" in text and "Article 25" in text and
          "26 unread" in text, text)
    t.keys("\x1b[B\x1b[B\x1b[B")
    check("reader: arrows", "title" in t.line(1) and "\u65e5\u672c\u8a9e" in t.line(1), t.text())
    t.keys("\r\r")
    text = t.text()
    for part in ("A heading", "Some bold, italic and code text with a relative link[1] and",
                 "a bad one.", "\u2502 A quote that", "1. one", "2. two", "  \u2022 nested",
                 "    if (x)", "        y();", "[image: A cat]", "a | b",
                 "\u20ac \u20ac &nosuch; \u2013", "Comments[2]"):
        check(f"article: {part.strip()}", part in text, text)
    check("article: every quoted line has a bar", sum("\u2502 " in t.line(y) for y in range(1, 29)) == 2,
          text)
    check("article: no script", "evil" not in text)
    check("article: hyperlinks", {"http://example.com/1", "http://example.com/rel?a=1&b=2"}
          <= t.urls(), t.urls())
    t.keys("1")
    check("article: pick a link", "Link 1: o open  y copy  http://example.com/rel?a=1&b=2"
          in t.text(), t.text())
    t.keys("y")
    check("article: copy a link", t.clipboard == "http://example.com/rel?a=1&b=2", t.clipboard)
    t.keys("y")
    check("article: copy the article", t.clipboard == "http://example.com/1", t.clipboard)
    t.keys("s").keys("q").keys("\x1b").keys("g")
    check("reader: unread count", "25 unread" in t.line(0), t.text())
    t.keys("j")
    check("reader: starred", "\u2605" in t.text() and "title" in t.line(1), t.text())

    t.keys("j\r\r")
    seen = t.text()
    t.keys(" ")
    check("article: space scrolls", t.text() != seen and "Article 25" not in t.line(2))
    t.keys("G ")
    check("article: space goes on at the end", "Article 24" in t.text() and "2/25" in t.line(0),
          t.text())
    t.keys("p")
    check("article: previous", "Article 25" in t.text())
    t.keys("pq")
    check("reader: q returns from an article", t.status is None and "Feed A" in t.text())
    t.keys("gm").keys("g")
    check("reader: mark as unread", "\u25cf" in t.line(1).split("\u2502")[1], t.line(1))
    t.keys("/body 7\r")
    check("reader: search", "Article 7" in t.text() and "Article 8" not in t.text(), t.text())
    t.keys("\x1b")
    check("reader: clear search", "Article 25" in t.text())
    t.keys("An")
    check("reader: mark all, no", "Feed A" in t.line(0) and "0 unread" not in t.line(0), t.text())
    t.keys("Ay")
    check("reader: mark all, yes", " 0 unread" in t.line(0), t.text())
    t.keys("\x1b").keys("u")
    check("reader: only unread", "Nothing unread" in t.text(), t.text())
    t.keys("u?")
    check("reader: help", "Everywhere" in t.text(), t.text())
    t.keys("?")

    Server.pages["/new"] = (200, {}, rss(item(1), "Feed N"))
    t.keys(f"a{url}/nex\x7fw\r")
    check("reader: add", t.wait("1 new article") and "Feed N" in t.text(), t.text())
    t.keys("dn")
    check("reader: remove, no", "/new" in home.read())
    t.keys("dy")
    check("reader: remove, yes", home.read() == f"{url}/a\n# keep this\n{url}/b\n" and
          "Feed N" not in t.text(), home.read())
    check("reader: remove deletes the file", len(home.files()) == 2, home.files())
    t.keys("a\x1b")
    check("reader: quit", t.close("q") == 0 and not t.alternate, t.status)
    check("reader: terminal is restored", t.raw.endswith(b"\x1b[0m\x1b[?25h\x1b[?1049l"), t.raw[-60:])

    t = Session(home, size=(100, 30))
    t.keys("jjj\r").read(0.1)
    sent = len(t.raw)
    t.keys("s")
    check("reader: only changed rows are sent", len(t.raw) - sent < 900, len(t.raw) - sent)
    for size in ((40, 12), (20, 5), (8, 3), (3, 1), (1, 2), (300, 90), (77, 24)):
        t.resize(*size)
        t.cells = {}
        t.read(0.1).keys("\r").keys("jjG").keys("?").keys("G?").keys("q").keys("\x1b").keys("\r")
    check("reader: sizes", t.close() == 0, t.status)


def test_background(url):
    """Updates while the reader is open, by itself and by someone else."""
    home = Home(f"{url}/live Live\n", "interval = 30\n")
    Server.pages["/live"] = (200, {}, rss(item(1)))
    t = Session(home)
    check("background: first update starts by itself", t.wait("Article 1"), t.text())
    Server.pages["/live"] = (200, {}, rss(item(1) + item(2)))
    home.run("-u")
    t.keys("\r").keys("s")  # notices the new file
    check("background: changes by another program", t.wait("Article 2", 2), t.text())
    Server.pages["/live"] = (200, {}, rss(item(1) + item(2) + item(3)))
    t.keys("r")
    check("background: manual update", t.wait("1 new article") and "Article 3" in t.text(),
          t.text())

    def slow(handler):
        time.sleep(3)
        return 200, {}, rss(item(4))
    Server.pages["/live"] = slow
    t.keys("r").keys("?")
    check("background: the keyboard works during an update", "Everywhere" in t.text() and
          "updating" in t.line(0), t.text())
    t.keys("?")
    t.keys("\x1b").keys("\x1b").keys("jjdy")
    check("background: remove during an update", home.read() == "" and t.wait("No new", 5) is False
          and t.read(1) and not home.files(), (home.read(), home.files()))
    home.write("feeds", f"{url}/live Live\n")
    t.close()
    t = Session(home)
    start = time.time()
    check("background: quit during an update", t.close() == 0 and time.time() - start < 1.5)
    t = Session(home)
    Server.log.clear()
    t.read(0.5)
    check("background: not due again", not Server.log, Server.log)
    sent = len(t.raw)
    t.read(1.5)
    check("background: silent when idle", len(t.raw) == sent)
    os.kill(t.pid, signal.SIGTERM)
    check("background: SIGTERM", t.close("") == 0 and not t.alternate)


def test_folders(url):
    for n, name in enumerate(("free", "n1", "n2", "c1", "c2")):
        Server.pages[f"/f/{name}"] = (200, {}, rss(
            f"<item><title>Story {name}</title><guid>{name}</guid><pubDate>Mon, {n + 1:02} Jun 2026 "
            f"10:00:00 GMT</pubDate></item>", name.upper()))
    feeds = (f"# mine\n{url}/f/free\n\n# about news\n[News]\n{url}/f/n1\n# between\n{url}/f/n2 Named\n\n"
             f"[Comics] every=1d\n{url}/f/c1\n{url}/f/c2 every=90 C two\n")
    home = Home(feeds)
    home.write("rules", "[comics]\nhide c2\n")
    run = home.run("-u")
    check("folders: update", run.returncode == 0 and len(home.list()) == 4, run)
    check("folders: a rule for a folder", "Story c2" not in home.run("-l").stdout)
    t = Session(home)

    def side():
        return [t.line(y)[:25].rstrip(" \u2502") for y in range(4, 14) if t.line(y)[:25].rstrip(" \u2502")]

    check("folders: feed list", [x.split()[0] for x in side()] ==
          ["FREE", "\u25be", "N1", "Named", "\u25be", "C1", "C"], side())
    check("folders: feeds are indented", side()[2].startswith("   N1") and
          side()[1].startswith(" \u25be News") and side()[1].endswith(" 2"), side())
    t.keys("jjj")
    check("folders: articles of a folder", t.line(0).startswith(" dcrss \u2502 News") and
          "Story n1" in t.text() and "Story n2" in t.text() and "Story c1" not in t.text() and
          "Story free" not in t.text() and "Named" in t.line(1)[30:], t.text())
    t.keys("\r\r")
    check("folders: read from a folder", "Story n2" in t.text() and "1/2" in t.line(0), t.text())
    t.keys("q").keys("\x1b").keys("c")
    check("folders: close", len(side()) == 5 and "\u25b8 News" in side()[1] and "News" in t.line(0), side())
    t.keys("jj").keys("c")
    check("folders: close from a feed", len(side()) == 3 and "\u25b8 Comics" in side()[2] and
          "Comics" in t.line(0), side())
    t.close()
    t = Session(home)
    check("folders: closed ones are remembered", len(side()) == 3, side())
    t.keys("jjj").keys("c").keys("G").keys("c")
    check("folders: open again", len(side()) == 7, side())
    check("folders: the file did not change", home.read() == feeds, home.read())

    # FREE, News, N1, Named, Comics, C1, C two
    t.keys("gjjjj").keys("f")
    check("folders: prompt has the old name", "Folder of this feed: News" in t.text(), t.text())
    t.keys("\x15comics\r")
    feeds = (f"# mine\n{url}/f/free\n\n# about news\n[News]\n# between\n{url}/f/n2 Named\n\n"
             f"[Comics] every=1d\n{url}/f/c1\n{url}/f/c2 every=90 C two\n{url}/f/n1\n")
    check("folders: move", home.read() == feeds and "N1" in t.line(0) and
          "N1" in side()[-1], (home.read(), side()))
    t.keys("f\x15\r")
    feeds = feeds.replace(f"{url}/f/n1\n", "").replace("/f/free\n", f"/f/free\n{url}/f/n1\n")
    check("folders: move out", home.read() == feeds and
          side()[1].startswith(" N1"), (home.read(), side()))
    t.keys("f\x15New \u00e4\r")
    feeds = feeds.replace(f"{url}/f/n1\n", "") + f"\n[New \u00e4]\n{url}/f/n1\n"
    check("folders: move to a new one", home.read() == feeds and
          "\u25be New \u00e4" in t.text(), (home.read(), side()))
    t.keys("gjjj").keys("f")
    check("folders: rename prompt", "New name of the folder: News" in t.text(), t.text())
    t.keys(" 2\r")
    feeds = feeds.replace("[News]", "[News 2]")
    check("folders: rename", home.read() == feeds and "News 2" in t.line(0),
          home.read())
    t.keys("f\x15\r")
    check("folders: needs a name", "needs a name" in t.text() and "[News 2]" in home.read())
    t.keys("f\x15a]b\r")
    check("folders: no brackets", "without brackets" in t.text() and "[News 2]" in home.read())
    t.keys("d")
    check("folders: cannot be removed", "Only feeds can be removed" in t.text(), t.text())
    Server.pages["/f/extra"] = (200, {}, rss(item(1), "Extra"))
    t.keys(f"a{url}/f/extra every=2h\r")
    feeds = feeds.replace("n2 Named\n", f"n2 Named\n{url}/f/extra every=2h\n")
    check("folders: add to the selected one", t.wait("1 new article") and
          home.read() == feeds and "Extra" in t.line(0), (home.read(), t.text()))
    t.keys("i")
    check("time: prompt", "empty = default): 2h" in t.text(), t.text())
    t.keys("\x15720m\r")
    feeds = feeds.replace("every=2h", "every=12h")
    check("time: change", home.read() == feeds and
          "Updated every 12h, but only by dcrss --update" in t.text(), (home.read(), t.text()))
    for bad in ("4", "x", "31d", "5w", "1h2", "-5"):
        t.keys(f"i\x15{bad}\r")
        check(f"time: {bad}", "Write the time like" in t.text() and "every=12h" in home.read(), t.text())
    t.keys("i\x15\r")
    feeds = feeds.replace(" every=12h", "")
    check("time: back to the default", home.read() == feeds, home.read())
    t.keys("gjjj").keys("i1d\r")
    feeds = feeds.replace("[News 2]", "[News 2] every=1d")
    check("time: of a folder", home.read() == feeds and
          "Updated every 1d" in t.text(), (home.read(), t.text()))
    t.keys("f\x15Comics\r")
    check("folders: rename to an existing one", home.read().count("[Comics] every=1d") == 2 and
          sum("Comics" in line for line in side()) == 1 and len(side()) == 8, (home.read(), side()))
    t.keys("jdy")
    check("folders: remove a feed of one", "/f/n2" not in home.read() and len(side()) == 7,
          (home.read(), side()))
    check("folders: quit", t.close() == 0, t.status)
    t = Session(home)
    check("folders: the same after a restart", len(side()) == 7, (home.read(), side()))
    t.keys("G").keys("\x1b[B").keys("c").keys("c")
    for size in ((40, 12), (20, 5), (3, 1), (100, 30)):
        t.resize(*size)
        t.cells = {}
        t.read(0.1).keys("kkf").keys("\x1b").keys("i").keys("\x1b").keys("cc")
    check("folders: sizes", t.close() == 0, t.status)
    t = Session(home, ["--ascii"])
    check("folders: ASCII", any(line.startswith(" - Comics") for line in side()), side())
    t.close()

    link = f"{home.dir}/elsewhere"
    path = f"{home.dir}/.config/dcrss/feeds"
    os.rename(path, link)
    os.symlink(link, path)
    home.run("--add", f"{url}/f/n2")
    check("folders: a linked feeds file stays linked", os.path.islink(path) and
          "/f/n2" in home.read() and home.feeds_files() == ["config", "feeds", "rules"], home.feeds_files())
    check("folders: --add goes before the folders", home.read().index("/f/n2") <
          home.read().index("["), home.read())

    home = Home("[B]\nhttp://b.invalid/\n[]\nhttp://a.invalid/ A\n")
    out = home.run("--export").stdout
    check("folders: export", out.index("a.invalid") < out.index('<outline text="B">') <
          out.index("b.invalid") < out.index("</outline>"), out)
    with open(f"{home.dir}/in.opml", "w") as f:
        f.write('<opml><body><outline text="Top"><outline text="In [x]"><outline text="One" '
                'xmlUrl="http://1.invalid/"/></outline><outline xmlUrl="http://2.invalid/"></outline>'
                '</outline><outline text="Three" xmlUrl="http://3.invalid/"/></body></opml>')
    home = Home()
    run = home.run("--import", "-", input=open(f.name).read())
    check("folders: import", home.read() == "http://3.invalid/ Three\n\n[In (x)]\nhttp://1.invalid/ One\n"
          "\n[Top]\nhttp://2.invalid/\n" or "[In (x)]\nhttp://1.invalid/ One\n" in home.read() and
          "[Top]\nhttp://2.invalid/\n" in home.read() and
          home.read().index("3.invalid") < home.read().index("["), home.read())
    for bad in ("[x", "[x] every=4", "http://x.invalid/ every=1w Name", "[x] y"):
        home.write("feeds", f"# ok\n{bad}\n")
        run = home.run("-c")
        check(f"folders: mistake {bad}", run.returncode == 2 and "feeds:2: expected" in run.stderr, run)


def age(home, minutes):
    """Make the feeds look like they were updated earlier."""
    for path in home.files():
        with open(path, "r+b") as f:
            f.seek(16)
            f.write(struct.pack("=q", int(time.time() - minutes * 60)))


def test_times(url):
    names = ("plain", "hour", "day", "hand", "free")
    for name in names:
        Server.pages[f"/t/{name}"] = (200, {}, rss(item(1), name))
    feeds = (f"{url}/t/plain\n{url}/t/hour every=1h\n{url}/t/hand every=0\n"
             f"[Slow] every=1d\n{url}/t/day\n{url}/t/free every=30m\n")
    home = Home(feeds)

    def asked(action):
        Server.log.clear()
        action()
        return {path[3:] for path, _ in Server.log}

    def update():
        home.run("-u")
    check("times: all at first", asked(update) == set(names), Server.log)
    check("times: --update has default feeds", asked(update) == {"plain"}, Server.log)
    for minutes, expected in ((20, {"plain"}), (29, {"plain", "free"}), (46, {"plain", "hour", "free"}),
                              (1400, {"plain", "hour", "free"}), (1411, {"plain", "hour", "free", "day"})):
        age(home, minutes)
        check(f"times: --update after {minutes} min", asked(update) == expected, Server.log)

    home.write("config", "interval = 2h\n")

    def open_reader():
        Session(home).read(0.5).close()
    for minutes, expected in ((20, set()), (31, {"free"}), (61, {"hour", "free"}),
                              (121, {"plain", "hour", "free"}),
                              (1441, {"plain", "hour", "free", "day"})):
        age(home, minutes)
        check(f"times: reader after {minutes} min", asked(open_reader) == expected, Server.log)
    home.write("config", "interval = 0\n")
    age(home, 5000)
    check("times: interval = 0 turns all off", asked(open_reader) == set(), Server.log)
    home.write("config", "interval = 30\n")
    home.write("feeds", f"{url}/t/hand every=0\n")
    t = Session(home)
    check("times: only by hand", asked(lambda: t.read(0.8)) == set(), Server.log)
    check("times: r updates it", asked(lambda: t.keys("r", 0.6)) == {"hand"}, Server.log)
    with open(f"/proc/{t.pid}/stat") as f:
        check("times: no busy loop", sum(map(int, f.read().split()[13:15])) < 20)
    t.close()


def patch(home, names, **fields):
    """Change times in feed files: days ago, or 0 for "not known"."""
    offsets = {"checked": 16, "since": 144, "good": 152}
    for path in home.files():
        with open(path, "r+b") as f:
            data = f.read()
            if not any(name.encode() in data for name in names):
                continue
            for field, days in fields.items():
                f.seek(offsets[field])
                f.write(struct.pack("=q", int(time.time() - days * 86400) if days else 0))


def dated(name, *days):
    return rss("".join(
        f"<item><title>{name} story {n}</title><guid>{name}{n}</guid><pubDate>"
        f"{email.utils.formatdate(time.time() - d * 86400)}</pubDate></item>"
        for n, d in enumerate(days)), name)


def test_health(url):
    feeds = {
        "Busy": [n / 4 for n in range(1, 30)], "Weekly": [n * 7 for n in range(1, 9)],
        "Monthly": [100, 130, 160], "Gone": [2, 4, 6], "Silent": [45, 47, 49, 51],
        "Ancient": [400, 900], "Boring": [n for n in range(1, 11)], "Few": [1, 2], "Empty": [],
    }
    for name, days in feeds.items():
        Server.pages[f"/h/{name}"] = (200, {}, dated(name, *days))
    home = Home("".join(f"{url}/h/{name}\n" for name in feeds) + f"{url}/h/Never Never\n")
    home.run("-u")
    Server.pages["/h/Gone"] = (404, {}, "")
    home.run("-u")
    patch(home, ["Boring", "Busy", "Few"], since=20)
    patch(home, ["Gone"], good=12)
    t = Session(home)

    def rows():
        return [t.line(y).split() for y in range(2, 2 + 10)]

    def states():
        return {next(w for w in row if w in feeds or w == "Never"): row
                for row in rows() if len(row) > 3}
    t.keys("jj\r\r").keys("q").keys("\x1b").keys("H")  # opens an article of Busy
    text = t.text()
    s = states()
    check("health: title", "Feed health" in t.line(0) and
          "2 failing \u00b7 3 quiet \u00b7 1 not read" in t.line(0), text)
    check("health: columns", t.line(1).split() == ["State", "Feed", "Posts", "Newest", "Opened", "Updated"],
          text)
    for name, expected in {"Never": "failing Never - - 0/0", "Gone": "failing Gone 4/week",
                           "Empty": "quiet Empty - - 0/0", "Ancient": "quiet Ancient 1/year",
                           "Silent": "quiet Silent 4/week", "Boring": "not read Boring 1/day",
                           "Busy": "ok Busy 4/day", "Weekly": "ok Weekly 1/week",
                           "Monthly": "ok Monthly 1/month", "Few": "ok Few 1/day"}.items():
        check(f"health: {name}", " ".join(s[name]).startswith(expected), s[name])
    check("health: opened articles", "1/29" in s["Busy"] and "0/10" in s["Boring"], text)
    order = [next(w for w in row if w in s) for row in rows()]
    check("health: order", order[:2] == ["Never", "Gone"] and order[2:5] ==
          ["Empty", "Ancient", "Silent"] and order[5:] == ["Boring", "Busy", "Weekly", "Monthly", "Few"],
          order)
    check("health: never worked", "Update failed: not found (404). It has never worked." in t.line(29),
          t.line(29))
    day = time.gmtime(time.time() - 12 * 86400)
    t.keys("j")
    check("health: when it worked", f"It last worked on {day.tm_mday} {time.strftime('%b %Y', day)}"
          in t.line(29), t.line(29))
    t.keys("j")
    check("health: no articles", "The feed has no articles." in t.line(29), t.line(29))
    t.keys("jj")
    day = time.gmtime(time.time() - 45 * 86400)
    check("health: since when quiet", f"Nothing new since {day.tm_mday} "
          f"{time.strftime('%b %Y', day)}, before that 4/week." in t.line(29), t.line(29))
    t.keys("j")
    check("health: not read", "You have not opened any of the 10 articles." in t.line(29), t.line(29))
    t.keys("\r")
    check("health: enter shows the articles", "Boring" in t.line(0) and "Boring story 0" in t.line(1),
          t.text())
    t.keys("Ay").keys("H")
    check("health: marking as read is not reading", "not read Boring" in " ".join(states()["Boring"]),
          t.text())
    t.keys("\x1b").keys("gm").keys("gm").keys("H")
    check("health: nor is the key m", "0/10" in states()["Boring"], t.text())
    t.keys("q")
    check("health: q goes back", t.status is None and "Boring story 0" in t.line(1), t.text())
    t.keys("g\r").keys("q").keys("H")
    check("health: opening is", " ".join(states()["Boring"]).startswith("ok Boring") and
          "1/10" in states()["Boring"], t.text())
    Server.log.clear()
    t.keys("gjr")
    check("health: r updates the feed", t.wait("1 feed failed") and
          [path for path, _ in Server.log] == ["/h/Gone"], Server.log)
    Server.pages["/h/Gone"] = (200, {}, dated("Gone", 1, 2, 4, 6))
    t.keys("r")
    check("health: it recovers", t.wait("1 new article") and states()["Gone"][0] == "ok", t.text())
    t.keys("g").keys("i2h\r")
    check("health: update time", f"{url}/h/Never every=2h Never\n" in home.read(), home.read())
    t.keys("dy")
    check("health: remove", "Never" not in home.read() and "Never" not in t.text() and
          "0 failing" in t.line(0), t.text())
    t.keys("\x1b")
    check("health: back after that", "Unread" in t.text() and "Feed health" not in t.text(), t.text())
    t.keys("H")
    for size in ((75, 12), (50, 9), (30, 5), (8, 3), (5, 2), (3, 1), (300, 90), (100, 30)):
        t.resize(*size)
        t.cells = {}
        t.read(0.1).keys("G").keys("g").keys("jjj")
    check("health: sizes", "Feed health" in t.line(0) and t.close() == 0, t.text())

    home = Home(f"{url}/h/Gone\n")
    home.run("-u")
    patch(home, ["Gone"], since=0, good=0)  # as written by an old version
    Server.pages["/h/Gone"] = (500, {}, "")
    home.run("-u")
    t = Session(home).keys("H")
    day = time.gmtime()
    check("health: files of old versions", f"It last worked on {day.tm_mday} " in t.line(29), t.line(29))
    t.close()
    patch(home, ["Gone"], since=0, good=0)
    t = Session(home).keys("H")
    check("health: no date if it is not known", "answered 500. " in t.line(29) and
          "worked" not in t.line(29), t.line(29))
    t.close()
    t = Session(Home()).keys("H").keys("jkdri\r").keys("\x1b[6~")
    t.mouse(5, 5).mouse(5, 1).mouse(5, 5, 65)
    check("health: without feeds", "Feed health" in t.line(0) and t.close() == 0, t.text())


def test_mouse(url):
    Server.pages["/m/a"] = (200, {}, rss("".join(item(n, body=f"Body {n} " + "word " * 900)
                                                 for n in range(1, 60)), "Feed A"))
    body = ("<![CDATA[<p>See <a href='/rel'>the first link</a> and <a href='http://two.example/'>another"
            "</a>.</p>]]>")
    Server.pages["/m/b"] = (200, {}, rss(item(1, "Linked", body) + item(2, "Second"), "Feed B"))
    feeds = f"{url}/m/a\n[Dir]\n{url}/m/b\n"
    home = Home(feeds)
    home.run("-u")
    t = Session(home)
    t.mouse(*t.find("Feed B"))
    check("mouse: select a feed", "Feed B" in t.line(0) and "Second" in t.line(1), t.text())
    t.mouse(*t.find("Linked"))
    check("mouse: select an article", "1/2" not in t.line(0) and "Enter read" in t.line(29), t.text())
    x, y = t.find("Linked")
    t.mouse(x, y)
    check("mouse: open it", "See the first link[1] and another[2]." in t.text(), t.text())
    x, y = t.find("another")
    t.mouse(x + 3, y)
    check("mouse: pick a link", "Link 2: o open  y copy  http://two.example/" in t.line(29), t.line(29))
    t.mouse(x - 1, y)
    check("mouse: between links", "Link" not in t.line(29), t.line(29))
    t.mouse(*t.find("[1]"))
    check("mouse: the number of a link", "Link 1:" in t.line(29), t.line(29))
    t.mouse(*t.find("[1]"))
    check("mouse: click again to copy without a browser", t.clipboard == "http://example.com/rel",
          t.clipboard)
    x, y = t.find("http://two.example/")
    t.mouse(x + 5, y)
    check("mouse: the list of links", "Link 2:" in t.line(29), t.line(29))
    t.keys("o")
    check("mouse: o without a browser", "No browser is set" in t.line(29), t.line(29))
    t.keys("y")
    check("mouse: y still copies the picked one", t.clipboard == "http://two.example/", t.clipboard)
    t.mouse(*t.find("http://example.com/1"))
    check("mouse: the link of the article", "Link 0:" in t.line(29), t.line(29))
    t.mouse(5, 5, 2).mouse(5, 5, 2)
    check("mouse: right click goes back", "Second" in t.text() and "Enter read" in t.line(29), t.text())

    x, y = t.find("\u25be Dir")
    t.mouse(x, y)
    check("mouse: the arrow closes a folder", "\u25b8 Dir" in t.text() and "Feed B" not in t.text()[:3000]
          .split("\n")[6][:25], t.text())
    t.mouse(x, y)
    check("mouse: the second click of a double click", "\u25b8 Dir" in t.text(), t.text())
    t.read(0.4).mouse(x, y)
    check("mouse: the arrow opens it", "\u25be Dir" in t.text(), t.text())
    t.mouse(0, 3).mouse(25, 1).mouse(50, 0).mouse(50, 29).mouse(50, 20)
    check("mouse: clicks on nothing", "Dir" in t.line(0), t.text())

    t.mouse(*t.find("Feed A"))
    first, fourth = t.line(1), t.line(4)[30:]
    t.mouse(50, 10, 65)
    check("mouse: wheel", t.line(1)[30:] == fourth, t.text())
    t.mouse(50, 10, 64).mouse(50, 10, 64)
    check("mouse: wheel up stops at the start", t.line(1) == first, t.text())
    for _ in range(30):
        t.mouse(50, 10, 65, 0.02)
    t.read()
    check("mouse: wheel stops at the end", "Article 28" in t.line(28), t.text())
    title = t.line(1).split("  ")[-1]
    t.mouse(50, 1).mouse(50, 1)
    check("mouse: open what is under the pointer", title in t.line(1) and "32/59" in t.line(0), t.text())
    t.mouse(50, 10, 65)
    check("mouse: wheel in an article", title not in t.text() and "word" in t.line(2), t.text())
    sent = len(t.raw)
    t.keys("\x1b[<0;5;5m").keys("\x1b[<35;5;5M").keys("\x1b[<4;5;5M").keys("\x1b[<1;5;5M")
    check("mouse: the rest is ignored", len(t.raw) == sent, t.raw[sent:])
    t.keys("\x1b[<2;5;5M\x1b[<2;6;5m")
    check("mouse: released elsewhere", len(t.raw) == sent, t.raw[sent:])
    t.keys("\x1b[<2;5;5M\x1b[<2;5;").keys("5m")
    check("mouse: a report in two parts", "Feed A" in t.line(0) and "Enter read" in t.line(29), t.text())
    t.keys("".join("\x1b[M" + chr(32 + b) + chr(33 + 5) + chr(33 + 5) for b in (2, 3)))
    check("mouse: old reports", "Enter articles" in t.line(29), t.text())
    t.mouse(50, 10, 64)
    t.keys("?").mouse(5, 5, 65)
    check("mouse: wheel in the help", "Everywhere" not in t.text() and "Feeds" in t.text(), t.text())
    t.mouse(5, 5).mouse(5, 5, 2)
    check("mouse: right click closes the help", "Feed A" in t.text(), t.text())
    t.keys("a")
    check("mouse: off while typing, for pasting", not t.modes, t.modes)
    t.keys("\x1b[<0;5;5M\x1b[<0;5;5m").keys("\x1b")
    check("mouse: on again", len(t.modes) == 2 and home.read() == feeds, t.modes)
    t.keys("A").mouse(5, 5).keys("n")
    check("mouse: a question needs a key", " 61 unread" not in t.line(0) and
          "0 unread" not in t.line(0).replace("60 unread", ""), t.line(0))
    t.keys("H").mouse(20, 3)
    check("mouse: feed health", "Feed health" in t.line(0), t.text())
    name = t.line(3).split()[1:3]
    t.mouse(20, 3)
    check("mouse: open from feed health", " ".join(name) in t.line(0), (name, t.text()))
    check("mouse: off at the end", t.close() == 0 and not t.modes, t.modes)

    t = Session(home, size=(50, 12))
    t.mouse(*t.find("Feed B"))
    check("mouse: narrow, select", "Feed B" in t.text() and "Second" not in t.text(), t.text())
    t.mouse(*t.find("Feed B"))
    check("mouse: narrow, open", "Second" in t.line(1), t.text())
    t.mouse(5, 1, 2)
    check("mouse: narrow, back", "Dir" in t.text(), t.text())
    t.close()

    home.write("feeds", "".join(f"http://{n}.invalid/ Feed {n}\n" for n in range(60)))
    t = Session(home)
    t.mouse(5, 10, 65).mouse(5, 10, 65)
    check("mouse: wheel in the feed list", "Feed 3" in t.line(1) and "Unread" in t.line(0), t.text())
    t.keys("j")
    check("mouse: keys return to the selected feed", "Starred" in t.line(1) and "Starred" in t.line(0),
          t.text())
    for _ in range(30):
        t.mouse(5, 10, 65, 0.02)
    t.read()
    check("mouse: the end of the feed list", "Feed 59" in t.line(28), t.text())
    t.keys("H")
    for _ in range(30):
        t.mouse(5, 10, 65, 0.02)
    t.read()
    check("mouse: the end of feed health", "waiting" in t.line(2) and "Feed 59" in t.line(28), t.text())
    t.close()

    home.write("config", "interval = 0\nmouse = no\n")
    t = Session(home)
    check("mouse: mouse = no", not t.modes and b"1000" not in t.raw)
    t.close()


def test_rules(url):
    Server.pages["/one"] = (200, {}, rss(
        item(1, "Football cup final", "goal") + item(2, "Foot care") +
        item(3, "Kernel football team", "about linux") + item(4, "Linux news", "football inside") +
        item(5, "\u00c4IDIT ja is\u00e4t", "x") + item(6, "Sponsored words", "y"), "One"))
    Server.pages["/two"] = (200, {}, rss(item(1, "Two football", extra="<author>Bob Foo</author>") +
                                         item(2, "Scarf") + item(3, "A car!"), "Second"))
    home = Home(f"{url}/one\n{url}/two Pair\n")
    home.write("rules", "# comment\n\nhide FOOTBALL\nstar kernel\nread sponsored\n"
               "hide \u00e4idit\n[second]\nhide \"car\"\n[*]\nhide text: nothing here\n")
    run = home.run("-u")
    check("rules: new articles", run.stdout == "One: 3 new\nPair: 1 new\n", run)
    titles = {row[2] for row in home.list()}
    check("rules: list", titles == {"Foot care", "Kernel football team", "Linux news", "Scarf"},
          titles)
    check("rules: count", home.run("-c").stdout == "4\n")

    def after(rules):
        home.write("rules", rules)
        return {row[2] for row in home.list()}
    every = {"Football cup final", "Foot care", "Kernel football team", "Linux news",
             "\u00c4IDIT ja is\u00e4t", "Two football", "Scarf", "A car!"}
    check("rules: removed again", after("") == every, home.list())
    check("rules: text", after("hide text: football") == every - {"Linux news"})
    check("rules: any", after("hide any:football") ==
          every - {"Football cup final", "Linux news", "Two football"})
    check("rules: author", after("hide author: bob") == every - {"Two football"})
    check("rules: link", after("hide link: example.com/2") == every - {"Foot care", "Scarf"})
    check("rules: address of a feed", after("[/two]\nhide a") == every -
          {"Two football", "Scarf", "A car!"})
    check("rules: own name of a feed", after("[pair]\nhide scarf\r\n") == every - {"Scarf"})
    os.remove(f"{home.dir}/.config/dcrss/rules")
    check("rules: file removed", {row[2] for row in home.list()} == every)
    for bad in ("foo bar", "hide", "hide title:", "[x", "[]"):
        home.write("rules", f"hide scarf\n{bad}\n")
        run = home.run("-l")
        check(f"rules: mistake {bad}", "rules, line 2: " in run.stderr and run.returncode == 0
              and "Scarf" not in run.stdout and "Foot care" in run.stdout, run)

    home.write("rules", "hide football\n")
    t = Session(home)
    t.keys("\r")
    check("rules: hidden in the reader", "Foot care" in t.text() and "cup final" not in t.text()
          and " 6 unread" in t.line(0), t.text())
    t.keys("x")
    check("rules: x shows them", " - " in t.text() and "cup final" in t.text(), t.text())
    t.keys("g")
    line = next(y for y in range(30) if "Two football" in t.line(y))
    t.keys("j" * (line - 1)).keys("s")
    check("rules: a star brings an article back", " 7 unread" in t.line(0), t.text())
    t.keys("s").keys("x")
    check("rules: and losing it hides the article", " 6 unread" in t.line(0), t.text())
    t.close()
    with open(f"{home.dir}/editor", "w") as f:
        f.write(f'#!/bin/sh\ngrep -c "^# *hide" "$1" > {home.dir}/seen\n'
                'echo "hide scarf" >> "$1"\necho "hide car" >> "$1"\n')
    os.chmod(f"{home.dir}/editor", 0o755)
    os.remove(f"{home.dir}/.config/dcrss/rules")
    t = Session(home, env={"EDITOR": f"{home.dir}/editor"})
    check("rules: applied at start", " 8 unread" in t.line(0), t.text())
    t.keys("e", 0.6)
    check("rules: editor", "2 rules in use, 3 articles hidden" in t.text() and
          "Scarf" not in t.text() and " 5 unread" in t.line(0), t.text())
    check("rules: example", open(f"{home.dir}/seen").read() == "3\n")
    home.write("rules", "bad\n")
    t.keys("r")
    check("rules: mistake in the reader", t.wait("Mistake in rules, line 1", 1) or
          t.wait("No new articles"), t.text())
    check("rules: file changed while open", " 8 unread" in t.line(0), t.text())
    t.close()


LONG = "This sentence is here to make the paragraph long enough to count. " * 3
ARTICLE = f"""<!DOCTYPE html><html><head><meta charset="windows-1252"><title>Site</title>
<script>var x = "<p>script text</p>";</script></head><body class="has-sidebar">
<nav><ul><li><a href="/">Menu item</a></li></ul></nav>
<div class="layout"><div class="sidebar"><p>Side text. {LONG}{LONG}</p></div>
<main><div class="content"><h1>The \u00c4 title</h1><p>Lead paragraph. {LONG}
<p>Second with <a href="../x">a link</a>. {LONG}</p>
<div class="article-share">Share this</div>
<ul class="list"><li>First point<li>Second point</ul>
<div class="relatedArticles"><h2>Read also</h2><p>Related text. {LONG}</p></div>
<h2>Middle heading</h2><p>Last \u201cparagraph\u201d. {LONG}</p>
<figure><img src="x" alt="A dog"><figcaption>Caption</figcaption></figure>
<h2>More for you</h2><ul><li><a href="1">One more story</a><li><a href="2">Two more stories</a>
<li><a href="3">Three more stories</a></ul></div></main></div>
<section id="comments"><article><p>Comment text. {LONG}{LONG}{LONG}{LONG}</p></article></section>
<footer><p>Footer text. {LONG}</p></footer></body></html>"""


def load_on_open(url, feed):
    """Articles with only a summary get the text of their page when opened."""
    Server.pages["/opened"] = (200, {}, feed(["full", "long", "none", "broken"]))
    home = Home(f"{url}/opened\n", "interval = 0\nload_pages = yes\n")
    home.run("-u")

    def loads(name):
        return sum(path == f"/page/{name}" for path, _ in Server.log)

    Server.log.clear()
    t = Session(home, size=(100, 40)).keys("jj\r")
    check("open: not when the list is shown", not loads("full"), Server.log)
    t.keys("\r")
    check("open: the page is loaded", t.wait("Lead paragraph.") and loads("full") == 1, t.text())
    t.keys("f")
    check("open: f shows the text of the feed", t.wait("Summary of full."), t.text())
    t.keys("n")
    check("open: a long text of the feed is enough", t.wait("Summary of long.") and not loads("long"),
          Server.log)
    t.keys("n")
    check("open: no article on the page", t.wait("as the page could not be used: found no article"),
          t.text())
    check("open: and the text of the feed stays", "Summary of none." in t.text(), t.text())
    t.keys("n")
    check("open: a server error", t.wait("the server answered 500") and loads("broken") == 1, t.text())
    t.keys("ppp").read(0.5)
    check("open: an article seen again", loads("full") == 1 and "Lead paragraph." in t.text(), t.text())
    t.keys("nn").read(0.5)
    check("open: a page without an article is not loaded again", loads("none") == 1, Server.log)
    t.keys("n").read(0.5)
    check("open: but one with an error is", loads("broken") == 2, Server.log)
    t.close()

    # Pressing f while the page loads, and going on before it is ready
    Server.pages["/page/full"] = lambda handler: (time.sleep(1), Server.pages["/full"])[1]
    home = Home(f"{url}/opened\n", "interval = 0\nload_pages = yes\n")
    home.run("-u")
    t = Session(home, size=(100, 40)).keys("jj\r\r")
    t.keys("f")
    check("open: f while loading", t.wait("Lead paragraph.", 3), t.text())
    t.close()
    Server.pages["/page/full"] = Server.pages["/full"]

    home = Home(f"{url}/opened\n")
    home.run("-u")
    Server.log.clear()
    t = Session(home, size=(100, 40)).keys("jj\r\r").read(0.5)
    check("open: load_pages = no", not loads("full") and "Summary of full." in t.text(), t.text())
    t.close()


def test_pages(url):
    pages = {
        "full": (200, {"Content-Type": "text/html"}, ARTICLE.encode("cp1252")),
        "moved": (302, {"Location": "/full"}, ""),
        "plain": (200, {"Content-Type": "text/plain; charset=utf-8"}, f"Plain <b> text\n\n{LONG}"),
        "none": (200, {"Content-Type": "text/html"}, "<html><body><div id=app></div></body></html>"),
        "image": (200, {"Content-Type": "image/png"}, "\x89PNG"),
        "broken": (500, {}, ""),
        "short": (200, {"Content-Type": "text/html"}, f"<body><p>{LONG}</p></body>"),
    }
    Server.pages.update({f"/page/{name}": page for name, page in pages.items()})
    Server.pages["/full"] = pages["full"]

    def feed(names, more=""):
        return rss("".join(f"<item><title>{'The \u00c4 title' if name == 'full' else name}</title>"
                           f"<guid>{name}</guid><link>{url}/page/{name}</link><pubDate>Mon, "
                           f"{28 - n:02} Jun 2026 10:00:00 GMT</pubDate><description>Summary of {name}."
                           f"{LONG * 2 if name == 'short' else LONG * 10 if name == 'long' else ''}</description></item>"
                           for n, name in enumerate(names)) + more, "Pages")
    Server.pages["/pages"] = (200, {}, feed(pages))
    load_on_open(url, feed)
    home = Home(f"{url}/pages\n")
    home.run("-u")
    t = Session(home, size=(100, 70))
    t.keys("jj\r\r")
    check("page: the feed has a summary", "Summary of full." in t.text(), t.text())
    Server.log.clear()
    t.keys("f")
    check("page: loaded", t.wait("Lead paragraph."), t.text())
    text = t.text()
    for part in ("Second with a link[1]", "\u2022 First point", "Middle heading",
                 "Last \u201cparagraph\u201d", "[image: A dog]", "Caption"):
        check(f"page: has {part}", part in text, text)
    for part in ("Menu item", "Side text", "Share this", "Read also", "Related text", "More for you",
                 "more stories", "Comment text", "Footer text", "script text", "Summary"):
        check(f"page: no {part}", part not in text, text)
    check("page: title only once", text.count("The \u00c4 title") == 1, text)
    label = [line for line in t.text().split("\n") if line.lstrip().startswith("[1]")]
    check("page: the number before a link", label and label[0].startswith(" " * 10 + "[1]   http"), label)
    check("page: links", f"{url}/x" in t.urls(), t.urls())
    check("page: asks for a web page", Server.log[0][1]["Accept"].startswith("text/html"))
    t.keys("f")
    check("page: back to the feed", "Summary of full." in t.text() and
          "Lead paragraph" not in t.text(), t.text())
    t.keys("f")
    check("page: is kept", "Lead paragraph" in t.text() and len(Server.log) == 1, Server.log)
    t.keys("F", 0.6)
    check("page: loads again", len(Server.log) == 2 and "Lead paragraph" in t.text(), Server.log)
    t.keys("nf")
    check("page: redirect", t.wait("Lead paragraph."), t.text())
    t.keys("nf")
    check("page: plain text", t.wait("Plain <b> text"), t.text())
    for error in ("found no article on the page", "the link does not lead to a web page",
                  "the server answered 500", "the page has no more text than the feed"):
        t.keys("nf")
        check(f"page: {error}", t.wait(f"Cannot load the page: {error}", 3) and
              "Summary of" in t.text(), t.text())
    t.keys("q").keys("/last \u201cpara\r")
    check("page: search finds it", "The \u00c4 title" in t.text() and "plain" not in t.text(), t.text())
    t.close()

    Server.pages["/pages"] = (200, {}, feed(pages, item(1)))
    check("page: update", home.run("-u").stdout == "Pages: 1 new\n")
    t = Session(home, size=(100, 70)).keys("jj\r").keys("/lead para\r\r")
    check("page: survives an update", "Lead paragraph" in t.text(), t.text())
    t.close()

    def slow(handler):
        time.sleep(2)
        return pages["full"]
    Server.pages["/page/slow"] = slow
    Server.pages["/pages"] = (200, {}, feed(["slow", "full", "other"]))
    home = Home(f"{url}/pages\n")
    home.run("-u")
    t = Session(home).keys("jj\r\rf")
    check("page: shows that it is loading", "loading the page" in t.line(0), t.text())
    t.keys("n")
    check("page: the keyboard works", "Summary of full" in t.text() and
          "loading" not in t.line(0), t.text())
    t.read(2.5)
    check("page: the open article stays", "Summary of full" in t.text(), t.text())
    t.keys("p")
    check("page: the other one was stored", "Lead paragraph" in t.text(), t.text())
    t.keys("F").keys("nf")
    check("page: the latest one wins", t.wait("Lead paragraph", 1.5), t.text())
    t.keys("pF")
    start = time.time()
    check("page: quit while loading", t.close() == 0 and time.time() - start < 1.5)
    t = Session(home).keys("jj\r\rF").keys("q").keys("\x1b").keys("dy")
    t.read(2.5)
    check("page: feed removed while loading", not home.files() and home.read() == "", home.files())
    t.close()

    # Broken pages must not crash it either.
    import random
    rng = random.Random(2)
    base = ARTICLE.encode("cp1252")
    items = ""
    for n in range(60):
        data = bytearray(base)
        for _ in range(rng.randint(1, 25)):
            at = rng.randrange(len(data))
            kind = rng.randrange(4)
            if kind == 0:
                data[at] = rng.choice(b"<>&\"'/=![]-;# \0\xff\xc3a")
            elif kind == 1:
                del data[at:at + rng.randint(1, 60)]
            elif kind == 2:
                data[at:at] = data[rng.randrange(len(data)):][:rng.randint(1, 200)]
            elif rng.random() < 0.1:
                data = data[:max(at, 500)]
        Server.pages[f"/fuzzpage{n}"] = (200, {"Content-Type": "text/html"}, bytes(data))
        items += f"<item><title>T{n}</title><link>{url}/fuzzpage{n}</link></item>"
    Server.pages["/fuzzpages"] = (200, {}, rss(items))
    Server.pages["/deep"] = (200, {"Content-Type": "text/html"},
                             "<div>" * 150000 + "<p>" + LONG * 3 + "</p>" + "</b></div></section>" * 50000)
    home = Home(f"{url}/fuzzpages\n")
    home.run("-u")
    t = Session(home).keys("jj\r\r")
    good = 0
    for n in range(60):
        t.keys("f", 0.05)
        end = time.time() + 10
        while "loading" in t.line(0) and time.time() < end:
            t.read(0.03)
        check_text = t.text()
        good += "Cannot load" not in check_text
        if "took too long" in check_text:  # the child crashed
            check(f"page: broken page {n}", False, check_text)
        t.keys("G", 0.02).keys("n", 0.05)
    check("page: broken pages", good > 45 and t.close() == 0, (good, t.status))
    Server.pages["/pages"] = (200, {}, rss(f"<item><title>Deep</title><link>{url}/deep</link></item>"))
    home = Home(f"{url}/pages\n")
    home.run("-u")
    t = Session(home).keys("jj\r\rf")
    check("page: deep nesting", t.wait("This sentence", 10), t.text())
    t.close()


def test_safety(url):
    Server.pages["/evil"] = (200, {}, rss(
        item(1, EVIL, EVIL + '&lt;a href="http://x/&amp;#27;]8;;y&amp;#7;"&gt;link&lt;/a&gt;'),
        EVIL))
    home = Home(f"{url}/evil\n")
    home.run("-u")
    out = home.run("-l").stdout
    check("safety: list", not re.search("[\x00-\x08\x0b-\x1f\x7f-\x9f\u202a-\u202e]", out), repr(out))
    t = Session(home)  # the emulator checks every byte
    t.keys("jj\r\r")
    check("safety: shown as text", "[31mred abc" in t.text(), t.text())
    check("safety: clipboard is not touched", t.clipboard is None)
    check("safety: quit", t.close() == 0)

    # Mutations of valid feeds must not crash the parser.
    import random
    rng = random.Random(1)
    bases = [rss(item(1, body=RICH)).encode(), ATOM.encode(), RDF.encode("latin-1"),
             PAGE.encode(), gzip.compress(rss(item(1, body=RICH) * 3).encode())]
    feeds = ""
    for n in range(400):
        data = bytearray(rng.choice(bases))
        zipped = data[:2] == b"\x1f\x8b"
        for _ in range(rng.randint(1, 12)):
            if not data:
                break
            at = rng.randrange(len(data))
            kind = rng.randrange(4)
            if kind == 0:
                data[at] = rng.choice(b"<>&\"'/=![]-;# \0\xff\xc3a")
            elif kind == 1:
                del data[at:at + rng.randint(1, 30)]
            elif kind == 2:
                data[at:at] = data[rng.randrange(len(data)):][:rng.randint(1, 60)]
            else:
                data = data[:max(at, 20)]
        Server.pages[f"/fuzz{n}"] = (200, {"Content-Encoding": "gzip"} if zipped else {},
                                     bytes(data))
        feeds += f"{url}/fuzz{n}\n"
    home = Home(feeds)
    run = home.run("-u")
    check("safety: broken feeds", run.returncode in (0, 1) and "Sanitizer" not in run.stderr and
          "runtime error" not in run.stderr, run.stderr[-3000:])
    check("safety: many of them parsed", len(home.list()) > 100, len(home.list()))
    t = Session(home)
    t.keys("\r\r")
    for _ in range(60):
        t.keys("G ", 0.02)
    check("safety: broken articles", t.close() == 0, t.status)


def test_options(url):
    Server.pages["/o"] = (200, {}, rss(item(1, "\u201cH\u00e4n\u201d \u2013 ok\u2026", "caf\u00e9")))
    home = Home(f"{url}/o\n")
    home.run("-u")
    out = home.run("--help").stdout
    for theme in THEMES:
        t = Session(home, ["-t", theme])
        t.keys("\r").keys("\r")
        has_color = any("38;5" in cell[1] for cell in t.cells.values())
        fill = len(t.cells) == t.cols * t.rows
        check(f"theme: {theme}", f"\n  {theme} " in out and t.close() == 0 and
              has_color == (theme not in ("default", "mono", "terminal")) and fill == has_color)
    t = Session(home)
    t.keys("t")
    check("theme: the shared one is the first", "Theme: shared (default)" in t.text(), t.text())
    for _ in range(len(THEMES) + 2):
        t.keys("t", 0.05)
    check("theme: t goes through all", "Theme: default" in t.text(), t.text())
    t.keys("jj")
    check("theme: shown at once", "Theme: nord" in t.text() and
          any("48;5;236" in cell[1] for cell in t.cells.values()), t.text())
    t.keys("\x1b", 0.3)
    check("theme: Esc cancels", "Theme" not in t.text() and
          not any("48;5" in cell[1] for cell in t.cells.values()), t.text())
    t.keys("tjjj\r")
    with open(f"{home.dir}/.config/dcrss/config") as f:
        text = f.read()
    check("theme: Enter saves", "theme = nord\n" in text and "interval = 0\n" in text, text)
    check("theme: no shared settings are made", not os.path.exists(f"{home.dir}/.config/dc"))
    t.close()
    home.write("config", "interval = 0\n")
    os.makedirs(f"{home.dir}/.config/dc/themes")
    with open(f"{home.dir}/.config/dc/config", "w") as f:
        f.write("theme = nord\nbackground = terminal\n")
    with open(f"{home.dir}/.config/dc/themes/mine.theme", "w") as f:
        f.write("background = #ff0000\n")
    t = Session(home)
    codes = " ".join(cell[1] for cell in t.cells.values())
    check("theme: shared settings", "38;5;253" in codes and "48;5;236" not in codes, codes[:300])
    t.keys("tjjs")
    t.close()
    with open(f"{home.dir}/.config/dc/config") as f:
        check("theme: saved for all", "theme = midnight\n" in f.read())
    with open(f"{home.dir}/.config/dc/config", "w") as f:
        f.write("theme = mine\ncolor = true\n")
    t = Session(home)
    t.close()
    check("theme: of the user", b"48;2;255;0;0" in t.raw and t.status == 0, t.status)
    shutil.rmtree(f"{home.dir}/.config/dc")
    t = Session(home, env={"NO_COLOR": "1"})
    check("options: NO_COLOR", not re.search(rb"\x1b\[([0-9;]*;)?[349][0-9][;m]", t.raw))
    t.close()
    for env in ({"LANG": "fi_FI.ISO-8859-1"}, {"LANG": "C"}):
        t = Session(home, env=env).keys("jj")
        want = '"Han" - ok...' if "ISO" in env["LANG"] else "\u201cH\u00e4n\u201d \u2013 ok\u2026"
        check(f"options: {env['LANG']}", want in t.text(), t.text())
        t.close()
    with open(f"{home.dir}/browser", "w") as f:
        f.write(f'#!/bin/sh\necho "$#,$1,$2" > {home.dir}/opened\n')
    os.chmod(f"{home.dir}/browser", 0o755)
    home.write("config", f"browser = {home.dir}/browser --new %url%\nhyperlinks = no\n")
    t = Session(home)
    t.keys("jj\r\r")
    check("options: hyperlinks = no", not t.urls(), t.urls())
    t.keys("o", 0.5)
    check("options: back from the browser", t.alternate and "caf\u00e9" in t.text(), t.text())
    with open(f"{home.dir}/opened") as f:
        opened = f.read()
    check("options: browser", opened == "2,--new,http://example.com/1\n", opened)
    check("options: a browser that ends at once", "ended at once, without an error" in t.line(29), t.line(29))
    t.close()

    def browse(script):
        with open(f"{home.dir}/browser", "w") as f:
            f.write(f"#!/bin/sh\n{script}\n")
        t = Session(home)
        return t.keys("jj\r\r").keys("o", 0.5)
    t = browse("echo cannot start; exit 3")
    check("options: the error of a browser stays", not t.alternate and b"cannot start" in t.raw[-200:] and
          b"ended with exit status 3.\r\nPress any key" in t.raw[-200:], t.raw[-300:])
    t.keys("q")
    check("options: a key goes back", t.alternate and "ended with exit status 3" in t.line(29) and
          "caf\u00e9" in t.text(), t.text())
    t.close()
    t = browse("kill -SEGV $$")
    check("options: a browser that crashes", b"was killed by signal 11." in t.raw[-200:], t.raw[-300:])
    t.keys("x").close()
    t = browse("stty -a > " + home.dir + "/tty; read a; read b; echo \"$a,$b\" > " + home.dir + "/typed")
    t.keys("one\r").keys("two\r")
    with open(f"{home.dir}/typed") as f:
        typed = f.read()
    with open(f"{home.dir}/tty") as f:
        tty = f.read().split()
    check("options: a browser gets the keyboard", typed == "one,two\n" and
          {"icanon", "echo", "isig", "icrnl"} <= set(tty), (typed, tty))
    check("options: and gives it back", t.alternate and "caf\u00e9" in t.text(), t.text())
    t.close()
    for config, error in (("theme = pink", 'no theme "pink"'), ("what = 1", "unknown setting"),
                          ("x", "expected"), ("interval = 1", "at least 5")):
        home.write("config", config + "\n")
        run = home.run("-c")
        check(f"options: {config}", run.returncode == 2 and error in run.stderr, run)
    home.write("config", "")
    for args in (["-x"], ["--theme"], ["-t", "x"], ["-i", "abc"]):
        check(f"options: {' '.join(args)}", home.run(*args).returncode == 2)
    run = home.run()
    check("options: no terminal", run.returncode == 2 and "not a terminal" in run.stderr, run)
    check("options: version", re.match(r"dcrss \d+\.\d+\.\d+\n$", home.run("-V").stdout))


if __name__ == "__main__":
    homes = os.path.join(tempfile.gettempdir(), "dcrss-tests")
    shutil.rmtree(homes, ignore_errors=True)
    os.makedirs(homes)
    tempfile.tempdir = homes
    address = serve()
    for test in (test_formats, test_http, test_update, test_subscriptions, test_reader,
                 test_background, test_folders, test_times, test_health, test_mouse, test_rules, test_pages, test_safety, test_options):
        test(address)
    shutil.rmtree(homes, ignore_errors=True)
    print(f"\n{failures} failed" if failures else "\nall passed")
    sys.exit(failures > 0)
