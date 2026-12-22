CC      ?= cc
CFLAGS  ?= -O2
PREFIX  ?= /usr/local
MANDIR  ?= $(PREFIX)/share/man
BASHDIR ?= $(PREFIX)/share/bash-completion/completions

ALL_CFLAGS  = -std=gnu11 -Wall -Wextra -fstack-protector-strong -pthread $(CFLAGS)
ALL_LDFLAGS = -Wl,-z,relro,-z,now -Wl,--as-needed $(LDFLAGS)
LDLIBS     += -lssl -lcrypto

dcrss: dcrss.c dckit.h
	$(CC) $(CPPFLAGS) $(ALL_CFLAGS) $(ALL_LDFLAGS) -o $@ $< $(LDLIBS)

debug: CFLAGS = -O1 -g -fsanitize=address,undefined
debug: clean dcrss

# Needs Python 3.
test: dcrss
	python3 tests/test.py ./dcrss

install: dcrss
	install -Dm755 dcrss $(DESTDIR)$(PREFIX)/bin/dcrss
	install -Dm644 dcrss.1 $(DESTDIR)$(MANDIR)/man1/dcrss.1
	install -Dm644 completions/dcrss.bash $(DESTDIR)$(BASHDIR)/dcrss

uninstall:
	rm -f $(DESTDIR)$(PREFIX)/bin/dcrss
	rm -f $(DESTDIR)$(MANDIR)/man1/dcrss.1
	rm -f $(DESTDIR)$(BASHDIR)/dcrss

clean:
	rm -f dcrss

.PHONY: debug test install uninstall clean
