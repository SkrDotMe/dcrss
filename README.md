# dcrss

A lightweight RSS and Atom reader for the Linux terminal, written in plain C.
It works well over SSH, loads full articles from the web when a feed has only a
summary, hides what you do not want to read, tells which feeds have gone quiet, has
many color themes and uses no CPU at all while it waits.

![Feeds in folders and a list of unread articles in the midnight theme](screenshots/list.png)

![An article with a heading, code, a quote and numbered links](screenshots/article.png)

The feeds in the screenshots are made up.

## Build

You need a C compiler, make and the OpenSSL 3 development files
(`libssl-dev` on Debian and Ubuntu, `openssl-devel` on Fedora). OpenSSL is the
only library besides the C library; it is needed for https.

```sh
make
sudo make install          # optional, installs to /usr/local
```

## Usage

Start `dcrss`, press `a` and type an address. The address of the site is usually
enough, for example `lwn.net`: dcrss finds the feed that the page announces.

The list on the left has all unread articles, the starred ones, and your feeds.
An `!` marks a feed whose last update failed; select it to see why.

| Key | Action |
|---|---|
| `↑` `↓`, `k` `j` | move, or scroll an article |
| `Enter`, `→` | open |
| `Esc`, `←` | back |
| `Space` | next page, and at the end of an article the next unread one |
| `n` `p` | next and previous article |
| `m`, `s` | mark as read or unread, add or remove a star |
| `A` | mark all articles of the list as read |
| `/` | search titles, authors and texts |
| `u` | show only unread articles, or all |
| `f` | load the full text from the web page, or switch between it and the feed |
| `F` | load the web page again |
| `o`, `y` | open the link in a browser, copy it |
| `1` `2` `3`... | pick a numbered link for `o` and `y` |
| `e` | edit the [rules](#rules) that hide, star or mark articles |
| `x` | show also the articles hidden by the rules |
| `a`, `d` | add a feed, remove the selected one |
| `f` | in the feed list: put the feed in a [folder](#folders), or rename the folder |
| `c` | open or close a folder |
| `i` | time between updates of the feed or the folder |
| `r`, `R` | update the selected feed, update all |
| `H` | [feed health](#feed-health): which feeds fail, are quiet or not read |
| `t` | choose a color theme |
| `?` | all keys |
| `q`, `Ctrl-C` | quit |

Reading everything takes one key: open the first unread article and keep pressing
`Space`.

The mouse works too, also over SSH: a click selects and another click opens, the
right button goes back and the wheel scrolls. See [Mouse](#mouse).

| Option | Meaning |
|---|---|
| `-t`, `--theme NAME` | color theme, see [Themes](#themes) |
| `-i`, `--interval TIME` | time between updates (default `30m`), `0` = only by hand |
| `--ascii` | use only ASCII characters |
| `--no-color` | use no colors; the `NO_COLOR` variable works too |
| `-a`, `--add URL [NAME]` | add a feed and update it |
| `-u`, `--update` | update the feeds and exit, see [cron](#updates-with-cron) |
| `-l`, `--list` | print unread articles: date, feed, title and link, separated by tabs |
| `-c`, `--count` | print the number of unread articles |
| `--import FILE`, `--export` | read or write a list of feeds as OPML |

### Folders

Press `f` on a feed and type the name of a folder, which is made if it does not
exist. An empty name takes the feed out again. A folder shows the articles of all
its feeds together, `r` updates them, and `c` closes it to a single row. A folder
without feeds disappears by itself.

A new feed goes to the folder that is selected. Folders are kept when you import
or export OPML; of nested folders, the innermost one is used.

### Feed health

![Feeds that fail, are quiet or are not read come first](screenshots/health.png)

Press `H` to see how your feeds are doing, the ones that need attention first:

| State | Meaning |
|---|---|
| `failing` | the last update failed; the bottom line tells why, and when it last worked |
| `quiet` | nothing new for much longer than usual |
| `not read` | you have not opened any of the stored articles, and the feed is at least two weeks old |
| `waiting` | not updated yet |

`quiet` adapts to the feed: one that has news every day is quiet after about a
month, and one that has news once a month after four. A year is too long for any.
`Opened` counts the articles that you have opened, so marking them as read with `A`
or `m` does not make a feed look like one that you read.

`Enter` shows the articles of the feed, `d` removes it, `i` changes its update time
and `Esc` goes back.

### Update times

Press `i` on a feed or a folder to give it a time of its own, such as `30m`, `6h`
or `1d`. News can be updated often and a comic once a day, which saves the network
and the battery. `0` means only by hand, and an empty time goes back to the
default, which is that of the folder or else the `interval` setting.

A feed can be updated up to half an hour early when other feeds are updated
anyway, so that the computer wakes up only once for them.

### Full articles

Many feeds carry only a summary. When you open such an article, dcrss loads its
web page and picks the article out of it, without the menus, comments and
advertisements around it. The summary is shown until the page is ready, which
usually takes less than a second. The text is stored, so it is there the next time
and the search finds it. `f` switches between the text of the page and that of the
feed, and `F` loads the page again.

A text of the feed with more than about 300 words is taken to be the whole article,
and its page is loaded only when you press `f`. A page that has no article, or no
more text than the feed, is not loaded again by itself. Put `load_pages = no` in the
configuration file to load pages only with `f`.

The article is found by looking at where the text of the page is, so now and then
something is missing or extra. It does not work for pages that are made by
JavaScript, or for what is behind a login or a paywall; `o` and `y` are for those.

### Rules

Press `e` to write rules in your editor (`$VISUAL`, `$EDITOR` or `vi`). They are in
the file `rules` next to the configuration file, one on each line:

```
hide sponsored
star "linux"

[bbc]
hide any: football
read author: newsroom
```

| Rule | Meaning |
|---|---|
| `hide WORDS` | do not show the article or count it as unread |
| `read WORDS` | mark it as read when it comes |
| `star WORDS` | add a star when it comes |

- The words are looked for in the title. Put `author:`, `text:`, `link:` or `any:`
  before them to look elsewhere; `any:` is the title, the author and the text.
- They match anywhere, also inside a longer word: `car` matches "scarf". Words in
  quotes match only as whole words. The case of letters does not matter.
- Rules after a line such as `[bbc]` are only for the feeds that have that text in
  their name, folder or address, until the next such line. `[*]` is all feeds.
- An article with a star is never hidden, so `star` also makes exceptions.
- `hide` works on old articles too, and they come back when the rule is removed.
  `read` and `star` are only for articles that come after the rule was written.

Press `x` to see what the rules hide: those articles have a `-` in front.

### Mouse

| | |
|---|---|
| Click | select a feed or an article; click it again to open it |
| Click the arrow of a folder | open or close the folder |
| Click a link in an article | pick it for `o` and `y`; click again to open it, or to copy it if there is no browser |
| Right click | back |
| Wheel | scroll what is under the pointer |

A terminal that sends clicks to a program does not select text with them. Hold
`Shift` while you drag to select, or `Option` in iTerm2. Put `mouse = no` in the
configuration file if you would rather have the mouse to yourself. While you type an
address or a search, the mouse belongs to the terminal, so you can paste with it.

### Links over SSH

The reader often runs on a server without a browser, so there are three ways to
get a link to your own machine:

- Links are real hyperlinks (OSC 8). Many terminals, such as Windows Terminal,
  iTerm2, kitty and GNOME Terminal, open them with `Ctrl` or `Cmd` and a click.
  Some of them need `Shift` as well while the [mouse](#mouse) is in use.
- `y` sends the link to the clipboard of your terminal (OSC 52). The terminal has
  to allow it, and tmux needs `set -g set-clipboard on`.
- `o` runs a browser on the machine where dcrss runs. See `browser` below.

### Themes

![The same list in twelve themes](screenshots/themes.png)

| Theme | |
|---|---|
| `default` | the 16 standard colors, so it follows the colors of your terminal |
| `midnight` | dark blue with clear colors |
| `nord`, `gruvbox`, `dracula`, `solarized`, `tokyo-night`, `catppuccin`, `rose-pine` | the well-known palettes |
| `ember` | glowing reds and yellows |
| `paper`, `snow` | light: warm and cool |
| `green`, `amber` | old monitors |
| `contrast` | strong colors on black, the easiest to read |
| `colorblind` | nothing depends on telling red from green |
| `mono` | no colors, only bold, dim and inverse text |
| `terminal` | the 16 colors and the background of your terminal |
| `aurora`, `forest`, `candy`, `lagoon`, `neon`, `fjord`, `harvest` | more colorful ones |
| `slate`, `teletext` | calm grays; bright colors on black, like on an old TV |

Press `t` and go through them with the arrow keys:

- `shared` is the first one, and what dcrss uses if you choose nothing: the theme that
  the dc programs have in common, or `default` if there is none.
- `Enter` keeps the one on the screen for dcrss only, as `theme = nord` in the
  configuration file.
- `s` makes it the shared theme of all dc programs.
- `Esc` brings the old one back.

A new shared theme that is saved in another dc program is taken at once.

`--theme nord` chooses one for one time. All but `default`, `mono` and `terminal` need
a terminal with 256 colors.

### Settings shared by the dc programs

This is optional. All dc programs that know the file `~/.config/dc/config` take their
theme from there. `s` in the choice of themes makes it, or you can write it yourself:

```ini
theme = nord
background = theme   # or terminal: leave the background alone
color = auto         # or none, 16, 256, true
mouse = yes
ascii = no
```

A theme on the command line or in the configuration file of dcrss goes before
it. Your own themes can be in `~/.config/dc/themes/NAME.theme`, with lines such as
`background = #101418`; the names of the colors are in `dckit.h`.

## Configuration

The files are in `~/.config/dcrss` (or `$XDG_CONFIG_HOME/dcrss`), and none of them
is required. The file `rules` is described [above](#rules).

`config` has the settings. [config.example](config.example) lists them all:

```
theme = nord
interval = 60
browser = w3m
```

| Setting | Default | Meaning |
|---|---|---|
| `theme` | `default` | color theme |
| `interval` | `30m` | time between updates, at least `5m`, or `0` = no automatic updates |
| `keep` | `200` | how many articles to keep of each feed |
| `width` | `80` | the longest line of an article |
| `unread_only` | `no` | start with only unread articles shown |
| `load_pages` | `yes` | load the [web page](#full-articles) of an article that has only a summary when it is opened |
| `hyperlinks` | `yes` | make links clickable |
| `mouse` | `yes` | use the mouse |
| `ascii` | `no` | use only ASCII characters |
| `browser` | `$BROWSER` | command for `o`; `%url%` marks the place of the address |

The browser command is not run in a shell, so quotes and pipes do not work in it.
Without one, dcrss uses `xdg-open` if there is a graphical session. Browsers for the
terminal work too, such as `w3m`, or [Chawan](https://chawan.net), which shows images
in terminals that can: `browser = cha -o buffer.images=true %url%`. If the browser
fails at once, its error message stays on the screen until you press a key.

`feeds` has one feed on each line, and after the address a name if you do not like
the one that the feed has. `[Name]` starts a folder, and `every=` sets the update
time:

```
https://lwn.net

[News] every=15m
https://feeds.bbci.co.uk/news/rss.xml BBC

[Comics] every=1d
https://xkcd.com
https://example.com/strips.xml every=6h Strips
```

The keys change this file and keep your comments. After editing it by hand, start
dcrss again.

Articles and what you have read are in `~/.local/share/dcrss` (or
`$XDG_DATA_HOME/dcrss`). Starred articles are kept even after the feed drops them.

### Updates with cron

Several copies of dcrss can run at the same time, for example in two SSH sessions,
and share their articles. You can also leave the updates to cron and only read:

```
*/30 * * * *  dcrss --update 2>/dev/null
```

Then set `interval = 0` in the configuration file: it turns off the automatic
updates of the reader, also of feeds that have a time of their own. `--update` skips
the feeds whose own time has not passed yet, so cron can run as often as the
busiest feed needs. A reader that is open shows the new articles after `r`.

For the status bar of tmux:

```
set -g status-right "#(dcrss --count) unread"
```

## Resource usage

Measured on x86-64 Ubuntu 26.04 (WSL 2) with eleven real feeds, one address that
does not exist, and a 100x30 terminal:

| | |
|---|---|
| CPU and wakeups while waiting for a key | none |
| CPU for updating all feeds | about 50 ms |
| Starting and listing everything | about 3 ms |
| Memory (private) | 4.5 MB (1.1 MB) |
| Scrolling an article by a line | 0.1 ms of CPU, about 3 KB of output |
| Loading the full text of an article | about 20 ms of CPU |
| Program size | 174 KB |

How it gets there:

- The reader sleeps in `ppoll()` until a key is pressed or feeds are due. Feeds
  that are nearly due are updated along with the others, so there are few wakeups.
- Feeds and web pages are loaded and parsed in a child process that exits when it
  is done.
  The memory of TLS and XML goes with it, and a slow server cannot block the
  keyboard.
- Servers are asked only for changes (`ETag`, `Last-Modified`), and responses are
  compressed. A response that is the same as the last one is not parsed again, and
  nothing is written to the disk if the articles are the same.
- Feed files are mapped to memory. Texts are read from the disk only when shown,
  and marking an article as read changes one word of the file.
- Articles are checked against the rules once, when they come or when the rules
  change.
- Only the screen rows that changed are sent, in a single write.

## Safety

Feeds are data from strangers, so:

- Control characters never reach the terminal, whether they are in the feed as
  such or as entities. Characters that reorder or hide text are dropped too.
- Certificates are checked, and a feed cannot redirect from https to http.
- Only http and https addresses are used, and links are never opened by
  themselves. Web pages are loaded without cookies, and no scripts are run.
- The size of responses is limited, also after decompression.
- Images, scripts and trackers are not loaded. Images show their description.

## Limits

- Feeds that need a password are not supported, nor is JSON Feed.
- Web pages are loaded one at a time, only for the article that you open, never in
  the background for the others.

## Terminal notes

dcrss uses UTF-8 unless the locale names another character set. This is on
purpose: servers often have no locale set for SSH sessions although the terminal
at the other end uses UTF-8. If you see garbage, use `--ascii`.

The feed list and the articles are side by side when the terminal has at least 76
columns, and one at a time in a narrower one.

The terminal is asked only for clicks and the wheel, not for movements, so moving
the mouse does not wake up dcrss or use the network.

## Tests

`make test` needs Python 3. It runs dcrss against a local web server and checks
everything that it sends to the terminal. `make debug test` does the same with the
address and undefined behaviour sanitizers.

### Optional: libraries for the debug build

**You can skip this.** Building with `make`, installing and using dcrss do not need it.
Only `make debug`, a build for developers, uses AddressSanitizer and
UndefinedBehaviorSanitizer, which look for memory errors. If the linker then says
`cannot find libasan.so`, install them:

| System | Command |
|---|---|
| Fedora, RHEL, Rocky, Alma | `sudo dnf install libasan libubsan` |
| Debian, Ubuntu | `sudo apt install build-essential`, which has them |

## License

[MIT](LICENSE)
