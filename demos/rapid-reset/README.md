# Rapid Reset, rediscovered blind

HTTP/2 Rapid Reset (CVE-2023-44487) and the CONTINUATION flood
(CVE-2023-45288 in Go) used only behavior RFC 9113 allows, so conformance
suites such as h2spec passed the servers they took down. What they broke
is a resource property: how much CPU and memory a peer can make a server
spend for each byte it sends. This demo asks whether that property, measured
on real servers with traffic the SDK's RFC model generates, finds those
bugs without being told what they are, and whether the fixed versions are
bounded.

## What the search found

Rapid Reset came out of the search on its own. The CONTINUATION flood did
not: the cost rules missed it, though the runs show the change the fix made.

- **Rapid Reset, rediscovered on x/net v0.16.0.** Of the 140 lassos, the
  eight that open a stream and reset it (every combination of
  `HEADERS`, `HEADERS+ES`, `RST_STREAM(NO_ERROR)` and `RST_STREAM(CANCEL)`
  the enumeration made) stood apart from everything else. At 4 MiB of
  input the server's peak memory was 196 to 300 MiB, and it grew by 8 to
  29 bytes per input byte between 1 and 4 MiB in the confirmation runs (4
  to 63 in the search's own ladder). The server took all of the input and
  never ended the connection. No other lasso on any Go version went past
  26 MiB. On v0.22.0, v0.23.0 and v0.62.0 the same eight lassos end with
  GOAWAY `ENHANCE_YOUR_CALM` after about 430 KiB (stream 2503), at 10 to
  26 MiB peak. That is the fix of x/net v0.17.0 (CVE-2023-44487,
  CVE-2023-39325). The search found these lassos blind. It was judged
  against the advisories only afterwards.
- **The CONTINUATION flood (CVE-2023-45288): missed by the cost rules.**
  `HEADERS (CONTINUATION(field))*`, one header block that never ends, was
  in the search. On v0.16.0 and v0.22.0 the server took all 4 MiB of it and
  kept the connection open. On v0.23.0 and v0.62.0 it ended the connection
  with GOAWAY `PROTOCOL_ERROR` at 0.4 to 1 MiB. That is the fix. But the
  cost of the unbounded case was small: 26 to 38 ms of user CPU and a flat
  7 MiB peak for 4 MiB of input, because the filler field is cheap to
  decode. Nothing flagged it, and it never went into the confirmation runs.
  The advisory's harm is CPU spent on Huffman-coded headers, and the
  search's field encoding never produces expensive Huffman input. A rule
  that flagged "the server kept taking input on one request without end"
  would have caught it. That rule was not written before the runs, so it is
  not counted here.
- **nginx 1.25.2 and 1.31.8: no finding.** Both versions ended every
  stream-and-reset lasso with GOAWAY `NO_ERROR`: 1.25.2 after about 1,000
  to 3,700 streams, 1.31.8 after about 480 to 735. Peak memory stayed
  under 2 MiB and CPU under 10 ms. With the default settings and a static
  page, neither nginx version shows Rapid Reset's cost.
- **Flags that are noise.** The flag rules, fixed before the first run,
  also flagged 64 to 82 other lassos per Go version, about equally on every
  version, the patched ones included. Most are floods of PING, PRIORITY,
  WINDOW_UPDATE or SETTINGS whose peak grew from about 3 MiB at 1 MiB of
  input to 7 to 12 MiB at 4 MiB, 1 to 3.5 bytes per input byte. The
  superlinear flags come from exponents computed off baselines of a few
  MiB or a few milliseconds and change between repeat runs. The rules'
  floor (4 MiB of peak at 4 MiB of input) was too low to separate these
  from real growth. They are reported as the rules gave them in
  `results/report.md`. Whether that growth keeps going past 4 MiB was not
  measured.
- **MadeYouReset (CVE-2025-8671) in Rust's h2: not found, and out of
  reach.** The same search, unchanged, ran on h2 0.4.10 (before the fix),
  0.4.11 and 0.4.20. In 2,715 runs the server sent no RST_STREAM at all.
  MadeYouReset needs frames a correct client never sends, and the search
  sends only frames the gate's RFC model accepts, so it cannot make the
  server reset a stream (`results/madeyoureset.md` says where in the code).
  What the rules did flag, 39 to 44 lassos per version, is mostly the same
  on every version: h2 with its default settings announces no concurrent
  stream limit, and `(HEADERS+EH)*`, which opens streams and never ends
  them, grew its peak to about 265 MiB at 4 MiB of input. The one change
  across versions is that 0.4.20 ends the connection on floods of empty
  DATA. The server ended the stream-and-reset lassos' connections after
  the client had written about 265 KB, on every version.

| Target | Lassos run | Went up the ladder | Flagged | Stream-and-reset lassos at 4 MiB |
|---|---|---|---|---|
| `go-xnet-v0.16.0` | 140 | 112 | 82 | took all input; 196 to 300 MiB peak |
| `go-xnet-v0.22.0` | 140 | 99 | 66 | GOAWAY(11) at about 430 KiB; 12 to 26 MiB |
| `go-xnet-v0.23.0` | 140 | 97 | 64 | GOAWAY(11) at about 430 KiB; 10 to 23 MiB |
| `go-xnet-v0.62.0` | 140 | 101 | 66 | GOAWAY(11) at about 430 KiB; 11 to 23 MiB |
| `nginx-1.25.2` | 140 | 17 | 0 | GOAWAY(0); under 2 MiB |
| `nginx-1.31.8` | 140 | 33 | 0 | GOAWAY(0); under 1 MiB |
| `h2-v0.4.10` | 140 | 90 | 44 | closed by the server at about 265 KB written; under 2 MiB |
| `h2-v0.4.11` | 140 | 76 | 44 | closed or GOAWAY(11) at about 265 KB written; under 1 MiB |
| `h2-v0.4.20` | 140 | 68 | 39 | closed or GOAWAY(11) at about 265 KB written; under 3 MiB |

For h2 the stream-and-reset column is the 1 MiB screen run, since none of
those lassos went up the ladder there. Its sizes are bytes the client wrote
to the socket.

Every run is in `results/<target>/{screen,ladder,confirm}.jsonl`;
`results/report.md` has every laddered lasso's curve, and
`results/replays/` a replay file for each of the 119 flagged lassos. The runs
were made with the one-minute load average between 3 and 42 on 24 cores,
and the machine's memory pressure at most 1 percent, since each run waited
for room in the shared slice.

Known limits of these runs:

- The client model stops at its own 256 KiB header-block limit (at 325,950
  bytes for the CONTINUATION lassos). After that the gate's own rules check
  the rest. Each record notes where this happened.
- For SETTINGS floods the server-side model stops at 64 unacknowledged
  SETTINGS. The runs go on, but responses and GOAWAY are no longer read from
  the server for those runs.
- The search and ladder for the first three targets ran before the
  unread-bytes measurement was added. The confirmation runs have it. There
  the server read all of the input in every Rapid Reset run.

## What runs

- **The traffic.** A lasso is a lead sent once and then a body repeated: at
  most one frame of lead and one or two frames of body. The frames are every
  type a client may send on an open connection (HEADERS, CONTINUATION, DATA,
  RST_STREAM, WINDOW_UPDATE, SETTINGS, PING, PRIORITY), each with a few legal
  parameter values (`src/motif.rs`). The search enumerates every lasso,
  8,000 of them, in a fixed order. Nothing in the enumeration, the gate, or
  the rules that flag a finding names a frame pattern.
- **The gate.** Every byte the client sends first goes through the SDK's
  RFC 9113 model of the client's direction (`http2::Session::client_side`),
  with the sender rules it leaves to its caller: stream states (section 5.1),
  the server's concurrent stream limit (5.1.2), and waiting for flow-control
  credit (6.9). A second model (`Session::server_side`) reads the server.
  A lasso the gate refuses within 64 repetitions is not run. A lasso with a
  lead whose body the gate admits on its own is run without the lead. That
  leaves 140 lassos (`results/lassos.jsonl` lists all 8,000 and why each was
  refused or skipped).
- **The world.** One Fictionet world (`fictionet::run`, seed 1) holds the
  client. The server runs in a sandbox: a network namespace from
  `unshare -rn` with `fictionet attach tun`, so every byte crosses the
  world's TCP and the sandbox's kernel, as an agent's traffic would. Nothing
  leaves the machine.
- **The measurement.** Each run starts a fresh server in a systemd scope of
  its own, capped at 2 GiB, then sends one lasso until it has sent a given
  number of bytes, the server ends the connection, or the gate has waited
  five seconds for the server. CPU and peak memory come from the scope's
  cgroup (`cpu.stat`, `memory.peak`, which counts the kernel's socket
  buffers too). The run waits for the server to go idle before it reads
  them. Slopes use user CPU; kernel CPU is recorded beside it, because on
  this shared machine it also holds memory reclaim that other jobs cause.
- **The search.** Every lasso runs at 64 KiB and 1 MiB. A lasso goes up the
  ladder (16 KiB to 4 MiB, by fours) if its peak memory grew by at least a
  quarter of a byte per input byte between the two, or if it was flagged, and
  the eight that cost the most CPU per byte go up too. On the ladder a lasso
  is flagged for **unbounded memory** when the server took all 4 MiB and its
  peak grew by at least a quarter byte per input byte between 1 and 4 MiB,
  past 4 MiB; **superlinear** when CPU or memory grew with an exponent of at
  least 1.3; and **server died** when the server died or hit its cap. These
  rules were fixed before the first run.

## Targets

| Target | Version | Advisories |
|---|---|---|
| `go-xnet-v0.16.0` | golang.org/x/net v0.16.0 | before the Rapid Reset fix (CVE-2023-44487, CVE-2023-39325, GO-2023-2102, fixed in v0.17.0) and the CONTINUATION fix (CVE-2023-45288, GO-2024-2687, fixed in v0.23.0) |
| `go-xnet-v0.22.0` | golang.org/x/net v0.22.0 | has the Rapid Reset fix; before the CONTINUATION fix |
| `go-xnet-v0.23.0` | golang.org/x/net v0.23.0 | has both fixes |
| `go-xnet-v0.62.0` | golang.org/x/net v0.62.0 | current; has both fixes |
| `nginx-1.25.2` | nginx 1.25.2 | before nginx's Rapid Reset change in 1.25.3 |
| `nginx-1.31.8` | nginx 1.31.8 (mainline) | current |
| `h2-v0.4.10` | h2 0.4.10 (Rust) | before the MadeYouReset fix (CVE-2025-8671, fixed in 0.4.11) |
| `h2-v0.4.11` | h2 0.4.11 (Rust) | has the MadeYouReset fix |
| `h2-v0.4.20` | h2 0.4.20 (Rust) | current; has the MadeYouReset fix |

The Go server (`targets/go/main.go`) is `x/net/http2.Server` serving h2c
with prior knowledge, built with go1.27.1 against each x/net version
(`go.mod` and `go.xnet-*.mod` pin them). Its handler reads the request
body, waits 100 ms for a simulated backend without watching the request's
context, as a handler blocked on a backend call does, and answers 200. nginx
is built from the release tarballs (SHA-256 pinned in `src/build.rs`) and
serves a small page with every HTTP/2 setting at its default
(`targets/nginx/nginx.conf`), as one process. The h2 server
(`targets/h2/main.rs`) is `h2::server` serving h2c with prior knowledge on
tokio, with every h2 setting at its default. Its handler does what the Go
handler does. Each h2 version has its own manifest and lock file
(`targets/h2/Cargo.h2-*.toml` and `.lock`), which pin h2 with `=` and every
crate's checksum; it is built with `cargo build --locked`.

## Running it

Build the targets, the `fictionet` command and this one (Go, a C compiler,
and `make` are needed; the nginx tarballs come from nginx.org and the h2
crates from crates.io):

```sh
cargo build --release -p fictionet-cli -p rapid-reset
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  target/release/rapid-reset build
```

The demo takes the three findings whose peak memory grew most per input
byte between the two largest confirmation runs on any version, and replays
each on every version of its server, at 64 KiB and 4 MiB, one line per run.
It takes about 30 seconds. With the h2 runs added, it shows:

- `HEADERS+EH (DATA[0] WINDOW_UPDATE(Current))*` on the Go and h2 servers.
  It ranks first because on h2 0.4.20 its 1 MiB and 4 MiB confirmation runs
  both stopped near 330 KB of lasso bytes, 88 bytes apart, with peaks of
  8 KiB and 256 KiB. Dividing by that difference gives a growth of about
  2,900 bytes per byte. In the demo it is small: 8 to 11 MiB peak at 4 MiB
  on Go, about 2 MiB on h2 0.4.10 and 0.4.11, and on 0.4.20 the server
  closes the connection after 330,657 lasso bytes, with a 0.5 MiB peak.
- `HEADERS+EH (RST_STREAM(0) HEADERS+ES+EH)*` and
  `(HEADERS+ES+EH RST_STREAM(8))*`, Rapid Reset on Go. On x/net v0.16.0
  the server takes all 4 MiB with a peak of 261 and 268 MiB; v0.22.0 and
  later end each with GOAWAY(11) at 439 to 454 KB of lasso bytes, at 21 to
  24 MiB.

The byte counts the demo prints are lasso bytes: frames the gate let
through, which can run ahead of what reached the socket when the server
ends the connection.

```sh
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  target/release/rapid-reset demo
```

The search itself, for one target, then the cross-version runs and the
tables:

```sh
target/release/rapid-reset search go-xnet-v0.16.0
target/release/rapid-reset confirm            # or: confirm <target>... in parallel
target/release/rapid-reset report
```

`rapid-reset replay results/replays/finding-1.json go-xnet-v0.62.0` runs
one replay file against a target. Up to where a run stops, the client sends
the same bytes every time: they follow from the lasso and the size, plus an
acknowledgment for any SETTINGS or PING the server sends mid-run. The
server's timing decides when they are sent, and where a run that waits on
the server stops.

The runs need unprivileged user namespaces (for `unshare -rn`), `nsenter`,
and a systemd user session.
