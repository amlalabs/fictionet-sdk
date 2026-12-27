# difftest

Differential tests of Fictionet's link, IP, TCP and UDP layers, and of its
DHCP and DNS clients, through `fictionet-net`.
Every scenario runs Fictionet against a peer and runs smoltcp 0.14 the same
way, so a failure only Fictionet shows is Fictionet's.

```
cargo xtask difftest                 # everything (about 4 minutes)
cargo xtask difftest --sim-only      # in-process only (under a minute)
cargo xtask difftest --part tcp --only duplex --verbose
```

## The peers

- **Linux, in a QEMU guest.** The guest boots the host's own kernel
  (`/boot/vmlinuz-linux`, or `--kernel`) with an initramfs the harness writes:
  the guest program (`guest/`, built for `x86_64-unknown-linux-musl`) as
  `/init`, and the virtio network driver from `/lib/modules/<release>` (none
  for a kernel with no modules there, built with virtio_net =y). The
  guest's network card is joined to the harness by Unix datagram sockets, one
  Ethernet frame per datagram (QEMU's `-netdev dgram`): the guest's kernel
  talks only to the stack under test, nothing touches the host's network, and
  no raw sockets, taps or privileges are needed (only `/dev/kvm`). The harness
  drives the guest's sockets through a virtio serial port (`tcp listen`,
  `tcp connect`, `udp ...`, `sysctl`, `mtu`). Runs are in real time.
- **smoltcp or Fictionet, in-process**, on a simulated clock: each stack is
  polled exactly when its `poll_at` asks, so a run is deterministic and fast,
  and a stall that `poll_at` hides shows (`--tick-us N` polls at least every N
  µs to tell such a stall from a stuck connection; `--one-frame-per-poll`
  polls after each frame to tell a burst problem).

smoltcp is 0.14.0 from crates.io, the release the benches use. With
`--features smoltcp-main` (or `cargo xtask difftest --smoltcp-main`) it is
smoltcp's main branch at the commit `Cargo.toml` pins instead; the run's
first line on stderr names which.

Between the two runs an emulated link: a delay, and loss, duplication and
reordering drawn from a seed (`--seed`, `--seeds`: in-process runs repeat over
that many seeds), plus drops aimed at chosen segments (the first SYN, the
second data segment, ...).

## lwIP (feature `lwip`, off by default)

With `--features lwip`, lwIP runs as a third stack: its raw callback
API (`NO_SYS=1`) behind the shim in `lwip/`, built by `build.rs` from the
source tree `LWIP_SRC` names: upstream master at
a33328d0ee94ad4d4656dcf80cc60b83cba941e2 (2026-11-26) of
https://git.savannah.nongnu.org/git/lwip.git, since the last release
(`STABLE-2_2_1_RELEASE`, 2025-02-05) is older and lacks later TCP fixes. It adds the columns
`lwip>linux`, `lwip>ours`, `lwip>smol` (lwIP under test) and `ours>lwip`,
`smol>lwip` (lwIP as the peer); the probes and settings run on it too.

```
LWIP_SRC=/path/to/lwip-master-a33328d0ee cargo run --release -p fictionet-difftest \
  --features lwip --bin difftest -- --sim-only
```

lwIP keeps its state in globals, some of which `lwip_init` does not reset,
so it is built into a shared library that each host loads afresh: one lwIP
host exists at a time (each host waits its turn, and a test that makes one
runs in a process of its own), no run has lwIP on both ends, and no run
sees the ones before it. The library is loaded with
`dlopen`, so the feature builds on Unix targets (Linux and the other ELF
systems, and macOS) and not on Windows. What lwIP fixes at build time
for every connection (`lwip/lwipopts.h`) is not set per socket: the receive
window, timestamps, delayed ACKs, the congestion controller. lwIP has no
user timeout.

lwIP is built with its assertions on (`LWIP_ASSERT`): a failed one prints
`lwIP assertion "..." failed at FILE:LINE` and aborts the process. With
`--features lwip-noassert` (it implies `lwip`) lwIP is built with
`LWIP_NOASSERT`, the checks compiled out, as in a release build of a
product: the run goes on past the point where the check would have failed.

## FreeRTOS-Plus-TCP (feature `freertos`, off by default)

With `--features freertos`, FreeRTOS-Plus-TCP 4.4.2 runs as another stack on
the FreeRTOS kernel 11.1.0 (the kernel it pins), built by `build.rs` from the
release directories `FREERTOS_TCP_SRC` and `FREERTOS_KERNEL_SRC` name (the
`V4.4.2` tag of https://github.com/FreeRTOS/FreeRTOS-Plus-TCP and the
`V11.1.0` tag of https://github.com/FreeRTOS/FreeRTOS-Kernel). The port in
`freertos/` runs the kernel's tasks (the IP task, an application task that
makes the socket calls, the idle task) as coroutines in one thread, with the
tick moved by the harness; the shim behind `src/freertos.rs` is the network
interface and the socket calls. It adds the columns `freertos>ours`,
`freertos>smol` (and `freertos>lwip` with the `lwip` feature too) with
FreeRTOS under test, and `ours>freertos`, `smol>freertos` with FreeRTOS as the
peer; the probes, the settings sweep and the in-process net cases run on it.

```
FREERTOS_TCP_SRC=/path/to/FreeRTOS-Plus-TCP-4.4.2 \
FREERTOS_KERNEL_SRC=/path/to/FreeRTOS-Kernel-11.1.0 \
  cargo run --release -p fictionet-difftest --features freertos \
  --bin difftest -- --sim-only
```

The kernel and the stack keep their state in globals, so they are built into
a shared library that each host loads afresh (with `dlopen`, so on Unix
targets only): one FreeRTOS host exists at a time, and no run has FreeRTOS on
both ends. FreeRTOS-Plus-TCP fixes at build
time, for every socket, what the harness sets per socket elsewhere
(`freertos/FreeRTOSIPConfig.h`): Nagle, timestamps, delayed ACKs, the
congestion controller, keep-alive (off) and the hop limit. It has no user
timeout and no ABORT (closing a socket frees it without a RST). Its DHCP and
DNS clients are not built.

## rattle-network (feature `rattle`, off by default)

With `--features rattle`, rattle-network 0.3.0
(https://github.com/roflcopterpanda/rattle-network, commit f451d21), a stack
written and proved in Rattle, runs as another stack, through its C interface
(`ffi/include/rattle_network.h`), which does no I/O. `RATTLE_NETWORK_DIR`
names the directory of the built `librattle_network.so` (its README says how
to build it: it needs Rattle's compiler and x86-64 Linux with AVX2). The
programs are linked to the library and look for it in that directory when they
run. It adds the columns `rattle>ours`, `rattle>smol`, `ours>rattle` and
`smol>rattle`, and takes part in the probes, `send`, the settings sweep, the
in-process net cases and `dst`.

```
RATTLE_NETWORK_DIR=/path/to/directory cargo run --release -p fictionet-difftest \
  --features rattle --bin difftest -- --sim-only
```

The library is somebody else's native code in this process: run it as a user
without rights, with no network and no secrets in reach, such as with
`bwrap --unshare-all --clearenv` and only `/usr`, the library and `--out`
bound.

A run repeats exactly. The library asks the system for no random numbers: all
of them come from the four keys in its settings, which the harness draws from
the host's seed. A stack is all behind its pointer, so any number of hosts run
at once, on both ends too.

What it cannot do, and how that shows:

- The settings of TCP (timestamps, Nagle, delayed ACKs, CUBIC or `NewReno`,
  keep-alive, user timeout) are the stack's, for all its connections. A host
  takes them from its sockets when they all ask for the same (in `dst`, else
  the defaults), and a change on an open socket is refused.
- The two buffers of a connection have one size: here the receive buffer's, so
  a `send` case with a larger send buffer has 65535 octets.
- TCP always goes with a hop limit of 64: the rows of `configs` with another
  one hold it to 64 and carry the note `not-applicable`.
- No device MTU under 1280 octets, for IPv4 either: it sits out the `dst` seeds
  that have one, and the run says how many.
- No path MTU discovery: it ignores Packet Too Big (`packet-too-big-ignored`),
  so a connection over a path that gets smaller hangs.
- TCP is not taken from IPv6 packets with extension headers, nor is a packet
  put together from very many small fragments (`no-connection`, `ack-delay`,
  `udp-delivery` and others in `dst`).
- No DHCP or DNS client.

It starts at the initial window of RFC 6928 (10 segments), as Linux does. The
table holds a stack under test to RFC 5681's, so most rows in which it sends
data fail on `rattle>ours` and `rattle>smol` with `initial-window` and
`initial-window-segments`; `dst` lists that window as allowed. Where segments
of it are lost, `dst` can still report it: the judge also counts what goes on
the duplicate ACKs before the first ACK of new data.

## The parts (`--part`)

- `tcp`: TCP scenarios, each a pair of applications (sink, source, duplex,
  echo, reset, hold the window shut, half-close, idle) and what must come out:
  handshakes both ways and with lost SYN, SYN-ACK and ACK, options both ways
  (timestamps, SACK and window scaling off on Linux, MSS 536), bulk both ways
  with loss, reordering and duplication, gaps, IPv4 and IPv6, small and large
  buffers, zero windows (also held 10 s, both ways), many small writes with
  Nagle on and off, half-close both ways (also through loss), simultaneous
  close, TIME-WAIT,
  lost FINs, resets every way, RTO backoff, keep-alives (and a dead peer), the
  user timeout, and 20 short connections in a row on one stack both ways.
- `probes`: crafted segments, as packetdrill sends them: RST in and out of
  the window and exact, SYN in ESTABLISHED, data right of the window, old
  duplicates, ACK of unsent data and too-old ACKs, no ACK bit, bad checksum,
  segments to closed and listening ports, SYN-RECEIVED and SYN-SENT with bad
  ACKs and resets, simultaneous open, TIME-WAIT's FIN, a zero-window probe,
  and pure ACKs out of sequence into a zero receive window (answered with
  an ACK, though the zero-window allowance takes their ACK field).
  Each step names the RFC 9293 (and RFC 5961) answer and runs against
  Fictionet, smoltcp and Linux (column `linux`).
- `send`: the sending path, from a crafted receiver. The stack under test
  connects to the harness and sends a stream; the harness plays the
  receiver segment by segment (`src/sendcases.rs`): MSS 1, 20, 536, 999,
  1220 and 9000, window scale 0, 7 and 14 (a window just under 2^30), SACK
  and timestamps; it loses chosen segments and takes others only in part,
  shrinks its window, shuts it (for up to 40 s, and from the SYN,ACK),
  loses a window update, repeats the stale window update of a segment
  below SND.WL1, sends window updates alone, duplicate ACK storms,
  partial, reordered and impossible ACKs, reneges on SACKed data, goes
  dark, loses the FIN, closes at once with the stack, offers a 100-octet
  window (sender SWS avoidance), shuts its window in the middle of timeout
  recovery (and opens it again: the octet the probes carried left to the
  retransmission timer is the note `probe-octet`, which the RFC allows),
  loses the stack's first SYN or its own first SYN,ACK (one segment until
  the first ACK of data), and loses three to five segments of one window
  without SACK, with ACKs sent once and twice (`NewReno`: each partial ACK
  repairs the next hole, and new data stays within the cwnd RFC 5681 3.2
  and RFC 6582 3.2 give, replayed from the wire). With ECN asked for
  (Linux is set to ask; the in-process stacks here cannot, so these cases
  note `not-exercised` there) the harness marks ECN-Echo on every ACK
  after a loss (a partial ACK with ECE still deflates cwnd), and sends a
  CE-marked data segment without ACK, which must set no ECN-Echo, then one
  with ACK, which must. Cases with Nagle and small writes, a full send
  buffer, writes during recovery, a pause (the restart window), an ISS
  just below 2^32 (found by host seed), and random receivers (losses, ACK
  losses, and a "chaos" receiver that does all of the above at random) run
  over `--seeds` seeds. Each case checks that the stream arrives whole,
  its own RFC requirement, and every monitor rule. They run on each
  in-process stack and on Linux (column `linux`). Every case runs by
  default, including those that find a bug not fixed yet.
- `configs`: every socket setting, not one default: buffers (1024 to 1 MiB),
  timestamps, Nagle, delayed ACK (default, off, 200 ms), Reno and CUBIC,
  keep-alives, hop limit, IPv4 and IPv6. In-process the full product (768
  combinations) on four traffic scenarios; against Linux a pairwise-covering
  set, each with different Linux settings. Only failing rows are printed.
- `net`: UDP both ways (with fragments that reassemble to 1500 octets), UDP to
  a closed port (ICMP port unreachable), ICMP echo (with fragments), ARP and
  ND toward a host that never answers (no flooding), a UDP socket closed
  with a datagram waiting for its neighbor and its port bound again
  (`udp-close`, Fictionet and Linux each on their own), a datagram read into
  too short a buffer (`udp-short-buffer`: Linux cuts it short and loses the
  rest, Fictionet refuses the read and keeps it, a difference on purpose,
  since a call that fails changes nothing), a TCP connection read only
  after both sides closed or after a reset (`tcp-read-after`: the octets
  first; then Linux gives a reset once and 0 after it, Fictionet the same
  end every time), the DHCP client against
  QEMU's user-mode DHCP server, and the DNS client through QEMU's DNS
  forwarder, judged by the response on the wire (needs network access).

- `router`: Fictionet's router (`crates/router/`) against Linux as a router. Both
  stand between the same two Ethernet links, with the same addresses, routes
  and hosts, get the same packets, and must send the same frames. The packets
  are cases written by hand (`src/router/cases.rs`: hop counts, no route, no
  answer, fragments, Packet Too Big, Redirect, IPv4 options, source routes,
  extension headers, addresses no router forwards, broadcast, ARP, Neighbor
  Discovery, damaged headers) and 200 more for each seed. A difference that
  is written down in `rfc/router/DEVIATIONS.md` is counted under its reason
  (`src/router/allowed.rs`); any other fails the part. `--linux-jobs N` runs N
  guests at once, and `--kernel` picks the Linux to compare with.

- `dst` (not in the default set): deterministic simulation. Each seed
  generates a whole scenario (`src/dst/plan.rs`): up to six TCP
  connections over IPv4 and IPv6, opened actively, passively,
  simultaneously or to a closed port at random times; a script of
  application calls for each (writes, read pauses and read sizes, CLOSE,
  ABORT, and every socket setting: Nagle, keep-alive, user timeout,
  delayed ACK, hop limit, congestion control, the timestamp clock), each
  at a time or on entering a state, the handshake included; a link with
  loss, duplication, jitter, held frames, outages, MTU drops (Packet Too
  Big, or a router's fragments without DF), SYN options a middlebox
  strips from one side's SYN (timestamps, window scale, SACK-permitted);
  forged RSTs (exact, in the window, outside it), SYNs and ACKs of unsent
  data, replays of old segments, ICMP errors (unreachable by code, Packet
  Too Big, time exceeded, parameter problem, source quench); UDP
  datagrams of every size and checksum (right, wrong, zero, ones for a
  zero sum) to open and closed ports, whole or in fragments (out of
  order, duplicated, missing, overlapping with the same or other octets,
  late past the reassembly timeout, of odd length), and datagrams the
  stack sends. The peer's applications are the guest's modes, so the same
  seed runs on Linux. Each seed runs every in-process stack as the stack
  under test against one peer the seed draws (Fictionet, smoltcp, or lwIP,
  gVisor or rattle-network with its feature), and one seed in `--linux-every` (300 by default) is
  drawn with short real-time scripts and runs against Linux too.
  Every run is judged (`src/dst/judge.rs`): every octet read is the
  stream's, the right ends, no hang (a run still moving data at the limit
  is reported apart as slow), no busy poll, every `monitor.rs` rule, the
  octets on the wire against the stream, Packet Too Big obeyed, and what
  UDP must, must not or may deliver (RFC 768, 791, 1122, 4862, 5722,
  8200). What the scenario lets end otherwise (an abort, a forged RST, a
  hard ICMP error, a closed port, crossing SYNs, a user timeout under
  loss) is named with the RFC text that allows it; octets acknowledged
  and never given to the application have no such excuse (`acked-unread`). A failure the run cannot attribute is put on the stack under test
  when another stack against the same peer passes, and on the peer when
  every one fails or the peer broke a MUST; differences the RFC allows are
  listed by their rule. `--seed S --seeds 1` replays one seed with every
  run's outcome (`--verbose` adds the frames; `DST_DELIVERED=1` adds when
  each was delivered); `--shrink` reduces each distinct finding's first
  seed to a minimal scenario, printed with the `--path` that replays it.
  Against Linux, `--linux-jobs N` runs N guests per stack under test at
  once, each in its own folder under `--out` (a guest's sockets are
  there, so guests never share one), the seeds dealt among them;
  `--linux-fresh` boots a new guest for every seed, so what one seed
  leaves in the guest (sockets still retransmitting, reassembly queues,
  route MTUs) does not reach the next. A panic is printed to stderr
  as it happens (`RUST_BACKTRACE=1` adds the backtrace) and becomes a
  finding against the stack whose call panicked. `DST_PEER=ours|smol|lwip|gvisor|rattle` makes
  every seed's in-process peer that stack instead of the drawn one (the
  draw depends on the features built in), so a seed's scenario can be
  replayed against each peer.
  Against Linux, `--kernel` may name a folder of kernel packages: the seeds
  go over all of them, and each seed sets its guest up its own way (sysctls,
  route settings, socket options; `src/linux_setup.rs`). `--linux-setup
  "cc=bbr sack=0"` gives that by hand, `plain` leaves the guest as it
  starts. `--seed-list N,N,..` runs those seeds. `--plans late-reader` runs
  peers that read late, `two-falls` a path whose MTU falls twice.
  `--ours` ends with one line per finding per run (`EACH`), `dst-runs.tsv`
  has a line per run (seed, pairing, frames, octets, kernel, setup, how it
  ended), and the frames of a run against Linux with a finding that may be
  ours are kept in `frames` (one put on the guest alone keeps its line, not
  its frames). A run that reaches a cap on its work ends there as the finding
  `stopped-at-cap`.
  With the `trace` feature, Fictionet's hosts are recorded for the clause
  checker as `difftest.dst.<pairing>.seed<S>.<side>`.

  ```
  cargo xtask difftest --part dst --seeds 100000 [--seed S] [--shrink]
  cargo run --release -p fictionet-difftest --bin difftest -- --sim-only \
    --part dst --seed 441 --seeds 1 --verbose
  ```

- `long` runs two Fictionet hosts for 3 to 30 simulated minutes each seed:
  several flows on one path, a clock that wraps, a stranger's flood. No flow
  may stand still for 5 s (`long-silence`), and every octet is compared. A
  silence after a host used every IPv4 Identification is
  `long-silence-identifications`; one of UDP datagrams longer than the path,
  whose program was not told, is `long-silence-udp-over-path`.
- `--every-setting` makes `configs` run every combination of settings
  against Linux, with each of Linux's own settings.

## The verdict

A run passes when the outcome is right (every octet once and in order, the
right ends and errors, no hang and no busy poll) and the stack under test
broke none of the rules `monitor.rs` checks on every frame it sent:
checksums, MSS only on SYN, the peer's MSS, data within the peer's window,
TCP options only as negotiated, ACKs that never go backward or acknowledge
what never arrived, TSecr echoing a real TSval, ACKs within 0.5 s, nothing
after FIN, retransmission and zero-window probe backoff, sequence numbers
that never skip octets that were never sent, no new data past the window
the peer gave last (`window-now`, RFC 9293 3.8.6 SHLD-15), the initial
window (RFC 5681 3.1: at most 2, 3 or 4 segments by SMSS,
`initial-window-segments`, and that many SMSS octets, `initial-window`;
one segment after a side sent its SYN or SYN,ACK again,
`initial-window-syn-lost`) and
one segment after a retransmission timeout (`loss-window`, RFC 5681 3.1).
The sender's SMSS is known when its largest segment equals the peer's MSS;
otherwise it lies between the two, only what no SMSS there allows is a
rule, and what only the peer's MSS would forbid is the note
`initial-window-unknown-smss`. The loss window is a rule when the wire
identifies the timer (nothing delivered to the sender since the resent
segment first went, and data past it sent); a resend only the 50 ms
heuristic takes for the timer's is the note `loss-window-inferred`.
"note" marks what the RFC allows but differs from Linux (a FIN held back
an RTO, a slow but moving run), what the wire cannot settle, or what a
case could not exercise on a stack (`not-exercised`). Failed runs print their
frames and leave a pcap in `target/difftest/pcap/` (`difftest --read-pcap FILE`
prints one).

## Optional packetdrill adapter

`cargo run -p fictionet-difftest --features packetdrill --bin packetdrill --
fictionet FILE.pkt` parses a small declarative subset and drives the existing
in-process `Stack` adapter. Replace `fictionet` with `smoltcp` for comparison,
or `lwip` when the existing `lwip` feature and `LWIP_SRC` are supplied.
The feature is off by default. No upstream command, embedded code, or shell
setup is executed. Unsupported input reports its original line and exits with
status 2; a failed assertion exits with status 1.

The current subset covers a single IPv4 TCP connect and close,
relative sequence numbers, exact microsecond event times, incoming TCP packets,
and outgoing flags, sequence, ACK, window, length and options assertions. Only
an explicit `<...>` ignores outgoing options. Checksums and the IP envelope are
checked. Unconsumed TCP output fails the run, including output emitted before
its expected time. Blocking connect has an explicit completion interval and
succeeds only after the real stack reaches ESTABLISHED within it. The exact
1000-byte write used below is supported. Other blocking calls, payload syscalls,
multiple descriptors and kernel-specific setup are unsupported.
Initial outgoing timestamps are normalized to script space, as upstream does.
Timestamp echo mapping and upstream timing tolerances are unsupported; event
times and subsequent timestamp deltas are exact.

For the Google packetdrill `gtests/net/tcp/close/close-on-syn-sent.pkt` at
`15ab46aedd01a5e664ec5cfb2b1888328cdd3901` and Linux v6.18
`tools/testing/selftests/net/packetdrill/tcp_close_close-on-syn-sent.pkt` at
`7d0a66e4bb9081d75c82ec4957c50034cb0ea449`, use
`--audited-syn-close` before the paths. This is an audited port, not execution
of the original Linux defaults. It replaces exactly one recognized defaults
command with explicit socket settings, requires the original seven-operation
0/100 ms timeline, and preserves every socket and packet assertion. Timestamps
are enabled and Fictionet uses CUBIC. SYN options are explicitly wildcarded by
the original scripts. The scripts send no payload and finish before the initial
retransmission timeout, so congestion recovery, buffer autotuning and other
Linux baseline settings are outside the asserted behavior. Smoltcp's adapter
has no congestion controller. This audit does not authorize replacing defaults
for another timeline: all other shell setup remains unsupported.

`--audited-blocking-connect` additionally supports the pinned Google
`gtests/net/tcp/blocking/blocking-connect.pkt` and Linux
`tools/testing/selftests/net/packetdrill/tcp_blocking_blocking-connect.pkt` with
every original assertion.
It requires its five-operation 0/100/200 ms handshake, uses a 15 MiB receive
capacity (the baseline receive maximum) and 256 KiB send capacity, and does not
emulate Linux autotuning. Exact option ordering remains an assertion; a
stack's permitted alternative option order is reported as a fixture failure,
not automatically classified as an RFC violation.

`--audited-local-close` runs the Google
`gtests/net/tcp/close/close-local-close-then-remote-fin.pkt` and Linux
`tools/testing/selftests/net/packetdrill/tcp_close_close-local-close-then-remote-fin.pkt`
at the same pins. It retains all thirteen original events, including successful
1000-byte write, exact zero-filled payload, acknowledgments and both FINs, at
0/10 ms. The peer does not negotiate timestamps and the exchange finishes below
the initial RTO. Buffer autotuning and congestion recovery are outside these
assertions; the socket buffers can hold the complete write. Every expected
packet, syscall result and timestamp remains checked.

Use `syntax` as the engine to parse only, without constructing or running a
stack. `SUPPORTED-SYNTAX` is a parser result, not execution or pass credit. Raw
scripts containing any defaults directive remain unsupported in this mode.
