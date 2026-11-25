# difftest

Differential tests of Fictionet's link, IP, TCP and UDP layers, and of its
DHCP and DNS clients, through `fictionet-net` (the smoltcp-shaped interface).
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
  `/init`, and the virtio network driver from `/lib/modules/<release>`. The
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

Between the two runs an emulated link: a delay, and loss, duplication and
reordering drawn from a seed (`--seed`, `--seeds`: in-process runs repeat over
that many seeds), plus drops aimed at chosen segments (the first SYN, the
second data segment, ...).

## lwIP (feature `lwip`, off by default)

With `--features lwip`, lwIP 2.1.3 runs as a third stack: its raw callback
API (`NO_SYS=1`) behind the shim in `lwip/`, built by `build.rs` from the
release directory `LWIP_SRC` names (the `STABLE-2_1_3_RELEASE` tag of
https://git.savannah.nongnu.org/git/lwip.git). It adds the columns
`lwip>linux`, `lwip>ours`, `lwip>smol` (lwIP under test) and `ours>lwip`,
`smol>lwip` (lwIP as the peer); the probes and settings run on it too.

```
LWIP_SRC=/path/to/lwip-2.1.3 cargo run --release -p fictionet-difftest \
  --features lwip --bin difftest -- --sim-only
```

lwIP keeps its state in globals: one lwIP host exists at a time (runs on it
take a lock), and no run has lwIP on both ends. What lwIP fixes at build time
for every connection (`lwip/lwipopts.h`) is not set per socket: the receive
window, timestamps, delayed ACKs, the congestion controller. lwIP has no
user timeout.

## The parts (`--part`)

- `tcp`: TCP scenarios, each a pair of applications (sink, source, duplex,
  echo, reset, hold the window shut, half-close, idle) and what must come out:
  handshakes both ways and with lost SYN, SYN-ACK and ACK, options both ways
  (timestamps, SACK and window scaling off on Linux, MSS 536), bulk both ways
  with loss, reordering and duplication, gaps, IPv4 and IPv6, small and large
  buffers, zero windows, half-close both ways, simultaneous close, TIME-WAIT,
  lost FINs, resets every way, RTO backoff, keep-alives (and a dead peer), the
  user timeout, and 20 short connections in a row on one stack both ways.
- `probes`: crafted segments, as packetdrill sends them: RST in and out of
  the window and exact, SYN in ESTABLISHED, data right of the window, old
  duplicates, ACK of unsent data and too-old ACKs, no ACK bit, bad checksum,
  segments to closed and listening ports, SYN-RECEIVED and SYN-SENT with bad
  ACKs and resets, simultaneous open, TIME-WAIT's FIN, a zero-window probe.
  Each step names the RFC 9293 (and RFC 5961) answer and runs against
  Fictionet, smoltcp and Linux (column `linux`).
- `configs`: every socket setting, not one default: buffers (1024 to 1 MiB),
  timestamps, Nagle, delayed ACK (default, off, 200 ms), Reno and CUBIC,
  keep-alives, hop limit, IPv4 and IPv6. In-process the full product (768
  combinations) on four traffic scenarios; against Linux a pairwise-covering
  set, each with different Linux settings. Only failing rows are printed.
- `net`: UDP both ways (with fragments that reassemble to 1500 octets), UDP to
  a closed port (ICMP port unreachable), ICMP echo (with fragments), ARP and
  ND toward a host that never answers (no flooding), the DHCP client against
  QEMU's user-mode DHCP server, and the DNS client through QEMU's DNS
  forwarder, judged by the response on the wire (needs network access).

## The verdict

A run passes when the outcome is right (every octet once and in order, the
right ends and errors, no hang and no busy poll) and the stack under test
broke none of the rules `monitor.rs` checks on every frame it sent:
checksums, MSS only on SYN, the peer's MSS, data within the peer's window,
TCP options only as negotiated, ACKs that never go backward or acknowledge
what never arrived, TSecr echoing a real TSval, ACKs within 0.5 s, nothing
after FIN, retransmission backoff, and sequence numbers that never skip
octets that were never sent. "note" marks what the RFC allows but differs from
Linux (a FIN held back an RTO, a slow but moving run). Failed runs print their
frames and leave a pcap in `target/difftest/pcap/` (`difftest --read-pcap FILE`
prints one).
