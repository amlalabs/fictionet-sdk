# fictionet-net

TCP and UDP sockets for Rust programs that bring their own network card. You
give a network the packets that arrive and the current time, and it gives you
sockets and the packets to send. The operating system is not involved.

```toml
[dependencies]
fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk" }
fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

It needs Rust 1.100 or later.

This is the stack alone. The crate `fictionet` has it as `fictionet::net`,
beside the router and the protocols.

`cargo doc -p fictionet-net --open` starts with a first program. Its guides
explain the main loop, TCP servers, UDP, devices, copies of a network and a
network without a heap.

## What you give it

- **Packets.** Implement the `Device` trait for your network card, TAP
  interface or queue. `phy::Loopback` is one for tests.
- **Time.** Pass the current time to `poll`. `poll_at` and `poll_delay` say when
  to call it next.
- **Random values.** `Secrets` holds secret 32-byte values, each for one
  use. Draw each on its own from a secure random source, new for each network
  and each start.
- **Memory.** Each call that opens a socket says how large its buffers are.
  `Net::builder(hardware, secrets).build(..)` takes them from the global
  allocator or from the one you give to `.allocator(..)`, when the socket opens,
  and gives them back when it has ended, or when you gave it up and it is in
  TIME-WAIT. A refused request is an error, and what was granted goes back. A
  poll asks only for a TCP connection with many small packets on their way, and
  goes on without if it is refused.
  `Net::builder_in(hardware, secrets, limits).build_in(..)`
  allocates nothing: its sockets are in an array of `limits.memory_bytes()`
  octets, in a `static` or on the stack, and `Limits` says how many of each size
  there are.
  That both make the network you asked for is proved
  ([heap or memory of your own](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/proofs.md#heap-or-memory-of-your-own)).

## What you get

`listen`, `connect` and `bind_udp` give small handles; `accept` gives each new
connection. Read a socket with `net.tcp(&stream)`, write with
`net.tcp_mut(&stream)`, and give it up with `net.close(stream)`.

It has Ethernet and bare IP links, ARP and IPv6 neighbor discovery, IPv4 and
IPv6, ICMP, multicast groups, path MTU discovery and reassembly of fragments.
TCP has selective acknowledgments, timestamps, window scaling, Reno and CUBIC,
and SYN cookies if you want them.

Choose TCP buffer sizes for each `connect` or `listen` with `TcpBuffers`.
Connections accepted from a listener use its sizes. For UDP, pass
`UdpBuffers` to `bind_udp`. With caller-provided memory, a free socket of
the requested size or larger must be available.

The supported links are Ethernet and bare IP. There are no raw or ICMP
sockets. Sending a UDP datagram larger than the device allows fails. To forward
packets, use [`fictionet-router`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/router).

## Examples

Run one with `cargo run -p fictionet-net --example tcp_echo`.

| Example | What it shows |
|---|---|
| `tcp_echo` | A server and its client |
| `udp_request_reply` | UDP both ways |
| `ipv6` | A connection over IPv6 |
| `ipv6_ethernet` | IPv6 between two hosts on Ethernet, and when a new address can be used |
| `many_connections` | Several connections on one port |
| `declared_memory` | A network without a heap |
| `frames` | Writing the packets to a capture file |
| `http1` | Answering one HTTP/1.1 request, with `fictionet-engine-http1` |

## Features

| Feature | Default | What it does |
|---|---|---|
| `std` | yes | Turns on `alloc`. |
| `alloc` | yes | Uses the global allocator when you give no allocator, and adds `clone` for a network and `phy::Loopback`. |
| `socket-tcp-cubic` | yes | Adds CUBIC beside Reno. The proofs are about the build with it. |
| `small` | no | Makes the code smaller, and keeps 4 ICMP messages by default instead of 16. |

With `default-features = false` it needs no standard library and no heap, and
builds for targets such as `thumbv7em-none-eabihf`. It has no `unsafe` code.

## Size and speed

Measured beside smoltcp 0.14.0 and lwIP 2.1.3, with Rust 1.101.0: the goodput
on 2026-12-30 with the network code of commit `108e9676ad7`, Fictionet's sizes
and instructions on 2027-01-01 with that of commit `e21edfc7510`.

**Size.** One small program: a TCP echo and a UDP echo on Ethernet, IPv4 and
IPv6, 2 KiB TCP buffers, no heap, and tables of about the same size. Bytes on a
Cortex-M4 at `opt-level = "z"`, unless the row says otherwise.

| | Fictionet | with `small` | smoltcp | lwIP |
|---|---|---|---|---|
| Flash | 249,237 | 211,069 | 51,625 | 38,230 |
| Flash, `opt-level = 3` | 423,241 | 353,133 | 81,636 | 60,178 |
| Flash, Cortex-M33 | 249,175 | 210,999 | 51,647 | 38,352 |
| Code and constants, x86-64, `opt-level = 3` | 522,746 | 379,322 | 90,078 | 76,848 |
| RAM the stack keeps | 66,848 | 48,128 | 18,312 | 13,764 |
| Call stack of a poll | 3,876 | 3,092 | 4,724 | 532 |
| Call stack of a poll, `opt-level = 3` | 3,712 | 2,720 | 2,452 | 588 |
| Call stack of a poll, x86-64, `opt-level = 3` | 4,580 | 2,876 | 2,840 | 764 |
| Call stack to make the network, once | 29,896 | 29,896 | 13,012 | 284 |

Fictionet takes about four to seven times the flash of the other two, four to five
times the RAM, and far more call stack to make the network. The RAM is less with
`small` because 4 ICMP messages can wait then, not 16. The call stack is the
deepest seen in one test run, not a bound. Only Fictionet has CUBIC in this program
(`small` without it takes 203,853 bytes of flash) and SYN cookies. smoltcp and lwIP
send selective acknowledgments, but their senders do not use the ones they get.
smoltcp does no path MTU discovery, lwIP only for IPv6. How much of the difference
each of these takes was not measured.

**Speed.** One connection or one UDP socket at each end, on an AMD Ryzen 9 9900X.
Instructions count both ends, from the write to the read and, for TCP, the
acknowledgment. Goodput is that of one 16 MiB transfer over a simulated link, so
the machine does not change it: the median of 1,001 transfers with different seeds.

| | Fictionet | smoltcp | lwIP |
|---|---|---|---|
| Instructions, 64 bytes over TCP | 4,674 | 5,284 | 4,196 |
| Instructions, 64 bytes over TCP on Ethernet | 4,960 | 5,630 | 4,638 |
| Instructions, 1,460 bytes over TCP | 6,157 | 7,137 | 6,123 |
| Instructions, 64 bytes over UDP | 2,185 | 2,230 | 1,770 |
| Mbit/s, link of 1,000 Mbit/s and 1 ms | 833.6 | 114.6 | 70.5 |
| Mbit/s, 100 Mbit/s and 50 ms | 67.0 | 63.5 | 72.9 |
| Mbit/s, the same with 1% loss | 2.65 | 1.67 | 2.44 |
| Mbit/s, the same with 1% out of order | 4.44 | 4.72 | 4.32 |
| Mbit/s, 10 Mbit/s and 200 ms | 7.78 | 6.78 | 6.38 |
| Mbit/s, the same with 1% loss | 0.68 | 0.48 | 0.66 |

The time after a link is a round trip. All three use their Reno here, which
smoltcp leaves off unless you ask for it, and 1 MiB buffers. The first link has a
short queue: it overflows early, and smoltcp and lwIP then wait for their
retransmission timers for most of the transfer. The seed chooses which packets are
lost or late, and where lwIP's 250 ms timer stands when the connection opens. That
timer alone takes lwIP from 50.6 to 80.9 Mbit/s on the first link and from 64.2 to
74.0 on the second, where the other two always give the same. With 1% loss at
100 Mbit/s the ranges overlap: 2.33 to 3.18 for Fictionet, 1.39 to 2.11 for smoltcp
and 1.84 to 3.00 for lwIP. There the median stall counts were 1 for Fictionet, 9 for
smoltcp and 4 for lwIP. A stall is a gap between consecutive data segments
from the sender longer than one round trip plus 25 ms. UDP has no goodput
row, since no stack sends a lost datagram again.

What else differs: in the speed programs smoltcp and lwIP are built for IPv4
only, and Fictionet has both. lwIP acknowledges every second segment in the
transfers, sends no selective acknowledgments there, and copies each packet once
more. lwIP is C, built by clang 23.1.7 for the size and gcc 16.2.1 for the speed.

To repeat it, unpack [lwIP 2.1.3](https://download.savannah.nongnu.org/releases/lwip/lwip-2.1.3.zip)
and name its folder in `LWIP_SRC`. In `tools/bench/size`, which holds the compiler
flags and the table sizes:

```sh
# fictionet,cubic or fictionet,cubic,small or smoltcp or lwip
cargo build --release --target thumbv7em-none-eabihf --bin echo --features fictionet,cubic
size -A target/thumbv7em-none-eabihf/release/echo   # flash: .text + .rodata + .data
cargo run --release --target thumbv7em-none-eabihf --bin stack --features fictionet,cubic   # in QEMU 11.2.0
```

The RAM is the memory that `stack` prints and the `.data` and `.bss` of `echo`.
`CARGO_PROFILE_RELEASE_OPT_LEVEL=3` sets the other level, and the other targets are
`thumbv8m.main-none-eabihf`, where only the flash was measured, and
`x86_64-unknown-linux-gnu`, where `.data.rel.ro` counts as constants. For the
speed, with the repository's own release profile and compiler flags
(`.cargo/config.toml`):

```sh
cargo bench -p fictionet-net-bench --features bench-lwip --bench against
cargo bench -p fictionet-net-bench --features bench-lwip,bench-smoltcp-cc --bench goodput -- --seeds=1001
```

## More

- [Porting from smoltcp or lwIP](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/net/docs/porting.md).
- [What is proved](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/proofs.md).

MIT or Apache-2.0, at your option.
