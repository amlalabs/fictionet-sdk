# fictionet-net

TCP and UDP sockets for Rust programs that bring their own network card. You
give a network the packets that arrive and the current time, and it gives you
sockets and the packets to send. The operating system is not involved.

```toml
[dependencies]
fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk" }
fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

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
- **Memory.** `Limits` says how many sockets there are and how large their
  buffers. `Net::builder(hardware, secrets, limits).build(..)` allocates them
  once, from the global allocator or from the one you give to `.allocator(..)`.
  A refused request is an error, and what was granted goes back.
  `.build_in(..)` takes them from an array of `limits.memory_bytes()` octets, in a
  `static` or on the stack, and allocates nothing. No table grows after that.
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

It has no raw or ICMP sockets, no link types beside Ethernet and bare IP, and no
buffer sizes per socket: all TCP sockets of a network have the same. A UDP
datagram longer than the device takes is refused when you send it. To forward
packets, use [`fictionet-router`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/router).

## Examples

Run one with `cargo run -p fictionet-net --example tcp_echo`.

| Example | What it shows |
|---|---|
| `tcp_echo` | A server and its client |
| `udp_request_reply` | UDP both ways |
| `ipv6` | A connection over IPv6 |
| `many_connections` | Several connections on one port |
| `declared_memory` | A network without a heap |
| `frames` | Writing the packets to a capture file |

## Features

| Feature | Default | What it does |
|---|---|---|
| `std` | yes | Turns on `alloc`. |
| `alloc` | yes | Uses the global allocator when you give no allocator, and adds `clone` for a network and `phy::Loopback`. |
| `socket-tcp-cubic` | yes | Adds CUBIC beside Reno. |
| `small` | no | Makes the code smaller. |

With `default-features = false` it needs no standard library and no heap, and
builds for targets such as `thumbv7em-none-eabihf`. It has no `unsafe` code.

## More

- [Porting from smoltcp or lwIP](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/net/docs/porting.md).
- [What is proved](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/proofs.md).

MIT or Apache-2.0, at your option.
