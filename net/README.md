# fictionet-net

A TCP/IP stack written in Rust, with machine-checked proofs that it follows
the RFCs.

The interface and the `Device` trait follow smoltcp 0.14. Sockets live in a
typed socket set on memory you hand in once, sized by limits you choose at
run time. Applications run their DHCPv4 and DNS engines over ordinary UDP
sockets.

It supports:

- Ethernet (with ARP and IPv6 neighbor discovery) or a plain IP link.
- IPv4 and IPv6, ICMP, and reassembly of fragmented packets.
- UDP.
- TCP with SACK, timestamps, window scaling, ECN, and the Reno and CUBIC
  congestion controls.
- Ordinary UDP socket transport for applications such as DHCPv4 and DNS.
  Applications drive their protocol engines and own the sockets.

## Using it

```toml
[dependencies]
fictionet-net = "0.1"
```

The stack never touches the network, the clock or the random number
generator by itself. You give it each of these:

- **Packets.** You implement the `Device` trait to send and receive
  frames, as in smoltcp.
- **Time.** You pass the current time to `poll`. `poll_at` and
  `poll_delay` tell you when to call it next.
- **Random values.** `Config::new` takes four secret 32-byte values:
  one for TCP sequence numbers (`IsnKey`), one for TCP port choice
  (`PortSource`), and two for IPv6 neighbor discovery (`NdSource` and
  `DadSource`, in `LinkSources`). A network with UDP sockets also needs
  one for UDP port choice, given with `.udp_ports(..)`. Read each one
  separately from your system's secure random source. Don't reuse them
  across machines. `.cookie_key(..)` adds an optional key for SYN cookies
  (below). DHCP and DNS clients take their own secrets.
- **Memory.** You set the limits of a socket set at run time and hand it
  its memory once, when you make it. It allocates nothing after, and no
  table grows.

The crate documentation (`cargo doc -p fictionet-net --open`) has a full
example: two interfaces connected in memory, with a TCP server on one and a
client on the other.

### `Net`

A `Net` is one network: the interface and every socket, in the shape of
smoltcp and lwIP. The network owns the sockets; you hold handles.

- `Net::builder(config)` starts one; `Config` holds the hardware address
  and the entropy sources. `.tcp(connections, receive_bytes, send_bytes)`
  and `.udp(sockets, entries, payload_bytes)` size it (or `.limits(l)`
  with a whole `Limits`); every listener and every connection takes one
  TCP row. `.acquiring()` lets its UDP sockets acquire an IPv4 address.
- `.build(&mut device, now)` allocates once;
  `.build_in(rows.storage(&mut buffers), &mut device, now)` takes memory
  that `net_storage!(ram, MAX)` declares.
- `net.listen(port)`, `net.connect(remote, local)` and
  `net.bind_udp(port)` give typed, move-only handles (`TcpListener`,
  `TcpStream`, `UdpSocket`); a refused open frees its row again.
  `net.accept(&mut listener)` hands over each connection once its
  handshake is done and keeps the listener listening.
- `net.tcp(&stream)`, `net.udp(&socket)` and `net.listener(&listener)`
  read through a shared borrow (status, settings, ready octets);
  `net.tcp_mut`, `net.udp_mut` and `net.listener_mut` give every call,
  smoltcp's zero-copy ones included.
- `net.close(handle)` closes and gives the handle up. Later polls send a
  stream's FIN and settle datagrams already queued by a UDP socket.
  `net.abort(stream)` or `net.abort(listener)` resets. A handle of a closed
  socket or of another network is refused.
- `net.start_bootstrap(socket)` gives a `BootstrapSocket`, the one
  kind that sends from 0.0.0.0, for a DHCP client; `end_bootstrap`
  turns it back.
- Every call returns one `Error`, which prints with `{}`; nothing in `Net`
  panics.

The `net` module's documentation answers what an empty receive gives, when
a connection is open, how a refused connect shows up and what dropping the
network does, with an echo server. [`docs/porting.md`](docs/porting.md)
maps smoltcp's and lwIP's calls and ports one program from each.

### The socket set

A `SocketConfig` holds a set's limits: its `id`, the TCP layer's
`fictionet_layer_tcp::Config` (how many connections, the octets of each
receive and send buffer, the run tables, the resets held) and the UDP
layer's `fictionet_layer_udp::Config` (how many sockets, the datagrams and
octets each queue holds). `socket_layout(&cfg)` gives the length of every
arena those limits take. It is a `const fn`, so a program can size static
memory with it.

There are two ways to make a set:

- `socket_set(&cfg, arenas, &iface, ports)` takes a `SocketArenas`: one
  slice per arena (TCP rows, entries, octets, runs and resets; UDP rows,
  entries, queue entries and octets), each at least as long as the layout
  says. The set borrows them for its life. It needs no allocator.
- `owned_socket_set(&cfg, &iface, ports)`, with the `alloc` feature,
  allocates the same arenas once and owns them. The set has no lifetime.

`ports` is the `UdpPortSource` of the set's UDP ephemeral ports, a secret
32-byte value like the others. Give each set a distinct `id`: a handle
carries its set's `id` and its row's generation, so a handle of another set
or of a removed socket is refused, never taken for another socket.
`iface.poll(now, &mut device, &mut sockets)` takes either kind of set.

Sockets are named by typed handles:

- `add_tcp()` and `add_udp()` give a `TcpHandle` or a `UdpHandle`, or
  `Full` when no row is free. `remove_tcp(h)` aborts an open connection,
  so the peer gets a reset; `release_tcp(h)` closes it as `close` does and
  keeps the row until the connection has closed. Either way the handle
  names nothing after. `remove_udp(h)` closes a UDP socket: its port is
  free and the handle names nothing after, the datagrams it queued go at
  the following polls, and its row is free once each has gone or been
  refused, at once when there are none. Until then the closed socket counts
  against the set's UDP rows, and `add_udp()` may give `Full`.
  `tcp_at(row)` and `udp_at(row)` give the handle in a row, to walk the
  set.
- The TCP calls are on `sockets.tcp_mut()` (or `sockets.tcp()` to read):
  `listen(h, 80.into())`, `connect(h, iface.context(), remote.into(),
  local.into())` (a local port of 0 takes an ephemeral port), `close`,
  `abort`, `status(h)` (a copy of the state, the readiness answers, the
  queue lengths and the ends), `options` and `set_options`,
  `send_slice`, `recv_slice`, `peek` and `peek_slice`, `take_icmp_error`
  and `take_abandoned`.
- The UDP calls are on `sockets.udp_mut()` (or `sockets.udp()`):
  `bind(h, 53.into())`, `close` (the same as `remove_udp`), `status`,
  `options` and `set_options`, `send_slice(h, data, &to)`, `recv` (the
  datagram in place and its addresses), `recv_slice`, `peek`, `peek_slice`
  and `take_icmp_error`. A `UdpTo` names a datagram's remote end and, when
  given, its local address: `UdpTo::from(endpoint)`, or
  `socket::udp_to(remote, Some(local))`.
- Both have in-place calls that copy nothing. TCP: `send_room(h)` lends
  the free part of the send buffer and `send_written(h, n)` queues the
  first `n` octets written there; `readable(h)` lends the octets ready to
  read and `consume(h, n)` takes `n` of them. UDP: `send_room(h, len, &to)`
  lends the place of one datagram, and `send_written(h)` queues it; until
  then nothing is queued. A poll, or another call that changes the socket,
  gives a lent room up; a UDP `send_room` that is refused keeps the one
  before.
- A datagram longer than the buffer given to `recv_slice` stays queued: the
  call answers `Truncated` until it is read into a buffer that holds it
  (`peek` gives its length) or taken by `recv`. Linux cuts it short and
  loses the rest.

Each call answers with its own error: `InvalidHandle` for a handle that
names no live socket of the set, `InvalidState` for a call the state does
not take, `WouldBlock` when a buffer or queue has no room or nothing to
read, `InvalidCount` for an in-place count the room did not hold, and
`Finished` (TCP) once the peer closed and every octet was read, or
`Reset`, `Refused` or `TimedOut` as the connection ended. Octets received
before the end stay readable until they are read or the socket is removed.
`permit_ipv4_bootstrap(h)` and `end_ipv4_bootstrap(h)` let a UDP socket
send and receive before the interface has an IPv4 address, for a DHCPv4
client.

### Configuring the interface MTU

`Interface` uses arenas sized for an IP MTU of up to 1500 octets. For a
larger configured IP MTU, choose the arena sizes at compile time:

```rust
use fictionet_net::iface::{Interface, InterfaceOf, message_arena, reassembly_arena};

const IP_MTU: usize = 9000;
type LargerInterface = InterfaceOf<{ reassembly_arena(IP_MTU) }, { message_arena(IP_MTU) }>;
```

Use `Interface::new(config, device, now)` for the standard interface, or
`LargerInterface::new(config, device, now)` for the configured one. The
facade clamps the device IP MTU to the capacity of its arenas (on Ethernet,
the device IP MTU excludes the Ethernet header). This differs from the
lower-level `Stack::new`, which returns `None` when its requested MTU
exceeds that capacity. Arena storage is fixed when the interface is made.

### A port that stays open between `listen` calls

A smoltcp server holds one socket per connection. When its listening
socket takes a connection, the port has no socket in LISTEN until the
program calls `listen` on another one. Without a cookie key, a client that
connects in that gap is reset, as in smoltcp.

With `Config::cookie_key`, the port keeps answering. A SYN that finds
no socket in LISTEN, on a port and address where a connection accepted by
`listen` is still open, gets a SYN,ACK carrying a SYN cookie (RFC 4987)
and takes no socket. The SYN,ACK offers window 0, so the client sends only
its ACK, window probes or a FIN, and each of these confirms the cookie. The
first one that arrives after a socket listens on the port is seated in
that socket, which then opens its window; the client's data follows. Until
then the client's segments are dropped without a reply.

A connection keeps the port open from `listen` until it is closed (2 MSL
after TIME-WAIT, a reset, or `abort`), its socket is removed from the set,
or its socket connects out. TIME-WAIT counts as open.

Limits:

- A client whose protocol waits for the server to speak first (SMTP, SSH)
  sends only its ACK. If it arrives while no socket listens, it is dropped
  and the client never sends again. Such a server needs two or more
  sockets in LISTEN.
- A cookie is good for 60 to 120 seconds. A client still waiting after
  that is reset.
- A SYN for a client address and port that has a connection in TIME-WAIT
  goes to that connection, as without a key, and gets no cookie.
- Once the port's last accepted connection is closed, a waiting client's
  next segment is reset unless a socket listens.
- A client that ignores window 0 and sends more than one segment before it
  is seated has the later ones reset.
- A copy of a client's ACK that arrives within the cookie's life, after
  its connection has ended and while a socket listens, opens the
  connection again (the known replay property of SYN cookies).

`rfc/tcp/DEVIATIONS.md` lists where this departs from RFC 9293.

### Features

| Feature | On by default | What it does |
|---|---|---|
| `std` | yes | Uses the standard library. Turns on `alloc`. |
| `alloc` | yes | Adds `owned_socket_set`, a set that allocates its arenas once, when it is made. |
| `socket-tcp-cubic` | yes | Adds CUBIC congestion control (RFC 9438) next to Reno. |
| `small` | no | Makes the code smaller by inlining less. |

### Embedded use

The crate is `no_std`. With `default-features = false` it needs neither the
standard library nor a heap, and it builds for targets such as
`thumbv7em-none-eabihf`.

### Rust version

The published crate requires Rust 1.99, and the repository uses the
Rust 1.99.0 toolchain pinned in `rust-toolchain.toml`.

### Unsafe code

The stack has no `unsafe` code: the workspace denies it
(`unsafe_code = "deny"` in `Cargo.toml`), and this crate forbids it
(`#![forbid(unsafe_code)]`). The one exception in the
dependencies is a SIMD helper in `base/simd/src/dispatch.rs`, which the
stack never calls.

## Testing

- `cargo test` runs the unit and integration tests. Some are programs
  written for smoltcp's API (`net/tests/suite/smoltcp_api.rs`).
- `cargo xtask difftest` runs the same connections through this stack,
  Linux and smoltcp, and compares them. Linux runs in a QEMU virtual
  machine connected only to the test, so your machine's network is not
  used. It needs `qemu-system-x86_64` and `/dev/kvm`. See
  `tools/difftest/README.md`.

## Proofs

The proofs are written in Lean 4. Tools called Charon and Aeneas translate
the stack's Rust code into Lean, and the proofs are about that translation,
not about a separate model of the code.

### What is proved

Each layer has a specification written in Lean from the text of its RFCs:

| Layer | Specification | Main RFCs |
|---|---|---|
| TCP | `rfc/tcp/` | 9293, 7323, 5681, 9438, 5961, 3168, 6298, 2018, 6675, 6582, 1122, 6528 |
| IP | `rfc/ip/` | 791, 792, 8200, 4443, 1122, 1191, 8201, 4291, 2675, 4884 |
| UDP | `rfc/udp/` | 768, 1122, 6056, 6936, 8085 |
| Link | `rfc/link/` | 826, 894, 2464, 4861, 4862 |

The RFC texts are in `rfc/texts/`, and a check confirms that every quote
in a specification appears in the RFC section it cites. The TCP
specification marks each of the 66 MUST rules of RFC 9293 it covers.
`rfc/tcp/DEVIATIONS.md` lists every place TCP knowingly differs from the
RFC text or picks one reading of it.

The main results:

- **Each layer follows its RFCs.** For TCP, IP, UDP and the link layer,
  every call returns normally, whatever packet arrives and whatever the
  user does, and everything the layer does is allowed by its
  specification. The theorems are `tcp_meets_rfc_discharged`,
  `ip_meets_rfc`, `udp_meets_rfc` and `link_meets_rfc`, in each layer's
  `verification/` folder.
- **The four layers joined follow their RFCs.** With the four layers
  joined by `fictionet-core`'s `Chain` and `Pair`, the same holds at any
  time, and a run that drives the join when it asks misses no deadline
  the RFCs set. See `net_meets_rfc_open` and `net_on_time_open` in
  `net/verification/NetProofs/Top/Top.lean`. These theorems are about the
  join, not yet about the calls `poll` makes (below).
- **No crashes.** A panic, an out-of-bounds index or an arithmetic
  overflow would make a call fail to return normally, so none can happen
  in the proved code. This holds on 32-bit and 64-bit targets.
- **The layer theorems are not empty.** For each layer, a test file
  (`layers/*/verification/Layer*Acceptance.lean`) shows a case the theorem
  applies to, and a broken implementation that it rules out.

No proof is left unfinished (`sorry`), and the build checks that the main
theorems rely only on Lean's standard axioms.

### What the proofs assume

- That Charon and Aeneas translate the Rust correctly, and that Lean
  itself is correct.
- That Aeneas's library models the standard library's `AsRef` and
  `AsMut` correctly. The stack is generic over its storage, and its
  general theorems take the storage laws (`SliceLawful`, `RowsLawful`,
  `PlacesLawful` in `base/core/verification/StorageLaws.lean`) as
  hypotheses. The laws are proved from that model for fixed-size arrays,
  and for `[T]`, `&mut [T]` and `Vec<T>`
  (`base/core/verification/CoreProofs/Lemmas/StorageSliceVec.lean`). The
  concrete theorems `net_meets_rfc_open_borrowed`, `net_on_time_open_borrowed`,
  `net_meets_rfc_open_vec` and `net_on_time_open_vec`
  (`net/verification/NetProofs/Top/Concrete.lean`) discharge them for the
  slices you hand in and for the vectors an owned network allocates. Their
  storage is built to match this crate's `BorrowTcp`, `BorrowUdp`,
  `OwnedTcp` and `OwnedUdp`; since this crate is not translated, that
  match is by reading the code.
- That the Lean specifications say what the RFCs say. This is checked by
  review and by the test files above, not by a proof.

### What is not proved yet

- This crate's own code (`net/src`), which connects your device and
  sockets to the stack. It is not translated to Lean.
- That `poll` does what the join does. `poll` calls `fictionet-stack`'s
  own fused entrances, not the join. The proof that those calls do what
  the join does is in progress.
- DHCP and DNS. They have their own proofs, but are not part of the stack
  theorem.
- A bound on the work of a whole `poll`. The `*Work` libraries bound the
  steps of many single calls (for example `StackWork.Tcp.tcp_arrive_bounded`
  in `stack/verification/work/StackWork/Tcp/Arrive/Bounded.lean`), but none
  of them is among the stack's release theorems yet, and none covers a
  whole `poll`.
- That the whole-stack theorem is not empty, as the layer test files do
  for each layer.
- Floods. No table grows, so an attacker cannot use up memory. But an
  attacker can fill the slots for new TCP connections and the slots for
  reassembling fragments. With a cookie key, a SYN that finds every
  listening socket of a port taken is answered with a SYN cookie and takes
  no slot.

### Building the proofs

Install [elan](https://github.com/leanprover/elan), the Lean version
manager. The Lean version is pinned in `lean-toolchain`. Then:

```sh
lake build net          # the whole-stack theorems and everything they use
lake build layerTcp     # one layer: layerTcp, layerIp, layerUdp or layerLink
```

To check that the Lean translation matches the Rust, and to run every
check in the repository:

```sh
cargo xtask aeneas --check
cargo xtask verify
```

## License

MIT or Apache-2.0, at your option.
