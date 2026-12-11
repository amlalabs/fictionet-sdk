# fictionet-net

A TCP/IP stack written in Rust, with machine-checked proofs that it follows
the RFCs.

It has the same API as smoltcp 0.14. A program written for smoltcp runs on
it once you change the imports.

It supports:

- Ethernet (with ARP and IPv6 neighbor discovery) or a plain IP link.
- IPv4 and IPv6, ICMP, and reassembly of fragmented packets.
- UDP.
- TCP with SACK, timestamps, window scaling, ECN, and the Reno and CUBIC
  congestion controls.
- A DHCPv4 client and server and a DNS client and server (optional).

## Using it

```toml
[dependencies]
fictionet-net = "0.1"
fictionet-core = "0.1" # for the random values `Config` takes
```

The stack never touches the network, the clock or the random number
generator by itself. You give it each of these:

- **Packets.** You implement the `Device` trait to send and receive
  frames, as in smoltcp.
- **Time.** You pass the current time to `poll`. `poll_at` and
  `poll_delay` tell you when to call it next.
- **Random values.** `Config::new` takes five secret 32-byte
  values: one each for TCP sequence numbers, TCP port choice, IPv6 neighbor
  discovery, DHCP and DNS. Read each one separately from your system's
  secure random source. Don't reuse them across machines.
  `Config::with_cookie_key` takes an optional sixth, for SYN cookies
  (below).
- **Memory.** You hand in the buffers for each socket. The stack never
  grows a table after you create it. With the `alloc` feature, DHCP and DNS
  sockets allocate their own buffers when you add them.

The crate documentation (`cargo doc -p fictionet-net --open`) has a full
example: two interfaces connected in memory, with a TCP server on one and a
client on the other. The docs of `iface`, `socket::tcp` and `socket::udp`
list where the behavior differs from smoltcp.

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

With `Config::with_cookie_key`, the port keeps answering. A SYN that finds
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
| `alloc` | yes | Lets DHCP and DNS sockets allocate their buffers. |
| `async` | yes | Adds wakers to sockets, for async code. |
| `socket-tcp-cubic` | yes | Adds CUBIC congestion control (RFC 9438) next to Reno. |
| `socket-dhcpv4` | yes | Adds the DHCPv4 client and server sockets. |
| `socket-dns` | yes | Adds the DNS client and server sockets. |
| `small` | no | Makes the code smaller by inlining less. |
| `trace` | no | For testing only, never for a host carrying real traffic: records every call into TCP to the folder `CLAUSE_TRACE_DIR` names, including the ISN key so the trace can be replayed exactly. |

### Embedded use

The crate is `no_std`. With `default-features = false` it needs neither the
standard library nor a heap, and it builds for targets such as
`thumbv7em-none-eabihf`.

### Rust version

The published crate requires Rust 1.99, and the repository uses the
Rust 1.99.0 toolchain pinned in `rust-toolchain.toml`.

### Unsafe code

The stack has no `unsafe` code: the workspace denies it
(`unsafe_code = "deny"` in `Cargo.toml`). The one exception in the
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
- **The whole stack follows its RFCs.** With the four layers joined, the
  same holds at any time, and when you call `poll` when asked, no layer
  misses a deadline its RFCs set. See `net_meets_rfc_open` and
  `net_on_time_open` in `net/verification/NetProofs/Top/Top.lean`.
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
- That the memory you hand in behaves like ordinary memory. This is proved
  for fixed-size arrays. For this crate's own socket tables, bounded Kani
  checks of individual storage laws have passed: managed slice and run table
  slice laws, mutable UDP row laws, the supported read-only UDP row laws, and
  socket row and place laws. The read-only row mutation checks fail as expected.
  The three combined socket-set harnesses exceed model-checking capacity and
  are not proved. These bounded results are not a general proof.
- That the Lean specifications say what the RFCs say. This is checked by
  review and by the test files above, not by a proof.

### What is not proved yet

- This crate's own code (`net/src`), which connects your device and
  sockets to the stack. Some of the shortcuts it takes into the stack are
  not the calls the stack theorem covers.
- DHCP and DNS. They have their own proofs, but are not part of the stack
  theorem.
- That each call does a bounded amount of work, and that the stack never
  waits forever. Every call is proved to finish, but not how fast.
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
