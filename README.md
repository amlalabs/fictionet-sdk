# Fictionet SDK

Fictionet is a `no_std` TCP/IP stack in Rust, with an API in the shape of
smoltcp's. Its four protocol layers (link, IP, UDP and TCP) are translated
from Rust into Lean 4, where each is proved to do only what a Lean reading
of its RFCs allows.

The crate to use is `fictionet-net`, in [`crates/net/`](crates/net/). The rest of this
repository holds the layers under it with their Lean proofs, and protocol
crates that run on top of it.

## Example

A TCP server and a client on one network, over a loopback device. The
stack never reads a clock or a random source by itself: you pass the time
to each `poll`, and the secrets to `Config::new`.

```rust
use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Error, Net};

fn main() -> Result<(), Error> {
    // A device that receives every frame it sends.
    let mut device = Loopback::new(Medium::Ip);
    // Read each secret from your platform's secure random source.
    let config = Config::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
        Ipv4IdKey::new([6; 32]),
    );
    // Three TCP sockets (the listener, the connection it accepts and the
    // client), each with 4096-octet buffers. Allocated now, never after.
    let mut net = Net::builder(config)
        .tcp(3, 4096, 4096)
        .build(&mut device, Instant::ZERO)?;
    let address = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)?;
    net.set_ip_addrs(&[address])?;

    let mut listener = net.listen(7)?;
    let client = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 7), 0)?;
    let (mut server, mut sent, mut received) = (None, false, Vec::new());
    for ms in 0..100 {
        net.poll(Instant::from_millis(ms), &mut device);
        if server.is_none() {
            server = net.accept(&mut listener)?;
        }
        if !sent && net.tcp(&client).status()?.may_send {
            sent = net.tcp_mut(&client).send(b"hello")? == 5;
        }
        if let Some(stream) = &server {
            let mut buf = [0; 64];
            let n = net.tcp_mut(stream).recv(&mut buf)?;
            received.extend_from_slice(&buf[..n]);
        }
    }
    assert_eq!(received, b"hello");

    net.close(client)?;
    net.close(listener)?;
    if let Some(stream) = server {
        net.close(stream)?;
    }
    Ok(())
}
```

This example is the first doctest of `fictionet-net` (`crates/net/src/lib.rs`),
so `cargo test -p fictionet-net --doc` compiles and runs it. To use the
crate from this repository:

```toml
[dependencies]
fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

More examples are in the crate documentation (`cargo doc -p fictionet-net
--open`). The `net` module has an echo server. `net_storage!` shows a
network on memory you declare, with no allocation. The crate's front page
also uses the interface and the socket set without `Net`.
[`crates/net/docs/porting.md`](crates/net/docs/porting.md) maps smoltcp 0.14 and lwIP
raw API calls to `fictionet-net` and ports one echo server from each.

## Features

- Ethernet with ARP and IPv6 neighbor discovery, or a bare IP link.
- IPv4 and IPv6. ICMP and ICMPv6 echo requests are answered.
- Reassembly of fragmented IPv4 and IPv6 packets.
- Path MTU discovery for IPv4 and IPv6.
- IGMP and MLD for multicast groups (`join_multicast_group`).
- UDP sockets.
- TCP with SACK, timestamps, window scaling and ECN.
- Reno congestion control, and CUBIC behind the default feature
  `socket-tcp-cubic`.
- SYN cookies (RFC 4987), when you set a key with `Config::cookie_key`.
- Sockets through typed handles (`TcpListener`, `TcpStream`,
  `UdpSocket`). A handle of a closed socket is refused with an error and
  never reaches the row's next socket.
- Fixed memory. `Net::builder` sets the number of sockets and their
  buffer sizes. `.build(..)` allocates once; `.build_in(..)` takes memory
  you declare with `net_storage!` and allocates nothing. No table grows
  after.
- A DHCPv4 client and a DNS resolver, as separate crates
  (`fictionet-engine-dhcp`, `fictionet-engine-dns`) that your program
  runs over UDP sockets.

The layers' RFCs are listed in [How it is verified](#how-it-is-verified).

### Missing, compared with smoltcp and lwIP

- ICMP sockets and raw sockets. smoltcp has `icmp::Socket` and
  `raw::Socket`; lwIP has raw PCBs. Fictionet answers echo requests but
  has no way to send them.
- Fragmenting outgoing packets. A UDP datagram larger than the
  interface MTU allows is refused at the send call. smoltcp and lwIP can
  fragment outgoing IPv4 packets.
- Other link types. There is no IEEE 802.15.4 or 6LoWPAN (smoltcp has
  both), and no PPP or SLIP (lwIP has both).
- IP forwarding. Fictionet is a host stack; lwIP can forward between its
  interfaces.
- lwIP's sequential APIs (netconn, BSD sockets), which need an operating
  system, and lwIP's bundled applications, such as its HTTP server.
- Per-socket buffer sizes. Every TCP socket of a network has the same
  buffer sizes, and so does every UDP socket.

## C

`fictionet-c` is the C API over `fictionet-net`. The header is
[`crates/fictionet-c/include/fictionet.h`](crates/fictionet-c/include/fictionet.h): the
program hands a network its memory once, polls it, and reads its sockets
after each poll. The crate is `no_std` and allocates nothing. Build it as a
static library and link it:

```sh
cargo rustc -p fictionet-c --release --crate-type staticlib \
    --config 'profile.release.panic="abort"' -- --cfg fictionet_c_staticlib
cc -I crates/fictionet-c/include app.c target/release/libfictionet_c.a
```

[`crates/fictionet-c/docs/porting.md`](crates/fictionet-c/docs/porting.md) maps lwIP's
raw API to the C calls and lists what lwIP has that they do not.
`crates/fictionet-c/examples/` has an echo server and a UDP client, which the
crate's tests build with the system C compiler and run.

## How it is verified

### In plain words

Each layer crate is translated from Rust into Lean 4 by two tools,
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas). The proofs are about that
translation, not about a separate model written by hand. In the
translation, a call that would panic fails, and so does one that would
index out of bounds or overflow. So a proof that every call returns
normally also proves that the proved code does none of these.

Each layer also has a specification in Lean, written from the text of its
RFCs and quoting it. The RFC texts are checked into `rfc/texts/`, and
`cargo xtask rfc-quotes` checks that every quote appears in the RFC section
it cites. `rfc/tcp/DEVIATIONS.md` lists every place TCP knowingly differs
from the RFC text or picks one reading of it.

| Layer | Specification | Main RFCs |
|---|---|---|
| TCP | `rfc/tcp/` | 9293, 7323, 5681, 9438, 5961, 3168, 6298, 2018, 6675, 6582, 1122, 6528 |
| IP | `rfc/ip/` | 791, 792, 8200, 4443, 1122, 1191, 8201, 4291, 2675, 4884 |
| UDP | `rfc/udp/` | 768, 1122, 6056, 6936, 8085 |
| Link | `rfc/link/` | 826, 894, 2464, 4861, 4862 |

### What is proved

**Each layer meets its specification.** From any state its constructor
builds, whatever the layer below hands it and whatever call its API
accepts, every call of the layer returns normally, and everything it does is
allowed by its specification. Each theorem also states that the layer
misses no deadline its specification sets.
For TCP that API is not every function the stack calls: "What each layer
does is allowed by its RFCs" in [`crates/net/README.md`](crates/net/README.md) says
what is left out.

| Layer | Theorem | File |
|---|---|---|
| TCP | `TcpTop.tcp_meets_rfc` | `crates/layers/tcp/verification/TcpLayer/Top/Calls/MeetsRfc.lean` |
| IP | `ip_meets_rfc` | `crates/layers/ip/verification/IpLayer/Top/Rfc/Reasm6Delivers.lean` |
| UDP | `udp_meets_rfc` | `crates/layers/udp/verification/UdpLayer/Top/CallForm.lean` |
| Link | `link_meets_rfc` | `crates/layers/link/verification/LinkLayer/Top/Nd/Bridge.lean` |

The TCP and UDP theorems take, as a hypothesis, facts IP states about
each datagram it hands up. For TCP the fact is that an IPv6 datagram
arrives only on a device that carries IPv6 (IP MTU 0 or at least 1280).
In the joined theorems below, IP's side supplies these facts. The TCP
theorem also needs a device MTU of 0 or between 68 and 65535.

**The four layers joined meet their specifications together.**
`fictionet-core` defines two joins: `Chain` puts one layer on another,
and `Pair` puts TCP and UDP side by side. With the four layers joined by
them:

- Every state a run reaches keeps each layer's log allowed by its own
  specification: `stack_reach_joined_open_api`, in
  `crates/stack/verification/StackProofs/Top/HeadlineJoin.lean`, and
  `net_meets_rfc_open`, in `crates/net/verification/NetProofs/Top/Top.lean`.
- A run that makes each call no later than the time the join last asked
  to be woken misses no deadline of any of the four specifications:
  `net_on_time_open`, in the same file.

The two `net_` theorems start from the state `fictionet-stack`'s
constructor builds.

These theorems hold for any storage that keeps the storage laws (below),
which they take as hypotheses. Their concrete forms discharge those
hypotheses for the two kinds of memory a socket set uses:

| Memory | Theorems | Files |
|---|---|---|
| Borrowed slices (`&mut [T]`), as `Builder::build_in` takes | `net_meets_rfc_open_borrowed`, `net_on_time_open_borrowed`, `stack_reach_joined_open_api_borrowed`, `iface_reach_joined_open_api_borrowed` | `crates/net/verification/NetProofs/Top/Concrete.lean`, `crates/stack/verification/StackProofs/Top/HeadlineJoinConcrete.lean` |
| Owned vectors (`Vec<T>`), as `Builder::build` allocates | `net_meets_rfc_open_vec`, `net_on_time_open_vec`, `stack_reach_joined_open_api_vec`, `iface_reach_joined_open_api_vec` | the same files |

`Builder::build` answers with a network the theorem on the public calls may
start from, on new memory of the sizes asked for and with the settings asked
for, or with the error of the first thing that does not allow one:
`new_network_is_as_asked`, in `crates/net/verification/NetProofs/Top/NewNetwork.lean`.
The statement is in `crates/net/verification/NetProofs/Acceptance/NewNetwork.lean`,
with what it leaves out. No theorem is about `Builder::build_in`: it is not
translated.

The storage these use is built in
`crates/stack/verification/StackProofs/Lemmas/StackStorageSliceVec.lean` to match
the types `fictionet-net` declares (`BorrowTcp`, `BorrowUdp`, `OwnedTcp`,
`OwnedUdp`). Lean checks that match for the owned types, in
`crates/net/verification/NetProofs/Lemmas/Calls/OwnedMemory.lean`. For the borrowed
types it is by reading the code: no theorem says it.

**The layer theorems are not empty.** Each layer has acceptance files
(`crates/layers/*/verification/Layer*Acceptance*.lean`). Each check applies a
theorem to a concrete case, and shows that a deliberately broken version
of the code would make it false. For IP, UDP and the link layer, the
files check the top theorem above. For TCP,
`LayerTcpAcceptanceRelease.lean` checks it, and the other files check
theorems it is built from.

No proof is left unfinished: the build refuses `sorry`, `axiom`
declarations and `native_decide`. Each library's release theorems are
listed in `tools/lean/required/Required/`, and the build checks that each
rests only on Lean's standard axioms.

**The native public calls follow the network model.**
[`public_net_trace_correspondence`](crates/stack/verification/StackProofs/Top/Glue/PollNetTrace.lean)
starts from the actual constructor state and follows any finite sequence
of returned calls to the translated public interface, including the poll
methods. It accounts for the final model state, ordered device frames
and accepted UDP datagrams. The release checks also
cover owned and borrowed loopback exchanges and the TCP close, read,
settlement and reuse traces.

### What the proofs assume

- That Charon and Aeneas translate the Rust correctly, and that Lean is
  correct.
- That Aeneas's library models the standard library's `AsRef` and
  `AsMut` correctly. The general theorems take storage laws as hypotheses
  (`SliceLawful` and `RowsLawful` in
  `crates/base/core/verification/StorageLaws.lean`). The laws are proved from
  that model for fixed-size arrays (`sliceLawful_array`, in the same
  file), and for `[T]`, `&mut [T]` and `Vec<T>` (`sliceLawful_slice`,
  `sliceLawful_mutSlice`, `sliceLawful_vec` and the row and place laws
  beside them, in
  `crates/base/core/verification/CoreProofs/Lemmas/StorageSliceVec.lean`).
- That the allocator answers `Vec::try_reserve_exact` as the model in
  `crates/net/verification/NetModels/TryReserveExact.lean` says. The model may
  refuse any request, so no theorem assumes there is memory. But it answers
  equal requests equally: no theorem covers a run in which the allocator
  grants a request and refuses a later one for as many values of the same
  type.
- That the Lean specifications say what the RFCs say. Review and the
  acceptance files check this; no proof can.

### What is not proved yet

- `Builder::build_in` and the other parts of `fictionet-net` that are not
  translated (`left_out` in `tools/xtask/src/main.rs` lists them).
- Termination of an arbitrary device or an unbounded stream of incoming
  frames. The public trace theorem covers finite sequences of calls that
  return, including errors and refusals.
- That the joined theorems are not empty. No acceptance file applies
  them yet.
- The router (`fictionet-router`). It is tested beside Linux, but not
  translated, and no theorem covers it.
- DHCP and DNS. Their engine crates are translated and have proofs of
  their own, outside the stack theorems.
- A bound on the work of a whole `poll`. The `*Work` libraries bound the
  steps of many single calls, counted on a copy of the translation that
  counts each step: for example `StackWork.Tcp.tcp_arrive_bounded`, in
  `crates/stack/verification/work/StackWork/Tcp/Arrive/Bounded.lean`. None of
  them is among the stack's release theorems yet, and none covers a whole
  `poll`.
- Floods. No table grows, so an attacker cannot exhaust memory. But an
  attacker can fill the slots for new TCP connections and the slots for
  reassembling fragments.

### Translated crates

These crates have a checked-in Lean translation, in
`<crate>/verification/generated/`:

- `crates/stack/` and the four crates under `crates/layers/`.
- Every crate under `crates/protocols/`.
- Every crate under `crates/interfaces/` except `sockets`.
- The DHCP, DNS and HTTP/1 crates under `crates/engines/`.
- Under `crates/base/`: `codec`, `core`, `core-examples`, `crypto/kdf`, `pz`,
  `pz/check` and `simd`.
- `crates/wire/`.
- `crates/net/`, except what `left_out` in `tools/xtask/src/main.rs` lists.

The rest are not translated. Among them are the other engines,
`crates/router/`, `crates/base/crypto` and `crates/tls-rustls/`. A translated crate is not
necessarily proved: the release theorems are what is proved.

### Checking it yourself

Install Rust with [rustup](https://rustup.rs) (the toolchain is pinned in
`rust-toolchain.toml`) and Lean with
[elan](https://github.com/leanprover/elan) (the version is pinned in
`lean-toolchain`). Then, from the repository root:

```sh
lake build layerTcp      # one layer's proofs: layerTcp, layerIp, layerUdp, layerLink
lake build stack         # the joined stack theorems
lake build net           # net_meets_rfc_open and net_on_time_open
lake build               # every Lean library
```

`cargo xtask verify` runs every check in the repository at once. Among
them:

- The Rust checks of every crate: `rustfmt`, clippy, tests and docs.
- `cargo xtask aeneas --check`: each Lean translation matches its Rust.
- `cargo xtask rfc-quotes`: each quote matches its RFC.
- `lake build --wfail`: every proof, with warnings as errors.

It needs a build directory. The first run builds Charon and Aeneas, at
the versions the Lean package pins, with `rustup` and opam's `dune`. They
stay in the repository's git folder, one build for all its worktrees.
`cargo xtask verify --help` lists every check.

```sh
CARGO_TARGET_DIR=<dir> cargo xtask verify
```

### Tests

- `cargo test -p fictionet-net` runs the unit and integration tests. Some
  of them are programs written for smoltcp's API
  (`crates/net/tests/suite/smoltcp_api.rs`).
- `cargo xtask difftest` compares Fictionet with Linux and with smoltcp
  on the same connections. Linux runs in a QEMU virtual
  machine connected only to the test. It needs `qemu-system-x86_64` and
  `/dev/kvm`; see [`tools/difftest/README.md`](tools/difftest/README.md).
- `cargo bench -p fictionet-net-bench --bench against` runs the same
  program on Fictionet and on smoltcp 0.14 and reports instructions per
  call. With `--features bench-lwip` and `LWIP_SRC` naming an lwIP 2.1.3
  source tree, it runs lwIP too.

## Building

`fictionet-net` is `no_std`. Its features:

| Feature | Default | What it does |
|---|---|---|
| `std` | yes | Uses the standard library. Turns on `alloc`. |
| `alloc` | yes | Lets `Builder::build` allocate a network's memory once, when it is made. |
| `socket-tcp-cubic` | yes | Adds CUBIC congestion control (RFC 9438) next to Reno. |
| `small` | no | Makes the code smaller by inlining less. |

With `default-features = false` it needs neither the standard library nor
a heap: use `Builder::build_in` with memory from `net_storage!`. It builds for
bare-metal targets, for example:

```sh
cargo build -p fictionet-net --no-default-features --target thumbv7em-none-eabihf
```

The workspace builds with the Rust 1.99.0 toolchain pinned in
`rust-toolchain.toml`. The workspace denies `unsafe` code, and
`fictionet-net` forbids it. The repository has three exceptions. One is a
SIMD dispatch in `crates/base/simd/src/dispatch.rs`, which the stack does not
call. Another is a libc call in the benchmark harness. The third is
`fictionet-c`, the C API, which reads the pointers C passes; each of its
unsafe blocks says why it is sound.

## Repository layout

| Folder | What it holds |
|---|---|
| [`crates/net/`](crates/net/) | `fictionet-net`: the API you use (`Net`, `Interface`, the socket set, `Device`, `poll`), its tests, and the whole-stack theorems. |
| [`crates/fictionet-c/`](crates/fictionet-c/) | `fictionet-c`: the C API over `fictionet-net`, its header, examples and tests. |
| [`crates/stack/`](crates/stack/) | `fictionet-stack`: the four layers joined into one stack, with the joined theorems. |
| [`crates/layers/`](crates/layers/) | The link, IP, UDP and TCP layer crates, each with its translation and proofs. |
| [`crates/interfaces/`](crates/interfaces/) | The records neighboring layers pass to each other. |
| [`crates/base/`](crates/base/) | Shared crates: the layer joins and storage traits (`fictionet-core`), codecs, cryptography, SIMD helpers. |
| [`crates/protocols/`](crates/protocols/) | Parsers and encoders for wire formats (DNS, DHCP, HTTP/1 to HTTP/3, QUIC, TLS, SSH, X.509 and others), with no I/O. |
| [`crates/engines/`](crates/engines/) | Protocol state machines with no I/O: DHCP, DNS, HTTP/1, HTTP/2, HTTP/3, Modbus, MPTCP and SSH. |
| [`rfc/`](rfc/) | The Lean specifications of the RFCs, and the RFC texts they quote (`rfc/texts/`). |
| [`crates/router/`](crates/router/) | `fictionet-router`: a router between ports, for IPv4 and IPv6, over Ethernet or bare IP. |
| [`crates/wire/`](crates/wire/) | A simulated network between hosts, for tests. |
| [`crates/fictionet/`](crates/fictionet/) | One crate that re-exports the others under one name. |
| [`crates/tls-rustls/`](crates/tls-rustls/) | A TLS server over a byte stream, using rustls. |
| [`tools/`](tools/) | `cargo xtask`, the differential tests, the benchmarks and the Lean checking tools. |
| [`docs/`](docs/) | How the proofs are laid out and written ([`docs/proofs.md`](docs/proofs.md)). |

`lakefile.lean` is the one Lean package for the repository, with one
library per folder of Lean files.

## Contributing and security

See [.github/CONTRIBUTING.md](.github/CONTRIBUTING.md) for the lints, style and checks.
Report security problems privately as [.github/SECURITY.md](.github/SECURITY.md) says.

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE)
or the [MIT license](LICENSE-MIT), at your option.
