#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

//! Fictionet: a simulated internet for AI agent evals and RL environments.
//!
//! Fictionet lets you decide what an AI agent sees when it uses the network.
//! You write a *world*: an ordinary Rust program that decides what every
//! name resolves to, which sites exist, what they serve over TLS under the
//! world's own certificate authority, and how packets are routed, delayed
//! and dropped. Then you attach the agent's sandbox to it. From inside the
//! sandbox, the agent's own tools (`curl`, `dig`, `ping`, a browser) see the
//! world as the whole network.
//!
//! Use it to build evals, RL environments and tests where the network is part
//! of the task: a tampered website, a slow or lossy link, a hijacked route, an
//! impostor service.
//!
//! Every world defines and emits its own typed observations. Optional stdlib
//! pieces provide packet decoding, capture files and page streaming.
//!
//! # How a sandbox connects to a world
//!
//! The world runs as its own process and listens on a Unix socket, such as
//! `/run/fictionet/world.sock`. Next to each sandbox, you run
//! `fictionet attach`. In the most common setup, attach makes a network
//! device, `tun0`, inside the sandbox's network namespace, and routes the
//! sandbox's traffic through it. Every packet the sandbox sends through
//! `tun0` goes to the world, and every packet the world sends back comes
//! out of `tun0`. The agent needs no proxy settings and no special
//! software.
//!
//! Attach adds `tun0` and its routes, and leaves the rest of the namespace
//! as it was. So `tun0` is the sandbox's only way out when the namespace
//! has no other interface, such as a new one from `ip netns add`. In a
//! namespace that already has one, such as a Kubernetes pod's `eth0`,
//! attach can take that interface down first (`--down-link`).
//!
//! <style>.fn-attach > svg {display:block;width:100%;max-width:696px;min-width:480px;height:auto}</style>
//! <div class="fn-attach" style="overflow-x:auto;margin:1.25em 0">
#![doc = include_str!("../docs/diagrams/attach.svg")]
//! </div>
//!
//! This command, run as root on the host, attaches the network namespace
//! `/run/netns/agent` as a sandbox named `agent`. `--world` names the
//! world's socket, `--name` the sandbox, and `attach tun` asks for a
//! `tun0` device. `--netns` is the namespace to put it in. The last six
//! flags give the sandbox an address, a gateway and a DNS server inside
//! the world, for both IPv4 and IPv6, because attach runs no DHCP for
//! `tun`:
//!
//! ```text
//! fictionet attach tun --world unix:/run/fictionet/world.sock --name agent \
//!     --netns /run/netns/agent \
//!     --ip-addr 10.0.0.2/24 --gateway 10.0.0.1 --dns 10.0.0.1 \
//!     --ip-addr-v6 2001:db8::2/64 --gateway-v6 2001:db8::1 --dns-v6 2001:db8::1
//! ```
//!
//! Sandboxes can attach and detach at any time while the world runs. Each one
//! has a name, and the world receives it as an [`Attachment`]. A virtual
//! machine attaches through its network card instead (`attach tap`). A sandbox
//! that cannot have a network device, because it has no privileges at all, can
//! attach through a proxy (`attach http-proxy` or `attach socks5`). Whatever
//! the type, the world receives IP packets: [`lowering`](guide::lowering) shows
//! how each type turns what its sandbox sends into them.
//!
//! # Protocols
//!
//! The stdlib provides codecs (no I/O) for about a hundred protocols and
//! data formats, listed in the [module table](stdlib#modules). Their message
//! types parse and write bytes ([`Wire`](stdlib::codec::Wire)), and their
//! decoders cut items out of input ([`Decode`](stdlib::codec::Decode)).
//! HTTP has a ready server, [`stdlib::world::net::Net`] serves DHCP and runs a
//! DNS resolver ([`stdlib::services::dns`]), and
//! TLS is built in. For other protocols, a world writes a server
//! [layer](stdlib::layer) around the module's decoder.
//! The codecs also work in unit tests and fuzz targets. The
//! [`stdlib::dissect`] adapters use them to inspect caller-supplied packets.
//! See [Changing a protocol by copying it](stdlib#changing-a-protocol-by-copying-it).
//!
//! # Watching a world
//!
//! Each world owns its observation types, views, and page. The optional
//! [`stdlib::dissect`] and [`stdlib::pcap`] pieces inspect and export packets
//! supplied by the caller. With the `page` feature, `stdlib::page` streams
//! one concrete state type to a browser and supplies copyable socket UI pieces.
//!
//! # Where to go next
//!
//! 1. [`getting_started`](guide::getting_started): from `cargo build` to an
//!    HTTPS request from a sandbox, with every command and its output.
//! 2. [`running`](guide::running): the program around a world, and worlds in tests.
//! 3. [`lowering`](guide::lowering): how each attach type turns what its
//!    sandbox sends into IP packets, and what the world sees from each.
//! 4. [`stdlib`], then [`stdlib::world::net`] and [`stdlib::layer`]: the
//!    networking pieces a world is built from, and a network of hosts and
//!    services in a few lines. [`stdlib::web`] does the same for websites.
//! 5. [`stdlib::dissect`]: packet inspection built on the protocol decoders.
//! 6. [`proto`](guide::proto): the protocol between attach and a world, if you
//!    want to write your own attach.
//! 7. [`roadmap`](guide::roadmap): what is planned, such as attaching remote
//!    sandboxes.
//!
//! # Features and dependencies
//!
//! | Feature | What it gates | Implies | Default |
//! |---|---|---|---|
//! | `listen` | [`listen`] and [`WorldSocket`]: sandboxes that `fictionet attach` connects over a Unix socket | — | Yes |
//! | `tokio` | Tokio adapters and axum upgrades | — | No |
//! | `page` | One typed state stream and copyable terminal and screen components | `tokio` | No |
//! | `web-proxy` | `web::proxy` and `web::forward`, with an injected `Upstream` transport | — | No |
//!
//! Fictionet always uses the Rust standard library and its mutexes
//! ([`sync::Mutex`]). Real clocks, OS entropy and HTTP servers are
//! available without features, and native world sockets with the default
//! `listen`. A build without `listen` has no socket system calls: its
//! sandboxes come only from [`Attacher::attach`]. The default build has no
//! tokio, hyper or h2 dependency. Pcapng encoding in [`stdlib::pcap`] needs no file
//! I/O.
//!
//! # In a browser
//!
//! The library also builds for `wasm32-unknown-unknown`, with
//! no features needed for HTTP/1.1 and HTTP/2. A world
//! then runs inside a page: [`run`],
//! [`Cx`] and its timers, [`block_on`], [`pair`], [`attachments`], the
//! [`stdlib`] with smoltcp, DNS, `web::Sites` and TLS (rustls with the
//! run-aware provider and ring, whose C code needs a clang with the wasm32
//! target). Packet dissection and pcapng encoding work in a browser too.
//! The page plays the sandboxes through [`Attacher::attach`],
//! whose [`End`] carries raw IP packets.
//!
//! What needs an operating system is left out of that build: [`listen`],
//! [`WorldSocket`]. The clocks come from `performance.now()` and
//! `Date.now()`, random bytes from `crypto.getRandomValues`, and timers
//! from `setTimeout`. In a page, hand [`run`] to the event loop with
//! `wasm_bindgen_futures`. [`block_on`] also works, but spins between
//! timers. Opt-in axum upgrades still use hyper, whose internal clock is
//! unavailable on this target. [`httpd`](stdlib::web::httpd) says how the
//! native HTTP/2 server keeps time.

#![warn(missing_docs)]
#![deny(unsafe_code, unsafe_op_in_unsafe_fn)]
#![cfg_attr(
    not(all(feature = "tokio", feature = "web-proxy", feature = "listen")),
    allow(rustdoc::broken_intra_doc_links, rustdoc::private_intra_doc_links)
)]
#![cfg_attr(docsrs, feature(doc_cfg))]

// Protocol files use the same imports here and when copied into a user crate.
extern crate self as fictionet;

/// Counts what the code under a Kani proof allocates: see
/// verification/resources/kani/counting.rs.
#[cfg(kani)]
#[allow(unsafe_code)]
#[path = "../verification/resources/kani/counting.rs"]
mod counting;

/// The unit tests' allocator, which counts what each thread allocates, and
/// the cost bounds the replays among them hold each step to: see
/// verification/README.md, "Resource properties".
#[cfg(test)]
#[allow(unsafe_code)]
#[path = "../verification/resources/alloc.rs"]
mod alloc;
#[cfg(test)]
#[path = "../verification/resources/cost.rs"]
mod cost;

mod attach;
mod entropy;
mod error;
#[cfg(fuzzing)]
#[doc(hidden)]
pub mod fuzzing;
pub mod guide;
mod packet;
mod packet_queue;
#[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
#[doc(hidden)]
pub mod relay;
pub use entropy::{Entropy, Label, Seed, SeededEntropy, Stream};
pub mod stdlib;
pub mod sync;
#[allow(unsafe_code, reason = "operating system entropy")]
mod sys;
pub mod time;
pub mod world;

pub use attach::AttachError;
pub use error::{Error, ErrorChain};
pub use fictionet_buf::{Budget, Budgets, Charge, Chunk, Pool};
pub use packet::{Checksums, PACKET_COST, Packet};
pub use sys::random_bytes;

/// The result type of a world, and of most Fictionet functions that can
/// fail. Any error type that implements [`std::error::Error`], `Send` and
/// `Sync` converts into [`Error`] with `?`.
pub type Result<T = (), E = Error> = std::result::Result<T, E>;

#[cfg(doctest)]
#[doc(hidden)]
#[doc = include_str!("../README.md")]
mod readme {}

/// Includes tokens when the SDK's `tokio` feature is enabled.
///
/// An optional `else` block supplies the tokens for builds without the
/// feature. Prefix the branches with `items` to select item definitions.
#[cfg(feature = "tokio")]
#[macro_export]
macro_rules! cfg_tokio {
    (items { $($enabled:tt)* } else { $($disabled:tt)* }) => { $($enabled)* };
    ({ $($enabled:tt)* } else { $($disabled:tt)* }) => {{ $($enabled)* }};
    ($($enabled:tt)*) => { $($enabled)* };
}

/// Includes tokens selected by the SDK's `tokio` feature.
#[cfg(not(feature = "tokio"))]
#[macro_export]
macro_rules! cfg_tokio {
    (items { $($enabled:tt)* } else { $($disabled:tt)* }) => { $($disabled)* };
    ({ $($enabled:tt)* } else { $($disabled:tt)* }) => {{ $($disabled)* }};
    ($($enabled:tt)*) => {};
}

/// Includes tokens when the SDK's `web-proxy` feature is enabled.
///
/// An optional `else` block supplies the tokens for builds without the
/// feature. Prefix the branches with `items` to select item definitions.
#[cfg(feature = "web-proxy")]
#[macro_export]
macro_rules! cfg_web_proxy {
    (items { $($enabled:tt)* } else { $($disabled:tt)* }) => { $($enabled)* };
    ({ $($enabled:tt)* } else { $($disabled:tt)* }) => {{ $($enabled)* }};
    ($($enabled:tt)*) => { $($enabled)* };
}

/// Includes tokens selected by the SDK's `web-proxy` feature.
#[cfg(not(feature = "web-proxy"))]
#[macro_export]
macro_rules! cfg_web_proxy {
    (items { $($enabled:tt)* } else { $($disabled:tt)* }) => { $($disabled)* };
    ({ $($enabled:tt)* } else { $($disabled:tt)* }) => {{ $($disabled)* }};
    ($($enabled:tt)*) => {};
}
