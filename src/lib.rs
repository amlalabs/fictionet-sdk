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
//! A world's time and randomness come from its [`Cx`]. Randomness starts
//! from a seed. With real sandboxes it runs on real time ([`run`]).
//! In a test it runs on simulated time ([`lab`]), where the same seed and
//! ordered inputs, interests and limits give the same observations and stamps.
//! [Repeatable runs](guide::running#repeatable-runs) lists the requirements and
//! runtime boundaries. [`running`](guide::running) is the guide;
//! [`run`], [`lab`] and [`Cx`] document runtime operations.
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
//! # A world in code
//!
//! A world is an async function. It receives a context ([`Cx`], described
//! below) and the sandboxes that attach to it ([`Attachments`]). Here is
//! the start of one:
//!
//! ```
//! use fictionet::stdlib::network::{LINK_OUTPUT, Shaper, net::Role};
//! use fictionet::{Attachments, Cx, Result, stdlib, time::ms};
//!
//! async fn world(fcx: Cx, mut attachments: Attachments) -> Result {
//!     let budget = fcx.budget(256 << 20); // what the sandbox may hold in the world
//!     let agent = attachments.get(&fcx, "agent", &budget).await?;
//!     let (link, mine) = fictionet::pair_with_limit(LINK_OUTPUT);
//!     let ends = vec![(agent.into(), Role::Attachment), (mine, Role::Gateway)];
//!     fictionet::fabric::add(&fcx, Shaper::delay(ms(50)), ends);
//!     let (v4, v6, _) = stdlib::network::ip::split_versions(&fcx, link);
//!     // route v4 and v6 through a stdlib::network::net::Fabric
//!     Ok(())
//! }
//! ```
//!
//! The first line waits for the sandbox named `agent` to attach. The next
//! three put a 50 ms delay in front of it, a [`Shaper`] in the run's
//! fabric between the agent's end and a new one, and the one after splits
//! its traffic into IPv4 and IPv6. A complete world would go on to
//! connect `v4` and `v6` to more stdlib code, such as a router and the
//! machines behind it. The delay and the split each return immediately
//! and hand on new ends for the next call to use:
//!
//! [`Shaper`]: stdlib::network::Shaper
//!
#![doc = include_str!("../docs/diagrams/world.svg")]
//!
//! A few types do all the work in that example:
//!
//! - An [`End`] is one end of a link that carries IP packets: you send
//!   packets into it and receive packets from it. Every piece of a world
//!   talks to the next piece through an `End`.
//! - [`pair`] makes two connected ends. A packet sent into one comes out
//!   of the other. It is how you join two pieces of a world by hand.
//! - An [`Attachment`] is one attached sandbox, as seen by the world. It
//!   turns into an `End` like any other, so stdlib functions take it
//!   directly.
//!   [`Attachments`] hands them to the world by name or in arrival order.
//! - A [`Cx`] is the context that world code runs in. World code reads
//!   Fictionet's clock, waits, draws random numbers and starts background
//!   tasks through it.
//!   Background tasks belong to a [region](Cx#regions), a group of tasks
//!   that are cancelled together. Cancelling the region stops all of its
//!   tasks, and a region ends only after all of its tasks have ended. So a
//!   task can outlive the function that started it, but never its region.
//!   [What ends what](guide::running#what-ends-what) lists every case.
//! - [`Packet`] holds the raw bytes of one IP packet.
//!
//! These types, at the crate root, are the core of Fictionet. The core
//! moves packets but never parses them. Addresses, ports, names, routing,
//! TCP, TLS and HTTP are all in [`stdlib`], built on these types. For a
//! whole network of websites in a few lines, see [`stdlib::web`]. The core
//! runs a world's tasks as the procs of one [`world::World`], stepped by the
//! future [`run`] returns, which [`block_on`] polls.
//!
//! # Running a world
//!
//! Fictionet does not own `main` or the executor. A world runs inside an
//! ordinary program, and this is the whole of `main`:
//!
//! ```no_run
//! # use fictionet::{Attachments, Cx, Result};
//! # async fn world(_fcx: Cx, _attachments: Attachments) -> Result { Ok(()) }
//! fn main() -> fictionet::Result {
//!     let (attacher, attachments) = fictionet::attachments();
//!     let socket = fictionet::WorldSocket::UnixSocket("/run/fictionet/world.sock".into());
//!     let _listening = fictionet::listen(socket, attacher)?;
//!     std::thread::spawn(move || {
//!         fictionet::block_on(fictionet::run(fictionet::Seed::random(), |fcx| world(fcx, attachments)))
//!     }).join().expect("the world thread panicked")
//! }
//! ```
//!
//! [`attachments`] makes the channel that sandboxes arrive through. [`listen`]
//! opens the world socket that the [`WorldSocket`] names, so that each
//! `fictionet attach` that connects arrives in that channel. [`run`] turns the
//! world function into one future. Its poll never blocks. [`block_on`] drives
//! its wall-clock timers and waits between polls on the world's own thread
//! until the world ends. A real run that only waits for wakers can use any
//! executor. Each world is its own process, with no central daemon. It has the
//! host's real network, so world code can also reach the internet or a
//! database. [`running`](guide::running) explains each step, how a world stops,
//! and how to run one in a test with no socket at all.
//!
//! # Services on a network
//!
//! Most worlds are a network of hosts, each answering some protocols. Three
//! stdlib modules make one in a few lines:
//!
//! - [`stdlib::layer`]: a [`Layer`](stdlib::layer::Layer) is one protocol
//!   between the carrier below it and what it offers above, with no I/O.
//!   Layers stack on any carrier with the semantics they need: TLS on TCP,
//!   HTTP on TLS, an application on HTTP/2 streams or SSH channels. A server
//!   is a stack with nothing above it.
//! - [`stdlib::services::stack`]: the runners that move bytes, time and work
//!   between a stack and a live connection or UDP socket, and nothing else.
//! - [`stdlib::world::net`]: a [`Net`](stdlib::world::net::Net) builds the
//!   network around the [`Host`](stdlib::world::net::Host)s it is given: the
//!   sandboxes' subnet with DHCP, a resolver at the gateway that answers
//!   every host's names, a router, one machine per address, and each host's
//!   stacks on their ports.
//!
//! HTTP is a stack too ([`stdlib::web::httpd`]): a router whose handlers get
//! byte bodies, or any tower service such as an axum `Router`. Here a web
//! server and an echo run on two hosts:
//!
//! ```
//! # {
//! use std::convert::Infallible;
//! use fictionet::{Attachments, Cx, Result};
//! use fictionet::stdlib::layer::{Admit, Audit, ByteStream, Env, Layer, StreamCommand, StreamEvent, Top};
//! use fictionet::stdlib::web::httpd::Server;
//! use fictionet_extras::httpd::tower;
//! use fictionet::stdlib::world::net::Net;
//!
//! /// Sends back every byte it gets, and ends its side when the client
//! /// ends theirs.
//! #[derive(Audit, Default)]
//! struct Echo {
//!     out: Option<StreamCommand>,
//! }
//!
//! impl Layer for Echo {
//!     type Lower = ByteStream;
//!     type Upper = Top;
//!     type Report = Infallible;
//!     type Timer = ();
//!     type Work = ();
//!     type Done = ();
//!     type Error = Infallible;
//!
//!     fn on_event(&mut self, _: &mut Env<'_, Infallible>, event: StreamEvent) -> std::result::Result<Admit<StreamEvent>, Infallible> {
//!         match event {
//!             StreamEvent::Written(_) => {}
//!             StreamEvent::Reset => self.out = None,
//!             // One reply at a time: the next waits until this one is taken.
//!             event if self.out.is_some() => return Ok(Admit::Blocked(event)),
//!             StreamEvent::Data(bytes) => self.out = Some(StreamCommand::Write(bytes)),
//!             StreamEvent::Ended => self.out = Some(StreamCommand::End),
//!         }
//!         Ok(Admit::Taken)
//!     }
//!
//!     fn on_command(&mut self, _: &mut Env<'_, Infallible>, command: Infallible) -> std::result::Result<Admit<Infallible>, Infallible> {
//!         match command {}
//!     }
//!
//!     fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
//!         self.out.take()
//!     }
//!
//!     fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
//!         None
//!     }
//! }
//!
//! async fn world(fcx: Cx, attachments: Attachments) -> Result {
//!     let site = tower(axum::Router::new().route("/", axum::routing::get(|| async { "hello\n" })));
//!     // Hosts without a fixed address get one from public CDN space.
//!     Net::new(fictionet_extras::network::cdn_pools())
//!         .host("www", |h| h.dns_name("www.example.test").port_server(80, Server::new(site)))
//!         .host("echo", |h| h.dns_name("echo.example.test").tcp_stack(7, fictionet::stdlib::layer::Discard, |_| Echo::default()))
//!         .start(&fcx, attachments)
//! }
//! # }
//! ```
//!
//! [`stdlib::web::Sites`] is a preset on `Net` for a world of websites. The
//! guide in `docs/services.md` walks through stacks and `Net` step by step.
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
mod block_on;
mod cable;
mod cx;
mod entropy;
mod environment;
mod error;
#[cfg(fuzzing)]
#[doc(hidden)]
pub mod fuzzing;
pub mod guide;
#[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
#[allow(unsafe_code, reason = "Linux listener and readiness system calls")]
mod listen;
mod packet;
mod packet_queue;
#[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
#[doc(hidden)]
pub mod relay;
pub use entropy::{Entropy, Label, Seed, SeededEntropy, Stream};
pub mod run;
pub mod stdlib;
pub mod sync;
#[allow(unsafe_code, reason = "operating system entropy")]
mod sys;
pub mod time;
#[cfg(feature = "tokio")]
pub mod tokio;
pub mod world;

/// The extension traits. Import this to call methods such as
/// [`read`](stdlib::network::ConnectionExt::read).
///
/// ```
/// use fictionet::prelude::*;
/// ```
pub mod prelude {
    pub use crate::stdlib::network::{ConnectionExt, DatagramSocketExt};
    #[cfg(feature = "tokio")]
    pub use crate::tokio::ConnectionTokioExt;
}

pub use attach::{AttachError, Attacher, Attachment, Attachments, attachments};
pub use block_on::block_on;
pub use cable::{End, IntoLink, PACKET_COST, Recv, RecvError, pair, pair_with_limit};
pub use cx::{
    Cancelled, Cx, FromCancelled, JoinError, RaceError, Run, RunStep, Task, Timer, UntilCancelled,
};
pub use error::{Error, ErrorChain};
pub use fictionet_buf::{Budget, Budgets, Charge, Chunk, Pool};
#[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
pub use listen::{Listening, ParseWorldSocketError, WorldSocket, listen};
pub use packet::{Checksums, Packet};
pub use run::fabric;
pub use run::lab;
pub use run::outside;
pub use run::run;
pub use run::{
    Async, AsyncProcs, AsyncState, BoxedConnection, RunConnection, RunDatagramSocket, RunMode,
    RunProc, RunWake,
};
pub use run::{
    InRegion, JobRegion, JobStart, Keeping, KeptAsk, KeptWorks, WorkProc, Outside, RunBoxed, RunBoxedWork, RunPickStep, RunWork,
    Spawn, Spawned, TaskWorks, Waking,
};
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
