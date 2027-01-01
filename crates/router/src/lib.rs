#![no_std]
//! A router between networks, for IPv4 and IPv6, that runs inside your program.
//!
//! It takes the packets that arrive on one network and sends them out on the
//! right other one. A function of yours decides which packets may pass. Use it to
//! join virtual machines, to keep guests apart from the office, or to build a
//! network of several computers in one test.
//!
//! A [`Net`](fictionet_net::Net) is one computer with sockets. A [`Router`] is the
//! box between the computers. The operating system is involved in neither.
//!
//! ```toml
//! [dependencies]
//! fictionet-router = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! getrandom = "0.4" # for the secrets of the ports
//! ```
//!
//! If you depend on the one crate `fictionet` instead, write `fictionet::router`
//! for `fictionet_router`, `fictionet::net` for `fictionet_net` and `fictionet`
//! for `fictionet_core`.
//!
//! # A first router
//!
//! This one joins a local network to the internet. `lan` and `wan` are two network
//! cards of yours: anything that is a [`Device`](fictionet_net::phy::Device).
//!
//! ```
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::Route;
//! use fictionet_net::phy::Device;
//! use fictionet_net::time::Instant;
//! use fictionet_net::address::HardwareAddress;
//! use fictionet_router::{LinkSecrets, Port, Router, Slot};
//!
//! const WAN: usize = 1;
//!
//! fn run<D: Device>(
//!     (lan, lan_address, lan_secrets): (D, HardwareAddress, LinkSecrets),
//!     (wan, wan_address, wan_secrets): (D, HardwareAddress, LinkSecrets),
//!     mut wait_until: impl FnMut(Option<Instant>) -> Instant,
//! ) -> Result<(), Box<dyn std::error::Error>> {
//!     // The router's own address on each network.
//!     let inside = Cidr::new(Address::V4([198, 51, 100, 1]), 24)?;
//!     let outside = Cidr::new(Address::V4([192, 0, 2, 2]), 24)?;
//!     let ports = [
//!         Port::new(lan, lan_address, lan_secrets, &[inside])?,
//!         Port::new(wan, wan_address, wan_secrets, &[outside])?,
//!     ];
//!     // Memory for 64 packets of up to 1500 bytes. There is no rule, so every packet passes.
//!     let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
//!         // Everything else goes to the provider's router, out of port 1.
//!         .routes([(WAN, Route::new_ipv4_gateway([192, 0, 2, 1].into()))])
//!         .build()?;
//!
//!     let mut now = Instant::ZERO;
//!     loop {
//!         router.poll(now);
//!         // Sleep until a card has a packet, or until this time.
//!         now = wait_until(router.poll_at(now));
//!     }
//! }
//! ```
//!
//! - **Ports.** A [`Port`] of the router is a place for a network: a device and the
//!   router's own addresses there. Its number is its place in the list, from 0. This
//!   has nothing to do with the port numbers of TCP and UDP.
//! - **Routes.** The router knows the networks its ports are on. A route names the
//!   next router for the others, and the port it is behind.
//! - **The computers** on each network need the router's address there as their own
//!   route, `198.51.100.1` for those on `lan`. The router does not announce itself, so
//!   set this on each of them.
//! - **Memory.** All of it is in the [`Slot`]s you hand in, one for each packet that
//!   the router can hold. The [`Router`]'s page says how many to take.
//!
//! # Rules
//!
//! A rule decides what may pass. It is a function that sees each packet and where it
//! is about to go, its [`Hop`]:
//!
//! ```
//! use fictionet_router::{Hop, Origin, Packet, Refusal};
//!
//! const LAN: usize = 0;
//! const GUESTS: usize = 1;
//!
//! fn guests_stay_out(packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
//!     match (packet.origin(), hop) {
//!         (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => Err(Refusal::Drop),
//!         _ => Ok(()),
//!     }
//! }
//! ```
//!
//! Give it to [`Builder::rule`]. Without a rule every packet passes. A pair of rules is a rule too:
//! `(guests_stay_out, no_mail)` asks the first, then the second.
//!
//! A rule sees packets, not connections. With this one the local network can't open a
//! connection to a guest either, because the guest's answers are dropped. To let those
//! through, remember who was spoken to. Such a rule is a type of yours that implements
//! [`Rule`]:
//!
//! ```
//! use fictionet_core::Endpoint;
//! use fictionet_router::{Hop, Origin, Packet, Refusal, Rule};
//! use std::collections::HashSet;
//!
//! const LAN: usize = 0;
//! const GUESTS: usize = 1;
//!
//! /// Guests may answer the local network, and nothing else there.
//! #[derive(Default)]
//! struct GuestsOnlyAnswer {
//!     /// Who on the local network spoke to which guest.
//!     spoken: HashSet<(Endpoint, Endpoint)>,
//! }
//!
//! impl Rule for GuestsOnlyAnswer {
//!     fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
//!         match (packet.origin(), hop) {
//!             (Origin::Port(LAN), Hop::Port { port: GUESTS, .. }) => {
//!                 if let Some(flow) = packet.flow()? {
//!                     self.spoken.insert((flow.source, flow.destination));
//!                 }
//!                 Ok(())
//!             }
//!             (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => match packet.flow()? {
//!                 Some(flow) if self.spoken.contains(&(flow.destination, flow.source)) => Ok(()),
//!                 _ => Err(Refusal::Drop),
//!             },
//!             _ => Ok(()),
//!         }
//!     }
//! }
//! ```
//!
//! In a router that runs for long, also forget the pairs that were not used for a while:
//! [`Packet::time`] tells when a packet came.
//!
//! # A whole program
//!
//! Two computers, a router between them, and a rule, all in one program that runs
//! anywhere. A guest may use the web server in the office and nothing else there.
//!
//! ```
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! use fictionet_net::time::Instant;
//! use fictionet_net::address::{HardwareAddress, IpProtocol};
//! use fictionet_net::{Net, OwnedNet, Route, Secrets};
//! use fictionet_router::{Hop, LinkSecrets, Packet, Port, Refusal, Router, Slot};
//! use std::error::Error;
//!
//! const OFFICE: usize = 0;
//! const GUESTS: usize = 1;
//!
//! fn only_web(packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
//!     if !matches!(hop, Hop::Port { port: OFFICE, .. }) {
//!         return Ok(());
//!     }
//!     match packet.flow()? {
//!         Some(flow) if flow.protocol == IpProtocol::Tcp && flow.destination.port == 80 => Ok(()),
//!         _ => Err(Refusal::Drop),
//!     }
//! }
//!
//! fn main() -> Result<(), Box<dyn Error>> {
//!     let ports = [port([10, 0, 1, 1])?, port([10, 0, 2, 1])?];
//!     let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 16])
//!         .rule(only_web)
//!         .build()?;
//!     let mut office = computer([10, 0, 1, 9], [10, 0, 1, 1])?;
//!     let mut guest = computer([10, 0, 2, 9], [10, 0, 2, 1])?;
//!
//!     let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
//!     let mut listener = office.listen(80, 16, buffers, options)?;
//!     let server = Address::V4([10, 0, 1, 9]);
//!     let web = guest.connect((server, 80), LocalPort::Any, buffers, options)?;
//!     guest.tcp_mut(&web).send(b"hello")?;
//!     let _ssh = guest.connect((server, 22), LocalPort::Any, buffers, options)?;
//!
//!     let mut stream = None;
//!     for ms in 0..100 {
//!         let now = Instant::from_millis(ms);
//!         for (port, computer) in [(OFFICE, &mut office), (GUESTS, &mut guest)] {
//!             let cable = router.device_mut(port).ok_or("no such port")?;
//!             // The computer is at the other end of the router's cable.
//!             cable.turn();
//!             computer.poll(now, cable);
//!             cable.turn();
//!         }
//!         router.poll(now);
//!         if let Some(accepted) = office.accept(&mut listener)? {
//!             stream = Some(accepted);
//!         }
//!     }
//!
//!     let stream = stream.ok_or("the guest did not get through")?;
//!     let mut buffer = [0; 64];
//!     let n = office.tcp_mut(&stream).recv(&mut buffer)?;
//!     assert_eq!(&buffer[..n], b"hello");
//!     let counts = router.counts(GUESTS).ok_or("no such port")?;
//!     assert_eq!(counts.refused, 1); // the packet for port 22
//!     Ok(())
//! }
//!
//! /// A port with a new cable. `address` is the router's own there.
//! fn port(address: [u8; 4]) -> Result<Port<Cable>, Box<dyn Error>> {
//!     let secrets = LinkSecrets {
//!         neighbor_times: random()?,
//!         duplicate_address_nonces: random()?,
//!     };
//!     let network = Cidr::new(Address::V4(address), 24)?;
//!     Ok(Port::new(Cable::new(), HardwareAddress::Ip, secrets, &[network])?)
//! }
//!
//! /// A computer at `address`, which sends all it has for others to `router`.
//! fn computer(address: [u8; 4], router: [u8; 4]) -> Result<OwnedNet, Box<dyn Error>> {
//!     let secrets = Secrets {
//!         tcp_sequence_numbers: random()?,
//!         tcp_ports: random()?,
//!         udp_ports: random()?,
//!         ipv4_identifications: random()?,
//!         neighbor_times: random()?,
//!         duplicate_address_nonces: random()?,
//!     };
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets)
//!         .build(&mut Cable::new(), Instant::ZERO)?;
//!     net.set_ip_addrs(&[Cidr::new(Address::V4(address), 24)?])?;
//!     net.set_routes(&[Route::new_ipv4_gateway(router.into())])?;
//!     Ok(net)
//! }
//!
//! fn random() -> Result<[u8; 32], getrandom::Error> {
//!     let mut bytes = [0; 32];
//!     getrandom::fill(&mut bytes)?;
//!     Ok(bytes)
//! }
//!
//! /// One end of a cable: a queue of packets for each direction.
//! struct Cable {
//!     arriving: Loopback,
//!     leaving: Loopback,
//! }
//!
//! impl Cable {
//!     fn new() -> Self {
//!         let queue = Loopback::new(Medium::Ip);
//!         Self { arriving: queue.clone(), leaving: queue }
//!     }
//!
//!     /// Goes to the other end: what left there arrives here.
//!     fn turn(&mut self) {
//!         std::mem::swap(&mut self.arriving, &mut self.leaving);
//!     }
//! }
//!
//! impl Device for Cable {
//!     fn capabilities(&self) -> DeviceCapabilities {
//!         DeviceCapabilities { medium: Medium::Ip, max_transmission_unit: 1500, loopback: false }
//!     }
//!     fn receive(&mut self, now: Instant) -> Option<&[u8]> {
//!         self.arriving.receive(now)
//!     }
//!     fn release(&mut self) {
//!         self.arriving.release();
//!     }
//!     fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
//!         self.leaving.transmit(now, len)
//!     }
//!     fn send(&mut self) {
//!         self.leaving.send();
//!     }
//! }
//! ```
//!
//! This loop goes on by a millisecond each time. A program that runs for longer sleeps
//! until the earliest time that [`Router::poll_at`] and each `Net::poll_at` give, but
//! not while the `queued` of a `Loopback` says that packets still wait in it.
//!
//! [More programs](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/router/examples/src)
//! show a rate limit, address translation, virtual machines that come and go, and a
//! router without a heap.
//!
//! # A server on the router itself
//!
//! The router answers `ping` by itself. For sockets on it, make a `Net` with the router
//! as its device: see [`Router::attach`].
//!
//! # An IPv6 address from the provider
//!
//! Many providers announce an IPv6 prefix and their router in a Router Advertisement
//! (RFC 4861). The router here takes nothing from such a message, but your program can.
//! Your device sees every frame, so read the message there, with `fictionet_proto_link::ndp`
//! for example. Then set the address and the route:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::Route;
//! use fictionet_net::phy::Device;
//! use fictionet_net::time::Duration;
//!
//! const WAN: usize = 1;
//! /// The router's link-local address on the provider's network. Draw the second half at random,
//! /// so that no other machine there has it.
//! const LINK_LOCAL: [u8; 16] =
//!     [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x1c, 0x2d, 0x3e, 0x4f, 0x5a, 0x6b, 0x7c, 0x8d];
//!
//! /// What your program reads in an advertisement.
//! struct Advertisement {
//!     /// The address the message came from: the provider's router.
//!     from: [u8; 16],
//!     /// The Router Lifetime. Zero says not to use that router any more.
//!     lifetime: Duration,
//!     /// The prefix, of 64 bits and with the Autonomous flag set.
//!     prefix: [u8; 8],
//! }
//!
//! fn advertised<D: Device>(
//!     router: &mut OwnedRouter<D>,
//!     now: Instant,
//!     read: &Advertisement,
//! ) -> Result<(), Box<dyn std::error::Error>> {
//!     // The second half is that of the link-local address.
//!     let mut address = LINK_LOCAL;
//!     address[..8].copy_from_slice(&read.prefix);
//!     // These replace all addresses of the port. New ones are tested before they are used.
//!     router.set_ip_addrs(
//!         WAN,
//!         &[Cidr::new(Address::V6(LINK_LOCAL), 64)?, Cidr::new(Address::V6(address), 64)?],
//!     )?;
//!     // This replaces all routes.
//!     let mut routes = Vec::new();
//!     if read.lifetime > Duration::ZERO {
//!         let mut provider = Route::new_ipv6_gateway(read.from.into());
//!         provider.expires_at = Some(now + read.lifetime);
//!         routes.push((WAN, provider));
//!     }
//!     router.set_routes(routes)?;
//!     Ok(())
//! }
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let mut router = router()?;
//! # let from = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];
//! # let prefix = [0x20, 0x01, 0x0d, 0xb8, 0, 7, 0, 0];
//! # let read = Advertisement { from, lifetime: Duration::from_secs(1800), prefix };
//! # advertised(&mut router, Instant::ZERO, &read)?;
//! # Ok(())
//! # }
//! ```
//!
//! Call it for each advertisement, which makes the route last longer. The route ends by
//! itself. The address does not: an advertisement also says for how long it is valid, and
//! taking it away after that time is your program's work. To get an advertisement at once,
//! send a Router Solicitation from your device.
//!
//! # What happens to a packet
//!
//! It is the same for a packet that came in at a port, for one from the router's own
//! `Net`, and for an error message or `ping` answer that the router writes:
//!
//! 1. [`Rule::received`] sees it.
//! 2. The router finds its [`Hop`]: the port of the most specific network or route that
//!    has its destination, or the router itself.
//! 3. [`Rule::routed`] sees it, with that hop. A function used as a rule is asked here.
//! 4. It leaves. A packet that is passing through has one hop less to live, and one
//!    whose hops are used up is dropped. A packet too large for the next network is cut
//!    into fragments if it is IPv4 and allows that, and dropped otherwise.
//!
//! [`Router::counts`] tells how many packets were dropped, and why. Where the internet's
//! rules ask for it, the router tells the sender with an ICMP error, a short message that
//! says what became of its packet.
//!
//! The router does not put fragments back together. A rule sees each of them as a
//! packet of its own: [`Packet::flow`] says what that means for rules on TCP and UDP
//! ports.
//!
//! # Features
//!
//! | Feature | On by default | What it does |
//! |---|---|---|
//! | `alloc` | yes | Lets the lists be `Vec`s, and adds [`OwnedRouter`]. Without it they are arrays or slices. |

#[cfg(feature = "alloc")]
extern crate alloc;

mod cuts;
mod flows;
mod header;
mod host;
mod interface;
mod kinds;
mod memory;
mod message;
mod options;
mod order;
mod places;
mod queue;
mod room;
mod router;
mod rules;
mod table;
mod view;

pub use flows::Flow;
pub use interface::{LinkSecrets, Port};
pub use memory::Slot;
#[cfg(feature = "alloc")]
pub use router::OwnedRouter;
pub use router::{Builder, Router};
pub use rules::{Hop, Origin, Refusal, Rule};
pub use view::Packet;

/// Why the router refused a call. The call changed nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The router has no port with that number, or it is [`Port::UNUSED`].
    NoPort,
    /// An address that a router can't have or send to, such as a broadcast address, or
    /// too many: a port takes up to four IPv4 and four IPv6 addresses.
    Address,
    /// The hardware address is of another kind than the device's packets, or not one
    /// that a single machine can have.
    HardwareAddress,
    /// The device takes less than 68 bytes, too little for IP.
    Device,
    /// There are fewer than two slots, or a device has larger packets than a slot has
    /// room for.
    Slots,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::NoPort => "no such port in use",
            Self::Address => "an address a router may not hold or route to, or too many",
            Self::HardwareAddress => "a hardware address no machine on this device may have",
            Self::Device => "the device's packets are too small for IP",
            Self::Slots => "too few slots, or too small for the packets of a port",
        })
    }
}

impl core::error::Error for Error {}

/// What became of the packets that came in at one port, from [`Router::counts`].
///
/// Look here first when something does not get through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Sent on to another network. Errors and `ping` answers that the router writes do not
    /// count.
    pub forwarded: u64,
    /// Dropped: the packet has a wrong header, or a wrong IPv4 option in it.
    pub malformed: u64,
    /// Dropped: no route leads to its destination, or no router may send it on.
    pub unrouted: u64,
    /// Dropped: it passed through too many routers. Often two routers send it to each
    /// other.
    pub expired: u64,
    /// Dropped: too large for the next network, and it can't be cut into fragments.
    pub too_big: u64,
    /// Dropped: the next machine did not answer when the router asked for its hardware
    /// address. Often that machine is off.
    pub no_answer: u64,
    /// Dropped: every [`Slot`] was taken, or the router was already looking for as many
    /// machines as it can. If this grows, give it more slots.
    pub full: u64,
    /// Dropped: a [`Rule`] refused it.
    pub refused: u64,
    /// Dropped: a rule sent it to a port that is not in use, or it was for the router
    /// itself, which has no `Net` ([`Router::attach`]).
    pub no_port: u64,
    /// Dropped: it was waiting when a change of the ports or routes took its way, or when
    /// the rule was replaced.
    pub changed: u64,
}

impl Counts {
    const NONE: Self = Self {
        forwarded: 0,
        malformed: 0,
        unrouted: 0,
        expired: 0,
        too_big: 0,
        no_answer: 0,
        full: 0,
        refused: 0,
        no_port: 0,
        changed: 0,
    };
}
