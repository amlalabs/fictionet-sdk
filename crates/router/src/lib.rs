#![no_std]
//! An IPv4 and IPv6 router as a plain value.
//!
//! A [`Router`] has [`Port`]s, routes, and one [`Rule`]. A port is a
//! [`Device`](fictionet_net::phy::Device) with its addresses. The program
//! polls the router with the time, as it polls a `Net`, and hands in all
//! memory. Nothing allocates.
//!
//! # What happens to a packet
//!
//! Every packet goes the same way: one that came in at a port, one that the
//! router's own `Net` sends, and one that the router writes itself, an ICMP
//! error or an echo reply.
//!
//! 1. [`Rule::received`] sees it.
//! 2. The router looks up its [`Hop`]: by the longest prefix that has its
//!    destination, or to the router itself.
//! 3. [`Rule::routed`] sees it, with that hop.
//! 4. It leaves, with one hop less if it is passing through, in fragments if
//!    it is IPv4 that may be cut and the link is smaller.
//!
//! A rule may change the packet's [`Flow`] or its hop, or refuse it. It sees
//! each packet once, and each fragment as a packet: the router does not put
//! fragments together.
//!
//! # Rules
//!
//! A function is a rule, and two rules are one: a pair asks the first, then
//! the second. `()` is no rule.
//!
//! ```
//! use fictionet_net::wire::IpProtocol;
//! use fictionet_router::{Hop, Origin, Packet, Refusal, Rule};
//!
//! const LAN: usize = 0;
//! const GUESTS: usize = 1;
//!
//! fn guests_stay_out(packet: &mut Packet, hop: &mut Hop) -> Result<(), Refusal> {
//!     match (packet.origin(), hop) {
//!         (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => Err(Refusal::Drop),
//!         _ => Ok(()),
//!     }
//! }
//!
//! fn no_mail(packet: &mut Packet, _: &mut Hop) -> Result<(), Refusal> {
//!     if packet.protocol()? != IpProtocol::Tcp {
//!         return Ok(());
//!     }
//!     match packet.flow()? {
//!         Some(flow) if flow.destination.port == 25 => Err(Refusal::Reject),
//!         _ => Ok(()),
//!     }
//! }
//!
//! fn both() -> impl Rule {
//!     (guests_stay_out, no_mail)
//! }
//! ```
//!
//! # What a program keeps to
//!
//! Its devices do as `Device` says, and its [`Rule`] returns. A time before
//! the last one is read as the last.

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
pub use router::Router;
pub use rules::{Hop, Origin, Refusal, Rule};
pub use view::Packet;

/// Why a call was refused. Nothing changed then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The router has no port of that number, or it is not in use.
    NoPort,
    /// An address a router may not hold or route to, or more than a port or a
    /// `Net` has room for.
    Address,
    /// A hardware address that is not of the device's medium, or that no
    /// single machine may have.
    HardwareAddress,
    /// A device whose IP packets are under 68 octets.
    Device,
    /// Fewer than two slots, or slots smaller than a packet of a port's
    /// device.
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

/// What became of the packets that came in at one port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Sent on.
    pub forwarded: u64,
    /// Dropped: a header that is wrong, or an IPv4 option in it.
    pub malformed: u64,
    /// Dropped: no route, or an address no router forwards.
    pub unrouted: u64,
    /// Dropped: no hops left.
    pub expired: u64,
    /// Dropped: larger than the next link takes, and not to be cut.
    pub too_big: u64,
    /// Dropped: the next hop did not answer, or could not be asked for.
    pub no_answer: u64,
    /// Dropped: every slot was taken, or every place for a next hop.
    pub full: u64,
    /// Dropped: a rule refused it.
    pub refused: u64,
    /// Dropped: for a port that is not in use, or for the router itself
    /// before a `Net` on it was polled.
    pub no_port: u64,
    /// Dropped: a change left it without its hop.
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
