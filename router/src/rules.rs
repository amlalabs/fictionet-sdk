//! The program's say on every packet.

use fictionet_net::wire::IpAddress;

use crate::view::Packet;

mod function;

/// Where a packet came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The router's own `Net`.
    Host,
    /// The port of this number.
    Port(usize),
}

/// Where a packet goes next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hop {
    /// To the router itself.
    Host,
    /// Out of `port`, to the machine with `address` on its link.
    Port {
        /// The port's number.
        port: usize,
        /// The machine's address.
        address: IpAddress,
    },
}

/// How a rule refuses a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is dropped, and its sender hears nothing.
    Drop,
    /// It is dropped, and its sender is told that this is not allowed, in an
    /// ICMP error (RFC 1812 section 5.2.7.1, RFC 4443 section 3.1). The error
    /// goes past the rules as every packet does. About a packet that may have
    /// no error, none is sent.
    Reject,
}

/// The program's say on every packet.
///
/// Both calls let a packet pass unless a rule says more, so a rule writes the
/// one it needs. A function or closure of a packet and its hop is a rule by
/// itself, for [`routed`](Self::routed). `Ok` lets the packet go on.
///
/// A rule sees each packet once. What it changes in one it refuses is
/// forgotten. When the routes or ports change, a packet that waits to leave
/// goes on only if its hop is still the same, and is dropped otherwise. A new
/// rule finds no packet waiting: those the old one passed are dropped.
///
/// A sender may choose the way with an IPv4 source route: the hop a rule sees
/// is where that leads. A rule refuses all of these by dropping every IPv4
/// packet with option 131 or 137 in its [`octets`](Packet::octets).
///
/// A rule may keep anything it likes in itself, and has to return.
pub trait Rule {
    /// A packet, before the router looks up where it goes. This is the place
    /// to change its destination.
    ///
    /// # Errors
    ///
    /// The refusal, for a packet that may not go on.
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        let _ = packet;
        Ok(())
    }

    /// A packet and its hop, before it leaves. A rule may choose another hop.
    /// This is the place to change its source.
    ///
    /// # Errors
    ///
    /// The refusal, for a packet that may not go on.
    fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
        let _ = (packet, hop);
        Ok(())
    }
}

/// No rule: every packet passes.
impl Rule for () {}

/// Two rules as one: the second sees what the first let pass, as the first
/// left it.
impl<A: Rule, B: Rule> Rule for (A, B) {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        self.0.received(packet)?;
        self.1.received(packet)
    }

    fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
        self.0.routed(packet, hop)?;
        self.1.routed(packet, hop)
    }
}
