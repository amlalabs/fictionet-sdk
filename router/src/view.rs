//! A packet as a rule sees it.

use fictionet_net::iface::ip_of;
use fictionet_net::time::Instant;
use fictionet_net::wire::{IpAddress, IpProtocol};

use crate::flows::{self, Flow};
use crate::memory::Slot;
use crate::{Origin, Refusal};

/// A packet, as a [`Rule`](crate::Rule) sees it. A rule may change its flow,
/// and nothing else of it.
pub struct Packet<'a> {
    octets: &'a [u8],
    origin: Origin,
    time: Instant,
    /// The flow a rule gave it.
    changed: Option<Flow>,
}

impl<'a> Packet<'a> {
    /// The packet in `slot`.
    pub(crate) fn of<const MTU: usize>(slot: &'a Slot<MTU>) -> Self {
        Self {
            octets: slot.octets(),
            origin: slot.origin,
            time: slot.time,
            changed: None,
        }
    }

    /// The flow a rule gave it, if one did.
    pub(crate) const fn changed(&self) -> Option<Flow> {
        self.changed
    }

    /// Where it came from. For a message the router wrote about a packet, it
    /// is where that packet came from.
    #[must_use]
    pub const fn origin(&self) -> Origin {
        self.origin
    }

    /// When it came in, or was written.
    #[must_use]
    pub const fn time(&self) -> Instant {
        self.time
    }

    /// Its source address.
    #[must_use]
    pub fn source(&self) -> IpAddress {
        ip_of(flows::addresses_with(self.octets, self.changed).0)
    }

    /// Its destination address.
    #[must_use]
    pub fn destination(&self) -> IpAddress {
        ip_of(flows::addresses_with(self.octets, self.changed).1)
    }

    /// What it carries, after any IPv6 extension headers: also for a fragment
    /// other than the first.
    ///
    /// # Errors
    ///
    /// `Drop` for an IPv6 packet that does not show it, since its extension
    /// headers go on in another fragment. No sender should send one (RFC
    /// 7112), and with `?` a rule lets none pass.
    pub fn protocol(&self) -> Result<IpProtocol, Refusal> {
        flows::protocol(self.octets)
    }

    /// The conversation it is part of; `None` where that has no ports: its
    /// protocol is not TCP, UDP or ICMP, or it is another ICMP message than
    /// these.
    ///
    /// An echo request or reply has its identifier as the port of the side
    /// that asked, and 0 as the other. An ICMP error is part of the
    /// conversation it is about, as an answer: its flow is that of the packet
    /// it quotes, turned round.
    ///
    /// # Errors
    ///
    /// `Drop` for a packet that has ports and does not show them: every
    /// fragment but the first, and what [`protocol`](Self::protocol) refuses.
    /// With `?` a rule lets none pass, so a datagram that its sender or a
    /// router on the way cut does not arrive whole through a rule on ports or
    /// through address translation: the router does not put fragments
    /// together. A rule about one protocol asks for that first, and so leaves
    /// the fragments of the others alone.
    pub fn flow(&self) -> Result<Option<Flow>, Refusal> {
        if self.changed.is_some() {
            return Ok(self.changed);
        }
        flows::read(self.octets)
    }

    /// Makes it part of `flow`, and changes its checksums with it. This is
    /// how a program translates addresses.
    ///
    /// An ICMP error has the packet it quotes changed to match, and its own
    /// source and destination where the flow's address on that side changes.
    ///
    /// # Errors
    ///
    /// `Drop`, with nothing changed, for a packet that has no flow or can't
    /// say this one: of another protocol or IP version, or of an echo with a
    /// port on the side that did not ask.
    pub fn set_flow(&mut self, flow: Flow) -> Result<(), Refusal> {
        flows::may_say(self.octets, flow)?;
        self.changed = Some(flow);
        Ok(())
    }

    /// All its octets, as they were before this rule. The flow a rule sets
    /// is not in them yet.
    #[must_use]
    pub const fn octets(&self) -> &[u8] {
        self.octets
    }
}
