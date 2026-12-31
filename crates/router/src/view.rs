//! A packet as a rule sees it.

use fictionet_core::Address;
use fictionet_net::address::IpProtocol;
use fictionet_net::time::Instant;

use crate::flows::{self, Flow};
use crate::memory::Slot;
use crate::{Origin, Refusal};

/// A packet, as a [`Rule`](crate::Rule) sees it. A rule can read all of it, and change its
/// addresses and TCP or UDP ports with [`set_flow`](Self::set_flow).
#[derive(Debug)]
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

    /// The port it came in at, or the router itself.
    ///
    /// An error or a `ping` answer that the router writes has the origin of the packet it is
    /// about.
    #[must_use]
    pub const fn origin(&self) -> Origin {
        self.origin
    }

    /// When it came in: the time given to [`Router::poll`](crate::Router::poll).
    #[must_use]
    pub const fn time(&self) -> Instant {
        self.time
    }

    /// The address that sent it.
    #[must_use]
    pub fn source(&self) -> Address {
        flows::addresses_with(self.octets, self.changed).0
    }

    /// The address it is for, from its IP header (or the flow set by a rule).
    ///
    /// For an IPv4 packet with a source route, this is still the destination that arrived in
    /// the IP header (often one of the router's own addresses), even though the packet may
    /// go on to another address from the source-route option when it leaves.
    #[must_use]
    pub fn destination(&self) -> Address {
        flows::addresses_with(self.octets, self.changed).1
    }

    /// What it carries: TCP, UDP, ICMP or another protocol. This also works for every fragment
    /// of an IPv4 packet.
    ///
    /// # Errors
    ///
    /// [`Refusal::Drop`] for a malformed IPv6 packet whose headers go on in another fragment.
    /// Passing it on with `?` is right: no machine should send one (RFC 7112).
    pub fn protocol(&self) -> Result<IpProtocol, Refusal> {
        flows::protocol(self.octets)
    }

    /// The two ends of the conversation it is part of, with their ports. `None` when it has no
    /// ports: it is not TCP, UDP or `ping`.
    ///
    /// ```
    /// use fictionet_net::address::IpProtocol;
    /// use fictionet_router::{Hop, Packet, Refusal};
    ///
    /// fn no_mail(packet: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
    ///     // Ask for the protocol first: see "Errors".
    ///     if packet.protocol()? != IpProtocol::Tcp {
    ///         return Ok(());
    ///     }
    ///     match packet.flow()? {
    ///         Some(flow) if flow.destination.port == 25 => Err(Refusal::Reject),
    ///         _ => Ok(()),
    ///     }
    /// }
    /// ```
    ///
    /// # Errors
    ///
    /// [`Refusal::Drop`] for a fragment other than the first. Only the first has the ports, and
    /// the router does not put fragments together. With `?` such a fragment is dropped, so a
    /// large UDP message that was cut on its way does not arrive. A rule about TCP alone asks
    /// for [`protocol`](Self::protocol) first, as above, and leaves other fragments alone.
    ///
    /// # ICMP
    ///
    /// A `ping` has its identifier as the port of the side that asked, and 0 as the other. An ICMP
    /// error counts as an answer in the conversation it is about: its flow is that of the packet
    /// it quotes, turned round.
    pub fn flow(&self) -> Result<Option<Flow>, Refusal> {
        if self.changed.is_some() {
            return Ok(self.changed);
        }
        flows::read(self.octets)
    }

    /// Gives it other addresses or ports, and corrects its checksums. With this a rule translates
    /// addresses, so that many machines share one public address: the example
    /// [`translation`](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/router/examples/src/translation.rs)
    /// does that.
    ///
    /// In an ICMP error, the packet that it quotes is changed to match.
    ///
    /// # Errors
    ///
    /// [`Refusal::Drop`], and nothing is changed, for a packet that has no flow or can't have this
    /// one: it is of another protocol or IP version, or it is a `ping` and the flow has a port on
    /// the side that did not ask.
    pub fn set_flow(&mut self, flow: Flow) -> Result<(), Refusal> {
        flows::may_say(self.octets, flow)?;
        self.changed = Some(flow);
        Ok(())
    }

    /// All its bytes, from the IP header on. They are as they were before this rule: a flow that
    /// the rule sets is not in them yet.
    #[must_use]
    pub const fn octets(&self) -> &[u8] {
        self.octets
    }
}
