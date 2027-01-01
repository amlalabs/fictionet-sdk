//! The program's say on every packet.

use fictionet_core::Address;

use crate::view::Packet;

mod function;

/// Where a packet came from: a port, or the router itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The router's own `Net` sent it.
    Host,
    /// It came in at the port with this number.
    Port(usize),
}

/// Where a packet goes next: out of a port, or to the router itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hop {
    /// To the router itself.
    Host,
    /// Out of a port, to the machine with this address there.
    Port {
        /// The number of the port.
        port: usize,
        /// The next machine's address: the destination's own if it is on that network, or that of the
        /// next router.
        address: Address,
    },
}

/// How a [`Rule`] stops a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The packet is dropped, and its sender hears nothing.
    Drop,
    /// The packet is dropped, and its sender is told so in an ICMP error.
    ///
    /// What the sender makes of that is its own affair. In a `Net`, `take_error` of the TCP
    /// connection or UDP socket gives the error. The connection still goes on trying until it
    /// times out.
    ///
    /// The error passes your rule too, and its [`origin`](Packet::origin) is that of the packet
    /// it is about. So a rule that refuses everything from a port also stops the error. Refuse
    /// by the [`Hop`] instead, as the rule on the [front page](crate) does.
    ///
    /// No error is sent about a packet that must not have one, such as another ICMP error.
    ///
    /// The error is "administratively prohibited": type 3 code 13 in IPv4 (RFC 1812 section
    /// 5.2.7.1), type 1 code 1 in IPv6 (RFC 4443 section 3.1).
    Reject,
}

/// Decides about every packet: whether it may pass, and if you like, where to.
///
/// A function of a [`Packet`] and its [`Hop`] is a rule already, `()` is the rule that lets
/// everything pass, and a pair of rules asks the first, then the second. Implement this trait
/// when a rule has to remember something. This one lets a port send only so many packets a
/// second, and a few at once:
///
/// ```
/// use core::time::Duration;
/// use fictionet_core::Time;
/// use fictionet_router::{Origin, Packet, Refusal, Rule};
///
/// struct Limit {
///     port: usize,
///     each: Duration,
///     burst: Duration,
///     next: Time,
/// }
///
/// impl Rule for Limit {
///     fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
///         if packet.origin() != Origin::Port(self.port) {
///             return Ok(());
///         }
///         let turn = self.next.max(packet.time());
///         if turn > packet.time() + self.burst {
///             return Err(Refusal::Drop);
///         }
///         self.next = turn + self.each;
///         Ok(())
///     }
/// }
///
/// // Port 1 may send 200 packets a second, and some 20 of them at once.
/// let rule = Limit {
///     port: 1,
///     each: Duration::from_millis(5),
///     burst: Duration::from_millis(100),
///     next: Time::ZERO,
/// };
/// # let _ = rule;
/// ```
///
/// Both methods let a packet pass unless you write them, so write the one you need.
///
/// # Details
///
/// - A packet is shown once to each method, also when it then waits for its turn to leave.
/// - Errors and `ping` answers that the router writes are shown too, with the origin of the
///   packet they are about. The limit above counts them as that port's.
/// - What a rule changes in a packet that it refuses is forgotten.
/// - An IPv4 sender can ask for a way of its own through named routers (a source route).
///   Until the packet leaves, [`Packet::destination`] and [`Packet::flow`] still show the
///   destination that arrived in its IP header (which may be one of the router's own
///   addresses), while the packet can go on to another address taken from the source-route
///   option and written into the header as it leaves. The [`Hop`] given to
///   [`routed`](Self::routed) is where that leads. To allow none of it, drop IPv4 packets
///   that carry option 131 or 137 in their [`octets`](Packet::octets).
pub trait Rule {
    /// Sees a packet before the router looks up where it goes. Change its destination here.
    ///
    /// # Errors
    ///
    /// Return a [`Refusal`] to stop the packet.
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        let _ = packet;
        Ok(())
    }

    /// Sees a packet and its hop, before it leaves. Change its source here, or send it another
    /// way by writing to `hop`.
    ///
    /// # Errors
    ///
    /// Return a [`Refusal`] to stop the packet.
    fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
        let _ = (packet, hop);
        Ok(())
    }
}

/// Lets every packet pass.
impl Rule for () {}

/// Two rules as one: the second sees what the first let pass, as the first left it.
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
