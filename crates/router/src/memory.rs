//! The memory of a router: room for a packet, with what the router knows of
//! the one in it.

use fictionet_core::Address;
use fictionet_net::time::Instant;

use crate::flows::{self, Flow};
use crate::queue::END;
use crate::{Hop, Origin, Refusal};

/// Memory for one packet of up to `MTU` bytes, for [`Router::builder`](crate::Router::builder).
///
/// `MTU` is the largest IP packet of any of your devices, without the 14 bytes of Ethernet:
/// 1500 for most. A slot takes about 140 bytes more than that.
///
/// ```
/// use fictionet_router::Slot;
///
/// let slots = vec![Slot::<1500>::EMPTY; 64];
/// # let _ = slots;
/// ```
#[derive(Clone)]
pub struct Slot<const MTU: usize> {
    octets: [u8; MTU],
    len: usize,
    /// Where the packet came from, or the one it is about.
    pub(crate) origin: Origin,
    /// When it came in or was written.
    pub(crate) time: Instant,
    /// Whether no error may go about it, for what it was before a rule
    /// changed it.
    pub(crate) is_silent: bool,
    pub(crate) held: Held,
    /// The slot of the packet after it, or the next free one.
    pub(crate) next: usize,
}

/// Shows where its packet came from, and none of the octets.
impl<const MTU: usize> core::fmt::Debug for Slot<MTU> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Slot")
            .field("len", &self.len)
            .field("origin", &self.origin)
            .finish_non_exhaustive()
    }
}

/// What the router knows of a packet that waits.
#[derive(Clone, Copy)]
pub struct Held {
    /// Whether the router wrote it: an ICMP error, a Redirect or an echo
    /// reply.
    pub is_made: bool,
    /// The address its way was looked up for.
    pub stop: Address,
    /// The hop that was found for it.
    pub found: Hop,
    /// The hop it goes to, as the rule left it.
    pub hop: Hop,
    /// How many of its data octets have gone in fragments.
    pub sent: usize,
    /// Whether it waits for a lookup of its next hop. It waits for one only.
    pub is_asked: bool,
}

impl<const MTU: usize> Slot<MTU> {
    /// A slot with no packet in it.
    pub const EMPTY: Self = Self {
        octets: [0; MTU],
        len: 0,
        origin: Origin::Host,
        time: Instant::from_micros(0),
        is_silent: false,
        held: Held {
            is_made: false,
            stop: Address::V4([0; 4]),
            found: Hop::Host,
            hop: Hop::Host,
            sent: 0,
            is_asked: false,
        },
        next: END,
    };

    /// Notes that the packet to be put in it is from `origin`, at `now`.
    pub(crate) const fn begin(&mut self, origin: Origin, now: Instant) {
        self.origin = origin;
        self.time = now;
        self.is_silent = false;
    }

    /// The octets of the packet in it.
    pub(crate) fn octets(&self) -> &[u8] {
        &self.octets[..self.len]
    }

    /// The octets of the packet in it, to change.
    pub(crate) fn octets_mut(&mut self) -> &mut [u8] {
        &mut self.octets[..self.len]
    }

    /// Makes the packet in it part of `flow`.
    pub(crate) fn set_flow(&mut self, flow: Flow) -> Result<(), Refusal> {
        flows::write(self.octets_mut(), flow)
    }

    /// Puts the packet `octets`, at most `MTU` of them, in it.
    pub(crate) fn fill(&mut self, octets: &[u8]) {
        self.octets[..octets.len()].copy_from_slice(octets);
        self.len = octets.len();
    }

    /// Room to write a packet of `len` octets, at most `MTU`, in.
    pub(crate) fn room(&mut self, len: usize) -> &mut [u8] {
        self.len = len;
        self.octets_mut()
    }
}
