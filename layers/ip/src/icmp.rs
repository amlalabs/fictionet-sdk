//! The ICMP messages a host owes (echo replies, Destination Unreachable),
//! each written whole, its IP header included, when it is owed, and sent
//! in order.

use fictionet_core::Address;
use fictionet_core::layer::Header;
use fictionet_interface_packets::Frame;

/// The longest message kept: one full datagram of a 1500-octet link.
pub const MESSAGE_MAX: usize = 1500;
/// How many messages are kept at once. One more is not sent, as an ICMP
/// message lost on the way (RFC 1122 section 3.2.2 lets a host limit the
/// errors it sends; an echo reply lost is a lost reply).
pub const QUEUE: usize = 2;

/// One message: its octets and the next hop.
#[derive(Clone, Copy)]
pub struct Message {
    /// The datagram's octets, first `len`.
    pub bytes: [u8; MESSAGE_MAX],
    /// How many.
    pub len: usize,
    /// Where it goes.
    pub hop: Address,
}

/// The messages owed, in order.
pub struct Icmp {
    /// The messages, first `len`, from `start` round.
    pub queue: [Message; QUEUE],
    /// Where the first lies.
    pub start: usize,
    /// How many.
    pub len: usize,
}

impl Icmp {
    /// None owed.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            queue: [Message {
                bytes: [0; MESSAGE_MAX],
                len: 0,
                hop: Address::V4([0; 4]),
            }; QUEUE],
            start: 0,
            len: 0,
        }
    }

    /// The place for one more message, or `None` when full. The caller
    /// writes it and then counts it (`push`).
    pub const fn slot(&mut self) -> Option<&mut Message> {
        if self.len == QUEUE {
            return None;
        }
        let at = (self.start + self.len) % QUEUE;
        Some(&mut self.queue[at])
    }

    /// Counts the message written into `slot`.
    pub const fn push(&mut self) {
        if self.len < QUEUE {
            self.len += 1;
        }
    }

    /// The first message's length and next hop.
    #[must_use]
    pub const fn front(&self) -> Option<Header<Frame<()>>> {
        if self.len == 0 {
            return None;
        }
        let m = &self.queue[self.start];
        Some(Header {
            len: m.len,
            requested: Frame {
                next_hop: m.hop,
                bytes: (),
                tos: 0,
            },
            least: 0,
        })
    }

    /// Copies the first message into `out`, as long, and drops it.
    pub fn pop_into(&mut self, out: &mut [u8]) {
        if self.len == 0 {
            return;
        }
        let m = &self.queue[self.start];
        let n = m.len;
        if out.len() == n {
            out.copy_from_slice(&m.bytes[..n]);
        }
        self.start = (self.start + 1) % QUEUE;
        self.len -= 1;
    }
}

impl Default for Icmp {
    fn default() -> Self {
        Self::new()
    }
}
