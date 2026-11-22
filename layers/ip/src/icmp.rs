//! The ICMP messages a host owes (echo replies and errors), each written
//! whole, its IP header included, when it is owed, and sent in order; and
//! the limit on the rate of the errors it sends.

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
    pub const fn front(&self) -> Option<Header<Frame<usize>>> {
        if self.len == 0 {
            return None;
        }
        let m = &self.queue[self.start];
        Some(Header {
            len: m.len,
            requested: Frame {
                next_hop: m.hop,
                bytes: m.len,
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
        self.pop();
    }

    /// Drops the first message.
    pub const fn pop(&mut self) {
        if self.len == 0 {
            return;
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

/// The most errors sent at once after a quiet spell.
pub const BURST: u64 = 10;
/// The errors sent per second, at most, beyond the burst.
pub const PER_SECOND: u64 = 10;
/// One error's cost in the bucket: a thousandth of a token per
/// millisecond and error per second.
const COST: u64 = 1000;

/// The limit on the rate of ICMP and `ICMPv6` errors sent.
///
/// RFC 4443 section 2.4 (f): "an IPv6 node MUST limit the rate of `ICMPv6`
/// error messages it originates"; RFC 1122 section 3.2.2 lets an IPv4 host
/// do the same. A token bucket of `BURST` errors refilled with
/// `PER_SECOND` errors a second: in any `w` seconds at most `BURST +
/// PER_SECOND * w` errors leave (`Icmp6RateLimited`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    /// The tokens, in thousandths of an error.
    pub tokens: u64,
    /// When the bucket was last filled, in milliseconds.
    pub last: u64,
}

impl Limit {
    /// A full bucket.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tokens: BURST * COST,
            last: 0,
        }
    }

    /// Whether an error may be sent at `now`; takes its token when it may.
    pub const fn take(&mut self, now: u64) -> bool {
        if now > self.last {
            let elapsed = now - self.last;
            let full = BURST * COST;
            let room = full - self.tokens;
            if elapsed >= room {
                self.tokens = full;
            } else {
                let gained = elapsed * PER_SECOND;
                self.tokens = if gained >= room {
                    full
                } else {
                    self.tokens + gained
                };
            }
            self.last = now;
        }
        if self.tokens < COST {
            return false;
        }
        self.tokens -= COST;
        true
    }
}

impl Default for Limit {
    fn default() -> Self {
        Self::new()
    }
}
