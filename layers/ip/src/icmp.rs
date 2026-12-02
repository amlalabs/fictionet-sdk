//! The ICMP messages a host owes (echo replies and errors), each written
//! whole, its IP header included, when it is owed, and sent in order; and
//! the limit on the rate of the errors it sends.

use fictionet_core::layer::Header;
use fictionet_core::{Address, MILLIS_PER_SECOND};
use fictionet_interface_datagrams::length;
use fictionet_interface_packets::Frame;

use fictionet_proto_ip::ipv6;

use crate::memory::{Layout, Memory};
use crate::{Pmtu6, path_payload6};

/// The longest message kept by default (`Limits::message_bytes`): one
/// full datagram of a 1500-octet link.
pub const MESSAGE_MAX: usize = 1500;
/// How many messages are kept at once by default (`Limits::messages`).
pub const QUEUE: usize = 3;

/// One message owed: its length and the next hop. Its octets are in the
/// place of the same number in the messages' byte arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    /// The datagram's octets.
    pub len: usize,
    /// Where it goes.
    pub hop: Address,
}

/// A place holding no message.
pub const NO_MESSAGE: Message = Message {
    len: 0,
    hop: Address::V4([0; 4]),
};

/// The messages owed, in order, in the arenas `M` names.
pub struct Icmp<M: Memory> {
    /// The messages, `len` from `start` round, first `count`.
    pub queue: M::Messages,
    /// Their octets, `size` for each place.
    pub bytes: M::MessageBytes,
    /// How many places.
    pub count: usize,
    /// The octets of each place.
    pub size: usize,
    /// Where the first lies.
    pub start: usize,
    /// How many.
    pub len: usize,
}

impl<M: Memory> Icmp<M> {
    /// None owed: `layout.messages` places of `layout.message_bytes`
    /// octets in `queue` and `bytes`.
    #[must_use]
    pub fn new(queue: M::Messages, bytes: M::MessageBytes, layout: &Layout) -> Self {
        let mut icmp = Self {
            queue,
            bytes,
            count: layout.messages,
            size: layout.message_bytes,
            start: 0,
            len: 0,
        };
        icmp.queue.as_mut().fill(NO_MESSAGE);
        icmp
    }

    /// The place after the last message owed, or `count` when full.
    const fn next(&self) -> usize {
        if self.len >= self.count {
            return self.count;
        }
        let at = self.start + self.len;
        if at >= self.count {
            at - self.count
        } else {
            at
        }
    }

    /// The octets of the place for one more message, or `None` when full.
    /// The caller writes it and then counts it (`push`).
    pub fn slot(&mut self) -> Option<&mut [u8]> {
        let at = self.next();
        if at == self.count {
            return None;
        }
        let from = at * self.size;
        Some(&mut self.bytes.as_mut()[from..from + self.size])
    }

    /// Counts the message of `len` octets to `hop` written into `slot`.
    pub fn push(&mut self, len: usize, hop: Address) {
        let at = self.next();
        if at == self.count {
            return;
        }
        self.queue.as_mut()[at] = Message { len, hop };
        self.len += 1;
    }

    /// The first message's length and next hop.
    #[must_use]
    #[inline]
    pub fn front(&self) -> Option<Header<Frame<u32>>> {
        if self.len == 0 {
            return None;
        }
        Some(self.first())
    }

    /// The first message's length and next hop, one being owed. Out of
    /// line: `front` is asked in every pull, and a message is rarely owed.
    #[inline(never)]
    fn first(&self) -> Header<Frame<u32>> {
        let m = self.queue.as_ref()[self.start];
        Header {
            len: m.len,
            requested: Frame {
                next_hop: m.hop,
                bytes: length(m.len),
                tos: 0,
            },
            least: 0,
        }
    }

    /// The octets of the first message, one being owed.
    #[must_use]
    pub fn first_bytes(&self) -> &[u8] {
        self.message_bytes(self.start)
    }

    pub(crate) fn message_bytes(&self, at: usize) -> &[u8] {
        let len = self.queue.as_ref()[at].len;
        let from = at * self.size;
        &self.bytes.as_ref()[from..from + len]
    }

    /// The first message owed that fits its path, on a link whose longest
    /// payload is `link` with the IPv6 Path MTU entries `pmtu6`: an `ICMPv6`
    /// message longer than the PMTU a Packet Too Big set for its path since
    /// it was owed is dropped (RFC 8201 section 4: "After receiving a Packet
    /// Too Big message, a node must attempt to avoid eliciting more such
    /// messages in the near future. The node must reduce the size of the
    /// packets it is sending along the path").
    #[cold]
    #[inline(never)]
    pub fn front_fitting(&mut self, pmtu6: &[Pmtu6], link: u32) -> Option<Header<Frame<u32>>> {
        while self.len > 0 {
            let first = self.first_bytes();
            let fits = match ipv6::fixed(first) {
                Some(f) => first.len() <= path_payload6(pmtu6, link, f.destination) as usize + 40,
                None => true,
            };
            if fits {
                return self.front();
            }
            self.pop();
        }
        None
    }

    /// Copies the first message into `out`, as long, and drops it.
    pub fn pop_into(&mut self, out: &mut [u8]) {
        if self.len == 0 {
            return;
        }
        let n = self.queue.as_ref()[self.start].len;
        let from = self.start * self.size;
        if out.len() == n {
            out.copy_from_slice(&self.bytes.as_ref()[from..from + n]);
        }
        self.pop();
    }

    /// The place of the `i`-th message owed.
    pub(crate) const fn place(&self, i: usize) -> usize {
        let at = self.start + i;
        if at >= self.count {
            at - self.count
        } else {
            at
        }
    }

    /// Drops every message owed to `hop`, keeping the others in order: the
    /// link could not resolve `hop` (RFC 4861 section 7.2.2), so they can
    /// never leave. They are this host's own replies and errors, which no
    /// message reports (RFC 1122 section 3.2.2).
    pub fn drop_to(&mut self, hop: Address) {
        let mut kept = 0;
        let mut i = 0;
        while i < self.len {
            let from = self.place(i);
            let m = self.queue.as_ref()[from];
            if !same_hop(m.hop, hop) {
                if kept != i {
                    let to = self.place(kept);
                    self.move_message(from, to);
                }
                kept += 1;
            }
            i += 1;
        }
        self.len = kept;
    }

    /// Moves the message in place `from` to place `to`, its octets with it.
    pub(crate) fn move_message(&mut self, from: usize, to: usize) {
        let m = self.queue.as_ref()[from];
        self.queue.as_mut()[to] = m;
        let source = from * self.size;
        let target = to * self.size;
        let mut j = 0;
        while j < m.len {
            let b = self.bytes.as_ref()[source + j];
            self.bytes.as_mut()[target + j] = b;
            j += 1;
        }
    }

    /// Sends every owed IPv4 message from `source` to `destination` with
    /// TOS `tos` by `gateway` instead: a Redirect changed the first hop of
    /// that path (RFC 1122 section 3.2.2.2).
    pub fn reroute4(&mut self, source: u32, destination: u32, tos: u8, gateway: u32) {
        let mut index = 0;
        while index < self.len {
            let at = self.place(index);
            if self.on_path4(at, source, destination, tos) {
                let len = self.queue.as_ref()[at].len;
                self.queue.as_mut()[at] = Message {
                    len,
                    hop: Address::V4(gateway.to_be_bytes()),
                };
            }
            index += 1;
        }
    }

    /// Whether the message in place `at` is an IPv4 datagram from `source`
    /// to `destination` with TOS `tos`.
    fn on_path4(&self, at: usize, source: u32, destination: u32, tos: u8) -> bool {
        let len = self.queue.as_ref()[at].len;
        let base = at * self.size;
        let octets = &self.bytes.as_ref()[base..base + len];
        if (len < 20) || (octets[0] >> 4 != 4) {
            return false;
        }
        let from = u32::from_be_bytes([octets[12], octets[13], octets[14], octets[15]]);
        let to = u32::from_be_bytes([octets[16], octets[17], octets[18], octets[19]]);
        (from == source) & (to == destination) & (octets[1] == tos)
    }

    /// Drops the first message.
    pub const fn pop(&mut self) {
        if self.len == 0 {
            return;
        }
        self.start = if self.start + 1 < self.count {
            self.start + 1
        } else {
            0
        };
        self.len -= 1;
    }
}

/// Whether two next hops are the same address.
const fn same_hop(a: Address, b: Address) -> bool {
    match (a, b) {
        (Address::V4(x), Address::V4(y)) => u32::from_be_bytes(x) == u32::from_be_bytes(y),
        (Address::V6(x), Address::V6(y)) => u128::from_be_bytes(x) == u128::from_be_bytes(y),
        _ => false,
    }
}

/// The most errors sent at once after a quiet spell.
pub const BURST: u64 = 10;
/// The errors sent per second, at most, beyond the burst.
pub const PER_SECOND: u64 = 10;

/// The token budget for one IP family's ICMP errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorRate {
    /// How many errors can be sent at once after a quiet period.
    pub burst: u64,
    /// How many tokens each second refills.
    pub per_second: u64,
}

impl ErrorRate {
    /// The default rate for each family.
    pub const DEFAULT: Self = Self {
        burst: BURST,
        per_second: PER_SECOND,
    };
}

/// The limit on the rate of ICMP and `ICMPv6` errors sent.
///
/// RFC 4443 section 2.4 (f): "an IPv6 node MUST limit the rate of `ICMPv6`
/// error messages it originates"; RFC 1122 section 3.2.2 lets an IPv4 host
/// do the same. The configured burst bounds the available tokens and the
/// configured rate determines how fast consumed tokens return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    /// Available error tokens, up to the selected burst.
    pub tokens: u64,
    /// When the bucket was last filled, in milliseconds.
    pub last: u64,
}

impl Limit {
    /// A full bucket.
    #[must_use]
    pub const fn new() -> Self {
        Self::with_burst(BURST)
    }

    /// A full bucket with the specified burst capacity.
    #[must_use]
    pub const fn with_burst(burst: u64) -> Self {
        Self {
            tokens: burst,
            last: 0,
        }
    }

    /// Takes one token using the default burst and refill.
    pub const fn take(&mut self, now: u64) -> bool {
        self.take_with_rate(now, ErrorRate::DEFAULT)
    }

    /// Takes one token using the configured capacity and refill rate.
    pub const fn take_with_rate(&mut self, now: u64, rate: ErrorRate) -> bool {
        if self.tokens > rate.burst {
            self.tokens = rate.burst;
        }
        let now_tick = (now as u128) * (rate.per_second as u128) / MILLIS_PER_SECOND as u128;
        let last_tick = (self.last as u128) * (rate.per_second as u128) / MILLIS_PER_SECOND as u128;
        if now_tick > last_tick {
            let elapsed = now_tick - last_tick;
            let room = rate.burst - self.tokens;
            self.tokens = if elapsed >= room as u128 {
                rate.burst
            } else {
                self.tokens + elapsed as u64
            };
            self.last = now;
        }
        if self.tokens == 0 {
            return false;
        }
        self.tokens -= 1;
        true
    }
}

impl Default for Limit {
    fn default() -> Self {
        Self::new()
    }
}
