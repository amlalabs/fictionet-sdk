//! The ICMP messages a host owes (echo replies and errors), each written
//! whole, its IP header included, when it is owed, and sent in order, one
//! longer than its path carries in fragments; and the limit on the rate of
//! the errors it sends.

use fictionet_core::Address;
use fictionet_core::layer::Header;
use fictionet_interface_datagrams::length;
use fictionet_interface_packets::Frame;

use fictionet_proto_ip::{ipv4, ipv6};

use crate::memory::{Layout, Memory};
use crate::{LENGTH_MAX, Pmtu6, path_payload6, v4, v6};

/// How many ICMP messages are owed at once by default. A message keeps its
/// place while the link looks for the address of its next hop, so there are
/// places for the requests that come in that time.
pub const QUEUE: usize = 16;

/// One message owed: where its octets lie, its length and the next hop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    /// Where its octets start in the messages' byte arena.
    pub offset: usize,
    /// The datagram's octets.
    pub len: usize,
    /// Where it goes.
    pub hop: Address,
    /// The data octets of each fragment but the last, a multiple of eight;
    /// zero when it goes whole.
    pub piece: usize,
    /// The data octets that went in fragments.
    pub gone: usize,
    /// The Identification of its fragments. An IPv4 message has its own in
    /// its header.
    pub identification: u32,
}

/// Octets of an IPv6 Fragment header (RFC 8200 section 4.5).
const FRAGMENT_HEADER: usize = 8;

impl Message {
    /// Of a message in fragments: the octets of its IP header, of the
    /// headers in front of the next fragment's data, and of that data.
    const fn next_fragment(&self) -> (usize, usize, usize) {
        let (header, front) = match self.hop {
            Address::V4(_) => (v4::HEADER, v4::HEADER),
            Address::V6(_) => (v6::HEADER, v6::HEADER + FRAGMENT_HEADER),
        };
        let left = self.len - header - self.gone;
        let data = if left < self.piece { left } else { self.piece };
        (header, front, data)
    }

    /// The octets of the packet that goes next: the message, or its next
    /// fragment.
    const fn next_len(&self) -> usize {
        if self.piece == 0 {
            return self.len;
        }
        let (_, front, data) = self.next_fragment();
        front + data
    }
}

/// A place holding no message.
pub const NO_MESSAGE: Message = Message {
    offset: 0,
    len: 0,
    hop: Address::V4([0; 4]),
    piece: 0,
    gone: 0,
    identification: 0,
};

/// The messages owed, in order, in the arenas `M` names.
#[derive(Clone)]
pub struct Icmp<M: Memory> {
    /// The messages, `len` from `start` round, first `count`.
    pub queue: M::Messages,
    /// Their octets, those of each message right behind those of the one
    /// before it.
    pub bytes: M::MessageBytes,
    /// How many places.
    pub count: usize,
    /// How many places replies, and errors about packets, may take. Those past
    /// them are for the Time Exceeded of reassemblies, one for each slot.
    pub most: usize,
    /// The octets that replies, and errors about packets, leave free: the
    /// longest Time Exceeded for each place past `most`.
    pub kept: usize,
    /// The octets that hold every message there can be: `bytes` has as many,
    /// or grows up to them.
    pub limit: usize,
    /// Where the first lies.
    pub start: usize,
    /// How many.
    pub len: usize,
    /// Where the octets of the last end; zero with none owed.
    pub tail: usize,
}

impl<M: Memory> Icmp<M> {
    /// None owed, `layout.messages` places in `queue`.
    #[must_use]
    pub fn new(queue: M::Messages, bytes: M::MessageBytes, layout: &Layout) -> Self {
        let mut icmp = Self {
            queue,
            bytes,
            count: layout.messages,
            most: layout.messages - layout.slots,
            kept: layout.kept_bytes,
            limit: layout.messages_bytes,
            start: 0,
            len: 0,
            tail: 0,
        };
        icmp.queue.as_mut().fill(NO_MESSAGE);
        icmp
    }

    /// Whether no reply, and no error about a packet, has a place.
    #[must_use]
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.len >= self.most
    }

    /// The octets of the longest reply owed: each place it may take has as
    /// many, and a longer one would take those of the others. Nor is one longer
    /// than its Payload Length can say (RFC 8200 section 3).
    #[must_use]
    #[inline]
    pub const fn longest(&self) -> usize {
        let place = (self.limit - self.kept) / self.most;
        if place > v6::HEADER + LENGTH_MAX {
            v6::HEADER + LENGTH_MAX
        } else {
            place
        }
    }

    /// Whether `len` octets are free beside `kept` more.
    #[must_use]
    #[inline]
    pub fn has_room(&self, kept: usize, len: usize) -> bool {
        let free = self.bytes.as_ref().len() - self.octets();
        kept <= free && len <= free - kept
    }

    /// [`has_room`](Self::has_room), after asking the memory for more octets
    /// when it has none.
    pub fn make_room(&mut self, kept: usize, len: usize) -> bool {
        if !self.has_room(kept, len) {
            self.grow(kept, len);
        }
        self.has_room(kept, len)
    }

    /// Asks the memory once for `len` octets beside `kept`. A memory that
    /// refuses leaves the queue as it was.
    ///
    /// The octets double, or become as many as are needed if that is more, so
    /// that a burst of messages does not ask for each of them.
    #[cold]
    #[inline(never)]
    fn grow(&mut self, kept: usize, len: usize) {
        let size = self.bytes.as_ref().len();
        if size >= self.limit {
            return;
        }
        let needed = self.octets().saturating_add(kept).saturating_add(len);
        let double = size.saturating_add(size);
        let more = if double < needed { needed } else { double };
        let more = if more < self.limit { more } else { self.limit };
        M::more_message_bytes(&mut self.bytes, more);
    }

    /// How many messages wait past the places of the replies: each is the
    /// Time Exceeded of a reassembly that ended when they were all taken.
    #[must_use]
    pub const fn waiting(&self) -> usize {
        self.len.saturating_sub(self.most)
    }

    /// The octets of the messages owed.
    #[inline]
    fn octets(&self) -> usize {
        self.tail - self.head()
    }

    /// Where the octets of the first message start; zero with none owed.
    #[inline]
    pub(crate) fn head(&self) -> usize {
        if self.len == 0 { 0 } else { self.offset(0) }
    }

    /// Where the octets of the `i`-th message owed start.
    #[inline]
    fn offset(&self, i: usize) -> usize {
        self.queue.as_ref()[self.place(i)].offset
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

    /// The octets for one more message of `len`, behind the last one, or
    /// `None` without a place or without as many free ([`Self::make_room`]).
    /// The caller writes them and then counts the message (`push`).
    pub fn slot(&mut self, len: usize) -> Option<&mut [u8]> {
        if self.len >= self.count {
            return None;
        }
        if len > self.bytes.as_ref().len() - self.tail {
            self.move_to_front();
        }
        if len > self.bytes.as_ref().len() - self.tail {
            return None;
        }
        Some(&mut self.bytes.as_mut()[self.tail..self.tail + len])
    }

    /// Moves the octets of every message owed to the front, so that all the
    /// free ones lie behind the last.
    #[cold]
    #[inline(never)]
    fn move_to_front(&mut self) {
        let mut end = 0;
        let mut i = 0;
        while i < self.len {
            let at = self.place(i);
            end = self.move_message(at, at, end);
            i += 1;
        }
        self.tail = end;
    }

    /// Counts the message of `len` octets to `hop` written into `slot`, to
    /// go whole.
    pub fn push(&mut self, len: usize, hop: Address) {
        self.push_fragmented(len, hop, 0, 0);
    }

    /// Counts the message of `len` octets to `hop` written into `slot`, to
    /// go in fragments of `piece` data octets with `identification`.
    pub fn push_fragmented(&mut self, len: usize, hop: Address, piece: usize, identification: u32) {
        let at = self.next();
        if at == self.count {
            return;
        }
        self.queue.as_mut()[at] = Message {
            offset: self.tail,
            len,
            hop,
            piece,
            gone: 0,
            identification,
        };
        self.len += 1;
        self.tail += len;
    }

    /// The length and next hop of the packet that goes next: the first
    /// message, or its next fragment.
    #[must_use]
    #[inline]
    pub fn front(&self) -> Option<Header<Frame<u32>>> {
        if self.len == 0 {
            return None;
        }
        Some(self.first())
    }

    /// `front`, a message being owed. Out of line: `front` is asked in every
    /// pull, and a message is rarely owed.
    #[inline(never)]
    fn first(&self) -> Header<Frame<u32>> {
        let m = self.queue.as_ref()[self.start];
        let len = m.next_len();
        Header {
            len,
            requested: Frame {
                next_hop: m.hop,
                bytes: length(len),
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

    /// The octets of the `i`-th message owed.
    #[must_use]
    pub fn bytes_at(&self, i: usize) -> &[u8] {
        self.message_bytes(self.place(i))
    }

    /// Whether a fragment of the `i`-th message owed has left on the link.
    #[must_use]
    pub fn begun(&self, i: usize) -> bool {
        self.queue.as_ref()[self.place(i)].gone != 0
    }

    pub(crate) fn message_bytes(&self, at: usize) -> &[u8] {
        let m = self.queue.as_ref()[at];
        &self.bytes.as_ref()[m.offset..m.offset + m.len]
    }

    /// Drops the first messages while what goes next of them does not fit its path, on a
    /// link whose longest payload is `link` with the IPv6 Path MTU entries
    /// `pmtu6`, and answers whether it dropped any: an `ICMPv6` message or
    /// fragment longer than the PMTU a Packet Too Big set for its path since
    /// it was owed does not go (RFC 8201 section 4: "After receiving a Packet
    /// Too Big message, a node must attempt to avoid eliciting more such
    /// messages in the near future. The node must reduce the size of the
    /// packets it is sending along the path"). The rest of its datagram goes
    /// with it: no receiver can put that together.
    #[cold]
    #[inline(never)]
    pub fn drop_unfitting(&mut self, pmtu6: &[Pmtu6], link: u32, clock: (u64, u64)) -> bool {
        let (now, expiry_ms) = clock;
        let mut dropped = false;
        while self.len > 0 {
            let Some(f) = ipv6::fixed(self.first_bytes()) else {
                return dropped;
            };
            let most = path_payload6(pmtu6, link, f.destination, now, expiry_ms) as usize + 40;
            let m = self.queue.as_ref()[self.start];
            if m.next_len() <= most {
                return dropped;
            }
            self.drop_message();
            dropped = true;
        }
        dropped
    }

    /// Writes the packet that goes next into `out`, as long, and drops it.
    pub fn pop_into(&mut self, out: &mut [u8]) {
        if self.len == 0 {
            return;
        }
        let m = self.queue.as_ref()[self.start];
        if out.len() == m.next_len() {
            if m.piece == 0 {
                out.copy_from_slice(self.first_bytes());
            } else {
                write_fragment(&m, self.first_bytes(), out);
            }
        }
        self.advance();
    }

    /// Goes on behind the packet that went: to the next fragment of the first
    /// message, or past the message with its last.
    fn advance(&mut self) {
        let m = self.queue.as_ref()[self.start];
        if m.piece != 0 {
            let (header, _, data) = m.next_fragment();
            let gone = m.gone + data;
            if header + gone < m.len {
                self.queue.as_mut()[self.start] = Message { gone, ..m };
                return;
            }
        }
        self.drop_message();
    }

    /// Copies the `i`-th message into `out`, as long, and drops it, keeping
    /// the others in order.
    pub fn take_into(&mut self, i: usize, out: &mut [u8]) {
        if i >= self.len {
            return;
        }
        let message = self.bytes_at(i);
        if out.len() == message.len() {
            out.copy_from_slice(message);
        }
        let mut end = self.offset(i);
        let mut next = i + 1;
        while next < self.len {
            let from = self.place(next);
            let to = self.place(next - 1);
            end = self.move_message(from, to, end);
            next += 1;
        }
        self.keep(self.len - 1, end);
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
        let mut end = self.head();
        let mut kept = 0;
        let mut i = 0;
        while i < self.len {
            let from = self.place(i);
            let m = self.queue.as_ref()[from];
            if !same_hop(m.hop, hop) {
                let to = self.place(kept);
                end = self.move_message(from, to, end);
                kept += 1;
            }
            i += 1;
        }
        self.keep(kept, end);
    }

    /// Moves the message in place `from` to place `to` and its octets back to
    /// `at`, and answers where they end.
    pub(crate) fn move_message(&mut self, from: usize, to: usize, at: usize) -> usize {
        let m = self.queue.as_ref()[from];
        self.queue.as_mut()[to] = Message { offset: at, ..m };
        if at != m.offset {
            let mut j = 0;
            while j < m.len {
                let b = self.bytes.as_ref()[m.offset + j];
                self.bytes.as_mut()[at + j] = b;
                j += 1;
            }
        }
        at + m.len
    }

    /// Keeps the first `kept` messages, whose octets end at `end`.
    pub(crate) const fn keep(&mut self, kept: usize, end: usize) {
        self.len = kept;
        self.tail = if kept == 0 { 0 } else { end };
    }

    /// Sends every owed IPv4 message from `source` to `destination` with
    /// TOS `tos` by `gateway` instead: a Redirect changed the first hop of
    /// that path (RFC 1122 section 3.2.2.2). The rest of a datagram of which
    /// a fragment has left keeps its hop.
    pub fn reroute4(&mut self, source: u32, destination: u32, tos: u8, gateway: u32) {
        let mut index = 0;
        while index < self.len {
            let at = self.place(index);
            let m = self.queue.as_ref()[at];
            if m.gone == 0 && self.on_path4(at, source, destination, tos) {
                self.queue.as_mut()[at] = Message {
                    hop: Address::V4(gateway.to_be_bytes()),
                    ..m
                };
            }
            index += 1;
        }
    }

    /// Whether the message in place `at` is an IPv4 datagram from `source`
    /// to `destination` with TOS `tos`.
    fn on_path4(&self, at: usize, source: u32, destination: u32, tos: u8) -> bool {
        let octets = self.message_bytes(at);
        if (octets.len() < 20) || (octets[0] >> 4 != 4) {
            return false;
        }
        let from = u32::from_be_bytes([octets[12], octets[13], octets[14], octets[15]]);
        let to = u32::from_be_bytes([octets[16], octets[17], octets[18], octets[19]]);
        (from == source) & (to == destination) & (octets[1] == tos)
    }

    /// Drops the first message, or what is left of it.
    pub const fn pop(&mut self) {
        if self.len > 0 {
            self.drop_message();
        }
    }

    /// Drops the first message, of which there is one.
    const fn drop_message(&mut self) {
        self.start = if self.start + 1 < self.count {
            self.start + 1
        } else {
            0
        };
        self.keep(self.len - 1, self.tail);
    }
}

/// Writes the next fragment of the message `m`, whose octets are `whole`,
/// into `out`, as long as that fragment (RFC 791 section 3.2; RFC 8200
/// section 4.5).
#[cold]
#[inline(never)]
fn write_fragment(m: &Message, whole: &[u8], out: &mut [u8]) {
    let (header, front, data) = m.next_fragment();
    let at = header + m.gone;
    out[front..].copy_from_slice(&whole[at..at + data]);
    let more = at + data < m.len;
    let offset = (m.gone / 8) as u16;
    if let Some(h) = v4::taken(whole) {
        let outgoing = ipv4::Outgoing {
            tos: h.tos,
            identification: h.identification,
            dont_fragment: false,
            ttl: h.ttl,
            protocol: h.protocol,
            source: h.source,
            destination: h.destination,
        };
        let _ = ipv4::write_fragment(out, &outgoing, more, offset);
    } else if let Some(f) = ipv6::fixed(whole) {
        let outgoing = ipv6::Outgoing {
            traffic_class: 0,
            flow_label: 0,
            next_header: ipv6::FRAGMENT,
            hop_limit: f.hop_limit,
            source: f.source,
            destination: f.destination,
        };
        let _ = ipv6::write(out, &outgoing);
        let fragment = ipv6::Fragment {
            next_header: f.next_header,
            offset,
            more,
            identification: m.identification,
        };
        out[header..front].copy_from_slice(&ipv6::fragment_octets(&fragment));
    }
}

/// Whether two next hops are the same address.
pub const fn same_hop(a: Address, b: Address) -> bool {
    match (a, b) {
        (Address::V4(x), Address::V4(y)) => u32::from_be_bytes(x) == u32::from_be_bytes(y),
        (Address::V6(x), Address::V6(y)) => u128::from_be_bytes(x) == u128::from_be_bytes(y),
        _ => false,
    }
}

/// The most errors sent at once after a quiet spell.
pub const BURST: u64 = 10;

/// The limit on the rate of ICMP and `ICMPv6` errors sent.
///
/// RFC 4443 section 2.4 (f): "an IPv6 node MUST limit the rate of `ICMPv6`
/// error messages it originates"; RFC 1122 section 3.2.2 lets an IPv4 host
/// do the same. A token bucket of `BURST` errors refilled with one error
/// each 100 ms tick, ten a second: in any `w` seconds at most `BURST +
/// 10 * w` errors leave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    /// Available error tokens (`0..=BURST`).
    pub tokens: u64,
    /// When the bucket was last filled, in milliseconds.
    pub last: u64,
}

impl Limit {
    /// A full bucket.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tokens: BURST,
            last: 0,
        }
    }

    /// Whether an error may be sent at `now`; takes its token when it may.
    pub const fn take(&mut self, now: u64) -> bool {
        let now_tick = now / 100;
        let last_tick = self.last / 100;
        if now_tick > last_tick {
            let elapsed = now_tick - last_tick;
            let room = BURST - self.tokens;
            self.tokens = if elapsed >= room {
                BURST
            } else {
                self.tokens + elapsed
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
