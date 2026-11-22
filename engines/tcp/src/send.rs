//! The sending side's storage: the send buffer the opener hands over, the
//! retransmission queue's descriptors, and the peer's SACK coverage.
//!
//! The spec keeps queued text as `unsent` and each queue entry's text in
//! `Sent.data`. Here the application writes a SEND's octets in place, in
//! the free room of the send buffer, a ring that holds every octet from
//! `base` that is sent and not acknowledged or not yet sent, until it is
//! acknowledged; the SEND takes them (`SendBuffer::commit`). A descriptor
//! names positions. What
//! the connection owes IP is a few fields (`Owes`), built into a segment
//! when IP pulls it, its text copied from the send buffer then (`fill`).

use crate::control::{min64, sub0};
use crate::rules::Header;
use fictionet_codec::checksum::Internet;
use fictionet_core::Address;

/// A segment's IP fields and sockets, as the connection had them when the
/// segment became owed: what the shared SEND record (`IpSend`) is built
/// with besides the segment's octets.
#[derive(Clone, Copy)]
pub struct Ends {
    pub source: Address,
    pub destination: Address,
    pub source_port: u16,
    pub destination_port: u16,
    /// The Differentiated Services field and the ECN codepoint.
    pub tos: u8,
    pub ttl: u8,
    /// The receiver's permission (`rules::receiver_limit`).
    pub receiver_limit: u32,
    /// RCV.BUFF and RCV.USER (`Outgoing`).
    pub rcv_buff: u32,
    pub rcv_user: u32,
}

/// A reset the connection owes IP (RFC 9293 sections 3.5.2, 3.10.5 and
/// 3.10.7): its header as `decorate` made it when it became owed, with the
/// IP fields and sockets of that moment, since the connection that owes it
/// may be closed by the time IP pulls it.
#[derive(Clone, Copy)]
pub struct Reset {
    pub header: Header,
    pub ends: Ends,
    /// The source route then (RFC 9293 section 3.9.2.1).
    pub route: Option<crate::types::Route>,
}

/// What the connection owes IP, built into a request when IP pulls it
/// (`TcpConnection::pull`): an arriving segment, a command or a timer only
/// changes this state, and each pull builds one segment from the state of
/// that moment (`decorate` reads it then). Nothing here holds a built
/// segment but the reset, whose form an earlier segment fixed.
#[derive(Clone, Copy)]
pub struct Owes {
    /// A reset to answer, or the connection's own.
    pub reset: Option<Reset>,
    /// RFC 9293 section 3.10.7.4 and RFC 5961: an acknowledgment owed in
    /// reply (`<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`), which goes as a bare
    /// ACK before any segment with text (rfc/tcp's `Reply.ack`).
    pub reply: bool,
    /// The reply ACK became owed before the reset: it goes first.
    pub reply_first: bool,
    /// An acknowledgment owed: the next segment with ACK carries it, and
    /// with none to send it goes as a bare ACK.
    pub ack: bool,
    /// The retransmission point: the part of the head of the retransmission
    /// queue its last retransmission sends (`retransmit_head`).
    pub resend: Option<Sent>,
    /// The first sequence position of the retransmission queue's entries
    /// that are sent and not yet built: every entry from here up to SND.NXT
    /// is owed, oldest first (new text, SYN and FIN).
    pub next: u64,
    /// RFC 9293 section 3.8.4: a keep-alive owed.
    pub keep_alive: bool,
    /// RFC 9293 section 3.8.3 (b): negative advice owed to IP
    /// (`ADVISE_DELIVPROB`).
    pub advice: bool,
}

impl Owes {
    /// Nothing owed, the next entry at `next`.
    pub const fn idle(next: u64) -> Self {
        Self {
            reset: None,
            reply: false,
            reply_first: false,
            ack: false,
            resend: None,
            next,
            keep_alive: false,
            advice: false,
        }
    }
}

/// The send buffer: `len` octets from position `base`, the first at index
/// `head` of the ring of `size` octets. Without a buffer `size` is zero and
/// nothing is retained.
pub struct SendBuffer<R> {
    bytes: Option<R>,
    size: usize,
    head: usize,
    len: usize,
    /// The position of the first retained octet.
    base: u64,
}

impl<R: AsRef<[u8]> + AsMut<[u8]>> SendBuffer<R> {
    /// No buffer.
    pub const fn new() -> Self {
        Self {
            bytes: None,
            size: 0,
            head: 0,
            len: 0,
            base: 0,
        }
    }

    /// Takes `bytes` as the send buffer, its first `size` octets in use,
    /// empty, with the positions starting at `base`. Returns the previous
    /// buffer.
    pub fn attach(&mut self, bytes: R, size: usize, base: u64) -> Option<R> {
        let old = core::mem::replace(&mut self.bytes, Some(bytes));
        self.size = size;
        self.head = 0;
        self.len = 0;
        self.base = base;
        old
    }

    /// Gives the send buffer back, dropping what it holds.
    pub fn detach(&mut self) -> Option<R> {
        self.size = 0;
        self.head = 0;
        self.len = 0;
        self.bytes.take()
    }

    /// How many octets are retained.
    pub const fn bytes(&self) -> u64 {
        self.len as u64
    }

    /// The position of the first retained octet.
    pub const fn base(&self) -> u64 {
        self.base
    }

    /// Drops every retained octet and starts the positions at `base`.
    pub fn reset(&mut self, base: u64) {
        self.head = 0;
        self.len = 0;
        self.base = base;
    }

    /// Moves the positions so that the first retained octet is at `base`.
    /// Queued text that was never sent takes the positions after a new SYN.
    pub fn rebase(&mut self, base: u64) {
        self.base = base;
    }

    /// The free room after the newest retained octet, up to the end of the
    /// ring and at most `limit` octets, for the application to write a
    /// SEND's octets into in place (`commit`). `None` without a buffer.
    pub fn free_front_mut(&mut self, limit: u64) -> Option<&mut [u8]> {
        let size = self.size;
        let len = self.len;
        let head = self.head;
        match &mut self.bytes {
            Some(buffer) => {
                let tail = ring_index(head, len, size);
                let room = min64(min64((size - len) as u64, (size - tail) as u64), limit);
                Some(&mut buffer.as_mut()[tail..tail + room as usize])
            }
            None => None,
        }
    }

    /// Retains the `count` octets the application wrote in the free room
    /// after the newest retained octet (`free_front_mut`). Refused, with
    /// nothing retained, when the room is smaller.
    pub fn commit(&mut self, count: u64) -> bool {
        if count > (self.size - self.len) as u64 {
            return false;
        }
        match &self.bytes {
            Some(_) => {
                self.len += count as usize;
                true
            }
            None => count == 0,
        }
    }

    /// Releases every retained octet before `position`.
    pub fn release(&mut self, position: u64) {
        if self.base < position {
            let count = min64(self.len as u64, position - self.base) as usize;
            self.head = ring_index(self.head, count, self.size);
            self.len -= count;
            self.base += count as u64;
        }
    }

    /// Writes the octets at `[position, position + count)` into `out`, as
    /// many as it holds (`count`, its length), taking each into `sum` as it
    /// is copied (`Internet::copy`). Nothing when the buffer does not hold
    /// them all.
    pub fn fill(&self, position: u64, count: u64, out: &mut [u8], sum: &mut Internet) {
        if (count == 0) | (position < self.base) | (count > self.len as u64) {
            return;
        }
        if position - self.base > self.len as u64 - count {
            return;
        }
        if out.len() as u64 != count {
            return;
        }
        let Some(buffer) = &self.bytes else {
            return;
        };
        let start = ring_index(self.head, (position - self.base) as usize, self.size);
        copy_out(out, buffer.as_ref(), start, self.size, sum);
    }
}

/// Fills `out` from the ring of `size` octets `ring`, from index `start`
/// on and around the end, taking each octet into `sum` as it is copied: at
/// most two copies.
fn copy_out(out: &mut [u8], ring: &[u8], start: usize, size: usize, sum: &mut Internet) {
    let total = out.len();
    let first = min64(total as u64, (size - start) as u64) as usize;
    let _ = sum.copy(&ring[start..start + first], &mut out[0..first]);
    if first < total {
        let _ = sum.copy(&ring[0..total - first], &mut out[first..total]);
    }
}

/// The index `count` places after `head` in a ring of `capacity`, for
/// `head < capacity` and `count <= capacity`.
fn ring_index(head: usize, count: usize, capacity: usize) -> usize {
    if count >= capacity - head {
        count - (capacity - head)
    } else {
        head + count
    }
}

/// RFC 9293 sections 3.3.1 and 3.10.8 (`TcpSpec.Sent`): one entry of the
/// retransmission queue. Its text is the octets at `[text_start, end)`
/// minus a FIN; `ts` is the timestamp the spec's `tsHistory` holds for
/// this entry's end.
#[derive(Clone, Copy)]
pub struct Sent {
    pub start: u64,
    pub len: u64,
    pub syn: bool,
    pub fin: bool,
    pub psh: bool,
    pub first_sent_at: u64,
    pub sent_at: u64,
    /// The RTO in force at the last transmission: the entry is never resent
    /// by the timer before `sent_at` plus it (RFC 6298 section 5,
    /// `TcpProtoSpec.RetransmitTimingOk`), whatever later samples do.
    pub rto: u64,
    pub transmissions: u64,
    pub timeout_sent: bool,
    pub probe: bool,
    pub ts: Option<(u32, u64)>,
}

impl Sent {
    pub const EMPTY: Sent = Sent {
        start: 0,
        len: 0,
        syn: false,
        fin: false,
        psh: false,
        first_sent_at: 0,
        sent_at: 0,
        rto: 0,
        transmissions: 1,
        timeout_sent: false,
        probe: false,
        ts: None,
    };

    /// RFC 9293 section 3.4 (`TcpSpec.Sent.length`).
    pub fn length(&self) -> u64 {
        let syn = if self.syn { 1 } else { 0 };
        let fin = if self.fin { 1 } else { 0 };
        self.len + syn + fin
    }

    /// The position after the entry.
    pub fn end(&self) -> u64 {
        self.start + self.length()
    }

    /// The position of the entry's first octet of text.
    pub fn text_start(&self) -> u64 {
        if self.syn { self.start + 1 } else { self.start }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.Sent.after`): what remains
    /// after an acknowledgment of `ack`.
    pub fn after(&self, ack: u64) -> Sent {
        let used = sub0(ack, self.start);
        let end = self.end();
        let mut rest = *self;
        rest.start = if self.start < ack { ack } else { self.start };
        rest.syn = self.syn & (used == 0);
        let dropped = sub0(used, if self.syn { 1 } else { 0 });
        rest.len = sub0(self.len, dropped);
        rest.fin = self.fin & (ack < end);
        rest
    }
}

/// The retransmission queue, oldest first. Entries are contiguous in
/// sequence space.
pub struct SentRing<S> {
    entries: S,
    head: usize,
    len: usize,
    /// How many entries carry text.
    text: usize,
}

/// 1 when `entry` carries text.
/// Whether `entry` holds position `end`: `start < end <= entry end`.
fn holds(entry: Sent, end: u64) -> bool {
    (entry.start < end) & (end <= entry.end())
}

fn texts(entry: &Sent) -> usize {
    if entry.len > 0 { 1 } else { 0 }
}

impl<S: AsRef<[Sent]> + AsMut<[Sent]>> SentRing<S> {
    /// An empty queue over the caller's places.
    pub fn new(entries: S) -> Self {
        Self {
            entries,
            head: 0,
            len: 0,
            text: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// How many places there are.
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.entries.as_ref().len()
    }

    /// Free places.
    pub fn free(&self) -> usize {
        self.capacity() - self.len
    }

    fn slot(&self, j: usize) -> usize {
        let room = self.capacity() - self.head;
        if j < room { self.head + j } else { j - room }
    }

    pub fn clear(&mut self) {
        self.head = 0;
        self.len = 0;
        self.text = 0;
    }

    /// The entry `j` places after the oldest.
    pub fn get(&self, j: usize) -> Sent {
        if j < self.len {
            self.entries.as_ref()[self.slot(j)]
        } else {
            Sent::EMPTY
        }
    }

    pub fn set(&mut self, j: usize, entry: Sent) {
        if j < self.len {
            let at = self.slot(j);
            self.text = self.text - texts(&self.entries.as_ref()[at]) + texts(&entry);
            self.entries.as_mut()[at] = entry;
        }
    }

    /// Entry `j`'s stamp set to `ts` where it lies: `set` of entry `j` with that
    /// stamp, the entry not copied out and back.
    pub fn stamp(&mut self, j: usize, ts: Option<(u32, u64)>) {
        if j < self.len {
            let at = self.slot(j);
            self.entries.as_mut()[at].ts = ts;
        }
    }

    pub fn front(&self) -> Option<Sent> {
        if self.len > 0 {
            Some(self.entries.as_ref()[self.head])
        } else {
            None
        }
    }

    pub fn push_back(&mut self, entry: Sent) -> bool {
        if self.len >= self.capacity() {
            return false;
        }
        let at = self.slot(self.len);
        self.text += texts(&entry);
        self.entries.as_mut()[at] = entry;
        self.len += 1;
        true
    }

    pub fn push_front(&mut self, entry: Sent) -> bool {
        if self.len >= self.capacity() {
            return false;
        }
        self.head = if self.head == 0 {
            self.capacity() - 1
        } else {
            self.head - 1
        };
        self.text += texts(&entry);
        self.entries.as_mut()[self.head] = entry;
        self.len += 1;
        true
    }

    pub fn pop_front(&mut self) -> Option<Sent> {
        if self.len == 0 {
            return None;
        }
        let entry = self.entries.as_ref()[self.head];
        self.text -= texts(&entry);
        self.head = if self.head + 1 < self.capacity() {
            self.head + 1
        } else {
            0
        };
        self.len -= 1;
        Some(entry)
    }

    /// RFC 9293 section 3.10.7.4: drops the entries `ack` covers and trims
    /// the first remaining one (`filter` then `map (after ack)`).
    pub fn acknowledge(&mut self, ack: u64) {
        while self.len > 0 {
            let first = self.entries.as_ref()[self.head];
            self.text -= texts(&first);
            if ack < first.end() {
                let at = self.head;
                let rest = first.after(ack);
                self.text += texts(&rest);
                self.entries.as_mut()[at] = rest;
                return;
            }
            self.head = if self.head + 1 < self.capacity() {
                self.head + 1
            } else {
                0
            };
            self.len -= 1;
        }
    }

    /// Whether the entries' wire starts are distinct. Entries are
    /// contiguous and nonempty, so their starts increase from the oldest;
    /// when the newest starts less than 2^32 after the oldest, no two of
    /// them share a start modulo 2^32. Needs an entry.
    fn starts_distinct(&self) -> bool {
        let first = self.entries.as_ref()[self.head].start;
        let last = self.entries.as_ref()[self.slot(self.len - 1)].start;
        if first > last {
            return false;
        }
        last - first < crate::control::CYCLE
    }

    /// The place of the first entry, oldest first, that starts at wire
    /// position `seq` (`TcpSpec`'s `outstanding.find?`, the path MTU
    /// lookup). When the starts are distinct at most one entry starts
    /// there: the oldest and the newest are tried first, since a segment
    /// being queued is almost always one of them, then the rest.
    /// Otherwise every entry is tried in order.
    pub fn find_start(&self, seq: u32) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        if self.starts_distinct() {
            self.find_distinct(seq)
        } else {
            self.scan_start(seq)
        }
    }

    /// `find_start` with distinct starts and an entry.
    fn find_distinct(&self, seq: u32) -> Option<usize> {
        if crate::control::wire(self.entries.as_ref()[self.head].start) == seq {
            return Some(0);
        }
        let last = self.len - 1;
        if crate::control::wire(self.entries.as_ref()[self.slot(last)].start) == seq {
            return Some(last);
        }
        let mut j = 1;
        while j < last {
            let entry = self.entries.as_ref()[self.slot(j)];
            if crate::control::wire(entry.start) == seq {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// The place of the first entry, oldest first, that starts at wire
    /// position `seq`.
    fn scan_start(&self, seq: u32) -> Option<usize> {
        let mut j = 0;
        while j < self.len {
            if crate::control::wire(self.entries.as_ref()[self.slot(j)].start) == seq {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// Whether some entry starting at wire position `seq` is a window
    /// probe, over every entry in order.
    fn scan_probe(&self, seq: u32) -> bool {
        let mut j = 0;
        while j < self.len {
            let entry = self.entries.as_ref()[self.slot(j)];
            if entry.probe & (crate::control::wire(entry.start) == seq) {
                return true;
            }
            j += 1;
        }
        false
    }

    /// The place of the first entry holding position `end`, that is with
    /// `start < end <= entry end` (`TcpSpec.entryEnd`). Entries are
    /// contiguous, so at most one holds it: a segment just sent comes from
    /// the newest (a new segment) or the oldest (a retransmission), which
    /// are tried first, then the rest.
    pub fn find_holding(&self, end: u64) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        let last = self.len - 1;
        if holds(self.entries.as_ref()[self.slot(last)], end) {
            return Some(last);
        }
        if holds(self.entries.as_ref()[self.head], end) {
            return Some(0);
        }
        let mut j = 1;
        while j < last {
            if holds(self.entries.as_ref()[self.slot(j)], end) {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// Whether some entry carries text (`TcpSpec.isDuplicateAck`).
    pub fn any_text(&self) -> bool {
        self.text > 0
    }

    /// Whether some entry is a window probe starting at wire position `seq`
    /// (`TcpSpec.newData`'s `outstanding.any`). When the starts are
    /// distinct that is the one entry starting there, if any.
    pub fn probe_at(&self, seq: u32) -> bool {
        if self.len == 0 {
            return false;
        }
        if self.starts_distinct() {
            match self.find_distinct(seq) {
                Some(j) => self.get(j).probe,
                None => false,
            }
        } else {
            self.scan_probe(seq)
        }
    }

    /// Whether some entry that `ack` newly acknowledges (it starts below
    /// `ack`; every entry here is at or past SND.UNA) has the timestamp
    /// `echo`, recorded before `now` (`TcpSpec.takeTimestampSample`'s search
    /// of `tsHistory`). RFC 6298 section 3 with RFC 7323
    /// (`TcpProtoSpec.RttSamplesOk`): the sample is the time from a
    /// transmission of a newly acknowledged segment.
    pub fn echoed(&self, echo: u32, now: u64, ack: u64) -> bool {
        let mut j = 0;
        while j < self.len {
            let entry = self.entries.as_ref()[self.slot(j)];
            if let Some((value, at)) = entry.ts {
                if (value == echo) & (at < now) & (entry.start < ack) {
                    return true;
                }
            }
            j += 1;
        }
        false
    }

    /// RFC 6298 section 3 (`TcpSpec.takeSample`): the first entry sent once
    /// and wholly covered by `ack`.
    pub fn sampled(&self, ack: u64) -> Option<Sent> {
        let mut j = 0;
        while j < self.len {
            let entry = self.entries.as_ref()[self.slot(j)];
            if (entry.transmissions == 1) & (entry.end() <= ack) {
                return Some(entry);
            }
            j += 1;
        }
        None
    }
}

impl<S> SentRing<S> {
    /// The places, for the caller to have back.
    pub fn into_entries(self) -> S {
        self.entries
    }
}

/// How many bits of `x` are set.
pub fn ones(x: u64) -> u64 {
    let x = x - ((x >> 1) & 0x5555_5555_5555_5555);
    let x = (x & 0x3333_3333_3333_3333) + ((x >> 2) & 0x3333_3333_3333_3333);
    let x = (x + (x >> 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    let x = x + (x >> 8);
    let x = x + (x >> 16);
    let x = x + (x >> 32);
    x & 0x7f
}

/// The bits `[at, at + n)` of a word, for `at + n <= 64`.
pub fn mask(at: u64, n: u64) -> u64 {
    let ones = if n < 64 { (1u64 << n) - 1 } else { u64::MAX };
    ones << at
}

/// RFC 2018 (`TcpSpec.Tcb.peerSacks`): the positions the peer's SACK
/// blocks cover, at or after SND.UNA. The spec keeps the blocks; it reads
/// them only through their union and whether any reaches past SND.UNA, so
/// a bitmap of the union is all of it. Position `p` is bit `p mod 64 W`,
/// `W` the words in use: the connection's own bitmap, as many of its words
/// as the send buffer needs.
pub struct Scoreboard<V> {
    words: V,
    used: usize,
    count: u64,
}

impl<V: AsRef<[u64]> + AsMut<[u64]>> Scoreboard<V> {
    /// A scoreboard over `words`, none in use, cleared once here:
    /// afterwards every word is clear whenever nothing is covered.
    /// The words, for the caller to have back.
    pub fn into_words(self) -> V {
        self.words
    }

    pub fn new(words: V) -> Self {
        let mut words = words;
        let all = words.as_mut();
        let mut i = 0;
        while i < all.len() {
            all[i] = 0;
            i += 1;
        }
        Self {
            words,
            used: 0,
            count: 0,
        }
    }

    /// How many words the bitmap has.
    pub fn capacity(&self) -> usize {
        self.words.as_ref().len()
    }

    /// Puts the first `used` words in use, every position clear.
    pub fn resize(&mut self, used: usize) {
        self.clear();
        self.used = used;
    }

    /// How many positions are covered.
    pub const fn count(&self) -> u64 {
        self.count
    }

    pub fn clear(&mut self) {
        if self.count > 0 {
            let words = self.words.as_mut();
            let mut i = 0;
            while i < self.used {
                words[i] = 0;
                i += 1;
            }
            self.count = 0;
        }
    }

    /// Applies `op` to `[left, right)`: 0 tests that every bit is set, 1
    /// sets them, 2 clears them. Returns whether every bit was set before.
    fn walk(&mut self, left: u64, right: u64, op: u8) -> bool {
        if ((self.count == 0) & (op != 1)) | (self.used == 0) {
            // Nothing is covered: nothing to clear, and a nonempty range is
            // not covered. With no words in use nothing is recorded.
            return left >= right;
        }
        // Position `at` is bit `at mod 64 W`: word `(at / 64) mod W`, offset
        // `at mod 64`. Taken this way, no product of `W` can overflow.
        let used = self.used as u64;
        let words = self.words.as_mut();
        let mut all = true;
        let mut at = left;
        while at < right {
            let word = ((at / 64) % used) as usize;
            let offset = at % 64;
            let room = 64 - offset;
            let n = min64(room, right - at);
            let m = mask(offset, n);
            let old = words[word];
            if old & m != m {
                all = false;
                if op == 0 {
                    return false;
                }
            }
            if op == 1 {
                self.count += n - ones(old & m);
                words[word] = old | m;
            } else if op == 2 {
                self.count -= ones(old & m);
                words[word] = old & !m;
            }
            at += n;
        }
        all
    }

    /// Whether every position of `[left, right)` is covered.
    pub fn covers(&mut self, left: u64, right: u64) -> bool {
        self.walk(left, right, 0)
    }

    pub fn add(&mut self, left: u64, right: u64) {
        let _ = self.walk(left, right, 1);
    }

    pub fn remove(&mut self, left: u64, right: u64) {
        let _ = self.walk(left, right, 2);
    }
}
