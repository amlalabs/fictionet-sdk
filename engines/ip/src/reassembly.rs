//! IPv4 reassembly (RFC 791 3.2; RFC 815; RFC 1122 3.3.2; RFC 3168 5.3) and
//! what IPv4 and IPv6 reassembly share: the table of reassemblies, found by
//! key through a hash index, and the table of fragments.
//!
//! Each fragment is kept in the packet it came in, so nothing is copied
//! until the datagram is complete; then its octets are written once into a
//! packet of the pool. The fragments of every reassembly share one table.
//! Each reassembly chains its own rows sorted by where they start and
//! numbers them in the order they came (`arrival`). One pass along the chain
//! finds how far the data reaches without a gap, the ECN codepoints, and
//! where a new fragment goes. Reassemblies are chained by family in the
//! order they began, so the first of each is the first to time out.

use fictionet_codec::parse::Span;
use fictionet_core::net::Address;
use fictionet_core::pool::Packets;
use fictionet_interface_datagrams::LinkCast;

use crate::engine::{Fragment, Held, Ip, Key, Memory, Reassembly, Zero, passed};
use crate::errors::{Report, build_error};
use crate::receive::Whole4;
use crate::table::{Chain, END, Row, Table};
use crate::wire::{be16, be32};

/// What one pass along a reassembly's fragments finds, with a new fragment
/// `[start, finish)` counted.
#[derive(Clone, Copy)]
pub(crate) struct Scan {
    /// How far from octet 0 the fragments reach without a gap.
    pub(crate) reach: u64,
    /// Where the held fragments end, at the furthest.
    pub(crate) held_end: u64,
    /// A bit per ECN codepoint seen.
    pub(crate) seen: u8,
    /// The codepoint of the fragment that came first.
    pub(crate) first_code: u8,
    /// The last held row starting at or before the new fragment: it goes
    /// right after (`END`: first).
    pub(crate) after: usize,
    /// Whether the new fragment has been counted.
    pub(crate) placed: bool,
}

/// Counts `[start, end)` into how far the data reaches from octet 0.
const fn reach_over(reach: u64, start: u64, end: u64) -> u64 {
    if (start <= reach) & (end > reach) {
        end
    } else {
        reach
    }
}

/// A held fragment's place, end, codepoint and arrival number.
#[derive(Clone, Copy)]
struct Piece {
    present: bool,
    start: u64,
    end: u64,
    ecn: u8,
    arrival: u32,
}

/// The fragment in row `row`, or none (`present` false).
fn piece_at<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    row: usize,
) -> Piece {
    match links.get(row) {
        Some(f) => Piece {
            present: true,
            start: f.start as u64,
            end: f.start as u64 + f.data.len(),
            ecn: f.ecn & 3,
            arrival: f.arrival,
        },
        None => Piece {
            present: false,
            start: 0,
            end: 0,
            ecn: 0,
            arrival: 0,
        },
    }
}

/// Writes the octets of the fragment in row `row` into `out` at `offset`
/// plus where it starts.
fn write_fragment<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    row: usize,
    offset: usize,
    out: &mut [u8],
) {
    if let Some(f) = links.get(row) {
        put(out, offset + f.start as usize, f.data.bytes());
    }
}

/// One pass along `chain` with the new fragment `[start, finish)` of
/// codepoint `code` counted.
pub(crate) fn scan<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    chain: Chain,
    start: u64,
    finish: u64,
    code: u8,
) -> Scan {
    let mut s = Scan {
        reach: 0,
        held_end: 0,
        seen: 1u8 << (code & 3),
        first_code: code & 3,
        after: END,
        placed: false,
    };
    let mut row = chain.head;
    let mut k = 0;
    while k < chain.len {
        let p = piece_at(links, row);
        if p.present {
            if !s.placed & (p.start > start) {
                s.reach = reach_over(s.reach, start, finish);
                s.placed = true;
            }
            if p.arrival == 0 {
                s.first_code = p.ecn;
            }
            if !s.placed {
                s.after = row;
            }
            s.reach = reach_over(s.reach, p.start, p.end);
            if p.end > s.held_end {
                s.held_end = p.end;
            }
            s.seen |= 1u8 << p.ecn;
        }
        row = links.next(row);
        k += 1;
    }
    if !s.placed {
        s.reach = reach_over(s.reach, start, finish);
        s.placed = true;
    }
    s
}

/// Writes the octets of every fragment of `chain` into `out`, each at
/// `offset` plus where it starts.
pub(crate) fn gather<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    chain: Chain,
    offset: usize,
    out: &mut [u8],
) {
    let mut row = chain.head;
    let mut k = 0;
    while k < chain.len {
        write_fragment(links, row, offset, out);
        row = links.next(row);
        k += 1;
    }
}

/// Writes `bytes` into `out` from `at`, nothing past its end.
pub(crate) fn put(out: &mut [u8], at: usize, bytes: &[u8]) {
    if at > out.len() {
        return;
    }
    let room = out.len() - at;
    let n = if bytes.len() < room {
        bytes.len()
    } else {
        room
    };
    out[at..at + n].copy_from_slice(&bytes[..n]);
}

/// What a reassembly holds that the next fragment is checked against.
#[derive(Clone, Copy)]
pub(crate) struct Hold {
    pub(crate) chain: Chain,
    pub(crate) last: Option<u32>,
    pub(crate) zero: Option<Zero>,
    pub(crate) abandoned: bool,
}

const NO_HOLD: Hold = Hold {
    chain: Chain::EMPTY,
    last: None,
    zero: None,
    abandoned: false,
};

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// The row of the reassembly for `key`, or `END`.
    pub(crate) fn slot_of(&self, key: &Key, hash: u64) -> usize {
        if self.slots.len() == 0 {
            return END;
        }
        let mut row = self.slot_index.first(hash);
        while row != END {
            if let Some(r) = self.slots.get(row) {
                if r.key.same(key) {
                    return row;
                }
            }
            row = self.slots.bucket_next(row);
        }
        END
    }

    pub(crate) fn hold(&self, found: usize) -> Hold {
        match self.slots.copied(found) {
            Some(r) => Hold {
                chain: r.fragments,
                last: r.last,
                zero: r.zero,
                abandoned: r.abandoned,
            },
            None => NO_HOLD,
        }
    }

    /// Frees every fragment row of `chain`.
    pub(crate) fn free_chain(&mut self, chain: Chain) {
        let mut c = chain;
        let n = chain.len;
        let mut k = 0;
        while k < n {
            let row = c.head;
            let _ = self.fragments.remove(&mut c, row);
            k += 1;
        }
    }

    /// Removes the reassembly in row `row`, if any, with its fragments.
    pub(crate) fn free_slot(&mut self, row: usize) {
        let (hash, ipv6, fragments) = match self.slots.copied(row) {
            Some(r) => (r.hash, matches!(r.key, Key::V6 { .. }), r.fragments),
            None => return,
        };
        self.slot_index.drop_row(&mut self.slots, hash, row);
        let mut chain = if ipv6 { self.slots6 } else { self.slots4 };
        let _ = self.slots.remove(&mut chain, row);
        if ipv6 {
            self.slots6 = chain;
        } else {
            self.slots4 = chain;
        }
        self.free_chain(fragments);
    }

    /// Adds the fragment `piece` to its reassembly: the one in row `found`,
    /// or a new one for `key` begun now. When the fragment table or the
    /// reassembly table is full, the fragment is dropped: the sender's
    /// datagram times out at the receiver as if it were lost (RFC 1122
    /// 3.3.2).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn keep(
        &mut self,
        found: usize,
        key: Key,
        hash: u64,
        piece: Fragment<P::Packet>,
        zero: Option<Zero>,
        last: Option<u32>,
        after: usize,
    ) {
        if self.fragments.is_full() {
            return;
        }
        let row = if found != END {
            found
        } else {
            if self.slots.is_full() {
                return;
            }
            let ipv6 = matches!(key, Key::V6 { .. });
            let r = Reassembly {
                key,
                hash,
                first: self.now,
                fragments: Chain::EMPTY,
                last: None,
                zero: None,
                abandoned: false,
            };
            let mut chain = if ipv6 { self.slots6 } else { self.slots4 };
            let pushed = self.slots.push_back(&mut chain, r);
            if ipv6 {
                self.slots6 = chain;
            } else {
                self.slots4 = chain;
            }
            match pushed {
                Ok(row) => {
                    self.slot_index.add(&mut self.slots, hash, row);
                    row
                }
                Err(_) => return,
            }
        };
        let mut chain = match self.slots.copied(row) {
            Some(r) => r.fragments,
            None => return,
        };
        let placed = self.fragments.insert_after(&mut chain, after, piece);
        let Ok(at) = placed else {
            return;
        };
        if let Some(r) = self.slots.get_mut(row) {
            r.fragments = chain;
            r.last = last;
            if let Some(z) = zero {
                r.zero = Some(Zero { row: at, ..z });
            }
        }
    }

    /// One fragment of an IPv4 datagram, `total` octets long with a header
    /// of `ihl`, checked and addressed and its options sound. Its data
    /// follows the header; the offset-zero fragment's header is kept.
    pub(crate) fn fragment4(
        &mut self,
        packet: P::Packet,
        ihl: usize,
        total: usize,
        link: LinkCast,
    ) {
        let p = packet.as_ref();
        let flags = be16(p, 6);
        let more = flags & 0x2000 != 0;
        let start = ((flags & 0x1fff) as u32) * 8;
        let length = total - ihl;
        let finish = start + length as u32;
        // Unaligned or too long: dropped.
        if more & (length % 8 != 0) {
            return;
        }
        if 20 + finish as u64 > self.config.limit4() {
            return;
        }
        let key = Key::V4 {
            source: be32(p, 12),
            destination: be32(p, 16),
            protocol: p[9],
            id: be16(p, 4),
        };
        let hash = self.hash(key.words());
        let found = self.slot_of(&key, hash);
        let held = self.hold(found);
        let code = p[1] & 3;
        let s = scan(
            &self.fragments,
            held.chain,
            start as u64,
            finish as u64,
            code,
        );
        // An end that disagrees with what is held is dropped.
        if let Some(n) = held.last {
            if (finish > n) | (!more & (finish != n)) {
                return;
            }
        }
        if !more & (s.held_end > finish as u64) {
            return;
        }
        // RFC 3168 5.3: CE with Not-ECT abandons the datagram at once.
        if (s.seen & 0b1001) == 0b1001 {
            self.free_slot(found);
            return;
        }
        let zero = if start == 0 {
            Some(Zero {
                row: END,
                header_end: ihl as u32,
                field: 9,
                next: p[9],
                invoking_end: total as u32,
                reportable: self.may_report4(&p[..total], ihl, link),
                group: !matches!(link, LinkCast::Unicast),
            })
        } else {
            None
        };
        let last = if more { held.last } else { Some(finish) };
        let has_zero = zero.is_some() | held.zero.is_some();
        let piece = Fragment {
            start,
            more,
            ecn: code,
            arrival: held.chain.len as u32,
            data: Held {
                buf: packet,
                span: Span {
                    start: ihl,
                    end: total,
                },
            },
        };
        if let Some(n) = last {
            if (s.reach >= n as u64) & has_zero {
                // RFC 3168 5.3: CE wins; otherwise the first fragment's
                // codepoint.
                let ecn = if s.seen & 0b1000 != 0 {
                    3
                } else {
                    s.first_code
                };
                self.finish4(found, piece, zero, n, ecn, link);
                return;
            }
        }
        self.keep(found, key, hash, piece, zero, last, s.after);
    }

    /// The datagram of `n` data octets is complete: written once, with the
    /// offset-zero header, Total Length set, More Fragments and the offset
    /// cleared and the combined ECN codepoint `ecn` (`reassembledEcn4`), into
    /// a packet of the pool. Its reassembly goes, and the datagram goes on
    /// to its protocol. With no slot in the pool for it, it is dropped.
    fn finish4(
        &mut self,
        found: usize,
        piece: Fragment<P::Packet>,
        zero: Option<Zero>,
        n: u32,
        ecn: u8,
        link: LinkCast,
    ) {
        let held = self.hold(found);
        let (first, new_zero) = match zero {
            Some(z) => (z, true),
            None => match held.zero {
                Some(z) => (z, false),
                None => return,
            },
        };
        let ihl = first.header_end as usize;
        let out_len = ihl + n as usize;
        if out_len as u64 > self.config.limit4() {
            self.free_slot(found);
            return;
        }
        let Some(mut whole) = self.packets.take(out_len) else {
            self.free_slot(found);
            return;
        };
        {
            let out: &mut [u8] = whole.as_mut();
            if new_zero {
                put(out, 0, &piece.data.buf.as_ref()[..ihl]);
            } else if let Some(f) = self.fragments.get(first.row) {
                put(out, 0, &f.data.buf.as_ref()[..ihl]);
            }
            out[1] = (out[1] & 0xfc) | ecn;
            out[2] = (out_len >> 8) as u8;
            out[3] = out_len as u8;
            out[6] &= 0xc0;
            out[7] = 0;
            gather(&self.fragments, held.chain, ihl, out);
            put(out, ihl + piece.start as usize, piece.data.bytes());
        }
        self.free_slot(found);
        self.dispatch4(
            whole,
            Whole4 {
                ihl,
                total: out_len,
                link,
                reportable: first.reportable,
                fragmented: true,
            },
        );
    }

    /// The reassemblies timed out by `now` go, the oldest first: an IPv4
    /// datagram after the configured timeout (RFC 1122 3.3.2), an IPv6 one
    /// after 60 seconds (RFC 8200 4.5). Each whose offset-zero fragment
    /// arrived sends Time Exceeded, code 1, quoting it, when an error may be
    /// sent about it (RFC 792; RFC 4443 3.3). Only the first of each family
    /// is read when none is due.
    pub(crate) fn expire_slots(&mut self, now: u64) {
        let mut family = 0;
        while family < 2 {
            let ipv6 = family == 1;
            let timeout = if ipv6 {
                60000
            } else {
                self.config.timeout4 as u64
            };
            loop {
                let row = if ipv6 {
                    self.slots6.head
                } else {
                    self.slots4.head
                };
                let due = match self.slots.copied(row) {
                    Some(r) => passed(r.first, timeout, now),
                    None => false,
                };
                if !due {
                    break;
                }
                self.time_exceeded(row, ipv6);
                self.free_slot(row);
            }
            family += 1;
        }
    }

    /// Time Exceeded for the reassembly in row `row`, when its offset-zero
    /// fragment arrived and an error may be sent about it.
    fn time_exceeded(&mut self, row: usize, ipv6: bool) {
        let zero = match self.slots.copied(row) {
            Some(r) => {
                if r.abandoned {
                    return;
                }
                match r.zero {
                    Some(z) => z,
                    None => return,
                }
            }
            None => return,
        };
        if !zero.reportable {
            return;
        }
        let r = Report {
            ipv6,
            kind: if ipv6 { 3 } else { 11 },
            code: 1,
            pointer: 0,
        };
        let Some((source, destination)) = self.zero_ends(&r, &zero) else {
            return;
        };
        let message = quoted_error(
            &mut self.packets,
            &self.fragments,
            &zero,
            &r,
            &source,
            &destination,
        );
        if let Some(m) = message {
            self.send_error(ipv6, source, destination, m);
        }
    }

    /// Where a Time Exceeded about the offset-zero fragment `zero` goes,
    /// from where (`error_ends`).
    fn zero_ends(&self, r: &Report, zero: &Zero) -> Option<(Address, Address)> {
        match self.fragments.get(zero.row) {
            Some(f) => {
                let all = f.data.buf.as_ref();
                let end = zero.invoking_end as usize;
                if end > all.len() {
                    return None;
                }
                self.error_ends(r, &all[..end])
            }
            None => None,
        }
    }

    /// When the first reassembly times out.
    pub(crate) fn slots_due(&self) -> Option<u64> {
        let four = match self.slots.copied(self.slots4.head) {
            Some(r) => Some(r.first.saturating_add(self.config.timeout4 as u64)),
            None => None,
        };
        let six = match self.slots.copied(self.slots6.head) {
            Some(r) => Some(r.first.saturating_add(60000)),
            None => None,
        };
        match (four, six) {
            (Some(a), Some(b)) => Some(if a < b { a } else { b }),
            (Some(a), None) => Some(a),
            (None, b) => b,
        }
    }
}

/// The error `r` quoting the offset-zero fragment `zero` kept in
/// `fragments` (`build_error`).
fn quoted_error<
    P: Packets,
    S: AsRef<[Row<Fragment<P::Packet>>]> + AsMut<[Row<Fragment<P::Packet>>]>,
>(
    packets: &mut P,
    fragments: &Table<Fragment<P::Packet>, S>,
    zero: &Zero,
    r: &Report,
    source: &Address,
    destination: &Address,
) -> Option<P::Packet> {
    match fragments.get(zero.row) {
        Some(f) => {
            let all = f.data.buf.as_ref();
            let end = zero.invoking_end as usize;
            if end > all.len() {
                return None;
            }
            build_error(packets, r, source, destination, &all[..end])
        }
        None => None,
    }
}
