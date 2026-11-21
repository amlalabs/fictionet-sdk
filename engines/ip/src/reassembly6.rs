//! The IPv6 Fragment header (RFC 8200 4.5; RFC 5722 4; RFC 3168 5.3).
//! Fragments are kept in the packets they came in, in the same tables as
//! IPv4's (`reassembly.rs`), and the packet is written once, into a packet
//! of the pool, when it is complete.
//!
//! An exact duplicate is dropped before it can count as an overlap; an
//! overlap gives the packet up (RFC 5722 4: "the entire datagram (and any
//! constituent fragments) MUST be silently discarded"), its reassembly
//! staying, empty and marked, until it times out, so later fragments of it
//! are dropped too.

use fictionet_codec::parse::Span;
use fictionet_core::pool::Packets;

use crate::engine::{Fragment, Held, Ip, Key, Memory, Zero};
use crate::reassembly::{gather, put, scan};
use crate::receive6::{Next6, Walking};
use crate::table::{Chain, END, Row, Table};
use crate::walk6::{Order, error_limit6, headers_included};
use crate::wire::{be16, be32, be128, byte_at};

/// How a new fragment meets the held fragments of its packet.
#[derive(Clone, Copy)]
enum Collision {
    Clear,
    /// Some held fragment shares an octet with it.
    Overlap,
    /// Some held fragment is the same one.
    Duplicate,
}

/// Whether `a` and `b`, of one length, hold the same octets.
fn same_octets(a: &[u8], b: &[u8]) -> bool {
    let mut k = 0;
    let mut same = true;
    while k < a.len() {
        same &= a[k] == byte_at(b, k);
        k += 1;
    }
    same
}

/// How the held fragment in row `row` meets the new one `[start, ..)` with
/// `more` and the octets `data`.
fn meets<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    row: usize,
    start: u64,
    more: bool,
    data: &[u8],
) -> Collision {
    let Some(f) = links.get(row) else {
        return Collision::Clear;
    };
    let held = f.data.bytes();
    let old_start = f.start as u64;
    let old_finish = old_start + held.len() as u64;
    let finish = start + data.len() as u64;
    if (old_start == start) & (f.more == more) & (held.len() == data.len()) {
        if same_octets(held, data) {
            return Collision::Duplicate;
        }
    }
    let overlap =
        (old_start < old_finish) & (start < finish) & (old_start < finish) & (start < old_finish);
    if overlap {
        Collision::Overlap
    } else {
        Collision::Clear
    }
}

/// Whether any held fragment of `chain` is the new one `[start, ..)` with
/// `more` and the octets `data`, else whether any overlaps it.
fn collision<B: AsRef<[u8]>, S: AsRef<[Row<Fragment<B>>]> + AsMut<[Row<Fragment<B>>]>>(
    links: &Table<Fragment<B>, S>,
    chain: Chain,
    start: u64,
    more: bool,
    data: &[u8],
) -> Collision {
    let mut row = chain.head;
    let mut k = 0;
    let mut overlap = false;
    let mut duplicate = false;
    while k < chain.len {
        match meets(links, row, start, more, data) {
            Collision::Duplicate => duplicate = true,
            Collision::Overlap => overlap = true,
            Collision::Clear => {}
        }
        row = links.next(row);
        k += 1;
    }
    if duplicate {
        return Collision::Duplicate;
    }
    if overlap {
        Collision::Overlap
    } else {
        Collision::Clear
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// A Fragment header at `fp`, named by the octet at `field`, of the
    /// packet `at` describes. Returns what follows: nothing, the rest of a
    /// whole packet, or the reassembled packet.
    pub(crate) fn fragment6(
        &mut self,
        packet: P::Packet,
        at: Walking,
        fp: usize,
        field: usize,
    ) -> Next6<P::Packet> {
        let p = packet.as_ref();
        let word = be16(p, fp + 2);
        let offset = (word >> 3) as u32;
        let more = word & 1 == 1;
        let start = offset * 8;
        let length = at.limit - (fp + 8);
        let finish = start as usize + length;
        // RFC 8200 4.5: a fragment other than the last is a multiple of
        // eight octets.
        if more & (length % 8 != 0) {
            self.problem6(&packet, at, 0, 4, false);
            return Next6::Done;
        }
        // The packet would pass 65,535 octets of payload.
        let headers = if offset == 0 { fp - 40 } else { 0 };
        if headers + finish > 65535 {
            self.problem6(&packet, at, 0, fp + 2, false);
            return Next6::Done;
        }
        if offset == 0 {
            if !more {
                // A whole packet: go on after the Fragment header (RFC 6946).
                let rest = Walking {
                    limit: at.limit,
                    nh: byte_at(p, fp),
                    position: fp + 8,
                    field: fp,
                    order: Order::Later,
                    group: at.group,
                    fragmented: true,
                };
                return Next6::Again { packet, at: rest };
            }
            // The first fragment lacks the headers through the upper-layer
            // header (RFC 7112 5).
            if !headers_included(p, at.limit, fp) {
                self.problem6(&packet, at, 3, 0, false);
                return Next6::Done;
            }
        }
        // Larger than EMTU_R.
        if 40 + finish as u64 > self.config.emtu6 as u64 {
            return Next6::Done;
        }
        self.queue6(packet, at, fp, field)
    }

    /// A fragment that may be queued: given up when its reassembly was,
    /// dropped as a duplicate, giving its packet up on an overlap or a
    /// CE/Not-ECT mix, dropped when its end disagrees, else completing the
    /// packet or kept.
    fn queue6(
        &mut self,
        packet: P::Packet,
        at: Walking,
        fp: usize,
        field: usize,
    ) -> Next6<P::Packet> {
        let p = packet.as_ref();
        let key = Key::V6 {
            source: be128(p, 8),
            destination: be128(p, 24),
            id: be32(p, fp + 4),
        };
        let hash = self.hash(key.words());
        let found = self.slot_of(&key, hash);
        let held = self.hold(found);
        if held.abandoned {
            return Next6::Done;
        }
        let word = be16(p, fp + 2);
        let more = word & 1 == 1;
        let start = (word >> 3) as u32 * 8;
        let data_start = fp + 8;
        let finish = start + (at.limit - data_start) as u32;
        match collision(
            &self.fragments,
            held.chain,
            start as u64,
            more,
            &p[data_start..at.limit],
        ) {
            Collision::Duplicate => return Next6::Done,
            Collision::Overlap => {
                self.abandon6(found);
                return Next6::Done;
            }
            Collision::Clear => {}
        }
        let code = (p[1] >> 4) & 3;
        let s = scan(
            &self.fragments,
            held.chain,
            start as u64,
            finish as u64,
            code,
        );
        if let Some(n) = held.last {
            if (finish > n) | (!more & (finish != n)) {
                return Next6::Done;
            }
        }
        if !more & (s.held_end > finish as u64) {
            return Next6::Done;
        }
        // RFC 3168 5.3: CE with Not-ECT gives the packet up.
        if (s.seen & 0b1001) == 0b1001 {
            self.free_slot(found);
            return Next6::Done;
        }
        let zero = if start == 0 {
            Some(Zero {
                row: END,
                header_end: fp as u32,
                field: field as u32,
                next: byte_at(p, fp),
                invoking_end: at.limit as u32,
                reportable: self.may_report6(p, error_limit6(p, at.limit), at.group, false),
                group: at.group,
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
                    start: data_start,
                    end: at.limit,
                },
            },
        };
        if let Some(n) = last {
            if (s.reach >= n as u64) & has_zero {
                // RFC 3168 5.3: CE wins; a mix without CE takes the codepoint
                // of the fragment that completed the packet.
                let ecn = if s.seen & 0b1000 != 0 { 3 } else { piece.ecn };
                return self.finish6(found, piece, zero, n, ecn);
            }
        }
        self.keep(found, key, hash, piece, zero, last, s.after);
        Next6::Done
    }

    /// RFC 5722 4: the packet is given up. Its fragments go, and the
    /// reassembly stays, empty and marked, until it times out.
    fn abandon6(&mut self, row: usize) {
        let fragments = match self.slots.get_mut(row) {
            Some(r) => {
                let f = r.fragments;
                r.fragments = Chain::EMPTY;
                r.last = None;
                r.zero = None;
                r.abandoned = true;
                f
            }
            None => return,
        };
        self.free_chain(fragments);
    }

    /// The packet of `n` fragmentable octets is complete: written once, into
    /// a packet of the pool, the offset-zero fragment's headers with the Next
    /// Header octet that named the Fragment header set to the Fragment
    /// header's Next Header, the Payload Length and the combined ECN `ecn`
    /// set, then the fragments. Its reassembly goes, and the walk goes on
    /// with the packet.
    fn finish6(
        &mut self,
        found: usize,
        piece: Fragment<P::Packet>,
        zero: Option<Zero>,
        n: u32,
        ecn: u8,
    ) -> Next6<P::Packet> {
        let held = self.hold(found);
        let (first, new_zero) = match zero {
            Some(z) => (z, true),
            None => match held.zero {
                Some(z) => (z, false),
                None => return Next6::Done,
            },
        };
        let hl = first.header_end as usize;
        let out_len = hl + n as usize;
        if (hl - 40 + n as usize > 65535) | (out_len as u64 > self.config.emtu6 as u64) {
            self.free_slot(found);
            return Next6::Done;
        }
        let Some(mut whole) = self.packets.take(out_len) else {
            self.free_slot(found);
            return Next6::Done;
        };
        {
            let out: &mut [u8] = whole.as_mut();
            if new_zero {
                put(out, 0, &piece.data.buf.as_ref()[..hl]);
            } else if let Some(f) = self.fragments.get(first.row) {
                put(out, 0, &f.data.buf.as_ref()[..hl]);
            }
            let field = first.field as usize;
            if field < out.len() {
                out[field] = first.next;
            }
            let length = out_len - 40;
            let second = out[1];
            out[1] = (second & 0xc0) | (ecn << 4) | (second & 0x0f);
            out[4] = (length >> 8) as u8;
            out[5] = length as u8;
            gather(&self.fragments, held.chain, hl, out);
            put(out, hl + piece.start as usize, piece.data.bytes());
        }
        self.free_slot(found);
        Next6::Again {
            packet: whole,
            at: Walking {
                limit: out_len,
                nh: first.next,
                position: hl,
                field: first.field as usize,
                order: Order::Later,
                group: first.group,
                fragmented: true,
            },
        }
    }
}
