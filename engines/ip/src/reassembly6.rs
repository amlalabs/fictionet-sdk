//! The IPv6 Fragment header (RFC 8200 4.5, RFC 5722 4, RFC 3168 5.3;
//! `IpSpec.Receive6` from `unaligned` to `finishTooLong`). Fragments are
//! kept as ranges of the packets they came in, in the same tables as
//! IPv4's (`reassembly.rs`), and the packet is written once when it is
//! complete.
//!
//! Where the spec allows more than one step, the engine takes the one that
//! keeps least: an oversized fragment or one whose end disagrees is
//! dropped alone (`oversizeDrop`, `inconsistentDrop`), and an exact
//! duplicate is dropped (`duplicate`) before it can count as an overlap.

use fictionet_codec::parse::Span;

use crate::buffer::Buffer;
use crate::engine::{Fragment, Ip, Key, Zero};
use crate::reassembly::{Hold, free_chain, gather, scan};
use crate::receive6::{Next6, Released, Walking};
use crate::types::{Chain, END, Held, Links};
use crate::walk6::{Order, error_limit6, headers_included};
use crate::wire::{be16, be32, be128, byte_at};

/// How a new fragment meets the held fragments of its packet.
#[derive(Clone, Copy)]
enum Collision {
    Clear,
    /// Some held fragment shares an octet with it (`IpSpec.Overlap`).
    Overlap,
    /// Some held fragment is the same one (`IpSpec.SameFragment`).
    Duplicate,
}

/// How the held fragment in row `row` meets `[start, finish)` with `more`
/// and the octets `data`.
fn meets<B: AsRef<[u8]>, const F: usize>(
    links: &Links<Fragment<B>, F>,
    row: usize,
    start: u64,
    more: bool,
    data: &[u8],
) -> Collision {
    match links.get(row) {
        Some(f) => meets_fragment(f, start, more, data),
        None => Collision::Clear,
    }
}

/// How the held fragment `f` meets the new one.
fn meets_fragment<B: AsRef<[u8]>>(
    f: &Fragment<B>,
    start: u64,
    more: bool,
    data: &[u8],
) -> Collision {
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
        return Collision::Overlap;
    }
    Collision::Clear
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

/// Whether any held fragment of `chain` is the new one, else whether any
/// overlaps it.
fn collision<B: AsRef<[u8]>, const F: usize>(
    links: &Links<Fragment<B>, F>,
    chain: Chain,
    start: u64,
    more: bool,
    data: &[u8],
) -> Collision {
    let mut row = chain.head;
    let mut k = 0;
    let mut overlap = false;
    while k < chain.len {
        match meets(links, row, start, more, data) {
            Collision::Duplicate => return Collision::Duplicate,
            Collision::Overlap => overlap = true,
            Collision::Clear => {}
        }
        row = links.next(row);
        k += 1;
    }
    if overlap {
        Collision::Overlap
    } else {
        Collision::Clear
    }
}

/// What the offset-zero fragment of a packet brings for its rebuilding.
struct First6<B> {
    header: Held<B>,
    field: usize,
    next: u8,
    group: bool,
}

fn first6_of<B: Clone>(z: &Zero<B>) -> First6<B> {
    First6 {
        header: z.header.clone(),
        field: z.next_header_field as usize,
        next: z.next_header,
        group: z.link_group,
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// A Fragment header at `fp`, named by the octet at `field`, of the
    /// packet `at` describes. Returns what follows: nothing, the rest of a
    /// whole packet (`atomic`), or the reassembled packet (`finish`).
    #[cold]
    #[inline(never)]
    pub(crate) fn fragment6(
        &mut self,
        packet: B,
        at: Walking,
        fp: usize,
        field: usize,
        released: &Released<S>,
    ) -> Next6<B, S> {
        let p = packet.as_ref();
        let word = be16(p, fp + 2);
        let offset = (word >> 3) as u32;
        let more = word & 1 == 1;
        let start = offset * 8;
        let length = at.limit - (fp + 8);
        let finish = start as usize + length;
        // RFC 8200 4.5: a fragment other than the last is a multiple of
        // eight octets (`unaligned`).
        if more & (length % 8 != 0) {
            let _ = self.problem6(packet, at, 0, 4, false, released);
            return Next6::Done;
        }
        // The packet would pass 65,535 octets of payload (`tooLong`).
        let headers = if offset == 0 { fp - 40 } else { 0 };
        if headers + finish > 65535 {
            let _ = self.problem6(packet, at, 0, fp + 2, false, released);
            return Next6::Done;
        }
        if offset == 0 {
            if !more {
                // A whole packet: go on after the Fragment header (`atomic`).
                let rest = Walking {
                    limit: at.limit,
                    nh: byte_at(p, fp),
                    position: fp + 8,
                    field: fp,
                    order: Order::Later,
                    group: at.group,
                    fragmented: true,
                };
                return Next6::Again {
                    packet,
                    at: rest,
                    released: *released,
                };
            }
            // The first fragment lacks the headers through the upper-layer
            // header (`headless`).
            if !headers_included(p, at.limit, fp) {
                let _ = self.problem6(packet, at, 3, 0, false, released);
                return Next6::Done;
            }
        }
        // Larger than EMTU_R (`oversizeDrop`).
        if 40 + finish as u64 > self.config.emtu6 as u64 {
            self.free_released(released);
            return Next6::Done;
        }
        self.queue6(packet, at, fp, field, released)
    }

    /// The reassembly row for `key`, `END` when it is one of the completed
    /// ones (gone in the spec).
    fn live_slot(&self, key: &Key, released: &Released<S>) -> usize {
        let found = self.slot_of(key);
        if released.holds(found) {
            return END;
        }
        found
    }

    /// Whether the reassembly in row `row` was given up (RFC 5722 4).
    fn abandoned_at(&self, row: usize) -> bool {
        match self.slots.get(row) {
            Some(r) => r.abandoned,
            None => false,
        }
    }

    /// A queueable fragment that fits EMTU_R: `full`, `abandoned`,
    /// `duplicate`, `overlap`, `inconsistentDrop`, `ecnConflict`, then
    /// `finish`, `finishTooLong` or `keep`.
    fn queue6(
        &mut self,
        packet: B,
        at: Walking,
        fp: usize,
        field: usize,
        released: &Released<S>,
    ) -> Next6<B, S> {
        let p = packet.as_ref();
        let key = Key::V6 {
            source: be128(p, 8),
            destination: be128(p, 24),
            id: be32(p, fp + 4),
        };
        let found = self.live_slot(&key, released);
        if found >= S {
            let held_slots = self.slot_chain.len - released.count;
            if held_slots >= self.slot_limit() {
                self.free_released(released);
                return Next6::Done;
            }
        }
        if self.abandoned_at(found) {
            self.free_released(released);
            return Next6::Done;
        }
        let word = be16(p, fp + 2);
        let more = word & 1 == 1;
        let start = (word >> 3) as u32 * 8;
        let data_start = fp + 8;
        let finish = start + (at.limit - data_start) as u32;
        let held = self.hold(found);
        match collision(
            &self.fragments,
            held.chain,
            start as u64,
            more,
            &p[data_start..at.limit],
        ) {
            Collision::Duplicate => {
                self.free_released(released);
                return Next6::Done;
            }
            Collision::Overlap => {
                self.free_released(released);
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
        if !ends_fit(held, s.held_end, finish, more) {
            self.free_released(released);
            return Next6::Done;
        }
        // RFC 3168 5.3: CE with Not-ECT gives the packet up (`ecnConflict`).
        if (s.seen & 0b1001) == 0b1001 {
            self.free_released(released);
            self.free_slot(found);
            return Next6::Done;
        }
        let zero = if start == 0 {
            let reportable = self.may_report6(p, error_limit6(p, at.limit), at.group, false);
            Some(Zero {
                header: Held {
                    buf: packet.clone(),
                    span: Span { start: 0, end: fp },
                },
                next_header_field: field as u32,
                next_header: byte_at(p, fp),
                invoking: Held {
                    buf: packet.clone(),
                    span: Span {
                        start: 0,
                        end: at.limit,
                    },
                },
                reportable,
                link_group: at.group,
            })
        } else {
            None
        };
        let last = if more { held.last } else { Some(finish) };
        let has_zero = match &zero {
            Some(_) => true,
            None => held.has_zero,
        };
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
                // RFC 3168 5.3: CE wins; a mix without CE takes the
                // codepoint of the fragment that completed the packet
                // (`IpSpec.LastEcn`).
                let ecn = if s.seen & 0b1000 != 0 { 3 } else { piece.ecn };
                return self.finish6(found, piece, zero, n, ecn, released);
            }
        }
        self.keep6(found, key, piece, zero, last, s.after, released);
        Next6::Done
    }

    /// RFC 5722 4 (`Receive6.overlap`): the packet is given up. Its
    /// fragments go, and the reassembly stays, empty and marked, until its
    /// deadline, moving last (`Machine.put`).
    fn abandon6(&mut self, row: usize) {
        if row >= S {
            return;
        }
        let charge = self.slot_charge(row);
        let mut chain = self.slot_chain;
        let _ = self.slots.move_to_back(&mut chain, row);
        self.slot_chain = chain;
        let fragments = self.slot_fragments(row);
        free_chain(&mut self.fragments, fragments);
        if let Some(r) = self.slots.get_mut(row) {
            r.fragments = Chain::EMPTY;
            r.held = 0;
            r.last = None;
            r.zero = None;
            r.abandoned = true;
        }
        let kept = self.slot_charge(row);
        self.release_storage(charge - kept);
    }

    /// `Receive6.keep`: the fragment joins its reassembly. With completed
    /// reassemblies on the way, they go first, when the whole result fits.
    #[allow(clippy::too_many_arguments)]
    fn keep6(
        &mut self,
        found: usize,
        key: Key,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
        after: usize,
        released: &Released<S>,
    ) {
        if released.count == 0 {
            let _ = self.keep(found, key, piece, zero, last, after);
            return;
        }
        // The charges `keep` adds and replaces.
        let zero_charge = match &zero {
            Some(z) => z.header.len() + z.invoking.len(),
            None => 0,
        };
        let fresh = if found < S { 0 } else { 1 + key.storage() };
        let added = 1 + piece.data.len() + zero_charge + fresh;
        let replaced = if zero_charge > 0 {
            self.zero_storage(found)
        } else {
            0
        };
        let freed = self.released_charge(released);
        if !self.fits_after(added, replaced + freed) {
            return;
        }
        self.free_released(released);
        let _ = self.keep(found, key, piece, zero, last, after);
    }

    /// `Receive6.finish` and `finishTooLong`: the packet of `n` fragmentable
    /// octets is complete. It is written once: the offset-zero fragment's
    /// headers with the Next Header octet that named the Fragment header
    /// set to the Fragment header's Next Header, the Payload Length and the
    /// combined ECN `ecn` set, then the fragments (`IpSpec.rebuildEcn6`).
    /// The walk goes on with it, the reassembly counted as removed.
    fn finish6(
        &mut self,
        found: usize,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        n: u32,
        ecn: u8,
        released: &Released<S>,
    ) -> Next6<B, S> {
        let first = match self.first6(found, &zero) {
            Some(first) => first,
            None => {
                self.free_released(released);
                return Next6::Done;
            }
        };
        let head = first.header.bytes();
        let hl = head.len();
        let out_len = hl + n as usize;
        // `finishTooLong`.
        if (hl - 40 + n as usize > 65535) | (out_len as u64 > self.config.emtu6 as u64) {
            self.free_released(released);
            self.free_slot(found);
            return Next6::Done;
        }
        let length = out_len - 40;
        let second = byte_at(head, 1);
        let mut draft = B::draft(out_len);
        B::write(&mut draft, 0, head);
        B::write(&mut draft, first.field, &[first.next]);
        B::write(
            &mut draft,
            1,
            &[(second & 0xc0) | (ecn << 4) | (second & 0x0f)],
        );
        B::write(&mut draft, 4, &[(length >> 8) as u8, length as u8]);
        let chain = self.slot_fragments(found);
        gather(&self.fragments, chain, hl, &mut draft);
        B::write(&mut draft, hl + piece.start as usize, piece.data.bytes());
        let whole = B::seal(draft);
        let rest = Walking {
            limit: out_len,
            nh: first.next,
            position: hl,
            field: first.field,
            order: Order::Later,
            group: first.group,
            fragmented: true,
        };
        Next6::Again {
            packet: whole,
            at: rest,
            released: released.with(found),
        }
    }

    /// What the offset-zero fragment brings: the new one, else the held one.
    fn first6(&self, found: usize, zero: &Option<Zero<B>>) -> Option<First6<B>> {
        if let Some(z) = zero {
            return Some(first6_of(z));
        }
        match self.slots.get(found) {
            Some(r) => match &r.zero {
                Some(z) => Some(first6_of(z)),
                None => None,
            },
            None => None,
        }
    }
}

/// `IpSpec.EndFits`: a fragment ending at `finish` agrees with the end held
/// (`held.last`) and, when it is the last, with where the held fragments
/// end.
fn ends_fit(held: Hold, held_end: u64, finish: u32, more: bool) -> bool {
    if let Some(n) = held.last {
        if finish > n {
            return false;
        }
        if !more & (finish != n) {
            return false;
        }
    }
    if !more & (held_end > finish as u64) {
        return false;
    }
    true
}
