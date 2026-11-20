//! IPv4 reassembly (RFC 791 3.2, RFC 815, RFC 1122 3.3.2; `IpSpec.Receive4`
//! from `full` to `finishOversize`). Each fragment is kept as a range of the
//! packet it came in, so nothing is copied until the datagram is complete;
//! then its octets are written once into a draft of the caller's buffer type.
//!
//! The fragments of every reassembly share one table of `F` rows (the spec's
//! `fragmentRows`). Each reassembly chains its own rows sorted by where they
//! start, and numbers them in the order they came (`arrival`), which is the
//! spec's list order. One pass along the chain finds how far the data reaches
//! without a gap, the ECN codepoints, and where a new fragment goes.

use fictionet_codec::parse::Span;

use crate::buffer::Buffer;
use crate::engine::{Fragment, Ip, Key, Reassembly, Zero};
use crate::types::{Chain, END, Held, LinkCast, Links};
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

/// A held fragment's place, end, codepoint and arrival number.
#[derive(Clone, Copy)]
struct Piece {
    present: bool,
    start: u64,
    end: u64,
    ecn: u8,
    arrival: u32,
}

fn piece_of<B: AsRef<[u8]>>(f: &Fragment<B>) -> Piece {
    Piece {
        present: true,
        start: f.start as u64,
        end: f.start as u64 + f.data.len(),
        ecn: f.ecn & 3,
        arrival: f.arrival,
    }
}

const NO_PIECE: Piece = Piece {
    present: false,
    start: 0,
    end: 0,
    ecn: 0,
    arrival: 0,
};

fn piece_at<B: AsRef<[u8]>, const F: usize>(links: &Links<Fragment<B>, F>, row: usize) -> Piece {
    match links.get(row) {
        Some(f) => piece_of(f),
        None => NO_PIECE,
    }
}

/// Counts `[start, end)` into how far the data reaches from octet 0.
fn reach_over(reach: u64, start: u64, end: u64) -> u64 {
    if start <= reach {
        if end > reach {
            return end;
        }
    }
    reach
}

/// Counts the new fragment into `scan`, once.
fn place(scan: Scan, start: u64, finish: u64) -> Scan {
    Scan {
        reach: reach_over(scan.reach, start, finish),
        held_end: scan.held_end,
        seen: scan.seen,
        first_code: scan.first_code,
        after: scan.after,
        placed: true,
    }
}

/// Counts the held fragment `p` in row `row` into `scan`; the new fragment
/// `[start, finish)` is counted first when `p` starts after it.
fn step(scan: Scan, p: Piece, row: usize, start: u64, finish: u64) -> Scan {
    if !p.present {
        return scan;
    }
    let before = if !scan.placed {
        if p.start > start {
            place(scan, start, finish)
        } else {
            scan
        }
    } else {
        scan
    };
    let first_code = if p.arrival == 0 {
        p.ecn
    } else {
        before.first_code
    };
    let after = if before.placed { before.after } else { row };
    Scan {
        reach: reach_over(before.reach, p.start, p.end),
        held_end: if p.end > before.held_end {
            p.end
        } else {
            before.held_end
        },
        seen: before.seen | (1u8 << p.ecn),
        first_code,
        after,
        placed: before.placed,
    }
}

/// One pass along `chain` with the new fragment `[start, finish)` of
/// codepoint `code` counted.
pub(crate) fn scan<B: AsRef<[u8]>, const F: usize>(
    links: &Links<Fragment<B>, F>,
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
        s = step(s, p, row, start, finish);
        row = links.next(row);
        k += 1;
    }
    if s.placed { s } else { place(s, start, finish) }
}

/// Writes the octets of every fragment of `chain` into `draft`, each at
/// `offset` plus where it starts.
pub(crate) fn gather<B: Buffer, const F: usize>(
    links: &Links<Fragment<B>, F>,
    chain: Chain,
    offset: usize,
    draft: &mut B::Draft,
) {
    let mut row = chain.head;
    let mut k = 0;
    while k < chain.len {
        if let Some(f) = links.get(row) {
            B::write(draft, offset + f.start as usize, f.data.bytes());
        }
        row = links.next(row);
        k += 1;
    }
}

/// Frees every fragment row of `chain`.
pub(crate) fn free_chain<B, const F: usize>(links: &mut Links<Fragment<B>, F>, chain: Chain) {
    let mut c = chain;
    let mut k = 0;
    let n = chain.len;
    while k < n {
        let row = c.head;
        let _ = links.remove(&mut c, row);
        k += 1;
    }
}

/// What the offset-zero fragment of the datagram brings: its header, the
/// octet of it that names the protocol and that protocol, the datagram an
/// error would quote, and whether an error may be sent.
struct First<B> {
    header: Held<B>,
    field: usize,
    next: u8,
    invoking: Held<B>,
    reportable: bool,
}

/// What a reassembly holds that the next fragment is checked against.
#[derive(Clone, Copy)]
pub(crate) struct Hold {
    pub(crate) chain: Chain,
    pub(crate) last: Option<u32>,
    pub(crate) has_zero: bool,
}

const NO_HOLD: Hold = Hold {
    chain: Chain::EMPTY,
    last: None,
    has_zero: false,
};

fn hold_of<B, const F: usize>(r: &Reassembly<B>) -> Hold {
    let _ = F;
    Hold {
        chain: r.fragments,
        last: r.last,
        has_zero: r.zero.is_some(),
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// Whether the reassembly in row `row` is for `key`.
    fn slot_is(&self, row: usize, key: &Key) -> bool {
        match self.slots.get(row) {
            Some(r) => r.key.same(key),
            None => false,
        }
    }

    /// The row of the reassembly for `key`, or `END`.
    pub(crate) fn slot_of(&self, key: &Key) -> usize {
        let mut row = self.slot_chain.head;
        let mut k = 0;
        while k < self.slot_chain.len {
            if self.slot_is(row, key) {
                return row;
            }
            row = self.slots.next(row);
            k += 1;
        }
        END
    }

    pub(crate) fn slot_limit(&self) -> usize {
        let wanted = self.config.slots as usize;
        if wanted < S { wanted } else { S }
    }

    pub(crate) fn hold(&self, found: usize) -> Hold {
        match self.slots.get(found) {
            Some(r) => hold_of::<B, F>(r),
            None => NO_HOLD,
        }
    }

    /// Removes the reassembly in row `row`, if any, with its fragments, and
    /// frees their storage. Inlined: a whole datagram passes no row (`END`),
    /// and the checks that find nothing to free then cost no call.
    #[inline(always)]
    pub(crate) fn free_slot(&mut self, row: usize) {
        let charge = self.slot_charge(row);
        let mut chain = self.slot_chain;
        let removed = self.slots.remove(&mut chain, row);
        self.slot_chain = chain;
        if let Some(r) = removed {
            free_chain(&mut self.fragments, r.fragments);
            self.release_storage(charge);
        }
    }

    /// One fragment of an IPv4 datagram, `total` octets long with a header
    /// of `ihl`, already checked and addressed and its options clean. Always
    /// taken. Its data follows the header (`IpSpec.piece4`); the offset-zero
    /// fragment's whole header is kept (`IpSpec.zero4of`).
    #[cold]
    #[inline(never)]
    pub(crate) fn fragment4(
        &mut self,
        packet: B,
        ihl: usize,
        total: usize,
        link: LinkCast,
    ) -> bool {
        let p = packet.as_ref();
        let flags = be16(p, 6);
        let more = flags & 0x2000 != 0;
        let start = ((flags & 0x1fff) as u32) * 8;
        let length = total - ihl;
        let finish = start + length as u32;
        let key = Key::V4 {
            source: be32(p, 12),
            destination: be32(p, 16),
            protocol: p[9],
            id: be16(p, 4),
        };
        let found = self.slot_of(&key);
        // `Receive4.irregularDrop`: unaligned or too long.
        if more & (length % 8 != 0) {
            return true;
        }
        if 20 + finish as u64 > self.config.limit4() {
            return true;
        }
        // `Receive4.full`.
        if (found >= S) & (self.slot_chain.len >= self.slot_limit()) {
            return true;
        }
        let held = self.hold(found);
        let code = p[1] & 3;
        let s = scan(
            &self.fragments,
            held.chain,
            start as u64,
            finish as u64,
            code,
        );
        // `Receive4.irregularDrop`: an end that disagrees with what is held
        // (`IpSpec.EndFits`).
        if let Some(n) = held.last {
            if finish > n {
                return true;
            }
            if !more & (finish != n) {
                return true;
            }
        }
        if !more & (s.held_end > finish as u64) {
            return true;
        }
        // RFC 3168 5.3: CE with Not-ECT abandons the datagram at once
        // (`Receive4.ecnConflict`).
        if (s.seen & 0b1001) == 0b1001 {
            self.free_slot(found);
            return true;
        }
        let zero = if start == 0 {
            let reportable = self.may_report4(&p[..total], ihl, link);
            Some(Zero {
                header: Held {
                    buf: packet.clone(),
                    span: Span { start: 0, end: ihl },
                },
                next_header_field: 9,
                next_header: p[9],
                invoking: Held {
                    buf: packet.clone(),
                    span: Span {
                        start: 0,
                        end: total,
                    },
                },
                reportable,
                link_group: link != LinkCast::Unicast,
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
                    start: ihl,
                    end: total,
                },
            },
        };
        if let Some(n) = last {
            if (s.reach >= n as u64) & has_zero {
                return self.finish4(found, piece, zero, n, s);
            }
        }
        self.keep(found, key, piece, zero, last, s.after)
    }

    /// `Receive4.keep`: the fragment joins its reassembly, which moves last
    /// in the table's order (`IpSpec.Machine.put`). When it does not fit
    /// (no fragment row, no reassembly row, or not the storage) the engine
    /// is left as it was (`Admitted.congested`).
    pub(crate) fn keep(
        &mut self,
        found: usize,
        key: Key,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
        after: usize,
    ) -> bool {
        let piece_charge = 1 + piece.data.len();
        let zero_charge = match &zero {
            Some(z) => z.header.len() + z.invoking.len(),
            None => 0,
        };
        let fresh = if found < S { 0 } else { 1 + key.storage() };
        let replaced = if zero_charge > 0 {
            self.zero_storage(found)
        } else {
            0
        };
        let added = piece_charge + zero_charge + fresh;
        if self.fragments.is_full() {
            return true;
        }
        if (found >= S) & self.slots.is_full() {
            return true;
        }
        if !self.fits_after(added, replaced) {
            return true;
        }
        if found < S {
            let mut chain = self.slot_chain;
            let _ = self.slots.move_to_back(&mut chain, found);
            self.slot_chain = chain;
            self.add_fragment(found, piece, zero, last, after);
        } else {
            let r = Reassembly {
                key,
                first: self.now,
                fragments: Chain::EMPTY,
                held: 0,
                last,
                zero,
                abandoned: false,
            };
            let mut chain = self.slot_chain;
            let pushed = self.slots.push_back(&mut chain, r);
            self.slot_chain = chain;
            if let Ok(row) = pushed {
                self.add_fragment(row, piece, None, last, END);
            }
        }
        // The replaced record is released first: `fits_after` bounds the
        // storage after the release plus `added` by the budget, so the sum
        // cannot overflow.
        self.release_storage(replaced);
        self.storage += added;
        true
    }

    /// Whether `added` more fits once `freed` is released.
    pub(crate) fn fits_after(&self, added: u64, freed: u64) -> bool {
        let after = if self.storage >= freed {
            self.storage - freed
        } else {
            0
        };
        if after > self.config.state_budget {
            return false;
        }
        added <= self.config.state_budget - after
    }

    /// The octets the offset-zero record of the reassembly in row `row` holds.
    pub(crate) fn zero_storage(&self, row: usize) -> u64 {
        match self.slots.get(row) {
            Some(r) => match &r.zero {
                Some(z) => z.header.len() + z.invoking.len(),
                None => 0,
            },
            None => 0,
        }
    }

    pub(crate) fn slot_fragments(&self, row: usize) -> Chain {
        match self.slots.get(row) {
            Some(r) => r.fragments,
            None => Chain::EMPTY,
        }
    }

    /// Adds a fragment to the reassembly in row `row` after its fragment
    /// row `after` (`IpSpec.accumulate`).
    fn add_fragment(
        &mut self,
        row: usize,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
        after: usize,
    ) {
        let mut chain = self.slot_fragments(row);
        let charge = 1 + piece.data.len();
        let _ = self.fragments.insert_after(&mut chain, after, piece);
        if let Some(r) = self.slots.get_mut(row) {
            r.fragments = chain;
            r.held += charge;
            r.last = last;
            if let Some(z) = zero {
                r.zero = Some(z);
            }
        }
    }

    /// What the offset-zero fragment brings: the new one, else the held one.
    fn first_of(&self, found: usize, zero: &Option<Zero<B>>) -> Option<First<B>> {
        if let Some(z) = zero {
            return Some(First {
                header: z.header.clone(),
                field: z.next_header_field as usize,
                next: z.next_header,
                invoking: z.invoking.clone(),
                reportable: z.reportable,
            });
        }
        match self.slots.get(found) {
            Some(r) => match &r.zero {
                Some(z) => Some(First {
                    header: z.header.clone(),
                    field: z.next_header_field as usize,
                    next: z.next_header,
                    invoking: z.invoking.clone(),
                    reportable: z.reportable,
                }),
                None => None,
            },
            None => None,
        }
    }

    /// `Receive4.finish`, `finishOversize` and `Transition.finishFull4`: the
    /// datagram of `n` data octets is complete. Its reassembly goes; the
    /// datagram, written once, goes to its protocol. Its result is checked
    /// for room with the reassembly's storage freed, before anything
    /// changes; a result with no room is dropped (RFC 1122 3.2.2.3).
    fn finish4(
        &mut self,
        found: usize,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        n: u32,
        s: Scan,
    ) -> bool {
        let first = match self.first_of(found, &zero) {
            Some(first) => first,
            None => return true,
        };
        let head = first.header.bytes();
        let ihl = head.len();
        // `finishOversize`: too large with the offset-zero header.
        if ihl as u64 + n as u64 > self.config.limit4() {
            self.free_slot(found);
            return true;
        }
        // RFC 3168 5.3: CE wins; otherwise the first fragment's codepoint.
        let code = if s.seen & 0b1000 != 0 {
            3
        } else {
            s.first_code
        };
        let out_len = ihl + n as usize;
        let mut header = [0u8; 60];
        let mut k = 0;
        while k < ihl {
            if k < 60 {
                header[k] = head[k];
            }
            k += 1;
        }
        // The protocol octet as kept with the header (`IpRustView.zero`).
        if first.field < 60 {
            header[first.field] = first.next;
        }
        let source = be32(head, 12);
        let destination = be32(head, 16);
        let protocol = header[9];
        // `IpSpec.reassembledEcn4`: Total Length set, More Fragments and the
        // offset cleared, the combined ECN.
        header[1] = (header[1] & 0xfc) | code;
        header[2] = (out_len >> 8) as u8;
        header[3] = out_len as u8;
        header[6] &= 0xc0;
        header[7] = 0;
        let mut draft = B::draft(out_len);
        if ihl <= 60 {
            B::write(&mut draft, 0, &header[..ihl]);
        }
        let chain = self.slot_fragments(found);
        gather(&self.fragments, chain, ihl, &mut draft);
        B::write(&mut draft, ihl + piece.start as usize, piece.data.bytes());
        let whole = B::seal(draft);
        let header = Held {
            buf: whole.clone(),
            span: Span { start: 0, end: ihl },
        };
        let payload = Held {
            buf: whole,
            span: Span {
                start: ihl,
                end: out_len,
            },
        };
        // When the result does not fit, nothing changed; the datagram is
        // then dropped and its reassembly freed (`Transition.finishFull4`).
        let taken = self.dispatch4(
            source,
            destination,
            protocol,
            header,
            payload,
            first.invoking,
            first.reportable,
            true,
            found,
        );
        if !taken {
            self.free_slot(found);
        }
        true
    }
}
