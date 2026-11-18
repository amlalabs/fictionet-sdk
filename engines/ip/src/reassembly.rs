//! IPv4 reassembly (RFC 791 3.2, RFC 815, RFC 1122 3.3.2; `IpSpec.Receive4`
//! from `full` to `finishOversize`). Each fragment is kept as a range of the
//! packet it came in, so nothing is copied until the datagram is complete;
//! then its octets are written once into a buffer of the caller's type.

use fictionet_codec::parse::Span;

use crate::engine::{Fragment, Ip, Key, Reassembly, Zero};
use crate::types::{Held, LinkCast, Rows};
use crate::wire::{be16, be32};

/// The caller's buffer type: owned octets the engine can make one of, for
/// a datagram it put together.
pub trait Buffer: AsRef<[u8]> + Clone {
    /// A buffer holding a copy of `bytes`.
    fn copy_of(bytes: &[u8]) -> Self;
}

/// Whether some held fragment ends after `finish`.
fn ends_after<B: AsRef<[u8]>, const F: usize>(r: &Reassembly<B, F>, finish: u32) -> bool {
    let mut i = 0;
    while i < r.fragments.len() {
        if end_at(&r.fragments, i) > finish as u64 {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a fragment fits what is already held for its datagram
/// (`IpSpec.EndFits`).
fn end_fits<B: AsRef<[u8]>, const F: usize>(r: &Reassembly<B, F>, finish: u32, more: bool) -> bool {
    if let Some(n) = r.last {
        if finish > n {
            return false;
        }
        if !more & (finish != n) {
            return false;
        }
    }
    more | !ends_after(r, finish)
}

/// How far from octet 0 the fragments reach without a gap, starting from
/// `reach`, in one pass.
fn extend<B: AsRef<[u8]>, const F: usize>(r: &Rows<Fragment<B>, F>, reach: u64) -> u64 {
    let mut out = reach;
    let mut i = 0;
    while i < r.len() {
        let end = end_at(r, i);
        if (start_at(r, i) <= out) & (end > out) {
            out = end;
        }
        i += 1;
    }
    out
}

/// Whether every octet below `n` is held (`IpSpec.Complete`), with the new
/// fragment `[start, finish)` counted. Each pass that moves the reach takes
/// at least one fragment past it, so `len + 2` passes reach the end.
fn complete<B: AsRef<[u8]>, const F: usize>(
    r: &Rows<Fragment<B>, F>,
    n: u64,
    start: u64,
    finish: u64,
) -> bool {
    let mut reach = 0u64;
    let mut pass = 0usize;
    while pass < r.len() + 2 {
        if (start <= reach) & (finish > reach) {
            reach = finish;
        }
        reach = extend(r, reach);
        pass += 1;
    }
    reach >= n
}

/// The ECN codepoints of the held fragments (a bit per codepoint) and the
/// first fragment's codepoint.
fn ecn_seen<B, const F: usize>(r: &Rows<Fragment<B>, F>) -> (u8, u8) {
    let first = ecn_at(r, 0);
    let mut seen = 0u8;
    let mut i = 0;
    while i < r.len() {
        seen |= 1u8 << ecn_at(r, i);
        i += 1;
    }
    (seen, first)
}

/// The ECN codepoint of the fragment at `i`.
fn ecn_at<B, const F: usize>(r: &Rows<Fragment<B>, F>, i: usize) -> u8 {
    match r.get(i) {
        Some(f) => f.ecn & 3,
        None => 0,
    }
}

/// Where the fragment at `i` starts in its datagram.
fn start_at<B, const F: usize>(r: &Rows<Fragment<B>, F>, i: usize) -> u64 {
    match r.get(i) {
        Some(f) => f.start as u64,
        None => 0,
    }
}

/// Where the fragment at `i` ends in its datagram.
fn end_at<B: AsRef<[u8]>, const F: usize>(r: &Rows<Fragment<B>, F>, i: usize) -> u64 {
    match r.get(i) {
        Some(f) => fragment_end(f),
        None => 0,
    }
}

fn fragment_end<B: AsRef<[u8]>>(f: &Fragment<B>) -> u64 {
    f.start as u64 + f.data.len()
}

/// The ECN codepoints of a reassembly's fragments, its first fragment's
/// codepoint, and whether it holds none.
fn reassembly_ecn<B, const F: usize>(r: &Reassembly<B, F>) -> (u8, u8, bool) {
    let (seen, first) = ecn_seen(&r.fragments);
    (seen, first, r.fragments.is_empty())
}

/// Writes the fragments of the reassembly at `at` into `out`.
fn gather_into<B: AsRef<[u8]>, const F: usize, const S: usize>(
    slots: &Rows<Reassembly<B, F>, S>,
    at: usize,
    out: &mut alloc::vec::Vec<u8>,
) {
    if let Some(r) = slots.get(at) {
        gather(&r.fragments, out);
    }
}

/// Writes a fragment's octets into `out` at its place.
fn copy_fragment<B: AsRef<[u8]>>(f: &Fragment<B>, out: &mut alloc::vec::Vec<u8>) {
    copy_into(out, 20 + f.start as usize, f.data.bytes());
}

/// Writes the held fragments' octets into `out` in arrival order.
fn gather<B: AsRef<[u8]>, const F: usize>(r: &Rows<Fragment<B>, F>, out: &mut alloc::vec::Vec<u8>) {
    let mut i = 0;
    while i < r.len() {
        if let Some(f) = r.get(i) {
            copy_fragment(f, out);
        }
        i += 1;
    }
}

/// Writes `bytes` into `out` from `at`, as far as `out` reaches.
fn copy_into(out: &mut alloc::vec::Vec<u8>, at: usize, bytes: &[u8]) {
    let mut i = 0;
    while i < bytes.len() {
        if at + i < out.len() {
            out[at + i] = bytes[i];
        }
        i += 1;
    }
}

/// What the offset-zero fragment of the datagram brings: its header, the
/// datagram an error would quote, and whether an error may be sent.
struct First<B> {
    header: Held<B>,
    invoking: Held<B>,
    reportable: bool,
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// The row of the reassembly for `key`, if one is held.
    fn slot_of(&self, key: &Key) -> Option<usize> {
        let mut i = 0;
        while i < self.slots.len() {
            let hit = match self.slots.get(i) {
                Some(r) => r.key.same(key),
                None => false,
            };
            if hit {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn slot_limit(&self) -> usize {
        let wanted = self.config.slots as usize;
        if wanted < S { wanted } else { S }
    }

    /// Removes the reassembly at `at` and frees its storage.
    fn free_slot(&mut self, at: usize) {
        let charge = self.slot_charge(at);
        let _ = self.slots.remove(at);
        self.release_storage(charge);
    }

    /// RFC 1122 3.2.2: whether an error about this fragment's datagram may be
    /// sent (`IpSpec.mayReport4`).
    fn may_report_fragment4(&self, d: &[u8], link: LinkCast) -> bool {
        let protocol = d[9];
        let kind = if d.len() > 20 { d[20] } else { 0 };
        let error = (kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12);
        if (protocol == 1) & error {
            return false;
        }
        let destination = be32(d, 16);
        if self.config.broadcast_to4(destination) {
            return false;
        }
        if crate::engine::multicast4(destination) {
            return false;
        }
        if link == LinkCast::Broadcast {
            return false;
        }
        if be16(d, 6) & 0x1fff != 0 {
            return false;
        }
        self.config.single_host4(be32(d, 12))
    }

    /// Whether the fragment `[start, finish)` disagrees with the end held
    /// for its datagram (`IpSpec.Irregular4`, third case).
    fn end_conflicts(&self, found: Option<usize>, finish: u32, more: bool) -> bool {
        match found {
            Some(at) => match self.slots.get(at) {
                Some(r) => !end_fits(r, finish, more),
                None => false,
            },
            None => false,
        }
    }

    /// What is held for the reassembly at `found`: its known end, whether
    /// its offset-zero fragment came, and whether its fragment rows are full.
    fn held(&self, found: Option<usize>) -> (Option<u32>, bool, bool) {
        match found {
            Some(at) => match self.slots.get(at) {
                Some(r) => (r.last, r.zero.is_some(), r.fragments.is_full()),
                None => (None, false, true),
            },
            None => (None, false, false),
        }
    }

    /// Whether the datagram at `found` is complete up to `n` once the
    /// fragment `[start, finish)` joins it.
    fn completes(&self, found: Option<usize>, n: u32, start: u32, finish: u32) -> bool {
        match found {
            Some(at) => match self.slots.get(at) {
                Some(r) => complete(&r.fragments, n as u64, start as u64, finish as u64),
                None => false,
            },
            None => (start == 0) & (finish >= n),
        }
    }

    /// One fragment of an IPv4 datagram with no options, `total` octets
    /// long, already checked and addressed.
    pub(crate) fn fragment4(&mut self, packet: B, total: usize, link: LinkCast) -> bool {
        let p = packet.as_ref();
        let flags = be16(p, 6);
        let more = flags & 0x2000 != 0;
        let start = ((flags & 0x1fff) as u32) * 8;
        let length = total - 20;
        let finish = start + length as u32;
        let key = Key::V4 {
            source: be32(p, 12),
            destination: be32(p, 16),
            protocol: p[9],
            id: be16(p, 4),
        };
        let found = self.slot_of(&key);
        // `Receive4.irregularDrop`: unaligned, too long, or an end that
        // disagrees with what is held.
        if more & (length % 8 != 0) {
            return true;
        }
        if 20 + finish as u64 > self.config.limit4() {
            return true;
        }
        if self.end_conflicts(found, finish, more) {
            return true;
        }
        // `Receive4.full`.
        if found.is_none() & (self.slots.len() >= self.slot_limit()) {
            return true;
        }
        let (held_last, has_zero, rows_full) = self.held(found);
        if rows_full {
            return false;
        }
        let zero = if start == 0 {
            let reportable = self.may_report_fragment4(&p[..total], link);
            Some(Zero {
                header: Held {
                    buf: packet.clone(),
                    span: Span { start: 0, end: 20 },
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
        let piece = Fragment {
            start,
            more,
            ecn: p[1] & 3,
            data: Held {
                buf: packet,
                span: Span {
                    start: 20,
                    end: total,
                },
            },
        };
        let last = if more { held_last } else { Some(finish) };
        let finished = match last {
            Some(n) => self.completes(found, n, start, finish) & (has_zero | zero.is_some()),
            None => false,
        };
        if finished {
            return self.finish4(found, piece, zero, last);
        }
        self.keep(found, key, piece, zero, last)
    }

    /// `Receive4.keep`: the fragment joins its reassembly, which moves to
    /// the end of the table (`IpSpec.Machine.put`).
    fn keep(
        &mut self,
        found: Option<usize>,
        key: Key,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
    ) -> bool {
        let added = 1
            + piece.data.len()
            + match &zero {
                Some(z) => z.header.len() + z.invoking.len(),
                None => 0,
            };
        let replaced = match (&zero, found) {
            (Some(_), Some(at)) => self.zero_storage(at),
            _ => 0,
        };
        match found {
            Some(at) => {
                if !self.fits(added) {
                    return false;
                }
                if !self.slots.move_to_end(at) {
                    return false;
                }
                let end = self.slots.len() - 1;
                self.add_fragment(end, piece, zero, last);
                self.storage += added;
                self.release_storage(replaced);
                true
            }
            None => {
                if F == 0 {
                    return false;
                }
                let fresh = 1 + key.storage();
                if !self.fits(added + fresh) {
                    return false;
                }
                let mut fragments = Rows::new();
                let _ = fragments.push(piece);
                let r = Reassembly {
                    key,
                    first: self.now,
                    fragments,
                    last,
                    zero,
                    abandoned: false,
                };
                match self.slots.push(r) {
                    Ok(()) => {}
                    Err(_) => return false,
                }
                self.storage += added + fresh;
                true
            }
        }
    }

    /// The octets the offset-zero record of the reassembly at `at` holds.
    fn zero_storage(&self, at: usize) -> u64 {
        match self.slots.get(at) {
            Some(r) => match &r.zero {
                Some(z) => z.header.len() + z.invoking.len(),
                None => 0,
            },
            None => 0,
        }
    }

    /// Adds a fragment to the reassembly at `at` (`IpSpec.accumulate`).
    fn add_fragment(
        &mut self,
        at: usize,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
    ) {
        if let Some(r) = self.slots.get_mut(at) {
            let _ = r.fragments.push(piece);
            r.last = last;
            if let Some(z) = zero {
                r.zero = Some(z);
            }
        }
    }

    /// What the offset-zero fragment brings: the new one, else the held one.
    fn first_of(&self, found: Option<usize>, zero: &Option<Zero<B>>) -> Option<First<B>> {
        if let Some(z) = zero {
            return Some(First {
                header: z.header.clone(),
                invoking: z.invoking.clone(),
                reportable: z.reportable,
            });
        }
        match found {
            Some(at) => match self.slots.get(at) {
                Some(r) => match &r.zero {
                    Some(z) => Some(First {
                        header: z.header.clone(),
                        invoking: z.invoking.clone(),
                        reportable: z.reportable,
                    }),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }

    /// The ECN codepoints of the reassembly at `found` with `code` added,
    /// and the codepoint a mixed set takes.
    fn ecn_of(&self, found: Option<usize>, code: u8) -> (u8, u8) {
        let (seen, first, empty) = self.found_ecn(found);
        let first = if empty { code } else { first };
        (seen | (1u8 << (code & 3)), first)
    }

    /// `reassembly_ecn` of the reassembly at `found`, if any.
    fn found_ecn(&self, found: Option<usize>) -> (u8, u8, bool) {
        match found {
            Some(at) => self.slot_ecn(at),
            None => (0, 0, true),
        }
    }

    /// `reassembly_ecn` of the reassembly at `at`.
    fn slot_ecn(&self, at: usize) -> (u8, u8, bool) {
        match self.slots.get(at) {
            Some(r) => reassembly_ecn(r),
            None => (0, 0, true),
        }
    }

    /// Writes the held fragments of the reassembly at `found` into the
    /// scratch buffer.
    fn gather_slot(&mut self, found: Option<usize>) {
        if let Some(at) = found {
            gather_into(&self.slots, at, &mut self.scratch);
        }
    }

    /// `Receive4.finish`, `finishOversize` and `ecnConflict`: the datagram
    /// is complete. Its reassembly goes; the datagram, put together once,
    /// goes to its protocol.
    fn finish4(
        &mut self,
        found: Option<usize>,
        piece: Fragment<B>,
        zero: Option<Zero<B>>,
        last: Option<u32>,
    ) -> bool {
        let n = match last {
            Some(n) => n as usize,
            None => return false,
        };
        let first = match self.first_of(found, &zero) {
            Some(first) => first,
            None => return false,
        };
        // Room for whatever the datagram's protocol makes of it: a delivery
        // and its kept context, an output, or an error report. Checked before
        // anything changes, so a refused step changes nothing.
        let one = 1 + 4 + 4 + 20 + 4 + n as u64 + first.invoking.len();
        let error = 1 + 8 + 548;
        let room = (self.received.len() < Q) & !self.delivered.is_full() & (self.icmp.len() < Q);
        if !room | !self.fits(2 * one + error) {
            return false;
        }
        // RFC 3168 5.3: CE with Not-ECT abandons the datagram; CE wins;
        // identical codepoints are kept.
        let (seen, first_code) = self.ecn_of(found, piece.ecn);
        let size_ok = 20 + n as u64 <= self.config.limit4();
        let conflict = (seen & 0b1001) == 0b1001;
        if conflict | !size_ok {
            if let Some(at) = found {
                self.free_slot(at);
            }
            return true;
        }
        let code = if seen & 0b1000 != 0 { 3 } else { first_code };
        // One copy: the offset-zero header with Total Length set, More
        // Fragments and the offset cleared and the combined ECN
        // (`IpSpec.reassembledEcn4`), then the data in arrival order, so a
        // later fragment's octets win where fragments overlap.
        let out_len = 20 + n;
        if out_len > self.scratch.len() {
            return false;
        }
        let head = first.header.bytes();
        let mut k = 0;
        while k < 20 {
            self.scratch[k] = if k < head.len() { head[k] } else { 0 };
            k += 1;
        }
        let source = be32(head, 12);
        let destination = be32(head, 16);
        let protocol = if head.len() > 9 { head[9] } else { 0 };
        self.scratch[1] = (self.scratch[1] & 0xfc) | code;
        self.scratch[2] = (out_len >> 8) as u8;
        self.scratch[3] = out_len as u8;
        self.scratch[6] &= 0xc0;
        self.scratch[7] = 0;
        self.gather_slot(found);
        copy_into(
            &mut self.scratch,
            20 + piece.start as usize,
            piece.data.bytes(),
        );
        let whole = B::copy_of(&self.scratch[..out_len]);
        if let Some(at) = found {
            self.free_slot(at);
        }
        let header = Held {
            buf: whole.clone(),
            span: Span { start: 0, end: 20 },
        };
        let payload = Held {
            buf: whole,
            span: Span {
                start: 20,
                end: out_len,
            },
        };
        self.dispatch4(
            source,
            destination,
            protocol,
            header,
            payload,
            first.invoking,
            first.reportable,
            true,
        )
    }
}
