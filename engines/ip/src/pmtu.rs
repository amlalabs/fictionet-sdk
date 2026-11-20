//! Path MTU Discovery on a received IPv4 Too Big report (RFC 1191 3, 5,
//! 6.2-6.4) and IPv6 Packet Too Big (RFC 8201 4, 5; `IpSpec.receivedPmtu`,
//! `reportReceived`, `quoteMatches`).

use crate::buffer::Buffer;
use crate::engine::{Control, Ip, Output, PathMtu, PathNotice, Sent, output_storage, route_tos};
use crate::receive::quoted_upper;
use crate::walk6::payload_length6;
use crate::wire::{be16, be32, be128, byte_at};
use fictionet_core::net::Address;

/// The octets of an IPv4 packet a quote can cover and the history keeps
/// (`IpSpec.quoteRoom false`, RFC 1812 4.3.2.3: 576 less two headers).
const QUOTE_ROOM4: usize = 548;

/// Octet `at` of a kept sent packet: its headers, then its body.
fn sent_at<B: AsRef<[u8]>>(p: &Sent<B>, at: usize) -> u8 {
    let head = p.head_len as usize;
    if at < head {
        p.head[at]
    } else {
        byte_at(p.body.bytes(), at - head)
    }
}

/// The octets a kept sent packet holds.
fn sent_len<B: AsRef<[u8]>>(p: &Sent<B>) -> usize {
    p.head_len as usize + p.body.len() as usize
}

/// Octets `at .. at + 4` of a kept sent packet, most significant first.
fn sent_be32<B: AsRef<[u8]>>(p: &Sent<B>, at: usize) -> u32 {
    ((sent_at(p, at) as u32) << 24)
        | ((sent_at(p, at + 1) as u32) << 16)
        | ((sent_at(p, at + 2) as u32) << 8)
        | sent_at(p, at + 3) as u32
}

/// Whether `address` is one of the addresses of a source route in the
/// options of the kept sent packet `p` (`(options4 p).filter sourceRoute`,
/// `routeAddresses`).
fn routed_via<B: AsRef<[u8]>>(p: &Sent<B>, address: u32) -> bool {
    let ihl = (sent_at(p, 0) & 15) as usize * 4;
    let mut at = 20;
    let mut found = false;
    while at < ihl {
        let kind = sent_at(p, at);
        if kind == 0 {
            at = ihl;
        } else if kind == 1 {
            at += 1;
        } else {
            let len = sent_at(p, at + 1) as usize;
            if (kind == 131) | (kind == 137) {
                let count = if len >= 3 { (len - 3) / 4 } else { 0 };
                let mut k = 0;
                while k < count {
                    found |= sent_be32(p, at + 3 + 4 * k) == address;
                    k += 1;
                }
            }
            at = if len < 2 { ihl } else { at + len };
        }
    }
    found
}

/// `IpSpec.quoteMatches false q p`: the quoted IPv4 header `q` names the
/// kept sent packet `p` by its immutable fields and quoted data (RFC 1191
/// 6.3; RFC 8201 4): Version 4, the source, the destination (or an address of its
/// source route), the protocol, the Identification unless `p` had Don't
/// Fragment set, and every quoted data octet equal to `p`'s.
fn quote_matches4<B: AsRef<[u8]>>(quote: &[u8], p: &Sent<B>) -> bool {
    if p.ipv6 {
        return false;
    }
    // The history keeps the first `QUOTE_ROOM4` octets of each packet: a
    // longer quote is compared on those (`quoteRoom false`).
    let q = if quote.len() > QUOTE_ROOM4 {
        &quote[..QUOTE_ROOM4]
    } else {
        quote
    };
    let ihl = (byte_at(q, 0) & 15) as usize * 4;
    if (q.len() < 20) | (ihl < 20) | (ihl > q.len()) {
        return false;
    }
    // The Version is immutable: a quote of another version names nothing.
    if byte_at(q, 0) >> 4 != 4 {
        return false;
    }
    if be32(q, 12) != sent_be32(p, 12) {
        return false;
    }
    let destination = be32(q, 16);
    if (destination != sent_be32(p, 16)) && !routed_via(p, destination) {
        return false;
    }
    if byte_at(q, 9) != sent_at(p, 9) {
        return false;
    }
    let df = sent_at(p, 6) & 0x40 != 0;
    if !df & ((byte_at(q, 4) != sent_at(p, 4)) | (byte_at(q, 5) != sent_at(p, 5))) {
        return false;
    }
    // `payload4 p`: from the end of its header up to its Total Length, as
    // far as the kept prefix holds it.
    let sent_ihl = (sent_at(p, 0) & 15) as usize * 4;
    let total = ((sent_at(p, 2) as usize) << 8) | sent_at(p, 3) as usize;
    let held = sent_len(p);
    let end = if total < held { total } else { held };
    let available = if end > sent_ihl { end - sent_ihl } else { 0 };
    let quoted = q.len() - ihl;
    if quoted > available {
        return false;
    }
    let mut k = 0;
    let mut same = true;
    while k < quoted {
        same &= q[ihl + k] == sent_at(p, sent_ihl + k);
        k += 1;
    }
    same
}

/// Whether the quote `q` holds a whole IPv4 header
/// (`(IpSpec.quotedProtocol4 q).isSome`): 20 octets or more, Version 4, and
/// an Internet Header Length of at least 5 words that fits the quote.
fn quoted_header4(q: &[u8]) -> bool {
    let ihl = (byte_at(q, 0) & 15) as usize * 4;
    (q.len() >= 20) & (byte_at(q, 0) >> 4 == 4) & (ihl >= 20) & (ihl <= q.len())
}

/// RFC 1191 5 (`IpSpec.legacyMtu`): the plateau below both the current
/// estimate and the quoted datagram's size, for a report from a router that
/// names no MTU. With the quote's Total Length at least the estimate, the
/// router's Total Length is taken to include the header.
fn legacy_mtu(current: u64, total: u64, header: u64) -> u64 {
    let corrected = if current <= total {
        if total > header { total - header } else { 0 }
    } else {
        total
    };
    let bound = if current < corrected {
        current
    } else {
        corrected
    };
    let plateaus = [
        65535u64, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68,
    ];
    let mut i = 0;
    let mut found = 68;
    let mut done = false;
    while i < 11 {
        if !done & (plateaus[i] < bound) {
            found = plateaus[i];
            done = true;
        }
        i += 1;
    }
    found
}

/// One when there is an output, else none.
fn some_count<B>(o: &Option<Output<B>>) -> usize {
    match o {
        Some(_) => 1,
        None => 0,
    }
}

/// The storage of an output, if any, with its list cell.
fn output_charge<B: AsRef<[u8]>>(o: &Option<Output<B>>) -> u64 {
    match o {
        Some(e) => 1 + output_storage(e),
        None => 0,
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// The oldest kept sent packet the quote `q` names, as its index in the
    /// history (`s.sent.find? (quoteMatches false q)`); `H` when none.
    fn sent_named4(&self, q: &[u8]) -> usize {
        let mut i = 0;
        let mut found = H;
        while i < self.sent.len() {
            if found == H {
                if let Some(p) = self.sent.get(i) {
                    if quote_matches4(q, p) {
                        found = i;
                    }
                }
            }
            i += 1;
        }
        found
    }

    /// The destination and TOS of the path a quoted IPv4 header `q` names:
    /// those of the kept sent packet it names, else the quoted ones.
    fn quoted_path4(&self, q: &[u8]) -> (Address, u8) {
        match self.sent.get(self.sent_named4(q)) {
            Some(p) => (Address::V4(sent_be32(p, 16)), sent_at(p, 1)),
            None => (Address::V4(be32(q, 16)), byte_at(q, 1)),
        }
    }

    /// The index of the path entry for the triple, or `H` when there is none.
    pub(crate) fn path_index(&self, source: &Address, destination: &Address, tos: u8) -> usize {
        let mut i = 0;
        let mut found = H;
        while i < self.paths.len() {
            if found == H {
                if let Some(e) = self.paths.get(i) {
                    if crate::engine::path_on(e, source, destination, tos) {
                        found = i;
                    }
                }
            }
            i += 1;
        }
        found
    }

    /// The path entry for the triple (`IpSpec.Machine.pathEntry`): the one
    /// held, or a new one at the first-hop MTU `first`.
    fn path_entry(&self, at: usize, source: Address, destination: Address, tos: u8) -> PathMtu {
        match self.paths.get(at) {
            Some(e) => *e,
            None => PathMtu {
                source,
                destination,
                tos: route_tos(destination.is_v6(), tos),
                mtu: if destination.is_v6() {
                    self.config.mtu6
                } else {
                    self.config.mtu4
                },
                last_error: None,
                last_increase: None,
                last_probe: None,
                probe_mtu: None,
            },
        }
    }

    /// An IPv4 Destination Unreachable, Fragmentation Needed and DF Set
    /// (type 3, code 4) with discovery on, `c` its control
    /// (`IcmpAction.error4`, `reportReceived`, `receivedPmtu`). RFC 1191 3:
    /// the host "MUST reduce its estimate of the PMTU for the relevant
    /// path", so every report whose quote holds an IPv4 header lowers the
    /// estimate. The path is the quoted source, with the destination and
    /// TOS of the kept sent packet the quote names (a source-routed
    /// datagram is quoted with a hop as its destination), or the quoted
    /// ones when the history no longer holds it. The estimate becomes
    /// max(68, min(estimate, reported)), or the plateau below it when the
    /// router reports 0 (RFC 1191 5); its last error is now and its probe is
    /// forgotten; the path goes last; a lower estimate is noticed
    /// (`pathMtuChanged`). The transport error follows either way. Returns
    /// whether the result fit; when it did not, nothing changed.
    pub(crate) fn too_big4(&mut self, c: Control<B>, release: usize) -> bool {
        let bytes = c.bytes.bytes();
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        if !quoted_header4(q) {
            return self.transport_error(c, false, release);
        }
        let source = Address::V4(be32(q, 12));
        let (destination, tos) = self.quoted_path4(q);
        let at = self.path_index(&source, &destination, tos);
        let entry = self.path_entry(at, source, destination, tos);
        let reported = be16(bytes, 6) as u64;
        let old = entry.mtu as u64;
        let reduced = if reported == 0 {
            let ihl = (byte_at(q, 0) & 15) as u64 * 4;
            legacy_mtu(old, be16(q, 2) as u64, ihl)
        } else {
            let lower = if reported < old { reported } else { old };
            if lower > 68 { lower } else { 68 }
        };
        let updated = PathMtu {
            source: entry.source,
            destination: entry.destination,
            tos: entry.tos,
            mtu: reduced as u32,
            last_error: Some(self.now),
            last_increase: entry.last_increase,
            last_probe: entry.last_probe,
            probe_mtu: None,
        };
        let noticed = reduced < old;
        let notice = PathNotice {
            source: updated.source,
            destination: updated.destination,
            tos: updated.tos,
            mtu: updated.mtu,
        };
        let error = self.transport_error_of(c, false);
        let added = if at >= H {
            1 + source.octets() + destination.octets()
        } else {
            0
        };
        let notice_charge = if noticed {
            1 + notice.source.octets() + notice.destination.octets()
        } else {
            0
        };
        let outputs = noticed as usize + some_count(&error);
        let charge = added + notice_charge + output_charge(&error);
        if outputs > Q - self.received.len() {
            return false;
        }
        if (at >= H) & self.paths.is_full() {
            return false;
        }
        if !self.fits_after(charge, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        if at < H {
            let _ = self.paths.remove(at);
        }
        let _ = self.paths.push(updated);
        if noticed {
            let _ = self.hand_up(Output::PathMtuChanged(notice));
        }
        if let Some(e) = error {
            let _ = self.hand_up(e);
        }
        self.storage += charge;
        true
    }
}

/// The octets of an IPv6 packet a quote can cover and the history keeps
/// (`IpSpec.quoteRoom true`, RFC 4443 2.4(c): 1280 less two headers).
const QUOTE_ROOM6: usize = 1232;

/// The octets a kept IPv6 sent packet holds, in one array: its headers,
/// then its body, `QUOTE_ROOM6` at most (`SentPacket.bytes`).
fn sent_octets6<B: AsRef<[u8]>>(p: &Sent<B>) -> ([u8; QUOTE_ROOM6], usize) {
    let mut out = [0u8; QUOTE_ROOM6];
    let held = sent_len(p);
    let n = if held < QUOTE_ROOM6 {
        held
    } else {
        QUOTE_ROOM6
    };
    // Two copies: the headers the engine wrote, then the kept body.
    let head = p.head_len as usize;
    let first = if head < n { head } else { n };
    out[..first].copy_from_slice(&p.head[..first]);
    let kept = p.body.len() as usize;
    let rest = n - first;
    let from = if rest < kept { rest } else { kept };
    out[first..first + from].copy_from_slice(&p.body.bytes()[..from]);
    (out, n)
}

/// Whether the quote `q` and the kept sent packet `p` agree on the Version (6), the Next
/// Header and both addresses (octets 6 and 8 to 40), as `quote_matches6`
/// requires; false when either holds fewer than 40 octets.
fn fixed_match6<B: AsRef<[u8]>>(q: &[u8], p: &Sent<B>) -> bool {
    if (q.len() < 40) | (sent_len(p) < 40) {
        return false;
    }
    if q[0] >> 4 != 6 {
        return false;
    }
    let mut same = q[6] == sent_at(p, 6);
    let mut k = 8;
    while k < 40 {
        same &= q[k] == sent_at(p, k);
        k += 1;
    }
    same
}

/// `q` from `from` equals `sent` from `start` over the octets `q` has
/// there, which `sent` must hold (`q.drop pos == (sent.drop start).take ..`).
fn same_after(q: &[u8], from: usize, sent: &[u8], start: usize) -> bool {
    let wanted = if from < q.len() { q.len() - from } else { 0 };
    let available = if start < sent.len() {
        sent.len() - start
    } else {
        0
    };
    if available < wanted {
        return false;
    }
    let mut k = 0;
    let mut same = true;
    while k < wanted {
        same &= q[from + k] == sent[start + k];
        k += 1;
    }
    same
}

/// `IpSpec.quotedProtocol6`: the upper-layer protocol and offset of a
/// quoted IPv6 packet.
fn quoted_protocol6(x: &[u8]) -> Option<(u8, usize)> {
    if x.len() < 40 {
        return None;
    }
    if x[0] >> 4 != 6 {
        return None;
    }
    quoted_upper(x, x[6], 40)
}

/// `IpSpec.quoteMatches true q p`: the quoted IPv6 packet `q`, cut to the
/// octets the history keeps, names the kept sent octets `sent` by the
/// Version 6, the addresses, the Payload Length, the Next Header and the quoted
/// upper-layer octets (RFC 8201 4).
fn quote_matches6(q: &[u8], sent: &[u8]) -> bool {
    if (q.len() < 40) | (sent.len() < 40) {
        return false;
    }
    // The Version is immutable: a quote of another version names nothing.
    if q[0] >> 4 != 6 {
        return false;
    }
    let mut k = 8;
    let mut same = true;
    while k < 40 {
        same &= q[k] == sent[k];
        k += 1;
    }
    if !same {
        return false;
    }
    if q[6] != sent[6] {
        return false;
    }
    if payload_length6(q) != payload_length6(sent) {
        return false;
    }
    let quoted = match quoted_protocol6(q) {
        Some(found) => found,
        None => return true,
    };
    let original = match quoted_protocol6(sent) {
        Some(found) => found,
        None => return true,
    };
    if quoted.0 != original.0 {
        return false;
    }
    same_after(q, quoted.1, sent, original.1)
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// The oldest kept sent packet the IPv6 quote `q` names, as its index
    /// in the history (`s.sent.find? (quoteMatches true q)`); `H` when none.
    fn sent_named6(&self, q: &[u8]) -> usize {
        let cut = if q.len() > QUOTE_ROOM6 {
            &q[..QUOTE_ROOM6]
        } else {
            q
        };
        let mut i = 0;
        let mut found = H;
        while i < self.sent.len() {
            if found == H {
                if self.sent_matches6(i, cut) {
                    found = i;
                }
            }
            i += 1;
        }
        found
    }

    /// Whether the kept sent packet at `i` is an IPv6 one `q` names.
    fn sent_matches6(&self, i: usize, q: &[u8]) -> bool {
        let kept = match self.sent.get(i) {
            Some(p) => {
                if !p.ipv6 {
                    return false;
                }
                // The fixed header first: only a packet with the quoted
                // addresses and Next Header is copied out and compared whole.
                if !fixed_match6(q, p) {
                    return false;
                }
                sent_octets6(p)
            }
            None => return false,
        };
        quote_matches6(q, &kept.0[..kept.1])
    }

    /// An ICMPv6 Packet Too Big with discovery on, `c` its control
    /// (`IcmpAction.error6`, `reportReceived`, `receivedPmtu`). A report
    /// below 1280 octets, or one whose quote names no kept sent packet, is
    /// discarded (RFC 8201 4). Otherwise the path's estimate becomes
    /// max(1280, min(estimate, reported)); its last error is now and its
    /// probe is forgotten; the path goes last; a lower estimate is noticed
    /// (`pathMtuChanged`); the transport error follows. Returns whether the
    /// result fit; when it did not, nothing changed.
    pub(crate) fn too_big6(&mut self, c: Control<B>, release: usize) -> bool {
        let bytes = c.bytes.bytes();
        let reported = be32(bytes, 4) as u64;
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        if reported < 1280 {
            self.free_slot(release);
            return true;
        }
        if self.sent_named6(q) >= H {
            self.free_slot(release);
            return true;
        }
        let source = Address::V6(be128(q, 8));
        let destination = Address::V6(be128(q, 24));
        let at = self.path_index(&source, &destination, 0);
        let entry = self.path_entry(at, source, destination, 0);
        let old = entry.mtu as u64;
        let lower = if reported < old { reported } else { old };
        let reduced = if lower > 1280 { lower } else { 1280 };
        let updated = PathMtu {
            source: entry.source,
            destination: entry.destination,
            tos: entry.tos,
            mtu: reduced as u32,
            last_error: Some(self.now),
            last_increase: entry.last_increase,
            last_probe: entry.last_probe,
            probe_mtu: None,
        };
        let error = self.transport_error_of(c, true);
        self.put_estimate(at, updated, reduced < old, error, release)
    }

    /// Commits a lowered estimate `updated` for the path at `at` (`H`: a
    /// new path), with its notice when `noticed` and the transport error,
    /// when it all fits once the reassembly in row `release` is removed.
    fn put_estimate(
        &mut self,
        at: usize,
        updated: PathMtu,
        noticed: bool,
        error: Option<Output<B>>,
        release: usize,
    ) -> bool {
        let notice = PathNotice {
            source: updated.source,
            destination: updated.destination,
            tos: updated.tos,
            mtu: updated.mtu,
        };
        let added = if at >= H {
            1 + updated.source.octets() + updated.destination.octets()
        } else {
            0
        };
        let notice_charge = if noticed {
            1 + notice.source.octets() + notice.destination.octets()
        } else {
            0
        };
        let outputs = noticed as usize + some_count(&error);
        let charge = added + notice_charge + output_charge(&error);
        if outputs > Q - self.received.len() {
            return false;
        }
        if (at >= H) & self.paths.is_full() {
            return false;
        }
        if !self.fits_after(charge, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        if at < H {
            let _ = self.paths.remove(at);
        }
        let _ = self.paths.push(updated);
        if noticed {
            let _ = self.hand_up(Output::PathMtuChanged(notice));
        }
        if let Some(e) = error {
            let _ = self.hand_up(e);
        }
        self.storage += charge;
        true
    }
}
