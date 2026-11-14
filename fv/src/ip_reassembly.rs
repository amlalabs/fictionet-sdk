//! IPv4 header checks (RFC 791 section 3.1, RFC 1122 section 3.2.1) and
//! fragment reassembly over IPv4 (RFC 791 section 3.2) and IPv6 (RFC 8200
//! section 4.5, RFC 5722).
//!
//! The specification is written here from the RFCs: an IPv4 header reader,
//! and a reassembly that keeps one buffer per datagram key, puts each
//! fragment's data at its offset, hands the datagram up once it is whole,
//! and abandons a buffer at its timeout and on any overlap other than an
//! exact copy. It states the choices the Lean model in
//! `verification/packet-udp/lean/Ip/Reassembly.lean` and the TLA+ spec
//! `RfcReassembly.tla` make where the RFCs leave one open, and the code's
//! documented departures: RFC 5722's overlap rule applied to IPv4 too (RFC
//! 8900 section 3.5), a 30-second IPv4 timeout (Linux's `ipfrag_time`), a
//! packet waiting at a key killed by a fragment ending past 65,535 bytes.
//! The harness builds datagrams from the input, cuts them into fragments,
//! and hands `fictionet::stdlib::network::ip::Reassembly` those fragments
//! and others in the order the input says, comparing every step with the
//! specification.

use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::ops::Range;

use fictionet::Chunk;
use fictionet::stdlib::network::ip::reassembly_time_exceeded;
use fictionet::stdlib::network::ip::{Fragment, Header, Intake, Reassembly, Reject};
use fictionet::time::{Duration, Instant};

use crate::checksum::{pseudo_header, rfc1071};
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{self, Spec, Why};

// ---------------------------------------------------------------------------
// The IPv4 header (RFC 791 section 3.1)

/// What a reader takes from an IPv4 header.
#[derive(Debug, PartialEq)]
pub struct V4 {
    src: Ipv4Addr,
    dst: Ipv4Addr,
    protocol: u8,
    payload: Range<usize>,
    length: usize,
    /// Identification, offset in bytes, and "more fragments".
    fragment: Option<(u32, usize, bool)>,
}

/// RFC 791 section 3.1: version 4, an IHL of at least 5 words that fits
/// the bytes, and a total length of at least the header. A whole packet
/// has its total length present (RFC 1122 section 3.2.1.1); `truncated`
/// reads the start of one, as an ICMP error quotes it. The packet is a
/// fragment when "more fragments" is set or its offset (in 8-byte units)
/// is not 0; the reserved bit and "don't fragment" change nothing.
pub fn read_v4(b: &[u8], truncated: bool) -> Option<V4> {
    if b.len() < 20 || b[0] >> 4 != 4 {
        return None;
    }
    let ihl = usize::from(b[0] & 0x0f) * 4;
    let total = usize::from(u16::from_be_bytes([b[2], b[3]]));
    if ihl < 20 || ihl > b.len() || total < ihl || (!truncated && total > b.len()) {
        return None;
    }
    let more = b[6] & 0x20 != 0;
    let offset = usize::from(u16::from_be_bytes([b[6] & 0x1f, b[7]])) * 8;
    Some(V4 {
        src: Ipv4Addr::new(b[12], b[13], b[14], b[15]),
        dst: Ipv4Addr::new(b[16], b[17], b[18], b[19]),
        protocol: b[9],
        payload: ihl..total.min(b.len()),
        length: total,
        fragment: (more || offset != 0)
            .then(|| (u32::from(u16::from_be_bytes([b[4], b[5]])), offset, more)),
    })
}

/// RFC 1122: a host discards a datagram whose header checksum fails
/// (section 3.2.1.2) and one from the limited broadcast address or a
/// multicast address (section 3.2.1.3).
pub fn check_v4(b: &[u8]) -> Option<V4> {
    let h = read_v4(b, false)?;
    let ok = rfc1071(&b[..h.payload.start]) == 0 && !h.src.is_broadcast() && !h.src.is_multicast();
    ok.then_some(h)
}

fn same(h: &Header, r: &V4) -> bool {
    h.src == IpAddr::V4(r.src)
        && h.dst == IpAddr::V4(r.dst)
        && h.protocol == r.protocol
        && h.payload == r.payload
        && h.length == r.length
        && h.fragment.map(|f: Fragment| (f.id, f.offset, f.more)) == r.fragment
}

/// The header readers on `b` against the reference.
fn headers(b: &[u8]) -> Result<(), Why> {
    // IPv6 has readers of its own, outside this target.
    if b.first().is_some_and(|v| v >> 4 == 6) {
        let _ = Header::check(b);
        return Ok(());
    }
    let parsed = Header::parse(b);
    let reference = read_v4(b, false);
    // mutant: src/stdlib/network/ip.rs:v4 `if ihl < 20 || bytes.len() < ihl || total < ihl || (!truncated && total > bytes.len()) {` -> `if ihl < 20 || bytes.len() < ihl || (!truncated && total > bytes.len()) {`
    // input: seed-8
    ensure_eq!(
        parsed.is_some(),
        reference.is_some(),
        "RFC 791 3.1: which bytes are an IPv4 header"
    );
    if let (Some(h), Some(r)) = (&parsed, &reference) {
        // mutant: src/stdlib/network/ip.rs:v4 `let fragment = (flags & 0x3fff != 0).then(|| Fragment {` -> `let fragment = (flags & 0xbfff != 0).then(|| Fragment {`
        // input: seed-1
        ensure!(same(h, r), "RFC 791 3.1: the header's fields");
        let port = (r.fragment.is_none_or(|f| f.1 == 0)
            && matches!(r.protocol, 6 | 17)
            && r.payload.len() >= 4)
            .then(|| u16::from_be_bytes([b[r.payload.start + 2], b[r.payload.start + 3]]));
        // mutant: src/stdlib/network/ip.rs:dst_port `if self.fragment.is_some_and(|f| f.offset != 0)` -> `if self.fragment.is_some_and(|f| f.offset == 0)`
        // input: seed-0
        ensure_eq!(
            h.dst_port(b),
            port,
            "the destination port of a first fragment"
        );
    }
    let truncated = Header::parse_truncated(b);
    let reference = read_v4(b, true);
    // mutant: src/stdlib/network/ip.rs:v4 `(!truncated && total > bytes.len())` -> `(total > bytes.len())`
    // input: seed-8
    ensure!(
        truncated
            .as_ref()
            .map(|h| reference.as_ref().is_some_and(|r| same(h, r)))
            == reference.as_ref().map(|_| true),
        "RFC 791 3.1: a header followed by fewer bytes than it says"
    );
    let checked = Header::check(b);
    let reference = check_v4(b);
    match (&checked, &reference) {
        (Ok(h), Some(r)) => ensure!(same(h, r), "RFC 1122 3.2.1: a checked header"),
        (Err(Reject::Discard), None) => {}
        // mutant: src/stdlib/network/ip.rs:v4_checked `(checksum(&bytes[..h.payload.start]) == 0 && !src.is_broadcast() && !src.is_multicast())` -> `(checksum(&bytes[..h.payload.start]) == 0 && !src.is_broadcast())`
        // input: seed-0
        _ => fail!("RFC 1122 3.2.1.2, 3.2.1.3: {checked:?}, where the RFC says {reference:?}"),
    }
    // mutant: src/stdlib/network/ip.rs:parse_whole `Header::check(packet).ok().filter(|h| h.fragment.is_none())` -> `Header::check(packet).ok()`
    // input: seed-10
    ensure_eq!(
        Header::parse_whole(b).is_some(),
        reference.is_some_and(|r| r.fragment.is_none()),
        "a whole datagram is a checked one that is not a fragment"
    );
    Ok(())
}

/// An IPv4 header from the input, then one byte of it changed.
fn built_header(input: &mut Input) -> (Vec<u8>, Vec<u8>) {
    let words = 5 + usize::from(input.u8() % 11);
    let payload = usize::from(input.u8());
    let mut p = vec![0u8; words * 4 + payload];
    p[0] = 0x40 | words as u8;
    let total = (p.len() as u16)
        .wrapping_add(u16::from(input.u8() % 3))
        .wrapping_sub(1);
    p[2..4].copy_from_slice(&total.to_be_bytes());
    p[4..6].copy_from_slice(&input.u16().to_be_bytes());
    p[6..8].copy_from_slice(&input.u16().to_be_bytes());
    p[8] = input.u8();
    p[9] = input.u8();
    p[12..16].copy_from_slice(&input.u32().to_be_bytes());
    p[16..20].copy_from_slice(&input.u32().to_be_bytes());
    for (i, b) in p[20..].iter_mut().enumerate() {
        *b = i as u8;
    }
    let sum = rfc1071(&p[..words * 4]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    let mut changed = p.clone();
    let at = usize::from(input.u8()) % changed.len();
    changed[at] ^= input.u8();
    (p, changed)
}

// ---------------------------------------------------------------------------
// Datagrams and their fragments

/// How long reassembly waits from a datagram's first fragment: 60 seconds
/// for IPv6 (RFC 8200 section 4.5), and 30 for IPv4, Linux's
/// `ipfrag_time` and the code's documented choice.
fn timeout(v6: bool) -> u64 {
    if v6 { 60_000 } else { 30_000 }
}

/// The 4 MiB of fragments reassembly holds at most (its documentation's
/// limit, `Reassembly::MOST_HELD` less the maps' roots).
const LIMIT: usize = 4 << 20;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Datagram {
    v6: bool,
    src: u8,
    dst: u8,
    id: u32,
    protocol: u8,
    /// IPv4 options, in the first fragment and the whole datagram.
    options: Vec<u8>,
    data: Vec<u8>,
    /// Where the fragments of the cut start, ascending, 0 first.
    cuts: Vec<usize>,
}

/// The addresses: 10.0.0.0/8 and 2001:db8::/32, each one host.
fn v4_addr(n: u8) -> [u8; 4] {
    [10, 0, 1, n]
}

fn v6_addr(n: u8) -> [u8; 16] {
    let mut a = [0u8; 16];
    a[..4].copy_from_slice(&[0x20, 0x01, 0x0d, 0xb8]);
    a[15] = n;
    a[14] = 1;
    a
}

impl Datagram {
    /// The byte at `i` of the data, or of what lies past it, for fragments
    /// that run over the end.
    fn byte(&self, i: usize) -> u8 {
        self.data.get(i).copied().unwrap_or((i * 7) as u8)
    }

    /// An IPv4 header of `ihl` bytes before `len` bytes of data.
    fn v4_header(&self, options: &[u8], len: usize, flags: u16) -> Vec<u8> {
        let ihl = 20 + options.len();
        let mut h = vec![0u8; 20];
        h[0] = 0x40 | (ihl / 4) as u8;
        h[2..4].copy_from_slice(&((ihl + len) as u16).to_be_bytes());
        h[4..6].copy_from_slice(&(self.id as u16).to_be_bytes());
        h[6..8].copy_from_slice(&flags.to_be_bytes());
        h[8] = 64;
        h[9] = self.protocol;
        h[12..16].copy_from_slice(&v4_addr(self.src));
        h[16..20].copy_from_slice(&v4_addr(self.dst));
        h.extend_from_slice(options);
        let sum = rfc1071(&h);
        h[10..12].copy_from_slice(&sum.to_be_bytes());
        h
    }

    fn v6_header(&self, next: u8, len: usize) -> Vec<u8> {
        let mut h = vec![0x60, 0, 0, 0];
        h.extend_from_slice(&(len as u16).to_be_bytes());
        h.extend_from_slice(&[next, 64]);
        h.extend_from_slice(&v6_addr(self.src));
        h.extend_from_slice(&v6_addr(self.dst));
        h
    }

    /// The datagram before it was cut: no fragment fields, "don't
    /// fragment" clear.
    fn whole(&self) -> Vec<u8> {
        let mut p = if self.v6 {
            self.v6_header(self.protocol, self.data.len())
        } else {
            self.v4_header(&self.options, self.data.len(), 0)
        };
        p.extend_from_slice(&self.data);
        p
    }

    /// The fragment of `len` bytes at `offset`, with one byte of its data
    /// changed when `change` says so. IPv4 fragments after the first carry
    /// no options (RFC 791 section 3.2: only options marked to be copied go
    /// in every fragment).
    fn fragment(
        &self,
        offset: usize,
        len: usize,
        more: bool,
        change: Option<(usize, u8)>,
    ) -> Vec<u8> {
        let mut data: Vec<u8> = (offset..offset + len).map(|i| self.byte(i)).collect();
        if let Some((at, xor)) = change
            && !data.is_empty()
        {
            let n = data.len();
            data[at % n] ^= xor;
        }
        let units = (offset / 8) as u16;
        let mut p = if self.v6 {
            let mut p = self.v6_header(44, 8 + len);
            p.extend_from_slice(&[self.protocol, 0]);
            p.extend_from_slice(&((units << 3) | u16::from(more)).to_be_bytes());
            p.extend_from_slice(&self.id.to_be_bytes());
            p
        } else {
            let options = if offset == 0 { &self.options[..] } else { &[] };
            self.v4_header(options, len, (u16::from(more) << 13) | units)
        };
        p.extend_from_slice(&data);
        p
    }

    /// The `n`th fragment of the cut.
    fn piece(&self, n: usize) -> Vec<u8> {
        let start = self.cuts[n];
        let end = self.cuts.get(n + 1).copied().unwrap_or(self.data.len());
        self.fragment(start, end - start, n + 1 < self.cuts.len(), None)
    }
}

/// A datagram from the input. Every fragment but the last carries a
/// multiple of 8 bytes, and the first at least 24, which holds any
/// upper-layer header (RFC 7112).
fn datagram(input: &mut Input) -> Datagram {
    let v6 = input.bool();
    let (src, dst) = (input.u8() % 4, input.u8() % 4);
    let id = if v6 {
        input.u32() % 4
    } else {
        u32::from(input.u16() % 4)
    };
    let protocol = [6, 17, 253][usize::from(input.u8() % 3)];
    let options = if v6 {
        Vec::new()
    } else {
        vec![1; usize::from(input.u8() % 11) * 4]
    };
    let len = 24 + usize::from(input.u16()) % 3000;
    let salt = input.u8();
    let data = (0..len)
        .map(|i| (i as u8).wrapping_mul(131).wrapping_add(salt) ^ (i >> 8) as u8)
        .collect();
    let mut cuts = vec![0];
    for _ in 0..input.below(8) {
        let at = 24 + usize::from(input.u16()) % len;
        cuts.push(at / 8 * 8);
    }
    cuts.sort_unstable();
    cuts.dedup();
    cuts.retain(|&c| c < len);
    Datagram {
        v6,
        src,
        dst,
        id,
        protocol,
        options,
        data,
        cuts,
    }
}

// ---------------------------------------------------------------------------
// Reassembly, as the RFCs state it

/// Which datagram a fragment belongs to: RFC 791 section 3.2's source,
/// destination, protocol and identification; RFC 8200 section 4.5's
/// source, destination and Fragment Identification.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
enum Key {
    V4([u8; 4], [u8; 4], u16, u8),
    V6([u8; 16], [u8; 16], u32),
}

struct Piece {
    offset: usize,
    data: Vec<u8>,
    more: bool,
}

/// One reassembly buffer (RFC 815's, without its hole list).
struct Buffer {
    /// Abandoned for an overlap: its later fragments are discarded until
    /// its timer runs out (RFC 5722 section 4).
    dead: bool,
    pieces: Vec<Piece>,
    /// The data's length, once the fragment without "more fragments" came.
    total: Option<usize>,
    /// The fragment at offset 0, as it came.
    first: Option<Vec<u8>>,
    deadline: u64,
}

/// What a step does with a fragment.
#[derive(Debug, PartialEq)]
enum Out {
    Whole(Vec<u8>),
    Waiting,
    Discarded,
}

struct Arrived {
    key: Key,
    v6: bool,
    offset: usize,
    more: bool,
    data: Vec<u8>,
}

/// Reads a fragment the harness built. `None` for an IPv4 datagram that is
/// not a fragment.
fn arrived(p: &[u8]) -> Option<Arrived> {
    if p[0] >> 4 == 4 {
        let h = read_v4(p, false).expect("the harness builds headers");
        let (id, offset, more) = h.fragment?;
        Some(Arrived {
            key: Key::V4(h.src.octets(), h.dst.octets(), id as u16, h.protocol),
            v6: false,
            offset,
            more,
            data: p[h.payload].to_vec(),
        })
    } else {
        let f = u16::from_be_bytes([p[42], p[43]]);
        Some(Arrived {
            key: Key::V6(
                p[8..24].try_into().unwrap(),
                p[24..40].try_into().unwrap(),
                u32::from_be_bytes(p[44..48].try_into().unwrap()),
            ),
            v6: true,
            offset: usize::from(f & 0xfff8),
            more: f & 1 != 0,
            data: p[48..].to_vec(),
        })
    }
}

/// The whole datagram from its first fragment's headers and the data
/// (RFC 791 section 3.2: the first fragment's header with the total
/// length set, "more fragments" and the offset cleared, and a new
/// checksum; RFC 8200 section 4.5: the unfragmentable part with the
/// payload length set, and the next header the Fragment header named).
/// `None` past the 65,535 bytes a length field holds.
fn rebuild(first: &[u8], data: &[u8]) -> Option<Vec<u8>> {
    let mut p;
    if first[0] >> 4 == 4 {
        let ihl = usize::from(first[0] & 0x0f) * 4;
        p = first[..ihl].to_vec();
        let total = u16::try_from(ihl + data.len()).ok()?;
        p[2..4].copy_from_slice(&total.to_be_bytes());
        p[6] &= 0x40;
        p[7] = 0;
        p[10..12].copy_from_slice(&[0, 0]);
        let sum = rfc1071(&p);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
    } else {
        p = first[..40].to_vec();
        p[6] = first[40];
        p[4..6].copy_from_slice(&u16::try_from(data.len()).ok()?.to_be_bytes());
    }
    p.extend_from_slice(data);
    Some(p)
}

#[derive(Default)]
struct Rfc {
    buffers: BTreeMap<Key, Buffer>,
    /// First fragments of datagrams whose time ran out, to answer.
    expired: Vec<Vec<u8>>,
}

impl Rfc {
    /// RFC 8200 section 4.5: a datagram not whole within the timeout of its
    /// first-arriving fragment is abandoned; with fragment zero received,
    /// it is answered with Time Exceeded (RFC 1122 section 3.3.2).
    fn expire(&mut self, now: u64) {
        let gone: Vec<Key> = self
            .buffers
            .iter()
            .filter(|(_, b)| b.deadline <= now)
            .map(|(k, _)| *k)
            .collect();
        for k in gone {
            let b = self.buffers.remove(&k).expect("listed");
            if let Some(first) = b.first {
                self.expired.push(first);
            }
        }
    }

    fn kill(&mut self, key: Key) {
        if let Some(b) = self.buffers.get_mut(&key) {
            b.dead = true;
            b.pieces.clear();
            b.first = None;
        }
    }

    fn push(&mut self, packet: &[u8], now: u64) -> Out {
        self.expire(now);
        let Some(f) = arrived(packet) else {
            return Out::Whole(packet.to_vec());
        };
        // A datagram in one fragment is whole (RFC 6946).
        if f.offset == 0 && !f.more {
            return rebuild(packet, &f.data).map_or(Out::Discarded, Out::Whole);
        }
        // Every fragment but the last carries a multiple of 8 bytes, and
        // every fragment carries some (RFC 8200 section 4.5).
        if (f.more && f.data.len() % 8 != 0) || f.data.is_empty() {
            return Out::Discarded;
        }
        let end = f.offset + f.data.len();
        if end > 65_535 {
            self.kill(f.key);
            return Out::Discarded;
        }
        let Some(b) = self.buffers.get_mut(&f.key) else {
            self.buffers.insert(
                f.key,
                Buffer {
                    dead: false,
                    first: (f.offset == 0).then(|| packet.to_vec()),
                    total: (!f.more).then_some(end),
                    pieces: vec![Piece {
                        offset: f.offset,
                        data: f.data,
                        more: f.more,
                    }],
                    deadline: now + timeout(f.v6),
                },
            );
            return Out::Waiting;
        };
        if b.dead {
            return Out::Discarded;
        }
        // An exact copy (same place, bytes and flag) may be dropped.
        if b.pieces
            .iter()
            .any(|p| p.offset == f.offset && p.data == f.data && p.more == f.more)
        {
            return Out::Waiting;
        }
        // Any other overlap abandons the datagram (RFC 5722 section 4), and
        // so does a last fragment that disagrees with the length or the
        // data, or a fragment that reaches past the end.
        let overlaps = b
            .pieces
            .iter()
            .any(|p| p.offset < end && f.offset < p.offset + p.data.len());
        let disagrees = if f.more {
            b.total.is_some_and(|t| end >= t)
        } else {
            b.total.is_some_and(|t| t != end)
                || b.pieces.iter().any(|p| p.offset + p.data.len() > end)
        };
        if overlaps || disagrees {
            self.kill(f.key);
            return Out::Discarded;
        }
        if !f.more {
            b.total = Some(end);
        }
        if f.offset == 0 {
            b.first = Some(packet.to_vec());
        }
        b.pieces.push(Piece {
            offset: f.offset,
            data: f.data,
            more: f.more,
        });
        let have: usize = b.pieces.iter().map(|p| p.data.len()).sum();
        if let (Some(first), Some(total)) = (&b.first, b.total)
            && have == total
        {
            b.pieces.sort_by_key(|p| p.offset);
            let data: Vec<u8> = b.pieces.iter().flat_map(|p| p.data.clone()).collect();
            let whole = rebuild(first, &data);
            self.buffers.remove(&f.key);
            return whole.map_or(Out::Discarded, Out::Whole);
        }
        Out::Waiting
    }
}

// ---------------------------------------------------------------------------
// The checks

fn instant(ms: u64) -> Instant {
    Instant::from_since_start(Duration::from_millis(ms))
}

fn out(intake: Intake) -> Result<Out, Why> {
    Ok(match intake {
        Intake::Whole(p) => Out::Whole(p.to_vec()),
        Intake::Waiting => Out::Waiting,
        Intake::Discarded => Out::Discarded,
        Intake::Refused { packet, .. } => {
            fail!("a fragment the harness built refused: {packet:?}")
        }
    })
}

/// The ICMP answer to a datagram whose reassembly timed out (RFC 792 type
/// 11 code 1 over IPv4; RFC 4443 section 3.3 type 3 code 1 over IPv6): from
/// the fragment's destination to its source, quoting as much of the
/// fragment as fits in 576 bytes (RFC 1812 section 4.3.2.3) or the IPv6
/// minimum MTU (RFC 4443 section 2.4 (c)), with a checksum that verifies.
fn time_exceeded(first: &[u8]) -> Result<(), Why> {
    let answer = reassembly_time_exceeded(first);
    let v4 = first[0] >> 4 == 4;
    // What the answer says, read from its bytes: source, destination,
    // protocol, ICMP type, code and unused word, quote, and whether its
    // checksum verifies.
    let read = answer.as_deref().map(|a| {
        let (src, dst, protocol, icmp) = if v4 {
            let h = check_v4(a).expect("a checked IPv4 header");
            (
                a[12..16].to_vec(),
                a[16..20].to_vec(),
                h.protocol,
                &a[h.payload],
            )
        } else {
            let plen = usize::from(u16::from_be_bytes([a[4], a[5]]));
            (
                a[8..24].to_vec(),
                a[24..40].to_vec(),
                a[6],
                &a[40..40 + plen],
            )
        };
        let sum = if v4 {
            rfc1071(icmp)
        } else {
            let to = |b: &[u8]| IpAddr::V6(Ipv6Addr::from(<[u8; 16]>::try_from(b).unwrap()));
            let mut covered =
                pseudo_header(to(&src), to(&dst), 58, icmp.len()).expect("one family");
            covered.extend_from_slice(icmp);
            rfc1071(&covered)
        };
        (
            src,
            dst,
            protocol,
            icmp[..2].to_vec(),
            icmp[4..8].to_vec(),
            icmp[8..].to_vec(),
            sum,
        )
    });
    let want = if v4 {
        let quote = first[..first.len().min(576 - 28)].to_vec();
        (
            first[16..20].to_vec(),
            first[12..16].to_vec(),
            1,
            vec![11, 1],
            vec![0; 4],
            quote,
            0,
        )
    } else {
        let quote = first[..first.len().min(1280 - 48)].to_vec();
        (
            first[24..40].to_vec(),
            first[8..24].to_vec(),
            58,
            vec![3, 1],
            vec![0; 4],
            quote,
            0,
        )
    };
    // mutant: src/stdlib/network/ip.rs:reassembly_time_exceeded `let kind = if from.is_ipv4() { 11 } else { 3 };` -> `let kind = if from.is_ipv4() { 3 } else { 11 };`
    // input: seed-5
    ensure_eq!(
        read,
        Some(want),
        "RFC 792, RFC 4443 3.3: Time Exceeded (reassembly) to the source, quoting the fragment"
    );
    Ok(())
}

/// A fragment, or any packet, taken in at `now`, against the
/// specification.
fn push(r: &mut Reassembly, spec: &mut Rfc, packet: Vec<u8>, now: u64) -> Result<(), Why> {
    let want = spec.push(&packet, now);
    let got = out(r.push(Chunk::unpaid(packet), instant(now)))?;
    // mutant: src/stdlib/network/ip.rs:push_fragment `&& *o == frag.offset` -> `&& *o == frag.offset && false`
    // input: seed-0
    // mutant: src/stdlib/network/ip.rs:push_fragment `} else if partial.total.is_some_and(|t| end >= t) {` -> `} else if partial.total.is_some_and(|t| end > t) {`
    // input: seed-11
    // mutant: src/stdlib/network/ip.rs:expire `if t > now {` -> `if t >= now {`
    // input: seed-6
    // mutant: src/stdlib/network/ip.rs:finish `header[6] &= 0x40;` -> `header[6] &= 0x60;`
    // input: seed-1
    // mutant: src/stdlib/network/ip.rs:push_fragment `if partial.dead {` -> `if false {`
    // input: seed-3
    ensure_eq!(
        got,
        want,
        "RFC 791 3.2, RFC 8200 4.5, RFC 5722: the step on a fragment"
    );
    after(r, spec, now)
}

/// Time passes to `now`, and the timer runs when it is due.
fn wait(r: &mut Reassembly, spec: &mut Rfc, now: u64) -> Result<(), Why> {
    let due = r.next_expiry().is_some_and(|t| t <= instant(now));
    if due {
        r.expire(instant(now));
        spec.expire(now);
    }
    after(r, spec, now)
}

/// After every step: the first fragments of the datagrams that timed out
/// are those the specification abandoned, each answered; the next deadline
/// is the soonest buffer's; and memory is held exactly while a buffer is.
fn after(r: &mut Reassembly, spec: &mut Rfc, now: u64) -> Result<(), Why> {
    let mut got = Vec::new();
    while let Some(first) = r.take_expired() {
        got.push(first.to_vec());
    }
    let mut want = std::mem::take(&mut spec.expired);
    got.sort();
    want.sort();
    // mutant: src/stdlib/network/ip.rs:expire `if let (Some(header), Some(data)) = (p.header.take(), data) {` -> `if let (Some(header), Some(data)) = (p.header.take(), p.pieces.pop_last().map(|(_, d)| d)) {`
    // input: seed-5
    ensure_eq!(
        got,
        want,
        "RFC 1122 3.3.2, RFC 8200 4.5: fragment zero of each datagram that timed out"
    );
    for first in &got {
        time_exceeded(first)?;
    }
    let soonest = spec.buffers.values().map(|b| b.deadline).min();
    // mutant: src/stdlib/network/ip.rs:push_fragment `None => now + frag.timeout,` -> `None => now + frag.timeout + Duration::from_millis(1),`
    // input: seed-5
    ensure_eq!(
        r.next_expiry(),
        soonest.map(instant),
        "RFC 8200 4.5: the timeout runs from the first-arriving fragment"
    );
    // mutant: src/stdlib/network/ip.rs:push_fragment `self.size += added;` -> `self.size += added << 14;`
    // input: seed-0
    ensure!(r.counted() <= LIMIT, "at most 4 MiB of fragments wait");
    // mutant: src/stdlib/network/ip.rs:take `self.size -= p.size;` -> `self.size -= p.size - 1;`
    // input: seed-0
    ensure_eq!(
        r.counted() == 0,
        spec.buffers.is_empty(),
        "memory is held exactly while a datagram waits ({now} ms)"
    );
    Ok(())
}

/// More first fragments than 4 MiB holds, each of a datagram of its own:
/// the count stays within the limit, the datagrams that expire soonest go
/// first (the code's documented choice, which RFC 1122 section 3.3.2's
/// "give up for want of space" leaves open), and the newest still
/// completes.
fn flood(n: usize, len: usize) -> Result<(), Why> {
    let mut r = Reassembly::default();
    let datagram = |id: usize| Datagram {
        v6: false,
        src: 1,
        dst: 2,
        id: id as u32,
        protocol: 17,
        options: Vec::new(),
        data: (0..len + 8).map(|i| (i * 3) as u8).collect(),
        cuts: vec![0, len],
    };
    for id in 0..n {
        let got = out(r.push(Chunk::unpaid(datagram(id).piece(0)), instant(id as u64)))?;
        // mutant: src/stdlib/network/ip.rs:push_fragment `if frag.offset == 0 && !frag.more {` -> `if frag.offset == 0 {`
        // input: seed-9
        ensure_eq!(got, Out::Waiting, "a first fragment waits");
        // mutant: src/stdlib/network/ip.rs:Reassembly::default `limit: MAX_WAITING,` -> `limit: MAX_WAITING * 2,`
        // input: seed-9
        ensure!(r.counted() <= LIMIT, "at most 4 MiB of fragments wait");
    }
    let at = instant(n as u64);
    let newest = datagram(n - 1);
    let got = out(r.push(Chunk::unpaid(newest.piece(1)), at))?;
    // mutant: src/stdlib/network/ip.rs:push_fragment `if !self.make_room(key, expires, fresh, added) {` -> `if !self.make_room(key, expires, fresh, added) || added > 0 {`
    // input: seed-9
    ensure_eq!(
        got,
        Out::Whole(newest.whole()),
        "the newest datagram completes"
    );
    // When their data alone passes 4 MiB, the oldest went first.
    if n * len > LIMIT {
        let oldest = datagram(0);
        let got = out(r.push(Chunk::unpaid(oldest.piece(1)), at))?;
        // mutant: src/stdlib/network/ip.rs:make_room `let Some(&(_, k)) = self.by_expiry.first() else {` -> `let Some(&(_, k)) = self.by_expiry.last() else {`
        // input: seed-9
        ensure_eq!(got, Out::Waiting, "the soonest to expire went to make room");
    }
    Ok(())
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let mut s = Seed::new();
    // Every seed starts with header bytes and a built header.
    let header = |s: &mut Seed,
                  raw: &[u8],
                  words: u8,
                  payload: u8,
                  total: u8,
                  flags: u16,
                  src: u32,
                  at: u8,
                  xor: u8| {
        s.bytes(raw);
        s.u8(words)
            .u8(payload)
            .u8(total)
            .u16(0x1234)
            .u16(flags)
            .u8(64)
            .u8(6);
        s.u32(src).u32(0x0a00_0001).u8(at).u8(xor);
    };
    // A datagram: family, addresses, id, protocol, options, length, salt,
    // and its cuts.
    let datagram = |s: &mut Seed, v6: bool, src: u8, id: u16, proto: u8, len: u16, cuts: &[u16]| {
        s.bool(v6).u8(src).u8(2);
        if v6 {
            s.u32(u32::from(id));
        } else {
            s.u16(id);
        }
        s.u8(proto);
        if !v6 {
            s.u8(2);
        }
        s.u16(len).u8(7).u16(cuts.len() as u16);
        for c in cuts {
            s.u16(*c);
        }
    };
    let piece = |s: &mut Seed, d: u16, n: u16| {
        s.u8(0).u16(d).u16(n);
    };
    let wait = |s: &mut Seed, d: u16, quarter_ms: u16| {
        s.u8(6).u16(d).u16(quarter_ms);
    };
    let rogue = |s: &mut Seed, d: u16, units: u16, len: u16, more: bool, change: Option<u8>| {
        s.u8(5)
            .u16(d)
            .u16(units)
            .u16(len)
            .bool(more)
            .bool(change.is_some());
        if let Some(x) = change {
            s.u16(3).u8(x);
        }
    };

    // seed-0: an IPv4 header with options and a fragment's fields, a
    // multicast source; then one IPv4 datagram in five fragments, out of
    // order with copies.
    let mut raw = vec![
        0x46, 0, 0, 30, 0, 0, 0x20, 0, 64, 17, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2,
    ];
    raw.extend_from_slice(&[1, 1, 1, 1, 0, 0, 0x30, 0x39, 0, 0]);
    header(&mut s, &raw, 1, 12, 1, 0x2001, 0xe000_0001, 9, 0);
    s.u8(1).u16(0);
    datagram(&mut s, false, 1, 9, 0, 600, &[100, 300, 200, 500]);
    for n in [3, 0, 4, 0, 1, 2] {
        piece(&mut s, 0, n);
    }
    seeds.push(s.take());

    // seed-1: a header with a bad checksum; an IPv6 datagram whose pieces
    // arrive last first, one twice, and an IPv4 one.
    header(&mut s, &[0x45; 24], 0, 4, 0, 0x8000, 0x0a00_0003, 10, 0x55);
    s.u8(1).u16(1);
    datagram(&mut s, true, 1, 3, 1, 900, &[64, 400, 640]);
    datagram(&mut s, false, 2, 1, 2, 100, &[40]);
    for n in [3, 2, 2, 1, 0] {
        piece(&mut s, 0, n);
    }
    piece(&mut s, 1, 1);
    piece(&mut s, 1, 0);
    seeds.push(s.take());

    // seed-2: two datagrams that differ only in their identification,
    // interleaved; two that differ only in protocol.
    header(&mut s, &[], 2, 0, 2, 0, 0xffff_ffff, 0, 0);
    s.u8(1).u16(2);
    datagram(&mut s, false, 1, 0, 0, 200, &[64]);
    datagram(&mut s, false, 1, 1, 0, 200, &[64]);
    datagram(&mut s, false, 1, 0, 1, 200, &[64]);
    for (d, n) in [(0, 0), (1, 1), (2, 0), (1, 0), (0, 1), (2, 1)] {
        piece(&mut s, d, n);
    }
    seeds.push(s.take());

    // seed-3: an overlap with other bytes kills an IPv4 datagram; its
    // pieces are discarded until it times out, and then it completes.
    header(&mut s, &[0x40, 0, 0, 20], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(0);
    datagram(&mut s, false, 1, 5, 0, 400, &[160, 240]);
    piece(&mut s, 0, 0);
    rogue(&mut s, 0, 20, 64, true, Some(0x40));
    piece(&mut s, 0, 1);
    piece(&mut s, 0, 2);
    piece(&mut s, 0, 0);
    wait(&mut s, 0, 7500);
    for n in [2, 1, 0] {
        piece(&mut s, 0, n);
    }
    seeds.push(s.take());

    // seed-4: the same for IPv6, with an exact copy of a rogue piece
    // first, then a copy with the other "more fragments" flag.
    header(&mut s, &[0x60; 40], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(0);
    datagram(&mut s, true, 1, 2, 2, 400, &[160]);
    rogue(&mut s, 0, 20, 64, true, None);
    rogue(&mut s, 0, 20, 64, true, None);
    rogue(&mut s, 0, 20, 64, false, None);
    piece(&mut s, 0, 1);
    wait(&mut s, 0, 15_000);
    piece(&mut s, 0, 1);
    piece(&mut s, 0, 0);
    seeds.push(s.take());

    // seed-5: incomplete datagrams of both families time out with fragment
    // zero received, and are answered; one without fragment zero is not.
    header(&mut s, &[], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(2);
    datagram(&mut s, false, 1, 1, 0, 2000, &[1600]);
    datagram(&mut s, true, 2, 1, 1, 2000, &[200]);
    datagram(&mut s, false, 3, 2, 2, 300, &[64]);
    piece(&mut s, 0, 0);
    piece(&mut s, 1, 0);
    piece(&mut s, 2, 1);
    wait(&mut s, 0, 7500);
    wait(&mut s, 0, 7500);
    seeds.push(s.take());

    // seed-6: the last fragment arrives exactly at the deadline, and
    // completes nothing; a fragment past 65,535 bytes kills a datagram.
    header(&mut s, &[], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(1);
    datagram(&mut s, true, 1, 1, 0, 200, &[64]);
    datagram(&mut s, false, 2, 3, 0, 200, &[64]);
    piece(&mut s, 0, 0);
    s.u8(7).u16(0).u8(0);
    wait(&mut s, 0, 14_999);
    s.u8(7).u16(0).u8(4);
    piece(&mut s, 0, 1);
    piece(&mut s, 1, 0);
    rogue(&mut s, 1, 8191, 200, false, None);
    piece(&mut s, 1, 1);
    seeds.push(s.take());

    // seed-7: a fragment with "more fragments" that reaches the length a
    // last fragment set; a last fragment that disagrees; an empty one and
    // one not a multiple of 8; a datagram in one fragment of each family.
    header(&mut s, &[], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(2);
    datagram(&mut s, false, 1, 1, 0, 200, &[64]);
    datagram(&mut s, true, 1, 1, 0, 200, &[64]);
    datagram(&mut s, true, 2, 2, 0, 100, &[]);
    piece(&mut s, 0, 1);
    rogue(&mut s, 0, 28, 8, true, None);
    piece(&mut s, 1, 1);
    rogue(&mut s, 1, 1, 40, false, None);
    rogue(&mut s, 2, 4, 0, false, None);
    rogue(&mut s, 2, 4, 13, true, None);
    piece(&mut s, 2, 0);
    rogue(&mut s, 0, 0, 300, false, None);
    seeds.push(s.take());

    // seed-8: an IPv4 header of 60 bytes followed by fewer bytes than its
    // total length; a built one whose total length is below its header's.
    let mut raw = vec![0x4f, 0, 0, 70, 0, 0, 0, 0, 64, 6];
    raw.extend_from_slice(&[0; 50]);
    header(&mut s, &raw, 10, 0, 0, 0x1fff, 0x0a00_0001, 1, 0xf0);
    s.u8(1).u16(0);
    datagram(&mut s, false, 1, 1, 0, 64, &[]);
    rogue(&mut s, 0, 0, 400, true, None);
    rogue(&mut s, 0, 8190, 15, false, None);
    seeds.push(s.take());

    // seed-9: more than 4 MiB of first fragments.
    header(&mut s, &[], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(3).u16(99).u16(24_000);
    seeds.push(s.take());

    // seed-10: a built header that checks and is a fragment, so it is not
    // a whole datagram.
    header(&mut s, &[], 0, 8, 1, 0x2001, 0x0a00_0003, 0, 0);
    seeds.push(s.take());

    // seed-11: an empty last fragment sets the length; a fragment with
    // "more fragments" ends there, overlapping nothing.
    header(&mut s, &[], 0, 0, 1, 0, 0x0a00_0001, 0, 0);
    s.u8(1).u16(0);
    datagram(&mut s, false, 1, 1, 0, 200, &[]);
    rogue(&mut s, 0, 25, 0, false, None);
    rogue(&mut s, 0, 0, 200, true, None);
    seeds.push(s.take());
    seeds
}

// ---------------------------------------------------------------------------
// The specification as a transition system

/// What the environment does next.
#[derive(Clone, Debug)]
pub enum Choice {
    /// Header bytes, a header built from fields, and that header with one
    /// byte changed, each read by the header readers.
    Headers {
        raw: Vec<u8>,
        built: Vec<u8>,
        changed: Vec<u8>,
    },
    /// The datagrams the steps after cut into fragments.
    Datagrams(Vec<Datagram>),
    /// More first fragments than 4 MiB holds, of `n` datagrams of
    /// `len + 8` bytes, then the last fragments of the newest and oldest.
    Flood { n: usize, len: usize },
    /// A packet taken in.
    Push(Vec<u8>),
    /// Time passes, and the timer runs when it is due.
    Wait(u64),
    /// Time passes, and the timer does not run.
    Pause(u64),
}

/// The reassembly and the specification beside it, and the datagrams the
/// input cuts.
pub struct State {
    headers: bool,
    datagrams: Option<Vec<Datagram>>,
    flooded: bool,
    reassembly: Reassembly,
    rfc: Rfc,
    now: u64,
    steps: usize,
    verdict: Result<(), Why>,
}

/// The most steps after the datagrams.
const STEPS: usize = 48;

/// The key: the specification's buffers, with their deadlines counted
/// from now, the datagrams, and what the reassembly counts and when it
/// next expires, from now.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Seen {
    phase: (bool, bool),
    verdict: Result<(), Why>,
    datagrams: Option<Vec<Datagram>>,
    buffers: Vec<SeenBuffer>,
    counted: usize,
    next: Option<u64>,
}

/// One buffer as the key holds it: its key, whether the first fragment
/// came, the pieces held (offset, bytes, more), the total length once
/// known, the header kept, and the deadline counted from now.
type SeenBuffer = (
    Key,
    bool,
    Vec<(usize, Vec<u8>, bool)>,
    Option<usize>,
    Option<Vec<u8>>,
    u64,
);

/// IPv4 headers and IPv4 and IPv6 reassembly (RFC 791, RFC 1122, RFC 8200,
/// RFC 5722).
pub struct Reassemble;

impl Spec for Reassemble {
    type State = State;
    type Choice = Choice;
    type Key = Seen;

    fn start(&self) -> State {
        State {
            headers: false,
            datagrams: None,
            flooded: false,
            reassembly: Reassembly::default(),
            rfc: Rfc::default(),
            now: 0,
            steps: 0,
            verdict: Ok(()),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if !state.headers {
            let ok = vec![
                0x45, 0, 0, 24, 0, 1, 0x20, 0, 64, 17, 0x66, 0xc9, 10, 0, 0, 1, 10, 0, 0, 2, 0, 0,
                0x30, 0x39,
            ];
            let mut changed = ok.clone();
            changed[12] = 224;
            out.push(Choice::Headers {
                raw: vec![0x46, 0, 0, 20],
                built: ok,
                changed,
            });
            return;
        }
        let Some(datagrams) = &state.datagrams else {
            if !state.flooded {
                let one = |v6: bool, id: u32| Datagram {
                    v6,
                    src: 1,
                    dst: 2,
                    id,
                    protocol: 17,
                    options: if v6 { Vec::new() } else { vec![1; 4] },
                    data: (0..72).map(|i| i as u8).collect(),
                    cuts: vec![0, 32, 64],
                };
                out.push(Choice::Datagrams(vec![
                    one(false, 1),
                    one(true, 1),
                    one(false, 2),
                ]));
                out.push(Choice::Flood { n: 70, len: 64_000 });
            }
            return;
        };
        for d in datagrams {
            for n in 0..d.cuts.len() {
                out.push(Choice::Push(d.piece(n)));
            }
            out.push(Choice::Push(d.fragment(24, 16, true, Some((0, 1)))));
        }
        out.push(Choice::Wait(30_000));
        out.push(Choice::Wait(30_000 - 1));
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        // The headers and the mode read zeros from an input that has ended.
        if !state.headers {
            let raw = input.bytes(80).to_vec();
            let (built, changed) = built_header(input);
            return Some(Choice::Headers {
                raw,
                built,
                changed,
            });
        }
        let Some(datagrams) = &state.datagrams else {
            if state.flooded {
                return None;
            }
            return Some(match input.u8() % 4 {
                3 => {
                    let n = 1 + input.below(100);
                    let len = 40_000 + usize::from(input.u16()) % 25_000 / 8 * 8;
                    Choice::Flood { n, len }
                }
                _ => Choice::Datagrams((0..1 + input.below(3)).map(|_| datagram(input)).collect()),
            });
        };
        if state.steps >= STEPS || input.is_empty() {
            return None;
        }
        let op = input.u8() % 8;
        let d = &datagrams[input.below(datagrams.len())];
        Some(match op {
            0..=4 => Choice::Push(d.piece(input.below(d.cuts.len()))),
            5 => {
                // Any fragment of the datagram: any offset, length and
                // flag, its bytes changed or not.
                let offset = usize::from(input.u16() % 8192) * 8;
                let mut len = usize::from(input.u16()) % 600;
                if offset == 0 {
                    len = len.max(24);
                }
                let more = input.bool();
                let change = input
                    .bool()
                    .then(|| (usize::from(input.u16()), input.u8() | 1));
                Choice::Push(d.fragment(offset, len, more, change))
            }
            6 => Choice::Wait(u64::from(input.u16()) * 4),
            _ => Choice::Pause(u64::from(input.u8())),
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.verdict = match choice {
            Choice::Headers {
                raw,
                built,
                changed,
            } => {
                state.headers = true;
                headers(&raw)
                    .and_then(|()| headers(&built))
                    .and_then(|()| headers(&changed))
            }
            Choice::Datagrams(d) => {
                state.datagrams = Some(d);
                Ok(())
            }
            Choice::Flood { n, len } => {
                state.flooded = true;
                flood(n, len)
            }
            Choice::Push(packet) => {
                state.steps += 1;
                push(&mut state.reassembly, &mut state.rfc, packet, state.now)
            }
            Choice::Wait(ms) => {
                state.steps += 1;
                state.now += ms;
                wait(&mut state.reassembly, &mut state.rfc, state.now)
            }
            Choice::Pause(ms) => {
                state.steps += 1;
                state.now += ms;
                Ok(())
            }
        };
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.verdict.clone()
    }

    fn key(&self, state: &State) -> Seen {
        let now = state.now;
        Seen {
            phase: (state.headers, state.flooded),
            verdict: state.verdict.clone(),
            datagrams: state.datagrams.clone(),
            buffers: state
                .rfc
                .buffers
                .iter()
                .map(|(k, b)| {
                    let pieces = b
                        .pieces
                        .iter()
                        .map(|p| (p.offset, p.data.clone(), p.more))
                        .collect();
                    (
                        *k,
                        b.dead,
                        pieces,
                        b.total,
                        b.first.clone(),
                        b.deadline.saturating_sub(now),
                    )
                })
                .collect(),
            counted: state.reassembly.counted(),
            next: state
                .reassembly
                .next_expiry()
                .map(|t| (t.since_start().as_millis() as u64).saturating_sub(now)),
        }
    }

    /// Every choice is the environment acting, so each moves the
    /// explorer's clock: a cycle of choices is the environment repeating
    /// itself, not the code spinning. The count is not in the key.
    fn clock(&self, state: &State) -> u64 {
        state.steps as u64
    }
}

pub fn run(data: &[u8]) {
    spec::run(&Reassemble, data);
}
