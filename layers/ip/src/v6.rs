//! IPv6 (RFC 8200, RFC 4291) and `ICMPv6` (RFC 4443).

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_core::layer::Arrival;
use fictionet_interface_datagrams::{Datagram, Errored, Specific, Up, Upward};
use fictionet_interface_packets::{LinkCast, Taken};

use crate::reasm::{HEAD, Key, Overlaps, Placed, Reasm, Version, ecn_of};
use crate::v4::{Error, slot_for};
use crate::{Above, Host, Ip, Memory, Refused};

/// The fixed header.
pub const HEADER: usize = 40;
/// `ICMPv6`'s next-header value.
const ICMP6: u8 = 58;
/// Hop-by-Hop Options.
const HOP_BY_HOP: u8 = 0;
/// Routing.
const ROUTING: u8 = 43;
/// Fragment.
const FRAGMENT: u8 = 44;
/// Destination Options.
const DESTINATION: u8 = 60;
/// No Next Header.
const NO_NEXT: u8 = 59;
/// The minimum IPv6 MTU (RFC 8200 section 5), which no `ICMPv6` error
/// exceeds (RFC 4443 section 2.4 (c)).
const MTU_MIN: usize = 1280;
/// The reassembly timeout, in milliseconds (RFC 8200 section 4.5:
/// "within 60 seconds of the reception of the first-arriving fragment").
const REASSEMBLY_MS: u64 = 60_000;

/// Big-endian 16 bits at `at`.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((b[at] as u16) << 8) | (b[at + 1] as u16)
}

/// Big-endian 32 bits at `at`.
const fn be32(b: &[u8], at: usize) -> u32 {
    ((b[at] as u32) << 24)
        | ((b[at + 1] as u32) << 16)
        | ((b[at + 2] as u32) << 8)
        | (b[at + 3] as u32)
}

/// Big-endian 64 bits at `at`.
#[inline]
const fn be64(b: &[u8], at: usize) -> u64 {
    u64::from_be_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
}

/// Big-endian 128 bits at `at`.
#[inline]
const fn be128(b: &[u8], at: usize) -> u128 {
    ((be64(b, at) as u128) << 64) | (be64(b, at + 8) as u128)
}

/// The octet at `at`, or zero past the end.
const fn byte_at(b: &[u8], at: usize) -> u8 {
    if at < b.len() { b[at] } else { 0 }
}

/// What an IPv6 header and its extension headers say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct V6 {
    /// Where the upper-layer header (or the Fragment header) starts.
    pub start: usize,
    /// Where the packet ends (forty octets and the Payload Length).
    pub end: usize,
    /// The upper-layer protocol, or the Fragment header's 44.
    pub protocol: u8,
    /// Where the Next Header field naming `protocol` lies.
    pub field: usize,
    /// Source Address.
    pub source: u128,
    /// Destination Address.
    pub destination: u128,
}

/// A Parameter Problem the packet earns (RFC 4443 section 3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Problem {
    /// The code.
    pub code: u8,
    /// The pointer: the offset of the octet at fault.
    pub pointer: u32,
    /// Whether it goes even for a multicast destination or a link
    /// multicast or broadcast: an option of action 10 (RFC 8200 section
    /// 4.2, RFC 4443 section 2.4 (e.3)).
    pub group: bool,
}

/// What the walk over a packet's headers found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub enum Walked {
    /// The upper-layer header, or a Fragment header.
    Packet(V6),
    /// The packet is discarded, with no message.
    Discard,
    /// The packet is discarded, and earns a Parameter Problem.
    Problem(Problem),
}

/// The solicited-node multicast address of `address` (RFC 4291 section
/// 2.7.1).
#[must_use]
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0x00ff_ffff)
}

impl<M: Memory> Host<M> {
    /// Whether `destination` is this node: one of its addresses, the
    /// all-nodes group, or the solicited-node group of one of them (RFC
    /// 4291 section 2.8).
    #[must_use]
    pub fn for_us6(&self, destination: u128) -> bool {
        if destination == 0xff02_0000_0000_0000_0000_0000_0000_0001 {
            return true;
        }
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            let address = addresses[at].address;
            if (address == destination) | (solicited_node(address) == destination) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether `address` is one of this node's unicast addresses.
    #[must_use]
    pub fn own6(&self, address: u128) -> bool {
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            if addresses[at].address == address {
                return true;
            }
            at += 1;
        }
        false
    }
}

/// The header of `p` and its extension headers, walked to the upper-layer
/// header or a Fragment header (RFC 8200 section 4).
///
/// The packet is discarded when too short, not version 6, or its Payload
/// Length is past the packet (a jumbogram, zero, is not taken).
#[inline]
#[must_use]
pub const fn walk(p: &[u8]) -> Walked {
    if p.len() < HEADER {
        return Walked::Discard;
    }
    if p[0] >> 4 != 6 {
        return Walked::Discard;
    }
    let payload = be16(p, 4) as usize;
    if (payload == 0) | (HEADER + payload > p.len()) {
        return Walked::Discard;
    }
    let next = p[6];
    if (next != HOP_BY_HOP) & (next != ROUTING) & (next != DESTINATION) {
        return Walked::Packet(V6 {
            start: HEADER,
            end: HEADER + payload,
            protocol: next,
            field: 6,
            source: be128(p, 8),
            destination: be128(p, 24),
        });
    }
    walk_from(p, HEADER + payload, next, HEADER, 6, true)
}

/// The walk from the header `next` at `at`, named by the Next Header
/// field at `field`, in a packet ending at `end`; `first` when it follows
/// the IPv6 header.
#[cold]
#[inline(never)]
const fn walk_from(p: &[u8], end: usize, next: u8, at: usize, field: usize, first: bool) -> Walked {
    let mut next = next;
    let mut at = at;
    let mut field = field;
    let mut first = first;
    let mut going = Ext::Next { next, at, field };
    while let Ext::Next {
        next: n,
        at: a,
        field: f,
    } = going
    {
        next = n;
        at = a;
        field = f;
        going = extension(p, end, next, at, field, first);
        first = false;
    }
    match going {
        Ext::End => Walked::Packet(V6 {
            start: at,
            end,
            protocol: next,
            field,
            source: be128(p, 8),
            destination: be128(p, 24),
        }),
        Ext::Problem(problem) => Walked::Problem(problem),
        _ => Walked::Discard,
    }
}

/// One step of the walk over the extension headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ext {
    /// The next header is `next`, at `at`, named by the field at `field`.
    Next {
        /// Its type.
        next: u8,
        /// Where it starts.
        at: usize,
        /// Where the Next Header field naming it lies.
        field: usize,
    },
    /// The upper-layer header (or a Fragment header) is reached.
    End,
    /// The packet is discarded.
    Bad,
    /// The packet is discarded, and earns a Parameter Problem.
    Problem(Problem),
}

/// The extension header `next` at `at`, in a packet ending at `end`: the
/// header after it, the end of the walk, or the discard of the packet
/// (RFC 8200 section 4).
const fn extension(p: &[u8], end: usize, next: u8, at: usize, field: usize, first: bool) -> Ext {
    if next == HOP_BY_HOP {
        // RFC 8200 section 4: the Hop-by-Hop Options header is "restricted
        // to appear immediately after an IPv6 header only"; elsewhere its
        // value is an unrecognized Next Header (RFC 4443 section 3.4,
        // code 1).
        if !first {
            return Ext::Problem(Problem {
                code: 1,
                pointer: field as u32,
                group: false,
            });
        }
    } else if (next != DESTINATION) & (next != ROUTING) {
        return Ext::End;
    }
    if at + 8 > end {
        return Ext::Bad;
    }
    let length = 8 + 8 * (p[at + 1] as usize);
    if at + length > end {
        return Ext::Bad;
    }
    if next == ROUTING {
        // RFC 8200 section 4.4: this node recognizes no Routing Type; one
        // with Segments Left nonzero is discarded with a Parameter
        // Problem, code 0, "pointing to the unrecognized Routing Type".
        if p[at + 3] != 0 {
            return Ext::Problem(Problem {
                code: 0,
                pointer: (at + 2) as u32,
                group: false,
            });
        }
    } else {
        match options(p, at + 2, at + length) {
            Ext::End => {}
            other => return other,
        }
    }
    Ext::Next {
        next: p[at],
        at: at + length,
        field: at,
    }
}

/// The options of an options header, `p[from..to]`, by RFC 8200 section
/// 4.2: Pad1 and `PadN` skipped, and an option this node does not
/// recognize (it recognizes none other) acted on by the two high bits of
/// its type: 00 skipped; 01 the packet discarded; 10 discarded with a
/// Parameter Problem, code 2, pointing to the option's type, "regardless
/// of whether or not the packet's Destination Address was a multicast
/// address"; 11 the same, "only if the packet's Destination Address was
/// not a multicast address". `End` when every option is skipped.
const fn options(p: &[u8], from: usize, to: usize) -> Ext {
    let mut at = from;
    while at < to {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if at + 1 >= to {
                return Ext::Bad;
            }
            let action = kind >> 6;
            if (kind != 1) & (action != 0) {
                return option_action(action, at);
            }
            at += 2 + p[at + 1] as usize;
        }
    }
    if at == to { Ext::End } else { Ext::Bad }
}

/// The step for an option at `at` this node does not recognize, of action
/// `action` (not 00).
const fn option_action(action: u8, at: usize) -> Ext {
    if action == 1 {
        return Ext::Bad;
    }
    Ext::Problem(Problem {
        code: 2,
        pointer: at as u32,
        group: action == 2,
    })
}

/// Whether `source` may be a packet's source: not a multicast address (RFC
/// 4291 section 2.7).
const fn source_ok(source: u128) -> bool {
    source >> 120 != 0xff
}

/// Whether `address` is a multicast address (RFC 4291 section 2.7).
const fn multicast(address: u128) -> bool {
    address >> 120 == 0xff
}

/// An IPv6 packet from the link, its frame addressed as `link`: its
/// headers walked, a fragment reassembled, the whole packet handed up with
/// IP's facts about it (`interfaces/datagrams`' `Datagram`, its octets
/// read in place), `ICMPv6` answered here.
#[cold]
#[inline(never)]
pub fn arrive<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    match walk(p) {
        Walked::Packet(h) => {
            if !source_ok(h.source) {
                return Arrival::Done;
            }
            if !ip.host.for_us6(h.destination) {
                return Arrival::Done;
            }
            if h.protocol == FRAGMENT {
                return fragment(ip, now, link, p);
            }
            deliver(&mut ip.host, now, &h, link, false, p)
        }
        Walked::Problem(problem) => {
            if source_ok(be128(p, 8)) && ip.host.for_us6(be128(p, 24)) {
                parameter(&mut ip.host, now, link, p, problem);
            }
            Arrival::Done
        }
        Walked::Discard => Arrival::Done,
    }
}

/// A whole packet `d` for this node: `ICMPv6` answered here, an `ICMPv6`
/// error handed to the transport it quotes, anything else handed up.
// Called by the datagram path and by reassembly: inlined into both, so
// the datagram path is one body.
#[inline(always)]
fn deliver<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    h: &V6,
    link: LinkCast,
    fragments: bool,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    if h.protocol == NO_NEXT {
        return Arrival::Done;
    }
    if h.protocol == FRAGMENT {
        return Arrival::Done;
    }
    if h.protocol == ICMP6 {
        return icmp(host, now, fragments, d);
    }
    Arrival::Up(transport(h, link, d))
}

/// The record of a packet `d` for a transport: the packet, its payload at
/// `h.start..h.end`, with IP's facts about it.
fn transport<'a>(h: &V6, link: LinkCast, d: &'a [u8]) -> Above<'a> {
    let group = multicast(h.destination);
    let unicast = matches!(link, LinkCast::Unicast);
    let packet = &d[..h.end];
    Up::Upward(Upward::Transport {
        protocol: h.protocol,
        d: Datagram {
            packet,
            start: h.start as u32,
            end: h.end as u32,
            specific: Specific::Destination,
            link,
            reply_allowed: !group & unicast,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        },
    })
}

/// The `ICMPv6` checksum of `message` from `source` to `destination` (RFC
/// 4443 section 2.3): the pseudo-header of RFC 8200 section 8.1 and the
/// message, its checksum field as it is.
fn checksum6(source: u128, destination: u128, message: &[u8]) -> u16 {
    let mut pseudo = [0u8; 40];
    pseudo[..16].copy_from_slice(&source.to_be_bytes());
    pseudo[16..32].copy_from_slice(&destination.to_be_bytes());
    pseudo[32..36].copy_from_slice(&(message.len() as u32).to_be_bytes());
    pseudo[39] = ICMP6;
    let mut sum = Internet::new();
    let _ = sum.run(&pseudo);
    let _ = sum.run(message);
    sum.value()
}

/// An `ICMPv6` message to this node, checked (RFC 4443 section 2.3): an
/// Echo Request to a unicast address answered, an error handed to the
/// transport whose packet it quotes (RFC 4443 section 2.4 (a)), anything
/// else dropped.
// Off the datagram path: kept out of line so `deliver` stays small enough
// to inline wherever it is called.
#[inline(never)]
fn icmp<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    fragments: bool,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Walked again here rather than handed over: the datagram path keeps
    // its walk in registers.
    let Walked::Packet(h) = walk(d) else {
        return Arrival::Done;
    };
    let message = &d[h.start..h.end];
    if message.len() < 8 {
        return Arrival::Done;
    }
    if checksum6(h.source, h.destination, message) != 0 {
        return Arrival::Done;
    }
    let _ = now;
    let kind = message[0];
    if kind == 128 {
        if (message[1] == 0) & !multicast(h.destination) {
            echo(host, &h, d);
        }
        return Arrival::Done;
    }
    // Destination Unreachable, Packet Too Big, Time Exceeded and Parameter
    // Problem go to the transport (RFC 4443 sections 3.1 to 3.4, 2.4 (a)).
    if (kind == 0) | (kind > 4) {
        return Arrival::Done;
    }
    match quoted(&h, fragments, d) {
        Some(e) => Arrival::Up(e),
        None => Arrival::Done,
    }
}

/// An `ICMPv6` error `message` in the packet `h` describes: the quoted
/// packet's upper-layer octets go up to its transport, read in place,
/// with its addresses and protocol; dropped when the quote does not reach
/// an upper-layer header (RFC 4443 section 2.4 (d): "In cases where it is
/// not possible to retrieve the upper-layer protocol type from the `ICMPv6`
/// message, the `ICMPv6` message is silently dropped").
fn quoted<'a>(h: &V6, fragments: bool, d: &'a [u8]) -> Option<Above<'a>> {
    let q = &d[h.start + 8..h.end];
    if q.len() < HEADER {
        return None;
    }
    if q[0] >> 4 != 6 {
        return None;
    }
    let mut next = q[6];
    let mut at = HEADER;
    let mut going = Quote::Next { next, at };
    while let Quote::Next { next: n, at: a } = going {
        next = n;
        at = a;
        going = quote_step(q, next, at);
    }
    if matches!(going, Quote::Lost) {
        return None;
    }
    Some(Up::Upward(Upward::Error {
        protocol: next,
        e: Errored {
            packet: &d[..h.end],
            start: h.start as u32,
            upper: (h.start + 8 + at) as u32,
            end: h.end as u32,
            protocol: next,
            hop_limit: d[7],
            fragment_header: fragments,
            specific: Specific::Destination,
        },
    }))
}

/// One step of the walk over a quoted packet's headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Quote {
    /// The next header is `next`, at `at`.
    Next {
        /// Its type.
        next: u8,
        /// Where it starts.
        at: usize,
    },
    /// The upper-layer header is reached.
    Upper,
    /// The quote ends first, or holds a fragment other than the first.
    Lost,
}

/// The header `next` at `at` of the quoted packet `q`: past an extension
/// header (and a first fragment's Fragment header) to the next, or the
/// upper-layer header reached.
const fn quote_step(q: &[u8], next: u8, at: usize) -> Quote {
    let extension =
        (next == HOP_BY_HOP) | (next == ROUTING) | (next == DESTINATION) | (next == FRAGMENT);
    if !extension {
        return if at > q.len() {
            Quote::Lost
        } else {
            Quote::Upper
        };
    }
    if at + 8 > q.len() {
        return Quote::Lost;
    }
    if next == FRAGMENT {
        if (be16(q, at + 2) & 0xfff8) != 0 {
            return Quote::Lost;
        }
        return Quote::Next {
            next: q[at],
            at: at + 8,
        };
    }
    Quote::Next {
        next: q[at],
        at: at + 8 + 8 * (q[at + 1] as usize),
    }
}

/// An Echo Request to this node, answered with an Echo Reply of the same
/// identifier, sequence number and data (RFC 4443 section 4.2).
fn echo<M: Memory>(host: &mut Host<M>, h: &V6, p: &[u8]) {
    let message = &p[h.start..h.end];
    let length = HEADER + message.len();
    let Some(hop) = host.next_hop6(h.source) else {
        return;
    };
    let hops = host.config.hop_limit;
    let Some(place) = host.icmp.slot() else {
        return;
    };
    if length > place.len() {
        return;
    }
    let out = &mut place[..length];
    out[HEADER..].copy_from_slice(message);
    out[HEADER] = 129;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    let sum = checksum6(h.destination, h.source, &out[HEADER..]);
    out[HEADER + 2..HEADER + 4].copy_from_slice(&sum.to_be_bytes());
    write_header(out, ICMP6, hops, h.destination, h.source);
    host.icmp.push(length, hop);
}

/// A fragment `p` of a packet to this node (RFC 8200 section 4.5), its
/// Fragment header at `h.start`.
#[cold]
#[inline(never)]
fn fragment<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    cast: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Walked again here rather than handed over: the datagram path keeps
    // its walk in registers.
    let Walked::Packet(h) = walk(p) else {
        return Arrival::Done;
    };
    let at = h.start;
    if at + 8 > h.end {
        return Arrival::Done;
    }
    let next = p[at];
    let word = be16(p, at + 2);
    let start = ((word >> 3) as usize) * 8;
    let more = (word & 1) != 0;
    // RFC 6946 section 4: an atomic fragment is processed in isolation:
    // its packet goes on from the header after the Fragment header.
    if (start == 0) & !more {
        return match walk_from(p, h.end, next, at + 8, at, false) {
            Walked::Packet(inner) => deliver(&mut ip.host, now, &inner, cast, false, p),
            Walked::Problem(problem) => {
                parameter(&mut ip.host, now, cast, p, problem);
                Arrival::Done
            }
            Walked::Discard => Arrival::Done,
        };
    }
    match fragment_problem(p, &h, start, more, next) {
        Some(problem) => {
            parameter(&mut ip.host, now, cast, p, problem);
            Arrival::Done
        }
        None => gather(ip, now, cast, p, &h),
    }
}

/// The Parameter Problem a fragment earns before it is queued (RFC 8200
/// section 4.5), or `None`: a fragment with M set whose length is not a
/// multiple of eight ("code 0 ... pointing to the Payload Length field");
/// one that would make the reassembled Payload Length exceed 65,535
/// ("code 0 ... pointing to the Fragment Offset field"); a first fragment
/// without all headers through the upper-layer header ("code 3 ... with
/// the Pointer field set to zero"; RFC 7112 section 5).
const fn fragment_problem(p: &[u8], h: &V6, start: usize, more: bool, next: u8) -> Option<Problem> {
    let at = h.start;
    let length = h.end - at - 8;
    if more & !length.is_multiple_of(8) {
        return Some(Problem {
            code: 0,
            pointer: 4,
            group: false,
        });
    }
    if (at - HEADER) + start + length > 65_535 {
        return Some(Problem {
            code: 0,
            pointer: (at + 2) as u32,
            group: false,
        });
    }
    if (start == 0) & !headers_included(p, h.end, next, at + 8) {
        return Some(Problem {
            code: 3,
            pointer: 0,
            group: false,
        });
    }
    None
}

/// Whether the first fragment, ending at `limit`, holds every header from
/// `next` at `at` through the upper-layer header (RFC 7112 section 5, RFC
/// 8200 section 4.5).
const fn headers_included(p: &[u8], limit: usize, next: u8, at: usize) -> bool {
    let mut next = next;
    let mut at = at;
    let mut fuel = limit;
    while fuel > 0 {
        fuel -= 1;
        if next == NO_NEXT {
            return at <= limit;
        }
        let extension = (next == HOP_BY_HOP)
            | (next == ROUTING)
            | (next == DESTINATION)
            | (next == FRAGMENT)
            | (next == 51);
        if !extension {
            return at + upper_size(p, next, at) <= limit;
        }
        if at + 2 > limit {
            return false;
        }
        let size = extension_size(next, p[at + 1]);
        if at + size > limit {
            return false;
        }
        next = p[at];
        at += size;
    }
    false
}

/// The size of the extension header `next` whose length octet is
/// `length`: eight for a Fragment header, `(length + 2) * 4` for an
/// Authentication Header (RFC 4302 section 2.2), `(length + 1) * 8`
/// otherwise (RFC 8200 section 4).
const fn extension_size(next: u8, length: u8) -> usize {
    if next == FRAGMENT {
        8
    } else if next == 51 {
        (length as usize + 2) * 4
    } else {
        (length as usize + 1) * 8
    }
}

/// The size of the upper-layer header `next` at `at` (`upperHeaderSize`
/// in `rfc/ip`): TCP's data offset (at least twenty), eight for UDP and
/// ESP, eight for an `ICMPv6` error or echo and four for other `ICMPv6`
/// messages, IPv4's IHL, forty for IPv6, else one.
const fn upper_size(p: &[u8], next: u8, at: usize) -> usize {
    match next {
        6 => {
            let offset = 4 * (byte_at(p, at + 12) / 16) as usize;
            if offset > 20 { offset } else { 20 }
        }
        17 | 50 => 8,
        58 => match byte_at(p, at) {
            1 | 2 | 3 | 4 | 128 | 129 => 8,
            _ => 4,
        },
        4 => {
            let ihl = 4 * (byte_at(p, at) % 16) as usize;
            if ihl > 20 { ihl } else { 20 }
        }
        41 => 40,
        _ => 1,
    }
}

/// A fragment that passed its checks, placed in the slot of its key (RFC
/// 8200 section 4.5); the packet it completes handed up from the slot.
fn gather<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    cast: LinkCast,
    p: &[u8],
    h: &V6,
) -> Arrival<Above<'a>, Taken> {
    let at_f = h.start;
    let word = be16(p, at_f + 2);
    let start = ((word >> 3) as usize) * 8;
    let more = (word & 1) != 0;
    let data = &p[at_f + 8..h.end];
    let end = start + data.len();
    if (at_f > HEAD) | (end > ip.reasm.data_max) {
        return Arrival::Done;
    }
    let key = Key {
        version: Version::V6,
        source: h.source,
        destination: h.destination,
        protocol: 0,
        id: be32(p, at_f + 4),
    };
    let at = slot_for(&mut ip.reasm, &key, now, REASSEMBLY_MS);
    if at == ip.reasm.count {
        return Arrival::Done;
    }
    // RFC 8200 section 4.5: the fragments agree on one end; RFC 3168
    // section 5.3: no CE with Not-ECT; RFC 5722: no overlap. Overlapping
    // fragments abandon the packet, and no message is sent.
    if !ip.reasm.ends(at, end, more) {
        ip.reasm.abandon(at);
        return Arrival::Done;
    }
    if !ip.reasm.mark_ecn(at, (p[1] >> 4) & 3) {
        ip.reasm.abandon(at);
        return Arrival::Done;
    }
    if matches!(
        ip.reasm.place(at, start, data, Overlaps::Refused),
        Placed::Overlap
    ) {
        ip.reasm.abandon(at);
        return Arrival::Done;
    }
    if start == 0 {
        ip.reasm.keep_headers(at, &p[..at_f]);
        let slot = &mut ip.reasm.slots.as_mut()[at];
        slot.next = p[at_f];
        slot.field = h.field;
        slot.zero = data.len();
        slot.cast = cast;
    }
    if !ip.reasm.complete(at) {
        return Arrival::Done;
    }
    reassembled(ip, now, at)
}

/// The packet slot `at` completed: the offset-zero fragment's headers with
/// its Fragment header's Next Header in the field that named the Fragment
/// header, the Payload Length "computed from the length of the
/// Per-Fragment headers and the length and offset of the last fragment",
/// and RFC 3168 section 5.3's ECN (RFC 8200 section 4.5); then handled as
/// a packet that came whole.
fn reassembled<'a, M: Memory>(ip: &mut Ip<M>, now: u64, at: usize) -> Arrival<Above<'a>, Taken> {
    let slot = ip.reasm.slot(at);
    let unit = ip.reasm.unit_mut(at);
    unit[slot.field] = slot.next;
    let payload = (unit.len() - HEADER) as u16;
    unit[4..6].copy_from_slice(&payload.to_be_bytes());
    let code = ecn_of(slot.ecn, (unit[1] >> 4) & 3);
    unit[1] = (unit[1] & 0xcf) | (code << 4);
    if held(slot.cast, ip.reasm.unit(at)).is_some() {
        ip.reasm.hold(at);
        return Arrival::Held;
    }
    // Not for a transport: an option problem is answered, an Echo Request
    // answered as `deliver` answers one that came whole, anything else
    // dropped.
    match walk(ip.reasm.unit(at)) {
        Walked::Packet(h) => {
            if h.protocol == ICMP6 {
                echo_whole(&mut ip.host, &h, ip.reasm.unit(at));
            }
        }
        Walked::Problem(problem) => {
            parameter(&mut ip.host, now, slot.cast, ip.reasm.unit(at), problem);
        }
        Walked::Discard => {}
    }
    ip.reasm.free(at);
    Arrival::Done
}

/// An Echo Request `d` to this node, its headers `h`, answered as `icmp`
/// answers one: its message checked, then the Echo Reply owed.
fn echo_whole<M: Memory>(host: &mut Host<M>, h: &V6, d: &[u8]) {
    let message = &d[h.start..h.end];
    if message.len() < 8 {
        return;
    }
    if checksum6(h.source, h.destination, message) != 0 {
        return;
    }
    if (message[0] == 128) & (message[1] == 0) & !multicast(h.destination) {
        echo(host, h, d);
    }
}

/// The record of the packet reassembly completed, `unit`, its octets in
/// IP's reassembly memory, its first fragment's frame addressed as `cast`:
/// what `deliver` handed up when it completed (`reassembled`), read again.
/// An Echo Request is answered when it completes and goes no further, so
/// what is read here is a packet for a transport or an `ICMPv6` error.
#[cold]
#[inline(never)]
pub fn held(cast: LinkCast, unit: &[u8]) -> Option<Above<'_>> {
    let Walked::Packet(h) = walk(unit) else {
        return None;
    };
    if (h.protocol == NO_NEXT) | (h.protocol == FRAGMENT) {
        return None;
    }
    if h.protocol != ICMP6 {
        return Some(transport(&h, cast, unit));
    }
    let message = &unit[h.start..h.end];
    if message.len() < 8 {
        return None;
    }
    if checksum6(h.source, h.destination, message) != 0 {
        return None;
    }
    let kind = message[0];
    if (kind == 0) | (kind > 4) {
        return None;
    }
    quoted(&h, true, unit)
}

/// Reassembly of slot `at` timed out with its first fragment in hand: Time
/// Exceeded, code 1, to that fragment's source, quoting it (RFC 8200
/// section 4.5: "an ICMP Time Exceeded -- Fragment Reassembly Time
/// Exceeded message should be sent to the source of that fragment").
#[cold]
#[inline(never)]
pub fn timed_out<M: Memory>(host: &mut Host<M>, gathered: &Reasm<M>, at: usize, now: u64) {
    let slot = gathered.slot(at);
    let unit = gathered.unit(at);
    let mut header = [0u8; 8];
    header[0] = slot.next;
    header[3] = 1;
    header[4..8].copy_from_slice(&slot.key.id.to_be_bytes());
    let error = Error {
        kind: 3,
        code: 1,
        rest: 0,
    };
    let invoking = &unit[..slot.head];
    let tail = &unit[slot.head..slot.head + slot.zero];
    let quiet = Report6 {
        error,
        group: false,
    };
    report(host, now, slot.cast, invoking, &header, tail, quiet);
}

/// A transport refused the packet `p`, which came as `cast`: Destination
/// Unreachable, code 4 (port) for a transport's refusal, or Parameter
/// Problem, code 1 (unrecognized Next Header) pointing to the Next Header
/// field that named it, when no transport takes it (RFC 4443 sections 3.1
/// and 3.4, RFC 8200 section 4).
#[cold]
#[inline(never)]
pub fn refused<M: Memory>(host: &mut Host<M>, now: u64, cast: LinkCast, p: &[u8], why: Refused) {
    let Walked::Packet(h) = walk(p) else {
        return;
    };
    if h.protocol == ICMP6 {
        return;
    }
    let error = match why {
        Refused::Protocol => Error {
            kind: 4,
            code: 1,
            rest: h.field as u32,
        },
        Refused::Port => Error {
            kind: 1,
            code: 4,
            rest: 0,
        },
    };
    let report6 = Report6 {
        error,
        group: false,
    };
    report(host, now, cast, &p[..h.end], &[], &[], report6);
}

/// A Parameter Problem `problem` about the packet `p`, which came as
/// `cast`.
fn parameter<M: Memory>(host: &mut Host<M>, now: u64, cast: LinkCast, p: &[u8], problem: Problem) {
    let end = HEADER + be16(p, 4) as usize;
    let error = Error {
        kind: 4,
        code: problem.code,
        rest: problem.pointer,
    };
    let report6 = Report6 {
        error,
        group: problem.group,
    };
    report(host, now, cast, &p[..end], &[], &[], report6);
}

/// An `ICMPv6` error to send, and whether it goes for a packet to a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report6 {
    /// The error.
    pub error: Error,
    /// Whether it goes even for a multicast destination or a link
    /// multicast or broadcast (RFC 4443 section 2.4 (e.3)).
    pub group: bool,
}

/// The `ICMPv6` error `report.error` about the invoking packet, quoted
/// from `head` (the IPv6 header on), then `middle` and `tail`, which came
/// as `cast`, to its source; unless RFC 4443 section 2.4 (e) forbids it ("An
/// `ICMPv6` error message MUST NOT be originated as a result of receiving
/// ... (e.3) A packet destined to an IPv6 multicast address ... (e.4) A
/// packet sent as a link-layer multicast ... (e.5) A packet sent as a
/// link-layer broadcast ... (e.6) A packet whose source address does not
/// uniquely identify a single node"; `group` the exception for an option
/// of action 10), or the rate limit holds it back (section 2.4 (f)).
fn report<M: Memory>(
    host: &mut Host<M>,
    now: u64,
    cast: LinkCast,
    head: &[u8],
    middle: &[u8],
    tail: &[u8],
    report: Report6,
) {
    let p = head;
    let source = be128(p, 8);
    let destination = be128(p, 24);
    if (source == 0) | multicast(source) {
        return;
    }
    let to_group = multicast(destination) | !matches!(cast, LinkCast::Unicast);
    if to_group & !report.group {
        return;
    }
    let from = if host.own6(destination) {
        destination
    } else if host.v6_len > 0 {
        host.v6.as_ref()[0].address
    } else {
        return;
    };
    if !host.limit.take(now) {
        return;
    }
    send(host, (source, from), head, middle, tail, report.error);
}

/// Writes the `ICMPv6` error `error` to `ends.0` from `ends.1`, quoting as much
/// of the invoking packet as keeps the message within the minimum MTU (RFC
/// 4443 section 2.4 (c)).
fn send<M: Memory>(
    host: &mut Host<M>,
    ends: (u128, u128),
    head: &[u8],
    middle: &[u8],
    tail: &[u8],
    error: Error,
) {
    let (to, from) = ends;
    let room = MTU_MIN - HEADER - 8;
    let whole = head.len() + middle.len() + tail.len();
    let quoted = if whole < room { whole } else { room };
    let length = HEADER + 8 + quoted;
    let Some(hop) = host.next_hop6(to) else {
        return;
    };
    let hops = host.config.hop_limit;
    let Some(place) = host.icmp.slot() else {
        return;
    };
    if length > place.len() {
        return;
    }
    let out = &mut place[..length];
    out[HEADER] = error.kind;
    out[HEADER + 1] = error.code;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    out[HEADER + 4..HEADER + 8].copy_from_slice(&error.rest.to_be_bytes());
    let at = copy_run(out, HEADER + 8, head);
    let at = copy_run(out, at, middle);
    let _ = copy_run(out, at, tail);
    let sum = checksum6(from, to, &out[HEADER..]);
    out[HEADER + 2..HEADER + 4].copy_from_slice(&sum.to_be_bytes());
    write_header(out, ICMP6, hops, from, to);
    host.icmp.push(length, hop);
}

/// Copies as much of `run` into `out` from `at` as fits; where the next
/// run goes.
fn copy_run(out: &mut [u8], at: usize, run: &[u8]) -> usize {
    let room = out.len() - at;
    let n = if run.len() < room { run.len() } else { room };
    out[at..at + n].copy_from_slice(&run[..n]);
    at + n
}

/// Writes the forty-octet header into the front of `out`, a packet of
/// `out.len()` octets: version 6, no traffic class or flow label, Payload
/// Length, `next`, `hops` and the addresses (RFC 8200 section 3).
#[inline]
pub fn write_header(out: &mut [u8], next: u8, hops: u8, source: u128, destination: u128) {
    let payload = (out.len() - HEADER) as u16;
    let first = 0x6000_0000_0000_0000u64
        | (u64::from(payload) << 16)
        | (u64::from(next) << 8)
        | u64::from(hops);
    out[0..8].copy_from_slice(&first.to_be_bytes());
    out[8..24].copy_from_slice(&source.to_be_bytes());
    out[24..40].copy_from_slice(&destination.to_be_bytes());
}
