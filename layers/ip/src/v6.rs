//! IPv6 (RFC 8200, RFC 4291) and `ICMPv6` (RFC 4443).

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_core::layer::{Arrival, PairRefusal, Range};
use fictionet_interface_datagrams::{Datagram, PortUnreachable, Specific, Up, Upward};
use fictionet_interface_packets::{LinkCast, Taken};

use crate::{Above, Ip};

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

/// Big-endian 16 bits at `at`.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((b[at] as u16) << 8) | (b[at + 1] as u16)
}

/// Big-endian 128 bits at `at`.
const fn be128(b: &[u8], at: usize) -> u128 {
    let mut value = 0u128;
    let mut i = 0;
    while i < 16 {
        value = (value << 8) | (b[at + i] as u128);
        i += 1;
    }
    value
}

/// What an IPv6 header and its extension headers say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V6 {
    /// Where the upper-layer header starts.
    pub start: usize,
    /// Where the packet ends (forty octets and the Payload Length).
    pub end: usize,
    /// The upper-layer protocol.
    pub protocol: u8,
    /// Source Address.
    pub source: u128,
    /// Destination Address.
    pub destination: u128,
}

/// The solicited-node multicast address of `address` (RFC 4291 section
/// 2.7.1).
#[must_use]
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0x00ff_ffff)
}

impl Ip {
    /// Whether `destination` is this node: one of its addresses, the
    /// all-nodes group, or the solicited-node group of one of them (RFC
    /// 4291 section 2.8).
    #[must_use]
    pub const fn for_us6(&self, destination: u128) -> bool {
        if destination == 0xff02_0000_0000_0000_0000_0000_0000_0001 {
            return true;
        }
        let mut at = 0;
        while at < self.config.v6_len {
            let address = self.config.v6[at].address;
            if (address == destination) | (solicited_node(address) == destination) {
                return true;
            }
            at += 1;
        }
        false
    }
}

/// The header of `p` and its extension headers, walked to the upper-layer
/// header (RFC 8200 section 4.1), or `None` when the packet is to be
/// discarded: too short, not version 6, a Payload Length past the packet
/// (a jumbogram, zero, is not taken), a Hop-by-Hop header not first, a
/// Routing header with segments left (this node does not forward), a
/// fragment (not yet reassembled here), or an option this node must not
/// skip (RFC 8200 section 4.2).
#[must_use]
pub fn walk(p: &[u8]) -> Option<V6> {
    if p.len() < HEADER {
        return None;
    }
    if p[0] >> 4 != 6 {
        return None;
    }
    let payload = be16(p, 4) as usize;
    if (payload == 0) | (HEADER + payload > p.len()) {
        return None;
    }
    let end = HEADER + payload;
    let mut next = p[6];
    let mut at = HEADER;
    let mut first = true;
    let mut going = Ext::Next { next, at };
    while let Ext::Next { next: n, at: a } = going {
        next = n;
        at = a;
        going = extension(p, end, next, at, first);
        first = false;
    }
    if matches!(going, Ext::Bad) {
        return None;
    }
    if (next == FRAGMENT) | (next == NO_NEXT) {
        return None;
    }
    Some(V6 {
        start: at,
        end,
        protocol: next,
        source: be128(p, 8),
        destination: be128(p, 24),
    })
}

/// One step of the walk over the extension headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ext {
    /// The next header is `next`, at `at`.
    Next {
        /// Its type.
        next: u8,
        /// Where it starts.
        at: usize,
    },
    /// The upper-layer header is reached.
    End,
    /// The packet is discarded.
    Bad,
}

/// The extension header `next` at `at`, in a packet ending at `end`: the
/// header after it, the end of the walk at an upper-layer header, or the
/// discard of the packet (RFC 8200 section 4).
fn extension(p: &[u8], end: usize, next: u8, at: usize, first: bool) -> Ext {
    if next == HOP_BY_HOP {
        if !first {
            return Ext::Bad;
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
    if (next == ROUTING) & (p[at + 3] != 0) {
        return Ext::Bad;
    }
    let options = (next == HOP_BY_HOP) | (next == DESTINATION);
    if options && !options_skippable(&p[at + 2..at + length]) {
        return Ext::Bad;
    }
    Ext::Next {
        next: p[at],
        at: at + length,
    }
}

/// Whether every option of an options header may be skipped: Pad1, `PadN`,
/// or a type whose two high bits are 00 (RFC 8200 section 4.2). The other
/// actions discard the packet (with or without an ICMP message, which this
/// node does not send yet).
const fn options_skippable(area: &[u8]) -> bool {
    let mut at = 0;
    while at < area.len() {
        let kind = area[at];
        if kind == 0 {
            at += 1;
        } else {
            if at + 1 >= area.len() {
                return false;
            }
            if (kind != 1) & (kind >> 6 != 0) {
                return false;
            }
            at += 2 + area[at + 1] as usize;
        }
    }
    at == area.len()
}

/// Whether `source` may be a packet's source: not a multicast address (RFC
/// 4291 section 2.7).
const fn source_ok(source: u128) -> bool {
    source >> 120 != 0xff
}

/// An IPv6 packet from the link: its headers walked, its payload handed
/// up, `ICMPv6` echo answered here.
pub fn arrive(ip: &mut Ip, now: u64, multicast: bool, p: &[u8]) -> Arrival<Above, Taken> {
    let _ = now;
    let Some(h) = walk(p) else {
        return Arrival::Done;
    };
    if !source_ok(h.source) || !ip.for_us6(h.destination) {
        return Arrival::Done;
    }
    let group = h.destination >> 120 == 0xff;
    if h.protocol == ICMP6 {
        if !group {
            echo(ip, &h, p);
        }
        return Arrival::Done;
    }
    let link = if multicast {
        LinkCast::Multicast
    } else {
        LinkCast::Unicast
    };
    Arrival::Up(Range {
        start: 0,
        end: h.end,
        said: Up::Upward(Upward::Transport {
            protocol: h.protocol,
            d: Datagram {
                packet: (),
                start: h.start as u32,
                end: h.end as u32,
                specific: Specific::Destination,
                link,
                reply_allowed: !group & !multicast,
                directed_broadcast: false,
                source_directed_broadcast: false,
                from_outside: true,
                source_anycast: false,
            },
        }),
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

/// An Echo Request to this node, answered with an Echo Reply of the same
/// identifier, sequence number and data (RFC 4443 section 4.2).
fn echo(ip: &mut Ip, h: &V6, p: &[u8]) {
    let message = &p[h.start..h.end];
    if message.len() < 8 {
        return;
    }
    if checksum6(h.source, h.destination, message) != 0 {
        return;
    }
    if (message[0] != 128) | (message[1] != 0) {
        return;
    }
    let length = HEADER + message.len();
    let Some(hop) = ip.next_hop6(h.source) else {
        return;
    };
    let hops = ip.config.hop_limit;
    let Some(slot) = ip.icmp.slot() else {
        return;
    };
    if length > slot.bytes.len() {
        return;
    }
    let out = &mut slot.bytes[..length];
    out[HEADER..].copy_from_slice(message);
    out[HEADER] = 129;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    let sum = checksum6(h.destination, h.source, &out[HEADER..]);
    out[HEADER + 2..HEADER + 4].copy_from_slice(&sum.to_be_bytes());
    write_header(out, ICMP6, hops, h.destination, h.source);
    slot.len = length;
    slot.hop = hop;
    ip.icmp.push();
}

/// A transport refused the packet `p`: Destination Unreachable, code 4
/// (port) for a transport's refusal, or Parameter Problem, code 1
/// (unrecognized next header) when no transport takes it (RFC 4443 sections
/// 3.1 and 3.4), unless section 2.4 (e) forbids one: a multicast
/// destination.
pub fn refused(
    ip: &mut Ip,
    now: u64,
    multicast: bool,
    p: &[u8],
    why: PairRefusal<PortUnreachable<()>>,
) {
    let _ = now;
    if multicast {
        return;
    }
    let Some(h) = walk(p) else {
        return;
    };
    if h.destination >> 120 == 0xff {
        return;
    }
    let (kind, code, pointer) = match why {
        PairRefusal::Neither => (4u8, 1u8, 6u32),
        PairRefusal::Refused(_) => (1u8, 4u8, 0u32),
    };
    error(ip, &h, p, kind, code, pointer);
}

/// An `ICMPv6` error of `kind` and `code` about `p`, quoting as much of it
/// as fits the minimum MTU (RFC 4443 section 2.4 (c)).
fn error(ip: &mut Ip, h: &V6, p: &[u8], kind: u8, code: u8, pointer: u32) {
    let quoted = if h.end < 1280 - HEADER - 8 {
        h.end
    } else {
        1280 - HEADER - 8
    };
    let length = HEADER + 8 + quoted;
    let Some(hop) = ip.next_hop6(h.source) else {
        return;
    };
    let hops = ip.config.hop_limit;
    let Some(slot) = ip.icmp.slot() else {
        return;
    };
    let out = &mut slot.bytes[..length];
    out[HEADER] = kind;
    out[HEADER + 1] = code;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    out[HEADER + 4..HEADER + 8].copy_from_slice(&pointer.to_be_bytes());
    out[HEADER + 8..].copy_from_slice(&p[..quoted]);
    let sum = checksum6(h.destination, h.source, &out[HEADER..]);
    out[HEADER + 2..HEADER + 4].copy_from_slice(&sum.to_be_bytes());
    write_header(out, ICMP6, hops, h.destination, h.source);
    slot.len = length;
    slot.hop = hop;
    ip.icmp.push();
}

/// Writes the forty-octet header into the front of `out`, a packet of
/// `out.len()` octets: version 6, no traffic class or flow label, Payload
/// Length, `next`, `hops` and the addresses (RFC 8200 section 3).
pub fn write_header(out: &mut [u8], next: u8, hops: u8, source: u128, destination: u128) {
    let payload = (out.len() - HEADER) as u16;
    out[0..4].copy_from_slice(&0x6000_0000u32.to_be_bytes());
    out[4..6].copy_from_slice(&payload.to_be_bytes());
    out[6] = next;
    out[7] = hops;
    out[8..24].copy_from_slice(&source.to_be_bytes());
    out[24..40].copy_from_slice(&destination.to_be_bytes());
}
