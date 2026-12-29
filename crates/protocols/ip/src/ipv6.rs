//! A whole IPv6 packet over its octets: the fixed header and the walk over
//! its extension headers to the upper-layer header, read where they lie;
//! the walk over a quoted packet's headers; and the fixed header written in
//! front of a packet's payload (RFC 8200 sections 3 and 4); and a whole
//! packet with its extension headers written (`encode`).
//!
//! `decode` reads a packet as `rfc/ip`'s `ipv6Walk` does, for a node that
//! recognizes no option beyond Pad1, `PadN`, Router Alert (RFC 2711) and
//! Jumbo Payload (RFC 2675), and hands every upper-layer protocol to its
//! caller, which answers for the protocols it has no transport for. It
//! refuses exactly the packets that break a rule a node must reject for,
//! with the first such rule; a first fragment without its whole header
//! chain, which RFC 7112 section 5 says a node SHOULD discard; and an
//! options header past the limits RFC 8504 section 5.3 and RFC 4942
//! section 2.1.9.5 allow and Linux keeps (more than seven octets of
//! padding in a row, nonzero `PadN` data, or more than eight options).
//! Alignment rules a node may reject for it leaves alone.

use crate::ip::Extension;
use fictionet_codec::parse::Span;

/// The fixed header's length in octets.
pub const HEADER: usize = 40;
/// Hop-by-Hop Options.
pub const HOP_BY_HOP: u8 = 0;
/// Routing.
pub const ROUTING: u8 = 43;
/// Fragment.
pub const FRAGMENT: u8 = 44;
/// Encapsulating Security Payload (RFC 4303).
pub const ESP: u8 = 50;
/// Authentication Header (RFC 4302).
pub const AH: u8 = 51;
/// `ICMPv6`.
pub const ICMPV6: u8 = 58;
/// No Next Header.
pub const NO_NEXT: u8 = 59;
/// Destination Options.
pub const DESTINATION: u8 = 60;
/// The `PadN` option (RFC 8200 section 4.2).
const PAD_N: u8 = 1;
/// The most octets of padding in a row in an options header: "the purpose
/// of PadN is to align the containing header to multiples of 8. 7 is
/// therefore the highest valid value" (Linux `net/ipv6/exthdrs.c`
/// `ip6_parse_tlv`; RFC 8504 section 5.3).
const PADDING_MOST: usize = 7;
/// The most options besides padding in an options header (Linux
/// `include/net/ipv6.h` `IP6_DEFAULT_MAX_DST_OPTS_CNT` and
/// `IP6_DEFAULT_MAX_HBH_OPTS_CNT`; RFC 8504 section 5.3).
const OPTIONS_MOST: usize = 8;
/// The Router Alert option (RFC 2711 section 2).
const ROUTER_ALERT: u8 = 5;
/// The Jumbo Payload option (RFC 2675 section 2).
const JUMBO: u8 = 194;
/// The largest Payload Length; a Jumbo Payload Length is greater (RFC 2675
/// section 2), and no reassembled packet is (RFC 8200 section 4.5).
const PAYLOAD_MAX: usize = 65535;

/// Why octets are not a packet this node takes (`rfc/ip`'s `Ipv6Error`).
/// Each pointer is the offset of the octet at fault, as Parameter Problem
/// carries it (RFC 4443 section 3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer than forty octets, or than forty and the payload length.
    Truncated,
    /// A version other than 6.
    BadVersion,
    /// An extension header runs past the payload.
    ExtOverrun(usize),
    /// A Fragment header runs past the payload: at the header, as Linux's
    /// `ipv6_frag_rcv` names it in its Parameter Problem.
    FragmentCut(usize),
    /// An option runs past its header, or Router Alert or Jumbo Payload
    /// has a length other than its own.
    OptionOverrun(usize),
    /// An option this node does not recognize whose two high bits are not
    /// 00, and those two bits (RFC 8200 section 4.2).
    OptionUnrecognized(usize, u8),
    /// An options header with a run of more than seven octets of padding,
    /// `PadN` whose data is not zero, or more than eight options besides
    /// padding: limits RFC 8504 section 5.3 and RFC 4942 section 2.1.9.5
    /// allow a host, which Linux keeps. At the octet where the limit breaks.
    OptionLimit(usize),
    /// Next Header 0 other than after the IPv6 header (RFC 8200 section 4).
    HopByHopMisplaced(usize),
    /// A Routing header with Segments Left not zero: this node recognizes
    /// no Routing Type (RFC 8200 section 4.4).
    RoutingUnrecognized(usize),
    /// A fragment, not the last, whose length is not a multiple of eight.
    FragmentMisaligned,
    /// A fragment that makes the reassembled payload longer than 65,535.
    FragmentTooLong(usize),
    /// A first fragment without every header through the upper-layer
    /// header (RFC 7112 section 5).
    FirstFragmentIncomplete,
    /// An Authentication Header or ESP without its fixed fields.
    IpsecMalformed {
        /// Where the header starts.
        at: usize,
        /// The Next Header field that names it.
        field: usize,
    },
    /// A Jumbo Payload option missing, with a nonzero Payload Length, of a
    /// length not greater than 65,535, or beside a Fragment header (RFC
    /// 2675 section 3).
    JumboMalformed(usize),
}

/// Where the walk over a packet's headers ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tail {
    /// An upper-layer header of `protocol` at `at`.
    Upper {
        /// The protocol.
        protocol: u8,
        /// Where its header starts.
        at: usize,
    },
    /// An Authentication Header or ESP at `at`, for IPsec (RFC 4301).
    Ipsec {
        /// 51 or 50.
        protocol: u8,
        /// Where it starts.
        at: usize,
    },
    /// No Next Header: nothing follows the header that ends at `at`.
    NoNext {
        /// Where the octets after it start.
        at: usize,
    },
    /// A Fragment header at `at`, not an atomic fragment: its data, from
    /// `at + 8`, is held for reassembly.
    Fragment {
        /// Where the Fragment header starts.
        at: usize,
    },
}

/// What a packet says: its addresses, where it ends, where the walk over
/// its headers ended, and the Next Header field that named that header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet {
    /// Where the payload ends: forty and the payload length.
    pub end: usize,
    /// Where the walk ended.
    pub tail: Tail,
    /// Where the Next Header field naming the tail lies.
    pub field: usize,
    /// Source Address.
    pub source: u128,
    /// Destination Address.
    pub destination: u128,
}

/// Octet `at` of `b`, zero past its end.
const fn octet(b: &[u8], at: usize) -> u8 {
    if at < b.len() { b[at] } else { 0 }
}

/// Big-endian 16 bits at `at` of `b`, zero past its end.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((octet(b, at) as u16) << 8) | (octet(b, at + 1) as u16)
}

/// Big-endian 32 bits at `at` of `b`, zero past its end.
const fn be32(b: &[u8], at: usize) -> u32 {
    ((octet(b, at) as u32) << 24)
        | ((octet(b, at + 1) as u32) << 16)
        | ((octet(b, at + 2) as u32) << 8)
        | (octet(b, at + 3) as u32)
}

/// Big-endian 128 bits from `at` of `b`, which holds them.
const fn be128(b: &[u8], at: usize) -> u128 {
    let mut value = 0u128;
    let mut i = 0;
    while i < 16 {
        value = (value << 8) | (b[at + i] as u128);
        i += 1;
    }
    value
}

/// The value after the first Jumbo Payload option type of the options from
/// `at` to `to` of `p`, read as zero past `to`; `None` when an option runs
/// past `to` before one is found (`rfc/ip`'s `findJumboPayload`).
const fn find_jumbo(p: &[u8], at: usize, to: usize) -> Option<u32> {
    let mut at = at;
    while at < to {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if to - at < 2 {
                return None;
            }
            let data = p[at + 1] as usize;
            if data > to - at - 2 {
                return None;
            }
            if kind == JUMBO {
                if data == 4 {
                    return Some(jumbo_value(p, at + 2, to));
                }
                return None;
            }
            at += 2 + data;
        }
    }
    None
}

/// Big-endian 32 bits at `at` of the octets of `p` before `to`, zero at
/// and past `to`; `at` is at most `to`.
const fn jumbo_value(p: &[u8], at: usize, to: usize) -> u32 {
    let mut value = 0u32;
    let mut i = 0;
    while i < 4 {
        let byte = bounded(p, at, i, to);
        value = (value << 8) | (byte as u32);
        i += 1;
    }
    value
}

/// The Jumbo Payload Length of the Hop-by-Hop header right after the fixed
/// header of `p`, a packet of at least forty octets (`rfc/ip`'s
/// `v6JumboField`); `None` without that header all there, or without the
/// option in it.
const fn jumbo_field(p: &[u8]) -> Option<u32> {
    if p[6] != HOP_BY_HOP {
        return None;
    }
    if p.len() < HEADER + 8 {
        return None;
    }
    let end = HEADER + 8 + 8 * (p[HEADER + 1] as usize);
    if p.len() < end {
        return None;
    }
    find_jumbo(p, HEADER + 2, end)
}

/// The length of the payload of `p`, a packet of at least forty octets
/// whose Payload Length is `base` (`rfc/ip`'s `v6PacketPayloadLength`):
/// `base`, or for zero the Jumbo Payload Length there is, else zero.
const fn payload_length(p: &[u8], base: usize) -> usize {
    if base != 0 {
        return base;
    }
    match jumbo_field(p) {
        Some(length) => {
            let value = length as usize;
            if value > PAYLOAD_MAX { value } else { 0 }
        }
        None => 0,
    }
}

/// The octets of `p` from forty, a packet whose Payload Length is zero and
/// whose first extension header is Hop-by-Hop Options with no Jumbo Payload
/// option of a length greater than 65,535 (RFC 2675 section 3): an overrun
/// when the Hop-by-Hop header is absent or cut short, else the error of its
/// options, or the missing option.
fn missing_jumbo<R: Recognizes>(p: &[u8]) -> Error {
    if p.len() < HEADER + 2 {
        return Error::ExtOverrun(6);
    }
    let end = HEADER + 8 + 8 * (p[HEADER + 1] as usize);
    if p.len() < end {
        return Error::ExtOverrun(HEADER + 1);
    }
    match options::<R>(p, HEADER + 2, end, Carrier::HopByHop, 0) {
        Ok(()) => Error::JumboMalformed(4),
        Err(error) => error,
    }
}

/// The header an options area is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Carrier {
    /// Hop-by-Hop Options.
    HopByHop,
    /// Destination Options.
    Destination,
}

/// The options of an options header, from `at` to `to` of `p`, in a packet
/// whose Payload Length is `base` (RFC 8200 section 4.2, `rfc/ip`'s
/// `walkOptions` and `optionLimitStop`): Pad1 and `PadN` skipped, Router Alert (in
/// Hop-by-Hop Options) and Jumbo Payload checked, an option of another type
/// skipped when its two high bits are 00 and refused otherwise. Refused
/// too, as Linux `net/ipv6/exthdrs.c` `ip6_parse_tlv` and
/// `include/net/ipv6.h` (`IP6_DEFAULT_MAX_HBH_OPTS_CNT` /
/// `IP6_DEFAULT_MAX_DST_OPTS_CNT`) refuse it: a run of more than seven
/// octets of padding, `PadN` whose data is not zero, or more than eight
/// options besides padding (RFC 8504 section 5.3, RFC 4942 section
/// 2.1.9.5).
fn options<R: Recognizes>(
    p: &[u8],
    at: usize,
    to: usize,
    carrier: Carrier,
    base: usize,
) -> Result<(), Error> {
    let hop_by_hop = matches!(carrier, Carrier::HopByHop);
    let mut at = at;
    let mut padding = 0usize;
    let mut count = 0usize;
    while at < to {
        let kind = p[at];
        if kind == 0 {
            padding += 1;
            if padding > PADDING_MOST {
                return Err(Error::OptionLimit(at));
            }
            at += 1;
        } else {
            if to - at < 2 {
                return Err(Error::OptionOverrun(at));
            }
            let data = p[at + 1] as usize;
            if data > to - at - 2 {
                return Err(Error::OptionOverrun(at + 1));
            }
            if kind == PAD_N {
                padding += 2 + data;
                if padding > PADDING_MOST {
                    return Err(Error::OptionLimit(at));
                }
                if !zeros(p, at + 2, at + 2 + data) {
                    return Err(Error::OptionLimit(at));
                }
            } else {
                count += 1;
                if count > OPTIONS_MOST {
                    return Err(Error::OptionLimit(at));
                }
                padding = 0;
                match option::<R>(p, at, data, hop_by_hop, base) {
                    Ok(()) => {}
                    Err(error) => return Err(error),
                }
            }
            at += 2 + data;
        }
    }
    Ok(())
}

/// The option of type other than Pad1 and `PadN` at `at` of `p`, its `data`
/// octets of data within its header: whether the packet goes on past it.
fn option<R: Recognizes>(
    p: &[u8],
    at: usize,
    data: usize,
    hop_by_hop: bool,
    base: usize,
) -> Result<(), Error> {
    let kind = p[at];
    if (kind == ROUTER_ALERT) & hop_by_hop {
        if data != 2 {
            return Err(Error::OptionOverrun(at + 1));
        }
        return Ok(());
    }
    if kind == JUMBO {
        return jumbo_option(p, at, data, hop_by_hop, base);
    }
    if R::option(kind) | (kind >> 6 == 0) {
        return Ok(());
    }
    Err(Error::OptionUnrecognized(at, kind >> 6))
}

/// The Jumbo Payload option at `at` of `p` (RFC 2675 section 3): in a
/// Hop-by-Hop header, four octets of data, a Payload Length of zero, and a
/// Jumbo Payload Length greater than 65,535.
const fn jumbo_option(
    p: &[u8],
    at: usize,
    data: usize,
    hop_by_hop: bool,
    base: usize,
) -> Result<(), Error> {
    if !hop_by_hop {
        return Err(Error::OptionUnrecognized(at, 3));
    }
    if data != 4 {
        return Err(Error::OptionOverrun(at + 1));
    }
    if base != 0 {
        return Err(Error::JumboMalformed(at));
    }
    if (be32(p, at + 2) as usize) <= PAYLOAD_MAX {
        return Err(Error::JumboMalformed(at + 2));
    }
    Ok(())
}

/// The size of the extension header of type `next` whose length octet is
/// `length` (`rfc/ip`'s `extSize`): eight for a Fragment header, `(length +
/// 2) * 4` for an Authentication Header (RFC 4302 section 2.2), `(length +
/// 1) * 8` otherwise (RFC 8200 section 4).
const fn extension_size(next: u8, length: u8) -> usize {
    if next == FRAGMENT {
        8
    } else if next == AH {
        (length as usize + 2) * 4
    } else {
        8 + 8 * (length as usize)
    }
}

/// Whether `next` names an extension header the walks step over.
const fn chained(next: u8) -> bool {
    (next == HOP_BY_HOP)
        | (next == ROUTING)
        | (next == DESTINATION)
        | (next == FRAGMENT)
        | (next == AH)
}

/// Whether the Authentication Header at `at`, `size` octets by its length
/// octet, is not of a length RFC 4302 section 2.2 allows in IPv6: at least
/// twelve octets, a multiple of eight.
const fn ah_misaligned(next: u8, size: usize) -> bool {
    (next == AH) & ((size < 12) | !size.is_multiple_of(8))
}

/// Octet `offset` from `at` of `p`, at most `end`, read as zero at and
/// past `end`; `at` is at most `end`, which is at most `p.len()`.
const fn bounded(p: &[u8], at: usize, offset: usize, end: usize) -> u8 {
    if offset < end - at { p[at + offset] } else { 0 }
}

/// How a walk over the headers takes an Authentication Header of a length
/// RFC 4302 section 2.2 does not allow in IPv6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OddAh {
    /// The walk ends there.
    Ends,
    /// The walk steps over it by its length octet, as Linux's
    /// `ipv6_skip_exthdr` does.
    Skipped,
}

/// The upper-layer protocol of a quoted packet `q` and where its header
/// starts, from the header `next` at `at` (`rfc/ip`'s `chainUpperAt`):
/// `None` when the quote ends inside a header, holds a fragment other than
/// the first, ESP, No Next Header (RFC 4443 section 2.4 (d)), or an
/// Authentication Header of a length IPv6 does not allow.
#[must_use]
pub const fn upper(q: &[u8], next: u8, at: usize) -> Option<(u8, usize)> {
    walk_to_upper(q, next, at, OddAh::Ends)
}

/// [`upper`] for the walk that decides whether an `ICMPv6` error may be
/// sent about a packet (RFC 4443 section 2.4 (e.1), (e.2)): it steps over
/// an Authentication Header by its length octet whatever that length, as
/// Linux's `is_ineligible` (`ipv6_skip_exthdr`) does, so an error behind
/// an AH of a length IPv6 does not allow is still seen.
#[must_use]
pub const fn upper_skipping_ah(q: &[u8], next: u8, at: usize) -> Option<(u8, usize)> {
    walk_to_upper(q, next, at, OddAh::Skipped)
}

/// [`upper`], with an Authentication Header of a length IPv6 does not
/// allow taken as `odd` says.
const fn walk_to_upper(q: &[u8], next: u8, at: usize, odd: OddAh) -> Option<(u8, usize)> {
    let mut next = next;
    let mut at = at;
    loop {
        if (next == NO_NEXT) | (next == ESP) {
            return None;
        }
        if !chained(next) {
            return Some((next, at));
        }
        let rest = q.len().saturating_sub(at);
        if rest < 2 {
            return None;
        }
        if (next == FRAGMENT) & (fragment_offset(q, at) != 0) {
            return None;
        }
        let size = extension_size(next, q[at + 1]);
        if ah_misaligned(next, size) & matches!(odd, OddAh::Ends) {
            return None;
        }
        if size > rest {
            return None;
        }
        next = q[at];
        at += size;
    }
}

/// How far into `p`, a packet of at least forty octets, its headers are
/// read to tell whether it carries an `ICMPv6` error (`rfc/ip`'s
/// `v6ErrorInspectLength`): to the end of its payload (a jumbogram's from
/// its Jumbo Payload option) within `p`, or all of `p` when its Payload
/// Length is zero with Hop-by-Hop Options and no Jumbo Payload Length
/// greater than 65,535, since then no length bounds it.
const fn inspect_length(p: &[u8]) -> usize {
    let base = be16(p, 4) as usize;
    let payload = payload_length(p, base);
    if (base == 0) & (p[6] == HOP_BY_HOP) & (payload <= PAYLOAD_MAX) {
        return p.len();
    }
    if payload > p.len() - HEADER {
        return p.len();
    }
    HEADER + payload
}

/// Whether the packet `p` carries an `ICMPv6` error message or a Redirect
/// (type 137) as its upper layer (RFC 4443 section 2.4 (e.1), (e.2): no
/// `ICMPv6` error is sent for one; `rfc/ip`'s
/// `carriesIcmp6ErrorOrRedirect`). Its headers are skipped by their
/// lengths ([`upper_skipping_ah`]), not checked, since the packets that
/// call for an error usually break a rule, over the octets up to the end
/// of its payload; the type is the upper-layer header's first octet there.
#[must_use]
pub fn carries_icmp6_error_or_redirect(p: &[u8]) -> bool {
    if p.len() < HEADER {
        return false;
    }
    let limit = inspect_length(p);
    let Some((next, at)) = upper_skipping_ah(&p[..limit], p[6], HEADER) else {
        return false;
    };
    if next != ICMPV6 {
        return false;
    }
    if at >= limit {
        return false;
    }
    let kind = p[at];
    (kind < 128) | (kind == 137)
}

/// The Fragment Offset of the Fragment header at `at` of the quote `q`,
/// its octets read as zero past the end of `q`; `at` is at most `q.len()`.
const fn fragment_offset(q: &[u8], at: usize) -> u16 {
    let high = bounded(q, at, 2, q.len()) as u16;
    let low = bounded(q, at, 3, q.len()) as u16;
    ((high << 8) | low) / 8
}

/// One step of the walk over a packet's headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// The next header is `next`, at `at`, named by the field at `field`.
    Next {
        /// Its type.
        next: u8,
        /// Where it starts.
        at: usize,
        /// Where the Next Header field naming it lies.
        field: usize,
    },
    /// The walk ends here.
    End(Tail),
    /// The packet is refused.
    Refused(Error),
}

/// What the walk carries from the fixed header: where the payload ends,
/// its length, and the Payload Length field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Bounds {
    /// Forty and the payload length.
    end: usize,
    /// The payload length.
    payload: usize,
    /// The Payload Length field.
    base: usize,
}

/// The header `next` at `at` of `p`, named by the field at `field`, after
/// the IPv6 header when `first` (`rfc/ip`'s `walkChain`, one header).
fn step<R: Recognizes>(
    p: &[u8],
    bounds: Bounds,
    next: u8,
    at: usize,
    field: usize,
    first: bool,
) -> Step {
    if next == NO_NEXT {
        return Step::End(Tail::NoNext { at });
    }
    if (next == HOP_BY_HOP) & !first {
        return Step::Refused(Error::HopByHopMisplaced(field));
    }
    if (next == HOP_BY_HOP) | (next == DESTINATION) | (next == ROUTING) {
        return extension::<R>(p, bounds, next, at, field);
    }
    if next == FRAGMENT {
        return fragment::<R>(p, bounds, at);
    }
    if next == AH {
        return ah(p, bounds.end, at, field);
    }
    if next == ESP {
        return esp(p, bounds.end, at, field);
    }
    Step::End(Tail::Upper { protocol: next, at })
}

/// A Hop-by-Hop Options, Destination Options or Routing header `next` at
/// `at`: the header after it, or the packet refused.
fn extension<R: Recognizes>(p: &[u8], bounds: Bounds, next: u8, at: usize, field: usize) -> Step {
    let end = bounds.end;
    if end - at < 2 {
        return Step::Refused(Error::ExtOverrun(field));
    }
    let size = 8 + 8 * (p[at + 1] as usize);
    if size > end - at {
        return Step::Refused(Error::ExtOverrun(at + 1));
    }
    if next == ROUTING {
        if p[at + 3] != 0 {
            return Step::Refused(Error::RoutingUnrecognized(at + 2));
        }
    } else {
        let carrier = if next == HOP_BY_HOP {
            Carrier::HopByHop
        } else {
            Carrier::Destination
        };
        match options::<R>(p, at + 2, at + size, carrier, bounds.base) {
            Ok(()) => {}
            Err(error) => return Step::Refused(error),
        }
    }
    Step::Next {
        next: p[at],
        at: at + size,
        field: at,
    }
}

/// A Fragment header at `at` (RFC 8200 section 4.5): an atomic fragment
/// goes on to the header after it (RFC 6946); another ends the walk. One
/// cut short by the payload's end is refused at the header: RFC 8200 says
/// nothing of it, and Linux's `ipv6_frag_rcv` answers it with a Parameter
/// Problem, code 0, there ("goto fail_hdr").
fn fragment<R: Recognizes>(p: &[u8], bounds: Bounds, at: usize) -> Step {
    let end = bounds.end;
    if bounds.payload > PAYLOAD_MAX {
        return Step::Refused(Error::JumboMalformed(at));
    }
    if end - at < 8 {
        return Step::Refused(Error::FragmentCut(at));
    }
    let next = p[at];
    let word = be16(p, at + 2);
    let offset = (word / 8) as usize;
    let more = word % 2 == 1;
    if (offset == 0) & (next == HOP_BY_HOP) {
        return Step::Refused(Error::HopByHopMisplaced(at));
    }
    if (offset == 0) & !more {
        return Step::Next {
            next,
            at: at + 8,
            field: at,
        };
    }
    let length = end - at - 8;
    if more & !length.is_multiple_of(8) {
        return Step::Refused(Error::FragmentMisaligned);
    }
    let before = at - HEADER;
    if before + 8 * offset + length > PAYLOAD_MAX {
        return Step::Refused(Error::FragmentTooLong(at + 2));
    }
    if (offset == 0) & !chain_complete::<R>(p, next, at + 8, end) {
        return Step::Refused(Error::FirstFragmentIncomplete);
    }
    Step::End(Tail::Fragment { at })
}

/// An Authentication Header at `at` of a packet ending at `end`, named by
/// the field at `field`: its fixed fields there, a length RFC 4302 section
/// 2.2 allows in IPv6, and an SPI not zero (`rfc/ip`'s `ahMeaning`).
const fn ah(p: &[u8], end: usize, at: usize, field: usize) -> Step {
    if end - at < 12 {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    let size = extension_size(AH, p[at + 1]);
    if ah_misaligned(AH, size) {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    if size > end - at {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    if be32(p, at + 4) == 0 {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    Step::End(Tail::Ipsec { protocol: AH, at })
}

/// An ESP header at `at` of a packet ending at `end`, named by the field at
/// `field`: its SPI and Sequence Number there, the SPI not zero (`rfc/ip`'s
/// `espMeaning`).
const fn esp(p: &[u8], end: usize, at: usize, field: usize) -> Step {
    if end - at < 8 {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    if be32(p, at) == 0 {
        return Step::Refused(Error::IpsecMalformed { at, field });
    }
    Step::End(Tail::Ipsec { protocol: ESP, at })
}

/// The walk over the headers of `p` from the first after the fixed header
/// (`rfc/ip`'s `walkChain` from the IPv6 header).
fn walk<R: Recognizes>(p: &[u8], bounds: Bounds) -> Result<(Tail, usize), Error> {
    let mut next = p[6];
    let mut at = HEADER;
    let mut field = 6;
    let mut first = true;
    let mut going = step::<R>(p, bounds, next, at, field, first);
    while let Step::Next {
        next: n,
        at: a,
        field: f,
    } = going
    {
        next = n;
        at = a;
        field = f;
        first = false;
        going = step::<R>(p, bounds, next, at, field, first);
    }
    match going {
        Step::End(tail) => Ok((tail, field)),
        Step::Refused(error) => Err(error),
        Step::Next { .. } => Err(Error::Truncated),
    }
}

/// The packet whose octets begin `p`, the link's payload (`rfc/ip`'s
/// `ipv6Walk` and `ipv6Meaning`). Octets after the payload are the link's
/// padding.
///
/// # Errors
///
/// `Truncated` and `BadVersion` for octets that hold no packet; otherwise
/// the first rule the walk over the headers finds broken.
#[inline]
pub fn decode<R: Recognizes>(p: &[u8]) -> Result<Packet, Error> {
    if p.len() < HEADER {
        return Err(Error::Truncated);
    }
    if p[0] >> 4 != 6 {
        return Err(Error::BadVersion);
    }
    let base = be16(p, 4) as usize;
    if (base == 0) & (p[6] == HOP_BY_HOP) & (p.len() >= HEADER + 8) {
        let hbh_end = HEADER + 8 + 8 * (p[HEADER + 1] as usize);
        if p.len() >= hbh_end
            && let Err(error) = options::<R>(p, HEADER + 2, hbh_end, Carrier::HopByHop, 0)
        {
            return Err(error);
        }
    }
    let payload = payload_length(p, base);
    if p.len() - HEADER < payload {
        return Err(Error::Truncated);
    }
    if (base == 0) & (p[6] == HOP_BY_HOP) & (payload <= PAYLOAD_MAX) {
        return Err(missing_jumbo::<R>(p));
    }
    let bounds = Bounds {
        end: HEADER + payload,
        payload,
        base,
    };
    match walk::<R>(p, bounds) {
        Ok((tail, field)) => Ok(Packet {
            end: bounds.end,
            tail,
            field,
            source: be128(p, 8),
            destination: be128(p, 24),
        }),
        Err(error) => Err(error),
    }
}

/// The fields of the fixed header a node sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outgoing {
    /// Traffic Class.
    pub traffic_class: u8,
    /// Flow Label: its low twenty bits.
    pub flow_label: u32,
    /// Next Header.
    pub next_header: u8,
    /// Hop Limit.
    pub hop_limit: u8,
    /// Source Address, as `u128::from(Ipv6Addr)` gives it.
    pub source: u128,
    /// Destination Address, as `u128::from(Ipv6Addr)` gives it.
    pub destination: u128,
}

/// Writes the fixed header of `header` into the front of `out`, a packet of
/// `out.len()` octets: version 6, the Traffic Class, the Flow Label, Payload
/// Length the octets after the header, the Next Header, the Hop Limit and
/// the addresses (RFC 8200 section 3). Gives `false`, and writes nothing,
/// when `out` is shorter than the header, its payload longer than Payload
/// Length can say, or the Flow Label wider than twenty bits.
#[inline]
pub fn write(out: &mut [u8], header: &Outgoing) -> bool {
    if out.len() < HEADER {
        return false;
    }
    if out.len() - HEADER > PAYLOAD_MAX {
        return false;
    }
    if header.flow_label > 0xf_ffff {
        return false;
    }
    put_fixed(out, header, (out.len() - HEADER) as u16);
    true
}

/// Writes the fixed header of `header` into the front of `out`, which holds
/// forty octets, with `payload` as its Payload Length; the Flow Label fits
/// twenty bits.
fn put_fixed(out: &mut [u8], header: &Outgoing, payload: u16) {
    let first = 0x6000_0000 | ((header.traffic_class as u32) << 20) | header.flow_label;
    out[0..4].copy_from_slice(&first.to_be_bytes());
    out[4..6].copy_from_slice(&payload.to_be_bytes());
    out[6] = header.next_header;
    out[7] = header.hop_limit;
    out[8..24].copy_from_slice(&header.source.to_be_bytes());
    out[24..40].copy_from_slice(&header.destination.to_be_bytes());
}

/// The fixed header's fields (RFC 8200 section 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixed {
    /// Payload Length, as carried.
    pub payload_length: u16,
    /// Next Header.
    pub next_header: u8,
    /// Hop Limit.
    pub hop_limit: u8,
    /// Source Address.
    pub source: u128,
    /// Destination Address.
    pub destination: u128,
}

/// The fixed header at the front of `p`, when there is one: forty octets
/// and version 6. Its extension headers are not walked: `decode` does that.
#[must_use]
pub const fn fixed(p: &[u8]) -> Option<Fixed> {
    if p.len() < HEADER {
        return None;
    }
    if p[0] >> 4 != 6 {
        return None;
    }
    Some(Fixed {
        payload_length: be16(p, 4),
        next_header: p[6],
        hop_limit: p[7],
        source: be128(p, 8),
        destination: be128(p, 24),
    })
}

/// The ECN codepoint of the fixed header at the front of `p`, which holds
/// its first two octets: the two low bits of the Traffic Class (RFC 3168
/// section 5, RFC 8200 section 7).
#[must_use]
pub const fn ecn(p: &[u8]) -> u8 {
    (p[1] >> 4) & 3
}

/// A Fragment header's fields (RFC 8200 section 4.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// Next Header.
    pub next_header: u8,
    /// Fragment Offset, in eight-octet units.
    pub offset: u16,
    /// The M flag: more fragments follow.
    pub more: bool,
    /// Identification.
    pub identification: u32,
}

/// The Fragment header at `at` of `p`, when its eight octets are there.
#[must_use]
pub const fn fragment_at(p: &[u8], at: usize) -> Option<Fragment> {
    if at > p.len() {
        return None;
    }
    if p.len() - at < 8 {
        return None;
    }
    let word = be16(p, at + 2);
    Some(Fragment {
        next_header: p[at],
        offset: word >> 3,
        more: word & 1 == 1,
        identification: be32(p, at + 4),
    })
}

/// The eight octets of the Fragment header `fragment`, its two reserved
/// fields zero ("Initialized to zero for transmission", RFC 8200 section
/// 4.5). The offset's top three bits do not fit the field and are dropped.
#[must_use]
pub const fn fragment_octets(fragment: &Fragment) -> [u8; 8] {
    let more: u16 = if fragment.more { 1 } else { 0 };
    let word = ((fragment.offset & 0x1fff) << 3) | more;
    let id = fragment.identification;
    [
        fragment.next_header,
        0,
        (word >> 8) as u8,
        word as u8,
        (id >> 24) as u8,
        (id >> 16) as u8,
        (id >> 8) as u8,
        id as u8,
    ]
}

/// Makes the headers at the front of `unit`, the first fragment's headers
/// up to its Fragment header in front of a reassembled packet's whole
/// data, the packet's (RFC 8200 section 4.5): `next`, the Fragment
/// header's Next Header, in the field at `field` that named the Fragment
/// header, Payload Length the octets after the fixed header, and (RFC 3168
/// 5.3) `ecn` as its ECN codepoint. Gives `false`, and writes nothing, when
/// `unit` is shorter than the fixed header, its payload longer than Payload
/// Length can say, or `field` not within it.
pub fn rejoin(unit: &mut [u8], field: usize, next: u8, ecn: u8) -> bool {
    if unit.len() < HEADER {
        return false;
    }
    if unit.len() - HEADER > PAYLOAD_MAX {
        return false;
    }
    if field >= unit.len() {
        return false;
    }
    let payload = (unit.len() - HEADER) as u16;
    unit[field] = next;
    unit[1] = (unit[1] & 0xcf) | ((ecn & 3) << 4);
    unit[4..6].copy_from_slice(&payload.to_be_bytes());
    true
}

/// The largest payload a packet has: a Jumbo Payload Length is 32 bits
/// (RFC 2675 section 2).
const PACKET_PAYLOAD_MAX: usize = 0xffff_ffff;
/// The longest extension header: a length octet of 255 counts 256 units of
/// eight octets (RFC 8200 sections 4.3, 4.4 and 4.6).
const EXTENSION_MAX: usize = 2048;
/// The upper-layer protocol of RSVP (RFC 2205).
const RSVP: u8 = 46;
/// The Router Alert value of a datagram that holds an RSVP message (RFC
/// 2711 section 2.1).
const ALERT_RSVP: u16 = 1;

/// How an extension header a node sends is laid out: its length, the
/// octets of fields it starts with, and the octets of the caller's
/// `backing` that follow them (its options area or Routing data; none for
/// a Fragment header).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    /// Its length in octets.
    size: usize,
    /// The octets of fields before its data.
    fixed: usize,
    /// Where its data lies in the caller's octets.
    data: Span,
}

/// The layout of `header` whose data lies in `backing` octets: `None` for
/// an Authentication Header, which ends the header chain and so is sent as
/// the octets after it, a span outside `backing`, a header whose length is
/// not a multiple of eight octets (RFC 8200 section 4) or more than its
/// length octet can say, or a Fragment Offset wider than thirteen bits.
const fn shape(header: Extension, backing: usize) -> Option<Shape> {
    match header {
        Extension::HopByHop { options, .. } | Extension::DestinationOptions { options, .. } => {
            sized(options, 2, backing)
        }
        Extension::Routing { data, .. } => sized(data, 4, backing),
        Extension::Fragment { offset, .. } => {
            if offset > 0x1fff {
                return None;
            }
            Some(Shape {
                size: 8,
                fixed: 8,
                data: Span { start: 0, end: 0 },
            })
        }
        Extension::Authentication { .. } => None,
    }
}

/// The layout of an options or Routing header of `fixed` octets of fields
/// followed by the octets `data` of `backing` octets.
const fn sized(data: Span, fixed: usize, backing: usize) -> Option<Shape> {
    if data.start > data.end {
        return None;
    }
    if data.end > backing {
        return None;
    }
    let length = data.end - data.start;
    if length > EXTENSION_MAX - fixed {
        return None;
    }
    let size = fixed + length;
    if !size.is_multiple_of(8) {
        return None;
    }
    Some(Shape { size, fixed, data })
}

/// The octets the extension headers `headers` take, their data in
/// `backing` octets; `None` when one of them has no layout or they take
/// more than a payload can hold.
fn chain_size(headers: &[Extension], backing: usize) -> Option<usize> {
    let mut total = 0;
    let mut i = 0;
    while i < headers.len() {
        let Some(layout) = shape(headers[i], backing) else {
            return None;
        };
        if layout.size > PACKET_PAYLOAD_MAX - total {
            return None;
        }
        total += layout.size;
        i += 1;
    }
    Some(total)
}

/// The Next Header value that names `header` (RFC 8200 section 4).
const fn kind(header: Extension) -> u8 {
    match header {
        Extension::HopByHop { .. } => HOP_BY_HOP,
        Extension::DestinationOptions { .. } => DESTINATION,
        Extension::Routing { .. } => ROUTING,
        Extension::Fragment { .. } => FRAGMENT,
        Extension::Authentication { .. } => AH,
    }
}

/// The Next Header field of `header`: what follows it.
const fn names(header: Extension) -> u8 {
    match header {
        Extension::HopByHop { next_header, .. }
        | Extension::DestinationOptions { next_header, .. }
        | Extension::Routing { next_header, .. }
        | Extension::Fragment { next_header, .. }
        | Extension::Authentication { next_header, .. } => next_header,
    }
}

/// Whether each header of `headers` is the one the Next Header field before
/// it names, the first named by `next` (RFC 8200 section 4).
fn linked(next: u8, headers: &[Extension]) -> bool {
    let mut naming = next;
    let mut i = 0;
    while i < headers.len() {
        let header = headers[i];
        if kind(header) != naming {
            return false;
        }
        naming = names(header);
        i += 1;
    }
    true
}

/// Writes the fields of `header` at `at` of `out`, its length octet
/// counting `size` octets: the Next Header, then the length octet and the
/// Routing Type and Segments Left, or the Fragment header's eight octets
/// with its reserved fields zero (RFC 8200 sections 4.3 to 4.6).
fn put_fields(out: &mut [u8], at: usize, header: Extension, size: usize) {
    let length = (size / 8 - 1) as u8;
    match header {
        Extension::HopByHop { next_header, .. }
        | Extension::DestinationOptions { next_header, .. } => {
            out[at] = next_header;
            out[at + 1] = length;
        }
        Extension::Routing {
            next_header,
            routing_type,
            segments_left,
            ..
        } => {
            out[at] = next_header;
            out[at + 1] = length;
            out[at + 2] = routing_type;
            out[at + 3] = segments_left;
        }
        Extension::Fragment {
            next_header,
            offset,
            more,
            identification,
        } => {
            let octets = fragment_octets(&Fragment {
                next_header,
                offset,
                more,
                identification,
            });
            out[at..at + 8].copy_from_slice(&octets);
        }
        Extension::Authentication { .. } => {}
    }
}

/// Writes the extension headers `headers`, their data in `backing`, one
/// after another from the end of the fixed header of `out`, which holds
/// them.
fn put_chain(out: &mut [u8], headers: &[Extension], backing: &[u8]) {
    let mut at = HEADER;
    let mut i = 0;
    while i < headers.len() {
        let header = headers[i];
        if let Some(layout) = shape(header, backing.len()) {
            put_fields(out, at, header, layout.size);
            out[at + layout.fixed..at + layout.size]
                .copy_from_slice(&backing[layout.data.start..layout.data.end]);
            at += layout.size;
        }
        i += 1;
    }
}

/// What a node recognizes beyond what RFC 8200 and the options this crate
/// reads fix (`rfc/ip`'s `Ipv6Config`): the option types it knows besides
/// Pad1, `PadN`, Router Alert and Jumbo Payload, the upper-layer protocols
/// it handles, and the header length of a protocol whose length RFC 8200
/// section 4.5 leaves to the protocol that defines it. Whether a packet is
/// one a node may send depends on these (RFC 8200 sections 4 and 4.2): an
/// option of a type it does not know whose action is not to skip it, or a
/// protocol it does not handle, makes the packet one its receiver refuses.
pub trait Recognizes {
    /// Whether the option type `kind` is known.
    fn option(kind: u8) -> bool;
    /// Whether the upper-layer protocol `next` is handled.
    fn upper(next: u8) -> bool;
    /// The upper-layer header length of `next` from the protocol that
    /// defines it, for a protocol whose length RFC 8200 does not fix.
    fn upper_length(next: u8) -> u64;
}

/// What [`decode`] recognizes: no option beyond Pad1, `PadN`, Router Alert
/// and Jumbo Payload, every upper-layer protocol, and no header length
/// beyond the ones the protocols this crate measures fix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receiver;

impl Recognizes for Receiver {
    fn option(_kind: u8) -> bool {
        false
    }
    fn upper(_next: u8) -> bool {
        true
    }
    fn upper_length(_next: u8) -> u64 {
        0
    }
}

/// The larger of `length`, from a node's settings, and `least`.
const fn at_least(length: u64, least: usize) -> u64 {
    if length > least as u64 {
        length
    } else {
        least as u64
    }
}

/// The size of the upper-layer header of `next` at `at` of `p`, read as
/// zero past `end` (`rfc/ip`'s `upperHeaderSize` for the node `R`): TCP's
/// Data Offset and at least twenty, eight for UDP and ESP, eight for an
/// `ICMPv6` message RFC 4443 defines and the node's length and at least
/// four for another, IPv4's IHL and at least twenty, forty for IPv6, else
/// the node's length and at least one.
fn upper_size<R: Recognizes>(p: &[u8], next: u8, at: usize, end: usize) -> u64 {
    match next {
        6 => {
            let offset = 4 * (bounded(p, at, 12, end) / 16) as u64;
            if offset > 20 { offset } else { 20 }
        }
        17 | 50 => 8,
        58 => match bounded(p, at, 0, end) {
            1 | 2 | 3 | 4 | 128 | 129 => 8,
            _ => at_least(R::upper_length(next), 4),
        },
        4 => {
            let ihl = 4 * (bounded(p, at, 0, end) % 16) as u64;
            if ihl > 20 { ihl } else { 20 }
        }
        41 => 40,
        _ => at_least(R::upper_length(next), 1),
    }
}

/// Whether the headers of `p` from `next` at `at` to `end` hold every
/// header through the upper-layer header, for the node `R` (`rfc/ip`'s
/// `chainComplete`, RFC 7112 section 5).
fn chain_complete<R: Recognizes>(p: &[u8], next: u8, at: usize, end: usize) -> bool {
    let mut next = next;
    let mut at = at;
    loop {
        if next == NO_NEXT {
            return true;
        }
        if !chained(next) {
            return upper_size::<R>(p, next, at, end) <= (end - at) as u64;
        }
        if end - at < 2 {
            return false;
        }
        let size = extension_size(next, p[at + 1]);
        if ah_misaligned(next, size) {
            return false;
        }
        if size > end - at {
            return false;
        }
        next = p[at];
        at += size;
    }
}

/// The sizes of the packet being sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sizes {
    /// Its Payload Length field.
    field: u16,
    /// The octets after its fixed header.
    payload: usize,
}

/// What the headers sent so far hold that the sending rules ask about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Seen {
    /// A Router Alert option.
    alert: bool,
    /// A Router Alert option for RSVP (RFC 2711 section 2.1).
    rsvp: bool,
    /// A Jumbo Payload option.
    jumbo: bool,
    /// A Fragment header.
    fragment: bool,
    /// The chain ended at a Fragment header whose data follows it.
    fragment_data: bool,
}

/// Whether the octets of `p` from `at` to `to` are zero: `PadN` data
/// (RFC 8200 section 4.2).
const fn zeros(p: &[u8], at: usize, to: usize) -> bool {
    let mut at = at;
    while at < to {
        if p[at] != 0 {
            return false;
        }
        at += 1;
    }
    true
}

/// The Jumbo Payload option at `at` of `p`, `offset` octets into its
/// header, with `data` octets of data, after the options `seen`, in a
/// packet of `sizes` (RFC 2675 sections 2 and 3): in Hop-by-Hop Options,
/// four octets of data, the only one, at an offset of 4n + 2, with a
/// Payload Length of zero and the payload's length, which is more than
/// 65,535.
fn jumbo_valid(p: &[u8], offset: usize, at: usize, data: usize, sizes: Sizes, seen: Seen) -> bool {
    if data != 4 {
        return false;
    }
    if sizes.field != 0 {
        return false;
    }
    let value = be32(p, at + 2) as usize;
    if value <= PAYLOAD_MAX {
        return false;
    }
    if value != sizes.payload {
        return false;
    }
    if seen.jumbo {
        return false;
    }
    offset % 4 == 2
}

/// The option of type other than Pad1 at `at` of `p`, `offset` octets into
/// its header, its `data` octets of data within the header, in Hop-by-Hop
/// Options when `hop_by_hop`, after the options `seen`, for the node `R`
/// (`rfc/ip`'s `walkOptions`, one option, with what a sender may not do):
/// `PadN` data zero (RFC 8200 section 4.2); one Router Alert, in Hop-by-Hop
/// Options only, of two octets at an offset of 2n (RFC 2711 section 2.1);
/// the Jumbo Payload option as [`jumbo_valid`] asks; another type known to
/// the node or whose action is to skip it (RFC 8200 section 4.2). `None`
/// when the option may not be sent.
fn option_valid<R: Recognizes>(
    p: &[u8],
    offset: usize,
    at: usize,
    data: usize,
    hop_by_hop: bool,
    sizes: Sizes,
    seen: Seen,
) -> Option<Seen> {
    let kind = p[at];
    if kind == PAD_N {
        if zeros(p, at + 2, at + 2 + data) {
            return Some(seen);
        }
        return None;
    }
    if kind == ROUTER_ALERT {
        if !hop_by_hop {
            return None;
        }
        if data != 2 {
            return None;
        }
        if seen.alert {
            return None;
        }
        if !offset.is_multiple_of(2) {
            return None;
        }
        return Some(Seen {
            alert: true,
            rsvp: be16(p, at + 2) == ALERT_RSVP,
            jumbo: seen.jumbo,
            fragment: seen.fragment,
            fragment_data: seen.fragment_data,
        });
    }
    if kind == JUMBO {
        if !hop_by_hop {
            return None;
        }
        if !jumbo_valid(p, offset, at, data, sizes, seen) {
            return None;
        }
        return Some(Seen {
            alert: seen.alert,
            rsvp: seen.rsvp,
            jumbo: true,
            fragment: seen.fragment,
            fragment_data: seen.fragment_data,
        });
    }
    if R::option(kind) | (kind >> 6 == 0) {
        return Some(seen);
    }
    None
}

/// The options of the options header from `start` to `end` of `p`, in
/// Hop-by-Hop Options when `hop_by_hop`, after the options `seen`, each as
/// [`option_valid`] asks, and filling the header. `None` when one may not be
/// sent.
fn options_valid<R: Recognizes>(
    p: &[u8],
    start: usize,
    end: usize,
    hop_by_hop: bool,
    sizes: Sizes,
    seen: Seen,
) -> Option<Seen> {
    let mut seen = seen;
    let mut at = start + 2;
    while at < end {
        if p[at] == 0 {
            at += 1;
        } else {
            if end - at < 2 {
                return None;
            }
            let data = p[at + 1] as usize;
            if data > end - at - 2 {
                return None;
            }
            match option_valid::<R>(p, at - start, at, data, hop_by_hop, sizes, seen) {
                Some(next) => seen = next,
                None => return None,
            }
            at += 2 + data;
        }
    }
    Some(seen)
}

/// Where a header lies in its chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Place {
    /// Where it starts in the packet.
    at: usize,
    /// It is the first header after the fixed header.
    first: bool,
    /// It is the last header of the chain.
    last: bool,
}

/// The Fragment header at `at` of `p`, with `offset`, `more` and naming
/// `next`, the last of its chain when `last`, in a packet of `sizes`, for
/// the node `R` (RFC 8200 section 4.5): no jumbogram; not naming
/// Hop-by-Hop Options when its offset is zero; and unless an atomic
/// fragment, the last header, its data a multiple of eight octets unless
/// it is the last fragment, ending within 65,535 octets of reassembled
/// payload, and the first fragment's data holding every header through the
/// upper-layer header (RFC 7112 section 5).
fn fragment_valid<R: Recognizes>(
    p: &[u8],
    at: usize,
    last: bool,
    fragment: Fragment,
    sizes: Sizes,
) -> Option<bool> {
    if sizes.payload > PAYLOAD_MAX {
        return None;
    }
    let offset = fragment.offset as usize;
    if (offset == 0) & (fragment.next_header == HOP_BY_HOP) {
        return None;
    }
    if (offset == 0) & !fragment.more {
        return Some(false);
    }
    if !last {
        return None;
    }
    let length = p.len() - at - 8;
    if fragment.more & !length.is_multiple_of(8) {
        return None;
    }
    if at - HEADER + 8 * offset + length > PAYLOAD_MAX {
        return None;
    }
    if (offset == 0) & !chain_complete::<R>(p, fragment.next_header, at + 8, p.len()) {
        return None;
    }
    Some(true)
}

/// The extension header `header` of `p` at `place`, in a packet of
/// `sizes`, after the headers whose options `seen` holds, for the node `R`:
/// Hop-by-Hop Options first, the options of an options header
/// ([`options_valid`]), a Routing header with no segments left (this node
/// knows no Routing Type, RFC 8200 section 4.4), a Fragment header as
/// [`fragment_valid`] asks, and no Authentication Header. `None` when it
/// may not be sent.
fn header_valid<R: Recognizes>(
    p: &[u8],
    place: Place,
    header: Extension,
    sizes: Sizes,
    seen: Seen,
) -> Option<Seen> {
    let at = place.at;
    match header {
        Extension::HopByHop { .. } => {
            if !place.first {
                return None;
            }
            let end = at + 8 + 8 * (p[at + 1] as usize);
            options_valid::<R>(p, at, end, true, sizes, seen)
        }
        Extension::DestinationOptions { .. } => {
            let end = at + 8 + 8 * (p[at + 1] as usize);
            options_valid::<R>(p, at, end, false, sizes, seen)
        }
        Extension::Routing { segments_left, .. } => {
            if segments_left != 0 {
                return None;
            }
            Some(seen)
        }
        Extension::Fragment {
            next_header,
            offset,
            more,
            identification,
        } => {
            let fragment = Fragment {
                next_header,
                offset,
                more,
                identification,
            };
            let Some(data) = fragment_valid::<R>(p, at, place.last, fragment, sizes) else {
                return None;
            };
            Some(Seen {
                alert: seen.alert,
                rsvp: seen.rsvp,
                jumbo: seen.jumbo,
                fragment: true,
                fragment_data: data,
            })
        }
        Extension::Authentication { .. } => None,
    }
}

/// The extension headers `headers` that `p` holds from the end of its
/// fixed header, in a packet of `sizes`, each as [`header_valid`] asks, for
/// the node `R`. `None` when one may not be sent; else what they hold.
fn headers_valid<R: Recognizes>(p: &[u8], headers: &[Extension], sizes: Sizes) -> Option<Seen> {
    let mut seen = Seen {
        alert: false,
        rsvp: false,
        jumbo: false,
        fragment: false,
        fragment_data: false,
    };
    let mut at = HEADER;
    let mut i = 0;
    while i < headers.len() {
        let header = headers[i];
        let place = Place {
            at,
            first: i == 0,
            last: i + 1 == headers.len(),
        };
        match header_valid::<R>(p, place, header, sizes, seen) {
            Some(next) => seen = next,
            None => return None,
        }
        if matches!(header, Extension::Fragment { .. }) {
            at += 8;
        } else {
            at += 8 + 8 * (p[at + 1] as usize);
        }
        i += 1;
    }
    Some(seen)
}

/// Whether a Fragment header follows in the headers of `p` from the header
/// `next` at `at` to `end`, each skipped by its length (`rfc/ip`'s
/// `chainHasFragment`): a jumbogram has none (RFC 2675 section 3).
const fn fragment_follows(p: &[u8], next: u8, at: usize, end: usize) -> bool {
    let mut next = next;
    let mut at = at;
    loop {
        if next == FRAGMENT {
            return true;
        }
        if !((next == HOP_BY_HOP) | (next == ROUTING) | (next == DESTINATION) | (next == AH)) {
            return false;
        }
        if end - at < 2 {
            return false;
        }
        let size = extension_size(next, p[at + 1]);
        if size > end - at {
            return false;
        }
        next = p[at];
        at += size;
    }
}

/// The Authentication Header at `at` of `p` as a sender writes it (RFC
/// 4302 sections 2.2 to 2.4, `rfc/ip`'s `AhEncodes`): its fixed fields, a
/// length of at least twelve octets and a multiple of eight within the
/// packet, the reserved field zero, and an SPI of at least 256.
const fn ah_valid(p: &[u8], at: usize) -> bool {
    let left = p.len() - at;
    if left < 12 {
        return false;
    }
    let size = extension_size(AH, p[at + 1]);
    if ah_misaligned(AH, size) {
        return false;
    }
    if size > left {
        return false;
    }
    (be16(p, at + 2) == 0) & (be32(p, at + 4) >= 256)
}

/// ESP at `at` of `p` as a sender writes it (RFC 4303 section 2,
/// `rfc/ip`'s `EspEncodes`): an SPI of at least 256, the Sequence Number,
/// and at least two octets after them.
const fn esp_valid(p: &[u8], at: usize) -> bool {
    if p.len() - at < 10 {
        return false;
    }
    be32(p, at) >= 256
}

/// What follows the header chain of `p`, at `at`, named `next`, its
/// headers holding `seen`, for the node `R`: no extension header the walk
/// would go on to; No Next Header; an Authentication Header or ESP as
/// [`ah_valid`] and [`esp_valid`] ask; or an upper-layer protocol the node
/// handles, RSVP with a Router Alert for RSVP (RFC 2711 section 3).
fn tail_valid<R: Recognizes>(p: &[u8], next: u8, at: usize, seen: Seen) -> bool {
    if (next == HOP_BY_HOP) | (next == ROUTING) | (next == FRAGMENT) | (next == DESTINATION) {
        return false;
    }
    if next == NO_NEXT {
        return true;
    }
    if next == AH {
        return ah_valid(p, at);
    }
    if next == ESP {
        return esp_valid(p, at);
    }
    if (next == ICMPV6) | R::upper(next) {
        return (next != RSVP) | seen.rsvp;
    }
    false
}

/// Whether `p`, a packet of `sizes` written from the extension headers
/// `headers`, the first named by `next`, that take `chain` octets after its
/// fixed header, is one a node `R` may send: its headers
/// ([`headers_valid`]); what follows them ([`tail_valid`]), unless they end
/// at a fragment's data; a jumbogram with its Jumbo Payload option and no
/// Fragment header (RFC 2675 section 3).
fn valid<R: Recognizes>(
    p: &[u8],
    next: u8,
    headers: &[Extension],
    chain: usize,
    sizes: Sizes,
) -> bool {
    let Some(seen) = headers_valid::<R>(p, headers, sizes) else {
        return false;
    };
    let after = HEADER + chain;
    let last = after_chain(next, headers);
    if !seen.fragment_data && !tail_valid::<R>(p, last, after, seen) {
        return false;
    }
    if sizes.payload > PAYLOAD_MAX {
        if !seen.jumbo {
            return false;
        }
        if seen.fragment {
            return false;
        }
        if (last == AH) & fragment_follows(p, AH, after, p.len()) {
            return false;
        }
    }
    true
}

/// The Next Header field after the chain `headers`, the first named by
/// `next`.
fn after_chain(next: u8, headers: &[Extension]) -> u8 {
    let mut naming = next;
    let mut i = 0;
    while i < headers.len() {
        naming = names(headers[i]);
        i += 1;
    }
    naming
}

/// Writes a whole packet into the front of `out` (RFC 8200 sections 3 and
/// 4): the fixed header of `header`, its Next Header naming the first of
/// `headers`; the extension headers `headers` in order, each with the Next
/// Header it names, its options area or Routing data read in place from
/// `backing`; then `body`, the octets after them (the upper-layer header
/// and data, an Authentication Header or ESP, a fragment's data). Payload
/// Length counts the octets after the fixed header, or is zero for a
/// jumbogram, whose Hop-by-Hop Options carry its Jumbo Payload option (RFC
/// 2675 section 2). Gives the packet's length, or `None` when `out` is too
/// short, a header has no layout, a header is not the one the Next Header
/// before it names, or the packet is not one a node sends to a node `R`
/// (`valid`: no header or option its receiver must refuse, and no rule
/// on sending broken; RFC 8200 sections 4 to 4.5, RFC 2675, RFC 2711, RFC
/// 4302, RFC 4303, RFC 7112).
pub fn encode<R: Recognizes>(
    out: &mut [u8],
    header: &Outgoing,
    headers: &[Extension],
    backing: &[u8],
    body: &[u8],
) -> Option<usize> {
    if out.len() < HEADER {
        return None;
    }
    if header.flow_label > 0xf_ffff {
        return None;
    }
    if !linked(header.next_header, headers) {
        return None;
    }
    let Some(chain) = chain_size(headers, backing.len()) else {
        return None;
    };
    if body.len() > PACKET_PAYLOAD_MAX - chain {
        return None;
    }
    let payload = chain + body.len();
    if payload > out.len() - HEADER {
        return None;
    }
    let end = HEADER + payload;
    let field = if payload > PAYLOAD_MAX {
        0
    } else {
        payload as u16
    };
    put_fixed(out, header, field);
    put_chain(out, headers, backing);
    out[HEADER + chain..end].copy_from_slice(body);
    let sizes = Sizes { field, payload };
    if valid::<R>(&out[..end], header.next_header, headers, chain, sizes) {
        Some(end)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `decode` for the node the tests mean: `Receiver`.
    fn decode(p: &[u8]) -> Result<Packet, Error> {
        super::decode::<Receiver>(p)
    }

    const ME: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    const YOU: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

    fn packet(next: u8, payload: &[u8]) -> std::vec::Vec<u8> {
        let mut p = vec![0u8; 40 + payload.len()];
        let header = Outgoing {
            traffic_class: 0,
            flow_label: 0,
            next_header: next,
            hop_limit: 64,
            source: YOU,
            destination: ME,
        };
        assert!(write(&mut p, &header));
        p[40..].copy_from_slice(payload);
        p
    }

    fn eight(first: &[u8]) -> std::vec::Vec<u8> {
        let mut h = first.to_vec();
        h.resize(8, 0);
        h
    }

    #[test]
    fn a_packet_walks_to_its_upper_layer_header() {
        let p = packet(17, &[0; 8]);
        let d = decode(&p).unwrap();
        assert_eq!(
            d.tail,
            Tail::Upper {
                protocol: 17,
                at: 40
            }
        );
        assert_eq!((d.end, d.field, d.source, d.destination), (48, 6, YOU, ME));
        let mut hbh = eight(&[60, 0, 1, 4]);
        hbh.extend_from_slice(&eight(&[17, 0, 1, 4]));
        hbh.extend_from_slice(&[0; 8]);
        let d = decode(&packet(0, &hbh)).unwrap();
        assert_eq!(
            (d.tail, d.field),
            (
                Tail::Upper {
                    protocol: 17,
                    at: 56
                },
                48
            )
        );
        let d = decode(&packet(59, &[1, 2, 3])).unwrap();
        assert_eq!(d.tail, Tail::NoNext { at: 40 });
    }

    #[test]
    fn an_icmp6_error_or_redirect_is_seen_through_its_headers() {
        // Destination Unreachable, Redirect: carried; Echo Request: not.
        assert!(carries_icmp6_error_or_redirect(&packet(58, &[1, 0, 0, 0])));
        assert!(carries_icmp6_error_or_redirect(&packet(
            58,
            &[137, 0, 0, 0]
        )));
        assert!(!carries_icmp6_error_or_redirect(&packet(
            58,
            &[128, 0, 0, 0]
        )));
        // Through a Destination Options header, and through a first fragment.
        let mut dst = eight(&[58]);
        dst.extend_from_slice(&[3, 0, 0, 0]);
        assert!(carries_icmp6_error_or_redirect(&packet(60, &dst)));
        let mut first = eight(&[58, 0, 0, 1]);
        first.extend_from_slice(&[2, 0, 0, 0]);
        assert!(carries_icmp6_error_or_redirect(&packet(44, &first)));
        // A later fragment, another protocol, ESP: no upper layer to read.
        let mut later = eight(&[58, 0, 0, 9]);
        later.extend_from_slice(&[2, 0, 0, 0]);
        assert!(!carries_icmp6_error_or_redirect(&packet(44, &later)));
        assert!(!carries_icmp6_error_or_redirect(&packet(17, &[1, 0, 0, 0])));
        assert!(!carries_icmp6_error_or_redirect(&packet(50, &[1, 0, 0, 0])));
        // The type octet past the Payload Length, and a packet cut short.
        let mut cut = packet(58, &[1, 0, 0, 0]);
        cut[4..6].copy_from_slice(&[0, 0]);
        cut[6] = 58;
        assert!(!carries_icmp6_error_or_redirect(&cut));
        assert!(!carries_icmp6_error_or_redirect(&[0x60; 39]));
    }

    #[test]
    fn options_are_acted_on_by_their_type() {
        // Skipped (00), discarded (01), and the two Parameter Problems.
        assert!(decode(&packet(0, &eight(&[17, 0, 0x3e, 4]))).is_ok());
        for (kind, action) in [(0x40, 1), (0x80, 2), (0xc0, 3)] {
            assert_eq!(
                decode(&packet(0, &eight(&[17, 0, kind, 4]))),
                Err(Error::OptionUnrecognized(42, action))
            );
        }
        // An option past its header.
        assert_eq!(
            decode(&packet(60, &eight(&[17, 0, 1, 5]))),
            Err(Error::OptionOverrun(43))
        );
        // Router Alert has two octets in Hop-by-Hop Options; in Destination
        // Options it is an option of action 00.
        assert!(decode(&packet(0, &eight(&[17, 0, 5, 2]))).is_ok());
        assert_eq!(
            decode(&packet(0, &eight(&[17, 0, 5, 4]))),
            Err(Error::OptionOverrun(43))
        );
        assert!(decode(&packet(60, &eight(&[17, 0, 5, 4]))).is_ok());
        // Hop-by-Hop Options only first.
        assert_eq!(
            decode(&packet(60, &eight(&[0, 0, 1, 4]))),
            Err(Error::HopByHopMisplaced(40))
        );
        // A Routing header with segments left.
        assert_eq!(
            decode(&packet(43, &eight(&[17, 0, 0, 1]))),
            Err(Error::RoutingUnrecognized(42))
        );
        // A header past the payload.
        assert_eq!(
            decode(&packet(60, &[17, 1, 1, 4, 0, 0, 0, 0])),
            Err(Error::ExtOverrun(41))
        );
    }

    /// A Hop-by-Hop header holding a Jumbo Payload option of `length`, with
    /// `data` octets of option data, then UDP; the Payload Length `base`.
    fn jumbogram(length: u32, data: u8, base: u16, total: usize) -> std::vec::Vec<u8> {
        let mut p = vec![0u8; total];
        p[0] = 0x60;
        p[4..6].copy_from_slice(&base.to_be_bytes());
        p[40] = 17;
        p[42] = 194;
        p[43] = data;
        p[44..48].copy_from_slice(&length.to_be_bytes());
        p
    }

    #[test]
    fn a_jumbogram_has_its_jumbo_payload_length() {
        let p = jumbogram(70_000, 4, 0, 40 + 70_000 + 3);
        let d = decode(&p).unwrap();
        assert_eq!(
            (d.end, d.tail),
            (
                70_040,
                Tail::Upper {
                    protocol: 17,
                    at: 48
                }
            )
        );
        assert_eq!(
            decode(&jumbogram(65_535, 4, 0, 40 + 65_535)),
            Err(Error::JumboMalformed(44))
        );
        assert_eq!(
            decode(&jumbogram(70_000, 5, 0, 40 + 70_000)),
            Err(Error::OptionOverrun(43))
        );
        assert_eq!(
            decode(&jumbogram(70_000, 4, 8, 40 + 70_000)),
            Err(Error::JumboMalformed(42))
        );
        assert_eq!(
            decode(&jumbogram(70_000, 4, 0, 40 + 70_000 - 1)),
            Err(Error::Truncated)
        );
        // Payload Length zero with no Hop-by-Hop header is an empty payload.
        let d = decode(&packet(17, &[])).unwrap();
        assert_eq!(d.end, 40);
        // With one and no Jumbo Payload option, it is an error.
        let mut empty = packet(0, &eight(&[17, 0, 1, 4]));
        empty[4] = 0;
        empty[5] = 0;
        assert_eq!(decode(&empty), Err(Error::JumboMalformed(4)));
        // Payload Length zero with Next Header Hop-by-Hop and an absent or
        // cut-short Hop-by-Hop header is an extension-header overrun, not a
        // missing Jumbo Payload option.
        let mut bare = packet(0, &[]);
        bare[4] = 0;
        bare[5] = 0;
        assert_eq!(decode(&bare), Err(Error::ExtOverrun(6)));
        let mut one = bare.clone();
        one.push(59);
        assert_eq!(decode(&one), Err(Error::ExtOverrun(6)));
        for pad in [0x00u8, 0xffu8] {
            for extra in 2..=7 {
                let mut short = bare.clone();
                short.resize(40 + extra, pad);
                assert_eq!(decode(&short), Err(Error::ExtOverrun(41)));
            }
        }
        let mut cut = packet(0, &eight(&[59, 1, 1, 4]));
        cut[4] = 0;
        cut[5] = 0;
        assert_eq!(decode(&cut), Err(Error::ExtOverrun(41)));
        // A Jumbo Payload option in Destination Options.
        let mut dest = vec![17, 0, 194, 4];
        dest.extend_from_slice(&70_000u32.to_be_bytes());
        assert_eq!(
            decode(&packet(60, &dest)),
            Err(Error::OptionUnrecognized(42, 3))
        );
    }

    #[test]
    fn fragments_are_checked_before_reassembly() {
        // An atomic fragment goes on to the header after it.
        let atomic = packet(44, &[17, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(
            decode(&atomic).unwrap().tail,
            Tail::Upper {
                protocol: 17,
                at: 48
            }
        );
        let first = packet(44, &[17, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(decode(&first).unwrap().tail, Tail::Fragment { at: 40 });
        // M set and a length not a multiple of eight.
        let odd = packet(44, &[17, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0]);
        assert_eq!(decode(&odd), Err(Error::FragmentMisaligned));
        // Past 65,535 once reassembled.
        let far = packet(44, &[17, 0, 0xff, 0xf8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(decode(&far), Err(Error::FragmentTooLong(42)));
        // A first fragment that ends inside its TCP header.
        let cut = packet(44, &[6, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(decode(&cut), Err(Error::FirstFragmentIncomplete));
        // A first fragment naming Hop-by-Hop Options.
        let hbh = packet(44, &[0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(decode(&hbh), Err(Error::HopByHopMisplaced(40)));
    }

    #[test]
    fn ipsec_headers_end_the_walk() {
        let mut ah = eight(&[17, 4, 0, 0, 0, 0, 1, 0]);
        ah.extend_from_slice(&[0; 16]);
        assert_eq!(
            decode(&packet(51, &ah)).unwrap().tail,
            Tail::Ipsec {
                protocol: 51,
                at: 40
            }
        );
        assert_eq!(
            decode(&packet(51, &[17, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])),
            Err(Error::IpsecMalformed { at: 40, field: 6 })
        );
        assert_eq!(
            decode(&packet(50, &[0, 0, 1, 0, 0, 0, 0, 1])).unwrap().tail,
            Tail::Ipsec {
                protocol: 50,
                at: 40
            }
        );
        assert_eq!(
            decode(&packet(50, &[0, 0, 0, 0, 0, 0, 0, 1])),
            Err(Error::IpsecMalformed { at: 40, field: 6 })
        );
        // After a Destination Options header, which names them at 40.
        for next in [51, 50] {
            assert_eq!(
                decode(&packet(60, &[next, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0])),
                Err(Error::IpsecMalformed { at: 48, field: 40 })
            );
        }
    }

    #[test]
    fn a_quote_walks_to_its_upper_layer_header() {
        let mut q = packet(60, &eight(&[17, 0, 1, 4]));
        q.extend_from_slice(&[0; 8]);
        assert_eq!(upper(&q, q[6], 40), Some((17, 48)));
        assert_eq!(upper(&q[..44], q[6], 40), None);
        let later = packet(44, &[17, 0, 0, 9, 0, 0, 0, 1]);
        assert_eq!(upper(&later, later[6], 40), None);
    }

    #[test]
    fn a_written_header_reads_back() {
        let mut out = [0xaau8; 48];
        let header = Outgoing {
            traffic_class: 0xb8,
            flow_label: 0x1_2345,
            next_header: 17,
            hop_limit: 9,
            source: YOU,
            destination: ME,
        };
        assert!(write(&mut out, &header));
        assert_eq!(&out[..8], &[0x6b, 0x81, 0x23, 0x45, 0, 8, 17, 9]);
        assert_eq!(decode(&out).unwrap().source, YOU);
        let wide = Outgoing {
            flow_label: 0x10_0000,
            ..header
        };
        assert!(!write(&mut out, &wide));
        assert!(!write(&mut out[..39], &header));
    }

    #[test]
    fn the_fixed_header_reads_without_a_walk() {
        let p = packet(200, &[1, 2, 3]);
        let f = fixed(&p).unwrap();
        assert_eq!((f.payload_length, f.next_header, f.hop_limit), (3, 200, 64));
        assert_eq!((f.source, f.destination), (YOU, ME));
        assert_eq!(fixed(&p[..39]), None);
        let mut four = p;
        four[0] = 0x45;
        assert_eq!(fixed(&four), None);
    }

    #[test]
    fn a_rejoined_packet_names_the_fragment_s_next_header() {
        let mut unit = packet(FRAGMENT, &[17, 0, 0, 1, 0, 0, 0, 9]);
        unit[1] = 0x30;
        unit.extend_from_slice(&[7; 24]);
        assert!(rejoin(&mut unit, 6, 17, 1));
        assert_eq!((unit[1], unit[6]), (0x10, 17));
        assert_eq!(u16::from_be_bytes([unit[4], unit[5]]), 32);
        assert!(!rejoin(&mut unit, 72, 17, 1));
        assert!(!rejoin(&mut unit[..39], 6, 17, 1));
    }

    #[test]
    fn a_fragment_header_reads_back() {
        let fragment = Fragment {
            next_header: 17,
            offset: 0x1abc,
            more: true,
            identification: 0xdead_beef,
        };
        let octets = fragment_octets(&fragment);
        assert_eq!(octets, [17, 0, 0xd5, 0xe1, 0xde, 0xad, 0xbe, 0xef]);
        let mut p = packet(FRAGMENT, &octets);
        assert_eq!(fragment_at(&p, 40), Some(fragment));
        assert_eq!(fragment_at(&p, 41), None);
        assert_eq!(fragment_at(&p, 49), None);
        p[1] = 0x2f;
        assert_eq!(ecn(&p), 2);
    }

    fn outgoing(next: u8) -> Outgoing {
        Outgoing {
            traffic_class: 0x12,
            flow_label: 0x3_4567,
            next_header: next,
            hop_limit: 64,
            source: YOU,
            destination: ME,
        }
    }

    fn options(next: u8, area: Span) -> crate::ip::Extension {
        crate::ip::Extension::HopByHop {
            next_header: next,
            options: area,
        }
    }

    fn destination(next: u8, area: Span) -> crate::ip::Extension {
        crate::ip::Extension::DestinationOptions {
            next_header: next,
            options: area,
        }
    }

    fn span(start: usize, end: usize) -> Span {
        Span { start, end }
    }

    #[test]
    fn a_packet_without_extension_headers_is_its_fixed_header_and_body() {
        let body = [1, 2, 3, 4, 5, 6, 7, 8];
        let mut out = [0xaa; 60];
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(17), &[], &[], &body),
            Some(48)
        );
        let mut written = [0; 48];
        assert!(write(&mut written, &outgoing(17)));
        written[40..].copy_from_slice(&body);
        assert_eq!(out[..48], written);
        assert_eq!(out[48..], [0xaa; 12]);
        // The buffer must hold the packet.
        assert_eq!(
            encode::<Receiver>(&mut [0; 47], &outgoing(17), &[], &[], &body),
            None
        );
        assert_eq!(
            encode::<Receiver>(&mut [0; 39], &outgoing(59), &[], &[], &[]),
            None
        );
        let mut wide = outgoing(17);
        wide.flow_label = 0x10_0000;
        assert_eq!(encode::<Receiver>(&mut out, &wide, &[], &[], &body), None);
    }

    #[test]
    fn a_header_chain_is_written_in_order_and_reads_back() {
        // Hop-by-Hop: Router Alert (MLD, value 0) at offset 2, PadN of two.
        // Destination Options: PadN of four. Routing: type 4, Segments
        // Left 0. An atomic fragment. Then eight octets of UDP.
        let backing = [5, 2, 0, 0, 1, 0, 1, 4, 0, 0, 0, 0, 9, 9, 9, 9];
        let headers = [
            options(DESTINATION, span(0, 6)),
            destination(ROUTING, span(6, 12)),
            crate::ip::Extension::Routing {
                next_header: FRAGMENT,
                routing_type: 4,
                segments_left: 0,
                data: span(12, 16),
            },
            crate::ip::Extension::Fragment {
                next_header: 17,
                offset: 0,
                more: false,
                identification: 0x0102_0304,
            },
        ];
        let body = [0x11; 8];
        let mut out = [0; 128];
        let end =
            encode::<Receiver>(&mut out, &outgoing(HOP_BY_HOP), &headers, &backing, &body).unwrap();
        assert_eq!(end, 40 + 8 + 8 + 8 + 8 + 8);
        assert_eq!(out[40..48], [60, 0, 5, 2, 0, 0, 1, 0]);
        assert_eq!(out[48..56], [43, 0, 1, 4, 0, 0, 0, 0]);
        assert_eq!(out[56..64], [44, 0, 4, 0, 9, 9, 9, 9]);
        assert_eq!(out[64..72], [17, 0, 0, 0, 1, 2, 3, 4]);
        assert_eq!(out[72..80], body);
        let d = decode(&out[..end]).unwrap();
        assert_eq!(
            (d.tail, d.end, d.field),
            (
                Tail::Upper {
                    protocol: 17,
                    at: 72
                },
                80,
                64
            )
        );
        assert_eq!(fixed(&out).unwrap().payload_length, 40);
    }

    #[test]
    fn a_header_chain_breaking_a_rule_on_sending_is_refused() {
        let body = [0x11; 8];
        let mut out = [0; 128];
        let mut send = |next: u8, headers: &[crate::ip::Extension], backing: &[u8]| {
            encode::<Receiver>(&mut out, &outgoing(next), headers, backing, &body)
        };
        // Router Alert at an odd offset, twice, or in Destination Options.
        assert!(send(0, &[options(17, span(0, 6))], &[1, 0, 5, 2, 0, 0]).is_some());
        assert_eq!(
            send(0, &[options(17, span(0, 6))], &[0, 5, 2, 0, 0, 0]),
            None
        );
        assert!(send(0, &[options(17, span(0, 6))], &[5, 2, 0, 0, 0, 0]).is_some());
        let twice = [5, 2, 0, 0, 5, 2, 0, 0, 1, 2, 0, 0, 0, 0];
        assert_eq!(send(0, &[options(17, span(0, 14))], &twice), None);
        assert_eq!(
            send(60, &[destination(17, span(0, 6))], &[5, 2, 0, 0, 0, 0]),
            None
        );
        // PadN data not zero.
        assert_eq!(
            send(0, &[options(17, span(0, 6))], &[1, 4, 0, 0, 0, 1]),
            None
        );
        // Options that overrun their header, or an option this node does
        // not know whose action is to discard.
        assert_eq!(
            send(0, &[options(17, span(0, 6))], &[1, 5, 0, 0, 0, 0]),
            None
        );
        assert_eq!(
            send(60, &[destination(17, span(0, 6))], &[0x80, 4, 0, 0, 0, 0]),
            None
        );
        assert!(send(60, &[destination(17, span(0, 6))], &[0x1e, 4, 0, 0, 0, 0]).is_some());
        // Hop-by-Hop Options not first, a Routing header with Segments Left,
        // an Authentication Header in the chain, a header of a length not a
        // multiple of eight, a Next Header that names another header.
        let hbh = [options(17, span(0, 6))];
        assert_eq!(
            send(
                60,
                &[destination(0, span(0, 6)), hbh[0]],
                &[1, 4, 0, 0, 0, 0]
            ),
            None
        );
        let routing = crate::ip::Extension::Routing {
            next_header: 17,
            routing_type: 4,
            segments_left: 1,
            data: span(0, 4),
        };
        assert_eq!(send(43, &[routing], &[0; 4]), None);
        let ah = crate::ip::Extension::Authentication {
            next_header: 17,
            spi: 0x1234,
            sequence: 1,
            icv: span(0, 12),
        };
        assert_eq!(send(51, &[ah], &[0; 12]), None);
        assert_eq!(send(0, &[options(17, span(0, 5))], &[1, 3, 0, 0, 0]), None);
        assert_eq!(send(17, &hbh, &[1, 4, 0, 0, 0, 0]), None);
        assert_eq!(send(60, &hbh, &[5, 2, 0, 0, 0, 0]), None);
        let two = [options(60, span(0, 6)), options(17, span(0, 6))];
        assert_eq!(send(0, &two, &[1, 4, 0, 0, 0, 0]), None);
        // RSVP carries a Router Alert for RSVP.
        assert_eq!(send(46, &[], &[]), None);
        assert_eq!(
            send(0, &[options(46, span(0, 6))], &[5, 2, 0, 0, 1, 0]),
            None
        );
        assert!(send(0, &[options(46, span(0, 6))], &[5, 2, 0, 1, 1, 0]).is_some());
    }

    #[test]
    fn fragments_and_ipsec_headers_are_sent_as_their_rules_ask() {
        let first = crate::ip::Extension::Fragment {
            next_header: 17,
            offset: 0,
            more: true,
            identification: 7,
        };
        let mut out = [0; 128];
        // A first fragment holds the whole UDP header, eight octets of data.
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 16]),
            Some(64)
        );
        assert_eq!(decode(&out[..64]).unwrap().tail, Tail::Fragment { at: 40 });
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 12]),
            None
        );
        let tcp = crate::ip::Extension::Fragment {
            next_header: 6,
            offset: 0,
            more: true,
            identification: 7,
        };
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[tcp], &[], &[0; 16]),
            None
        );
        let wide = crate::ip::Extension::Fragment {
            next_header: 17,
            offset: 0x2000,
            more: false,
            identification: 7,
        };
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[wide], &[], &[0; 16]),
            None
        );
        // An Authentication Header: reserved field zero, SPI at least 256.
        let mut ah = [
            17, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(AH), &[], &[], &ah),
            Some(64)
        );
        ah[3] = 1;
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(AH), &[], &[], &ah),
            None
        );
        ah[3] = 0;
        ah[6] = 0;
        ah[7] = 0xff;
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(AH), &[], &[], &ah),
            None
        );
        // ESP: SPI at least 256, two octets after its fixed fields.
        let esp = [0, 0, 1, 0, 0, 0, 0, 1, 2, 17];
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(ESP), &[], &[], &esp),
            Some(50)
        );
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(ESP), &[], &[], &esp[..9]),
            None
        );
        assert_eq!(
            encode::<Receiver>(
                &mut out,
                &outgoing(ESP),
                &[],
                &[],
                &[0, 0, 0, 0xff, 0, 0, 0, 1, 2, 17]
            ),
            None
        );
        // No Next Header.
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(NO_NEXT), &[], &[], &[1, 2, 3]),
            Some(43)
        );
    }

    #[test]
    fn a_jumbogram_carries_its_length_in_its_jumbo_payload_option() {
        let payload: u32 = 70_000;
        let jumbo = [194, 4, 0, 1, 0x11, 0x70];
        assert_eq!(u32::from_be_bytes([0, 1, 0x11, 0x70]), payload);
        let body = std::vec![0x33u8; payload as usize - 8];
        let mut out = std::vec![0u8; 40 + payload as usize];
        let end = encode::<Receiver>(
            &mut out,
            &outgoing(0),
            &[options(17, span(0, 6))],
            &jumbo,
            &body,
        );
        assert_eq!(end, Some(40 + payload as usize));
        assert_eq!(out[4..6], [0, 0]);
        assert_eq!(decode(&out).unwrap().end, 70_040);
        // The option off its 4n + 2 alignment, or a length that is not the
        // payload's.
        let off = [0, 194, 4, 0, 1, 0x11, 0x70, 0, 0, 0, 0, 0, 0, 0];
        let mut wide = std::vec![0u8; 40 + payload as usize + 8];
        assert_eq!(
            encode::<Receiver>(
                &mut wide,
                &outgoing(0),
                &[options(17, span(0, 14))],
                &off,
                &body
            ),
            None
        );
        let short = [194, 4, 0, 1, 0x11, 0x6f];
        assert_eq!(
            encode::<Receiver>(
                &mut out,
                &outgoing(0),
                &[options(17, span(0, 6))],
                &short,
                &body
            ),
            None
        );
        // A small packet with a Jumbo Payload option.
        let small = [194, 4, 0, 0, 0, 16];
        assert_eq!(
            encode::<Receiver>(
                &mut [0; 64],
                &outgoing(0),
                &[options(17, span(0, 6))],
                &small,
                &[0; 8]
            ),
            None
        );
    }

    /// A node that knows option type 0x80 and handles UDP and protocol
    /// 200, whose header is sixteen octets.
    struct Knows;

    impl Recognizes for Knows {
        fn option(kind: u8) -> bool {
            kind == 0x80
        }
        fn upper(next: u8) -> bool {
            (next == 17) | (next == 200)
        }
        fn upper_length(next: u8) -> u64 {
            if next == 200 { 16 } else { 0 }
        }
    }

    #[test]
    fn what_may_be_sent_depends_on_what_the_receiver_recognizes() {
        let mut out = [0; 128];
        let known = [destination(17, span(0, 6))];
        let area = [0x80, 4, 1, 2, 3, 4];
        assert!(encode::<Knows>(&mut out, &outgoing(60), &known, &area, &[0; 8]).is_some());
        assert_eq!(
            encode::<Receiver>(&mut out, &outgoing(60), &known, &area, &[0; 8]),
            None
        );
        // A protocol the node does not handle, one it does.
        assert_eq!(
            encode::<Knows>(&mut out, &outgoing(6), &[], &[], &[0; 20]),
            None
        );
        assert!(encode::<Knows>(&mut out, &outgoing(200), &[], &[], &[0; 3]).is_some());
        // A first fragment holds the whole header of protocol 200.
        let first = crate::ip::Extension::Fragment {
            next_header: 200,
            offset: 0,
            more: true,
            identification: 7,
        };
        assert_eq!(
            encode::<Knows>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 8]),
            None
        );
        assert!(encode::<Knows>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 16]).is_some());
        assert!(
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 8]).is_some()
        );
    }

    #[test]
    fn the_decoder_reads_for_the_node_the_encoder_sends_to() {
        let mut out = [0; 128];
        // An option only `Knows` recognizes: its decoder takes the packet,
        // the receiver's refuses it (RFC 8200 section 4.2).
        let known = [destination(17, span(0, 6))];
        let area = [0x80, 4, 1, 2, 3, 4];
        let end = encode::<Knows>(&mut out, &outgoing(60), &known, &area, &[0; 8]).unwrap();
        assert!(super::decode::<Knows>(&out[..end]).is_ok());
        assert_eq!(decode(&out[..end]), Err(Error::OptionUnrecognized(42, 2)));
        // A first fragment holds the whole header of protocol 200 only for
        // the node that measures it at sixteen octets.
        let first = crate::ip::Extension::Fragment {
            next_header: 200,
            offset: 0,
            more: true,
            identification: 7,
        };
        let end =
            encode::<Receiver>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 8]).unwrap();
        assert!(decode(&out[..end]).is_ok());
        assert_eq!(
            super::decode::<Knows>(&out[..end]),
            Err(Error::FirstFragmentIncomplete)
        );
        let end = encode::<Knows>(&mut out, &outgoing(FRAGMENT), &[first], &[], &[0; 16]).unwrap();
        assert!(super::decode::<Knows>(&out[..end]).is_ok());
    }
}
