//! A whole IPv6 packet over its octets: the fixed header and the walk over
//! its extension headers to the upper-layer header, read where they lie;
//! the walk over a quoted packet's headers; and the fixed header written in
//! front of a packet's payload (RFC 8200 sections 3 and 4).
//!
//! `decode` reads a packet as `rfc/ip`'s `ipv6Walk` does, for a node that
//! recognizes no option beyond Pad1, `PadN`, Router Alert (RFC 2711) and
//! Jumbo Payload (RFC 2675), and hands every upper-layer protocol to its
//! caller, which answers for the protocols it has no transport for. It
//! refuses exactly the packets that break a rule a node must reject for,
//! with the first such rule; and a first fragment without its whole header
//! chain, which RFC 7112 section 5 says a node SHOULD discard. The rules a
//! node may reject for (`PadN` data not zero, an option off its alignment)
//! it leaves alone.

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
    /// An option runs past its header, or Router Alert or Jumbo Payload
    /// has a length other than its own.
    OptionOverrun(usize),
    /// An option this node does not recognize whose two high bits are not
    /// 00, and those two bits (RFC 8200 section 4.2).
    OptionUnrecognized(usize, u8),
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
    IpsecMalformed(usize),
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
/// option of a length greater than 65,535 (RFC 2675 section 3): the error
/// of its options, or the missing option.
const fn missing_jumbo(p: &[u8]) -> Error {
    if p.len() < HEADER + 8 {
        return Error::JumboMalformed(4);
    }
    let end = HEADER + 8 + 8 * (p[HEADER + 1] as usize);
    if p.len() < end {
        return Error::JumboMalformed(4);
    }
    match options(p, HEADER + 2, end, Carrier::HopByHop, 0) {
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
/// `walkOptions`): Pad1 and `PadN` skipped, Router Alert (in Hop-by-Hop
/// Options) and Jumbo Payload checked, an option of another type skipped
/// when its two high bits are 00 and refused otherwise.
const fn options(
    p: &[u8],
    at: usize,
    to: usize,
    carrier: Carrier,
    base: usize,
) -> Result<(), Error> {
    let hop_by_hop = matches!(carrier, Carrier::HopByHop);
    let mut at = at;
    while at < to {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if to - at < 2 {
                return Err(Error::OptionOverrun(at));
            }
            let data = p[at + 1] as usize;
            if data > to - at - 2 {
                return Err(Error::OptionOverrun(at + 1));
            }
            match option(p, at, data, hop_by_hop, base) {
                Ok(()) => {}
                Err(error) => return Err(error),
            }
            at += 2 + data;
        }
    }
    Ok(())
}

/// The option of type other than Pad1 at `at` of `p`, its `data` octets of
/// data within its header: whether the packet goes on past it.
const fn option(
    p: &[u8],
    at: usize,
    data: usize,
    hop_by_hop: bool,
    base: usize,
) -> Result<(), Error> {
    let kind = p[at];
    if kind == PAD_N {
        return Ok(());
    }
    if (kind == ROUTER_ALERT) & hop_by_hop {
        if data != 2 {
            return Err(Error::OptionOverrun(at + 1));
        }
        return Ok(());
    }
    if kind == JUMBO {
        return jumbo_option(p, at, data, hop_by_hop, base);
    }
    if kind >> 6 == 0 {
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

/// The size of the upper-layer header of `next` at `at` of `p`, read as
/// zero past `end` (`rfc/ip`'s `upperHeaderSize` for a node that measures
/// no other protocol): TCP's Data Offset and at least twenty, eight for UDP
/// and ESP, eight for an `ICMPv6` message RFC 4443 defines and four for
/// another, IPv4's IHL and at least twenty, forty for IPv6, else one.
const fn upper_size(p: &[u8], next: u8, at: usize, end: usize) -> usize {
    match next {
        6 => {
            let offset = 4 * (bounded(p, at, 12, end) / 16) as usize;
            if offset > 20 { offset } else { 20 }
        }
        17 | 50 => 8,
        58 => match bounded(p, at, 0, end) {
            1 | 2 | 3 | 4 | 128 | 129 => 8,
            _ => 4,
        },
        4 => {
            let ihl = 4 * (bounded(p, at, 0, end) % 16) as usize;
            if ihl > 20 { ihl } else { 20 }
        }
        41 => 40,
        _ => 1,
    }
}

/// Octet `offset` from `at` of `p`, at most `end`, read as zero at and
/// past `end`; `at` is at most `end`, which is at most `p.len()`.
const fn bounded(p: &[u8], at: usize, offset: usize, end: usize) -> u8 {
    if offset < end - at { p[at + offset] } else { 0 }
}

/// Whether the headers of `p` from `next` at `at` to `end` hold every
/// header through the upper-layer header (`rfc/ip`'s `chainComplete`,
/// RFC 7112 section 5).
const fn chain_complete(p: &[u8], next: u8, at: usize, end: usize) -> bool {
    let mut next = next;
    let mut at = at;
    loop {
        if next == NO_NEXT {
            return true;
        }
        if !chained(next) {
            return upper_size(p, next, at, end) <= end - at;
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

/// The upper-layer protocol of a quoted packet `q` and where its header
/// starts, from the header `next` at `at` (`rfc/ip`'s `chainUpperAt`):
/// `None` when the quote ends inside a header, holds a fragment other than
/// the first, ESP or No Next Header (RFC 4443 section 2.4 (d)).
#[must_use]
pub const fn upper(q: &[u8], next: u8, at: usize) -> Option<(u8, usize)> {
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
        if ah_misaligned(next, size) {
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
/// lengths ([`upper`]), not checked, since the packets that call for an
/// error usually break a rule, over the octets up to the end of its
/// payload; the type is the upper-layer header's first octet there.
#[must_use]
pub fn carries_icmp6_error_or_redirect(p: &[u8]) -> bool {
    if p.len() < HEADER {
        return false;
    }
    let limit = inspect_length(p);
    let Some((next, at)) = upper(&p[..limit], p[6], HEADER) else {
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
const fn step(p: &[u8], bounds: Bounds, next: u8, at: usize, field: usize, first: bool) -> Step {
    if next == NO_NEXT {
        return Step::End(Tail::NoNext { at });
    }
    if (next == HOP_BY_HOP) & !first {
        return Step::Refused(Error::HopByHopMisplaced(field));
    }
    if (next == HOP_BY_HOP) | (next == DESTINATION) | (next == ROUTING) {
        return extension(p, bounds, next, at, field);
    }
    if next == FRAGMENT {
        return fragment(p, bounds, at, field);
    }
    if next == AH {
        return ah(p, bounds.end, at);
    }
    if next == ESP {
        return esp(p, bounds.end, at);
    }
    Step::End(Tail::Upper { protocol: next, at })
}

/// A Hop-by-Hop Options, Destination Options or Routing header `next` at
/// `at`: the header after it, or the packet refused.
const fn extension(p: &[u8], bounds: Bounds, next: u8, at: usize, field: usize) -> Step {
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
        match options(p, at + 2, at + size, carrier, bounds.base) {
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
/// goes on to the header after it (RFC 6946); another ends the walk.
const fn fragment(p: &[u8], bounds: Bounds, at: usize, field: usize) -> Step {
    let end = bounds.end;
    if bounds.payload > PAYLOAD_MAX {
        return Step::Refused(Error::JumboMalformed(at));
    }
    if end - at < 8 {
        return Step::Refused(Error::ExtOverrun(field));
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
    if (offset == 0) & !chain_complete(p, next, at + 8, end) {
        return Step::Refused(Error::FirstFragmentIncomplete);
    }
    Step::End(Tail::Fragment { at })
}

/// An Authentication Header at `at` of a packet ending at `end`: its fixed
/// fields there, a length RFC 4302 section 2.2 allows in IPv6, and an SPI
/// not zero (`rfc/ip`'s `ahMeaning`).
const fn ah(p: &[u8], end: usize, at: usize) -> Step {
    if end - at < 12 {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    let size = extension_size(AH, p[at + 1]);
    if ah_misaligned(AH, size) {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    if size > end - at {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    if be32(p, at + 4) == 0 {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    Step::End(Tail::Ipsec { protocol: AH, at })
}

/// An ESP header at `at` of a packet ending at `end`: its SPI and Sequence
/// Number there, the SPI not zero (`rfc/ip`'s `espMeaning`).
const fn esp(p: &[u8], end: usize, at: usize) -> Step {
    if end - at < 8 {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    if be32(p, at) == 0 {
        return Step::Refused(Error::IpsecMalformed(at));
    }
    Step::End(Tail::Ipsec { protocol: ESP, at })
}

/// The walk over the headers of `p` from the first after the fixed header
/// (`rfc/ip`'s `walkChain` from the IPv6 header).
const fn walk(p: &[u8], bounds: Bounds) -> Result<(Tail, usize), Error> {
    let mut next = p[6];
    let mut at = HEADER;
    let mut field = 6;
    let mut first = true;
    let mut going = step(p, bounds, next, at, field, first);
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
        going = step(p, bounds, next, at, field, first);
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
pub const fn decode(p: &[u8]) -> Result<Packet, Error> {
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
            && let Err(error) = options(p, HEADER + 2, hbh_end, Carrier::HopByHop, 0)
        {
            return Err(error);
        }
    }
    let payload = payload_length(p, base);
    if p.len() - HEADER < payload {
        return Err(Error::Truncated);
    }
    if (base == 0) & (p[6] == HOP_BY_HOP) & (payload <= PAYLOAD_MAX) {
        return Err(missing_jumbo(p));
    }
    let bounds = Bounds {
        end: HEADER + payload,
        payload,
        base,
    };
    match walk(p, bounds) {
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
    /// Source Address.
    pub source: u128,
    /// Destination Address.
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
    let payload = (out.len() - HEADER) as u16;
    let first = 0x6000_0000 | ((header.traffic_class as u32) << 20) | header.flow_label;
    out[0..4].copy_from_slice(&first.to_be_bytes());
    out[4..6].copy_from_slice(&payload.to_be_bytes());
    out[6] = header.next_header;
    out[7] = header.hop_limit;
    out[8..24].copy_from_slice(&header.source.to_be_bytes());
    out[24..40].copy_from_slice(&header.destination.to_be_bytes());
    true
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

#[cfg(test)]
mod tests {
    use super::*;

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
            Err(Error::IpsecMalformed(40))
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
            Err(Error::IpsecMalformed(40))
        );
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
}
