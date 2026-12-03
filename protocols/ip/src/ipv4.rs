//! A whole IPv4 header over the octets of a datagram: read where they lie,
//! and a header without options written in front of a datagram's data (RFC
//! 791 section 3.1, RFC 1122 section 3.2.1).
//!
//! `decode` checks a datagram in the order `rfc/ip`'s receiver does
//! (`decode4`): the length of a header, the version, the IHL, the header
//! there, its checksum, Total Length against the header and the octets,
//! then the options (`check_v4_option_contents`). It refuses exactly the
//! octets that break a rule a receiver must reject for, and gives the
//! header's fields. The rules a receiver may reject for (the reserved flag,
//! padding after End of Option List, a misaligned fragment, a repeated
//! option, two source routes) it leaves to its caller: RFC 791 3.2, "must
//! accept any datagram that it can interpret". On delivery to this host it
//! also refuses a source route that is not complete (RFC 1122 3.2.1.8 (c)).
//!
//! `write` writes the header a host sends: twenty octets, no options, not a
//! fragment, Total Length the octets it is written in front of, and the
//! header checksum.

use fictionet_codec::checksum::{Internet, internet};

use crate::ip::{Direction, check_v4_option_contents};

/// The minimum header length in octets (RFC 791 section 3.1).
pub const HEADER_MIN: usize = 20;
/// The fragment offset unit in octets (RFC 791 section 3.1).
pub const FRAGMENT_OFFSET_UNIT: usize = 8;
/// Minimum IPv4 datagram size forwarded without fragmentation (RFC 791 section 3.2).
pub const MIN_FORWARD_MTU: u16 = 68;
/// The most octets a header has: an IHL of fifteen.
pub const HEADER_MAX: usize = 60;
/// The most octets a datagram has: Total Length is sixteen bits.
pub const TOTAL_MAX: usize = 65535;

/// Why octets are not a datagram a receiver takes (`rfc/ip`'s
/// `Ipv4Error`, the rules a receiver must reject for).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer octets than the fixed header, the header or Total Length.
    Truncated,
    /// A version other than 4 (RFC 1122 3.2.1.1).
    BadVersion,
    /// An IHL below five (RFC 791 3.1).
    BadIhl,
    /// A header checksum that does not verify (RFC 1122 3.2.1.2).
    BadChecksum,
    /// Total Length below the header's length.
    BadTotalLength,
    /// An option that does not frame or breaks a rule of its definition
    /// (RFC 791 3.1), or on delivery a source route that is not complete.
    Option,
}

/// Every field of a header (RFC 791 3.1), read from its octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "the three flags of the header, each a bit on the wire"
)]
pub struct Header {
    /// The header's length in octets: IHL times four.
    pub header_len: usize,
    /// Total Length, the datagram's octets with its header.
    pub total_len: usize,
    /// Type of Service.
    pub tos: u8,
    /// Identification.
    pub identification: u16,
    /// The reserved flag, bit 0 of the flags.
    pub reserved: bool,
    /// Don't Fragment.
    pub dont_fragment: bool,
    /// More Fragments.
    pub more_fragments: bool,
    /// Fragment Offset, in eight-octet units.
    pub fragment_offset: u16,
    /// Time to Live.
    pub ttl: u8,
    /// Protocol.
    pub protocol: u8,
    /// Header Checksum, as carried.
    pub checksum: u16,
    /// Source Address.
    pub source: u32,
    /// Destination Address.
    pub destination: u32,
}

/// Big-endian 16 bits at `at` and `at + 1` of `p`, which holds them.
const fn be16(p: &[u8], at: usize) -> u16 {
    ((p[at] as u16) << 8) | (p[at + 1] as u16)
}

/// Big-endian 32 bits from `at` to `at + 3` of `p`, which holds them.
const fn be32(p: &[u8], at: usize) -> u32 {
    ((p[at] as u32) << 24)
        | ((p[at + 1] as u32) << 16)
        | ((p[at + 2] as u32) << 8)
        | (p[at + 3] as u32)
}

/// The fields of the header of `header_len` octets at the front of `p`,
/// whose Total Length is `total_len`.
#[cfg_attr(not(feature = "small"), inline(always))]
const fn fields(p: &[u8], header_len: usize, total_len: usize) -> Header {
    let flags = be16(p, 6);
    Header {
        header_len,
        total_len,
        tos: p[1],
        identification: be16(p, 4),
        reserved: flags & 0x8000 != 0,
        dont_fragment: flags & 0x4000 != 0,
        more_fragments: flags & 0x2000 != 0,
        fragment_offset: flags & 0x1fff,
        ttl: p[8],
        protocol: p[9],
        checksum: be16(p, 10),
        source: be32(p, 12),
        destination: be32(p, 16),
    }
}

/// Whether the options of the header of `header_len` octets at the front of
/// `p` pass the IPv4 options check in `direction`: a header of twenty
/// octets has none.
#[cfg_attr(not(feature = "small"), inline(always))]
fn options_ok(p: &[u8], header_len: usize, direction: Direction) -> bool {
    if header_len <= HEADER_MIN {
        return true;
    }
    options_checked(p, header_len, direction)
}

/// The options check over the header of `header_len` octets, more than
/// twenty and at most sixty, at the front of `p`, copied beside it.
// Off the datagram path: options are rare.
#[inline(never)]
fn options_checked(p: &[u8], header_len: usize, direction: Direction) -> bool {
    let mut held = [0u8; HEADER_MAX];
    held[..header_len].copy_from_slice(&p[..header_len]);
    matches!(
        check_v4_option_contents(&held, header_len, direction),
        Ok(())
    )
}

/// The header of `p` when the first octet is not `0x45` (bad version, bad
/// IHL, or options present). Out of line so the common 20-octet header
/// path stays in registers.
#[cold]
#[inline(never)]
fn decode_other(p: &[u8], first: u8, direction: Direction) -> Result<Header, Error> {
    if first >> 4 != 4 {
        return Err(Error::BadVersion);
    }
    let header_len = ((first & 15) as usize) * 4;
    if header_len < HEADER_MIN {
        return Err(Error::BadIhl);
    }
    if p.len() < header_len {
        return Err(Error::Truncated);
    }
    if internet(&p[..header_len]) != 0 {
        return Err(Error::BadChecksum);
    }
    let total_len = be16(p, 2) as usize;
    if total_len < header_len {
        return Err(Error::BadTotalLength);
    }
    if p.len() < total_len {
        return Err(Error::Truncated);
    }
    if !options_ok(p, header_len, direction) {
        return Err(Error::Option);
    }
    Ok(fields(p, header_len, total_len))
}

/// The header of the datagram whose octets begin `p`, the link's payload
/// (`rfc/ip`'s `decode4`). Octets after Total Length are the link's
/// padding. `direction` is `Receive` for a reader of the datagram, and
/// `Deliver` for the host it is addressed to.
///
/// # Errors
///
/// The first rule `decode4` finds broken, in its order: the fixed header
/// there, the version, the IHL, the header there, its checksum, Total
/// Length at least the header and there, the options.
// Inlined across crates: the header it gives is then read in registers
// where the caller uses it, not returned through memory.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn decode(p: &[u8], direction: Direction) -> Result<Header, Error> {
    if p.len() < HEADER_MIN {
        return Err(Error::Truncated);
    }
    let w0 = be32(p, 0);
    let first = (w0 >> 24) as u8;
    if first != 0x45 {
        return decode_other(p, first, direction);
    }
    let w1 = be32(p, 4);
    let w2 = be32(p, 8);
    let source = be32(p, 12);
    let destination = be32(p, 16);
    let sum =
        u64::from(w0) + u64::from(w1) + u64::from(w2) + u64::from(source) + u64::from(destination);
    if Internet::of_total(sum).value() != 0 {
        return Err(Error::BadChecksum);
    }
    let total_len = (w0 & 0xffff) as usize;
    if total_len < HEADER_MIN {
        return Err(Error::BadTotalLength);
    }
    if p.len() < total_len {
        return Err(Error::Truncated);
    }
    let flags = (w1 & 0xffff) as u16;
    Ok(Header {
        header_len: HEADER_MIN,
        total_len,
        tos: ((w0 >> 16) & 0xff) as u8,
        identification: (w1 >> 16) as u16,
        reserved: flags & 0x8000 != 0,
        dont_fragment: flags & 0x4000 != 0,
        more_fragments: flags & 0x2000 != 0,
        fragment_offset: flags & 0x1fff,
        ttl: (w2 >> 24) as u8,
        protocol: ((w2 >> 16) & 0xff) as u8,
        checksum: (w2 & 0xffff) as u16,
        source,
        destination,
    })
}

/// The fields of a header a host sends: no options, and not a fragment
/// (RFC 1122 3.3.3: a host sends a datagram whole).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outgoing {
    /// Type of Service.
    pub tos: u8,
    /// Identification.
    pub identification: u16,
    /// Don't Fragment.
    pub dont_fragment: bool,
    /// Time to Live.
    pub ttl: u8,
    /// Protocol.
    pub protocol: u8,
    /// Source Address.
    pub source: u32,
    /// Destination Address.
    pub destination: u32,
}

/// Writes `value` big-endian at `at` of `out`, which holds it.
fn put16(out: &mut [u8], at: usize, value: u16) {
    out[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian from `at` of `out`, which holds it.
#[cfg_attr(not(feature = "small"), inline(always))]
fn put32(out: &mut [u8], at: usize, value: u32) {
    out[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian from `at` of `out`, which holds it.
#[cfg_attr(not(feature = "small"), inline(always))]
fn put64(out: &mut [u8], at: usize, value: u64) {
    out[at..at + 8].copy_from_slice(&value.to_be_bytes());
}

/// Writes the header of `header` into the front of `out`, a datagram of
/// `out.len()` octets whose data follows the header: version 4, IHL 5, the
/// Type of Service, Total Length, the Identification, the flags with More
/// Fragments clear and offset 0, the Time to Live, the Protocol, the
/// addresses and the header checksum (RFC 791 3.1). Gives `false`, and
/// writes nothing, when `out` is shorter than the header or longer than
/// Total Length can say.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn write(out: &mut [u8], header: &Outgoing) -> bool {
    if out.len() < HEADER_MIN {
        return false;
    }
    if out.len() > TOTAL_MAX {
        return false;
    }
    let total = out.len() as u16;
    let ver_tos = 0x4500u16 | u16::from(header.tos);
    let flags: u16 = if header.dont_fragment { 0x4000 } else { 0 };
    let ttl_proto = (u16::from(header.ttl) << 8) | u16::from(header.protocol);
    let sum = Internet::of_total(
        u64::from(ver_tos)
            + u64::from(total)
            + u64::from(header.identification)
            + u64::from(flags)
            + u64::from(ttl_proto)
            + u64::from(header.source)
            + u64::from(header.destination),
    )
    .value();
    put64(
        out,
        0,
        (u64::from(ver_tos) << 48)
            | (u64::from(total) << 32)
            | (u64::from(header.identification) << 16)
            | u64::from(flags),
    );
    put64(
        out,
        8,
        (u64::from(ttl_proto) << 48) | (u64::from(sum) << 32) | u64::from(header.source),
    );
    put32(out, 16, header.destination);
    true
}

/// Writes an IPv4 fragment header into the front of `out`, a fragment of
/// `out.len()` octets whose data follows the 20-octet header: version 4,
/// IHL 5, Type of Service, Total Length, Identification, DF/MF flags,
/// 13-bit Fragment Offset (in 8-octet units), TTL, Protocol, addresses,
/// and header checksum (RFC 791 section 3.1, 3.2).
///
/// Gives `false`, and writes nothing, when `out` is shorter than 20 or
/// longer than 65,535 octets, when `fragment_offset > 0x1fff`, when
/// `more_fragments` is set and the payload length is not a multiple of 8
/// octets (RFC 791 section 3.2), or when `header.dont_fragment` is set
/// together with `more_fragments` or a nonzero `fragment_offset`.
pub fn write_fragment(
    out: &mut [u8],
    header: &Outgoing,
    more_fragments: bool,
    fragment_offset: u16,
) -> bool {
    if out.len() < HEADER_MIN {
        return false;
    }
    if out.len() > TOTAL_MAX {
        return false;
    }
    if fragment_offset > 0x1fff {
        return false;
    }
    let payload_len = out.len() - HEADER_MIN;
    if more_fragments & !payload_len.is_multiple_of(8) {
        return false;
    }
    if header.dont_fragment & (more_fragments | (fragment_offset != 0)) {
        return false;
    }
    let total = out.len() as u16;
    let ver_tos = 0x4500u16 | u16::from(header.tos);
    let df_bit: u16 = if header.dont_fragment { 0x4000 } else { 0 };
    let mf_bit: u16 = if more_fragments { 0x2000 } else { 0 };
    let flags: u16 = df_bit | mf_bit | fragment_offset;
    let ttl_proto = (u16::from(header.ttl) << 8) | u16::from(header.protocol);
    let sum = Internet::of_total(
        u64::from(ver_tos)
            + u64::from(total)
            + u64::from(header.identification)
            + u64::from(flags)
            + u64::from(ttl_proto)
            + u64::from(header.source)
            + u64::from(header.destination),
    )
    .value();
    put64(
        out,
        0,
        (u64::from(ver_tos) << 48)
            | (u64::from(total) << 32)
            | (u64::from(header.identification) << 16)
            | u64::from(flags),
    );
    put64(
        out,
        8,
        (u64::from(ttl_proto) << 48) | (u64::from(sum) << 32) | u64::from(header.source),
    );
    put32(out, 16, header.destination);
    true
}

/// The header an ICMP error quotes, as far as a receiver reads it: the
/// protocol of the datagram it quotes, and where its header ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quoted {
    /// Protocol.
    pub protocol: u8,
    /// The header's length in octets: IHL times four.
    pub header_len: usize,
}

/// The header at the front of `q`, the quote of an ICMP error ("Internet
/// Header + 64 bits of Original Data Datagram", RFC 792), when it is there
/// to name the protocol (`rfc/ip`'s `quotedProtocol`, RFC 1122 3.2.2: the
/// protocol number "MUST be extracted from the original header"): twenty
/// octets, version 4, an IHL of at least five, and the whole header.
#[must_use]
pub const fn quoted(q: &[u8]) -> Option<Quoted> {
    if q.len() < HEADER_MIN {
        return None;
    }
    let first = q[0];
    if first >> 4 != 4 {
        return None;
    }
    let header_len = ((first & 15) as usize) * 4;
    if header_len < HEADER_MIN {
        return None;
    }
    if q.len() < header_len {
        return None;
    }
    Some(Quoted {
        protocol: q[9],
        header_len,
    })
}

/// The ECN codepoint of the header at the front of `p`, which holds its
/// first two octets: the two low bits of the Type of Service octet (RFC
/// 3168 section 5).
#[must_use]
pub const fn ecn(p: &[u8]) -> u8 {
    p[1] & 3
}

/// Makes the header of `header_len` octets at the front of `unit`, the
/// first fragment's header in front of a reassembled datagram's whole
/// data, the datagram's (RFC 791 3.2: "TL <- TDL+(IHL*4)", the offset-zero
/// fragment's header with More Fragments and Fragment Offset cleared; RFC
/// 3168 5.3: `ecn` as its ECN codepoint), and its header checksum. Gives
/// `false`, and writes nothing, when `header_len` is not a header's length
/// within `unit` or `unit` is longer than Total Length can say.
pub fn rejoin(unit: &mut [u8], header_len: usize, ecn: u8) -> bool {
    if header_len < HEADER_MIN {
        return false;
    }
    if header_len > HEADER_MAX {
        return false;
    }
    if unit.len() < header_len {
        return false;
    }
    if unit.len() > TOTAL_MAX {
        return false;
    }
    let total = unit.len() as u16;
    let flags = be16(unit, 6) & 0xc000;
    unit[1] = (unit[1] & 0xfc) | (ecn & 3);
    put16(unit, 2, total);
    put16(unit, 6, flags);
    put16(unit, 10, 0);
    let sum = internet(&unit[..header_len]);
    put16(unit, 10, sum);
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A datagram from 192.0.2.1 to 192.0.2.2 of protocol 17 whose header
    /// carries `options`, padded to a whole word, and eight octets of data.
    fn datagram(options: &[u8]) -> std::vec::Vec<u8> {
        let header = 20 + options.len().div_ceil(4) * 4;
        let mut p = vec![0u8; header + 8];
        p[0] = 0x40 | (header / 4) as u8;
        p[2..4].copy_from_slice(&((header + 8) as u16).to_be_bytes());
        p[8] = 64;
        p[9] = 17;
        p[12..16].copy_from_slice(&[192, 0, 2, 1]);
        p[16..20].copy_from_slice(&[192, 0, 2, 2]);
        p[20..20 + options.len()].copy_from_slice(options);
        let sum = internet(&p[..header]);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
        p
    }

    /// `p` with its header checksum made right again.
    fn summed(mut p: std::vec::Vec<u8>) -> std::vec::Vec<u8> {
        let header = usize::from(p[0] & 15) * 4;
        p[10] = 0;
        p[11] = 0;
        let sum = internet(&p[..header]);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
        p
    }

    #[test]
    fn a_datagram_gives_every_field() {
        let mut p = datagram(&[]);
        p[1] = 0xb8;
        p[4..6].copy_from_slice(&0x1234u16.to_be_bytes());
        p[6..8].copy_from_slice(&0x6005u16.to_be_bytes());
        let p = summed(p);
        let h = decode(&p, Direction::Receive).unwrap();
        assert_eq!(
            (h.header_len, h.total_len, h.tos, h.identification),
            (20, 28, 0xb8, 0x1234)
        );
        assert_eq!(
            (
                h.reserved,
                h.dont_fragment,
                h.more_fragments,
                h.fragment_offset
            ),
            (false, true, true, 5)
        );
        assert_eq!(
            (h.ttl, h.protocol, h.source, h.destination),
            (64, 17, 0xc000_0201, 0xc000_0202)
        );
        assert_eq!(h.checksum, u16::from_be_bytes([p[10], p[11]]));
    }

    #[test]
    fn the_first_broken_rule_is_the_error() {
        let good = datagram(&[]);
        assert_eq!(
            decode(&good[..19], Direction::Receive),
            Err(Error::Truncated)
        );
        let mut v = good.clone();
        v[0] = 0x55;
        assert_eq!(decode(&v, Direction::Receive), Err(Error::BadVersion));
        let mut ihl = good.clone();
        ihl[0] = 0x44;
        assert_eq!(decode(&ihl, Direction::Receive), Err(Error::BadIhl));
        let mut long = good.clone();
        long[0] = 0x4f;
        assert_eq!(decode(&long, Direction::Receive), Err(Error::Truncated));
        let mut sum = good.clone();
        sum[10] ^= 1;
        assert_eq!(decode(&sum, Direction::Receive), Err(Error::BadChecksum));
        let mut total = good.clone();
        total[2..4].copy_from_slice(&19u16.to_be_bytes());
        assert_eq!(
            decode(&summed(total), Direction::Receive),
            Err(Error::BadTotalLength)
        );
        let mut past = good.clone();
        past[2..4].copy_from_slice(&29u16.to_be_bytes());
        assert_eq!(
            decode(&summed(past), Direction::Receive),
            Err(Error::Truncated)
        );
        // Octets past Total Length are the link's padding.
        let mut padded = good;
        padded.extend_from_slice(&[0; 6]);
        assert!(decode(&padded, Direction::Receive).is_ok());
    }

    #[test]
    fn rules_a_receiver_may_reject_for_are_left_to_the_caller() {
        // The reserved flag, a misaligned fragment, padding after End of
        // Option List, a repeated option.
        let mut flags = datagram(&[]);
        flags[6] = 0xa0;
        assert!(decode(&summed(flags), Direction::Receive).is_ok());
        assert!(decode(&datagram(&[1, 0, 9, 9]), Direction::Receive).is_ok());
        assert!(
            decode(
                &datagram(&[7, 7, 4, 0, 0, 0, 0, 7, 7, 4, 0, 0, 0, 0]),
                Direction::Receive
            )
            .is_ok()
        );
    }

    #[test]
    fn options_are_framed_and_checked() {
        let taken: [&[u8]; 5] = [
            &[7, 7, 4, 0, 0, 0, 0],
            &[131, 7, 8, 1, 2, 3, 4],
            &[200, 3, 9],
            &[148, 4, 0, 0],
            &[68, 8, 5, 0, 0, 0, 0, 0],
        ];
        for options in taken {
            assert!(
                decode(&datagram(options), Direction::Deliver).is_ok(),
                "{options:?}"
            );
        }
        let refused: [&[u8]; 6] = [
            &[200, 9, 0, 0],
            &[200, 1, 0, 0],
            &[7, 7, 5, 0, 0, 0, 0],
            &[148, 6, 0, 0, 0, 0],
            &[68, 8, 5, 2, 0, 0, 0, 0],
            &[1, 1, 1, 7],
        ];
        for options in refused {
            assert_eq!(
                decode(&datagram(options), Direction::Receive),
                Err(Error::Option),
                "{options:?}"
            );
        }
        // A source route not complete is read, and refused on delivery.
        let open = datagram(&[137, 7, 4, 1, 2, 3, 4]);
        assert!(decode(&open, Direction::Receive).is_ok());
        assert_eq!(decode(&open, Direction::Deliver), Err(Error::Option));
    }

    #[test]
    fn a_written_header_reads_back() {
        let mut out = [0xaau8; 48];
        let header = Outgoing {
            tos: 0x10,
            identification: 7,
            dont_fragment: true,
            ttl: 64,
            protocol: 6,
            source: 0x0a00_0001,
            destination: 0x0a00_0002,
        };
        assert!(write(&mut out, &header));
        assert_eq!(internet(&out[..20]), 0);
        let h = decode(&out, Direction::Receive).unwrap();
        assert_eq!((h.header_len, h.total_len, h.tos), (20, 48, 0x10));
        assert_eq!(
            (h.identification, h.dont_fragment, h.more_fragments),
            (7, true, false)
        );
        assert_eq!(
            (h.ttl, h.protocol, h.source, h.destination),
            (64, 6, 0x0a00_0001, 0x0a00_0002)
        );
        assert!(!write(&mut out[..19], &header));
    }

    #[test]
    fn a_quote_names_its_protocol() {
        let d = datagram(&[7, 7, 4, 0, 0, 0, 0]);
        assert_eq!(
            quoted(&d),
            Some(Quoted {
                protocol: 17,
                header_len: 28
            })
        );
        assert_eq!(quoted(&d[..28]).map(|q| q.header_len), Some(28));
        assert_eq!(quoted(&d[..27]), None);
        assert_eq!(quoted(&d[..19]), None);
        let mut six = d.clone();
        six[0] = 0x67;
        assert_eq!(quoted(&six), None);
        let mut short = d;
        short[0] = 0x44;
        assert_eq!(quoted(&short), None);
    }

    #[test]
    fn a_rejoined_header_is_the_whole_datagram_s() {
        let mut first = datagram(&[]);
        first[1] = 0xb9;
        first[6..8].copy_from_slice(&0xe000u16.to_be_bytes());
        let mut unit = summed(first);
        unit.extend_from_slice(&[5; 16]);
        assert!(rejoin(&mut unit, 20, 3));
        let h = decode(&unit, Direction::Receive).unwrap();
        assert_eq!((h.total_len, h.tos), (44, 0xbb));
        assert_eq!(
            (
                h.reserved,
                h.dont_fragment,
                h.more_fragments,
                h.fragment_offset
            ),
            (true, true, false, 0)
        );
        assert!(!rejoin(&mut unit, 19, 0));
        assert!(!rejoin(&mut unit[..18], 20, 0));
    }
}
