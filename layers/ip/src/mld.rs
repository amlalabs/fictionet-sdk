//! `MLDv2` on the wire: Multicast Listener Query and Version 2 Multicast
//! Listener Report messages (RFC 3810 section 5).
//!
//! `MLDv2` is a sub-protocol of `ICMPv6` (Next Header 58), so checksums
//! cover the IPv6 pseudo-header and the entire message (`icmp::checksum6`
//! and `icmp::seal6`, RFC 3810 sections 5.1.2 and 5.2.2).

use fictionet_proto_ip::icmp::{checksum6, seal6};

/// `ICMPv6` type for a Multicast Listener Query (RFC 3810 sections 5 and 5.1).
pub const QUERY_TYPE: u8 = 130;
/// `ICMPv6` type for a Version 2 Multicast Listener Report (RFC 3810
/// sections 5 and 5.2).
pub const V2_REPORT_TYPE: u8 = 143;
/// Link-scope all-nodes multicast address, `ff02::1` (RFC 3810 sections
/// 5.1.15 and 6).
pub const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
/// Link-scope all `MLDv2`-capable routers multicast address, `ff02::16`
/// (RFC 3810 section 5.2.14).
pub const ALL_MLDV2_ROUTERS: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0016;
/// Minimum length of an `MLDv2` Multicast Listener Query in octets, up
/// through Number of Sources (RFC 3810 section 5.1.10).
pub const QUERY_MIN_LEN: usize = 28;
/// Length of the fixed Version 2 Multicast Listener Report header in
/// octets, before the first Multicast Address Record (RFC 3810 section 5.2).
pub const REPORT_HEADER_LEN: usize = 8;
/// Length of a Multicast Address Record header in octets, with zero
/// sources and zero auxiliary data (RFC 3810 section 5.2).
pub const RECORD_HEADER_LEN: usize = 20;
/// Length in octets of a Version 2 Multicast Listener Report carrying a
/// single Multicast Address Record with no source addresses and no
/// auxiliary data (RFC 3810 section 5.2).
pub const SINGLE_REPORT_LEN: usize = 28;

/// Multicast Address Record types in a Version 2 Multicast Listener Report
/// (RFC 3810 section 5.2.12).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RecordType {
    /// Current-State Record: interface filter mode is `INCLUDE` (`1`).
    ModeIsInclude = 1,
    /// Current-State Record: interface filter mode is `EXCLUDE` (`2`).
    ModeIsExclude = 2,
    /// Filter-Mode-Change Record: interface changed to `INCLUDE` (`3`).
    ChangeToInclude = 3,
    /// Filter-Mode-Change Record: interface changed to `EXCLUDE` (`4`).
    ChangeToExclude = 4,
    /// Source-List-Change Record: additional sources allowed (`5`).
    AllowNewSources = 5,
    /// Source-List-Change Record: old sources blocked (`6`).
    BlockOldSources = 6,
}

impl RecordType {
    /// The wire Record Type octet (RFC 3810 section 5.2.12).
    #[must_use]
    pub const fn wire_type(self) -> u8 {
        match self {
            Self::ModeIsInclude => 1,
            Self::ModeIsExclude => 2,
            Self::ChangeToInclude => 3,
            Self::ChangeToExclude => 4,
            Self::AllowNewSources => 5,
            Self::BlockOldSources => 6,
        }
    }

    /// The `RecordType` for a wire Record Type octet, or `None` for an
    /// unrecognized value (RFC 3810 section 5.2.12).
    #[must_use]
    pub const fn from_wire_type(byte: u8) -> Option<Self> {
        match byte {
            1 => Some(Self::ModeIsInclude),
            2 => Some(Self::ModeIsExclude),
            3 => Some(Self::ChangeToInclude),
            4 => Some(Self::ChangeToExclude),
            5 => Some(Self::AllowNewSources),
            6 => Some(Self::BlockOldSources),
            _ => None,
        }
    }
}

/// An `MLDv2` Multicast Listener Query message (RFC 3810 section 5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Query {
    /// Maximum Response Code, encoding Maximum Response Delay in
    /// milliseconds (RFC 3810 section 5.1.3).
    pub max_resp_code: u16,
    /// Zero for a General Query, or the queried multicast address for a
    /// Multicast Address (and Source) Specific Query (RFC 3810 section 5.1.5).
    pub multicast_address: u128,
    /// Number of Source Addresses carried in the Query (RFC 3810 section
    /// 5.1.10).
    pub num_sources: u16,
}

/// A single Multicast Address Record with no source list (RFC 3810
/// section 5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportRecord {
    /// The record type (RFC 3810 section 5.2.12).
    pub record_type: RecordType,
    /// The multicast address to which the record pertains (RFC 3810
    /// section 5.2.8).
    pub multicast_address: u128,
}

/// Why octets are not a valid `MLDv2` message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer octets than required by the message header, source list, or
    /// auxiliary data.
    Truncated,
    /// The `ICMPv6` Type octet does not match the expected `MLDv2` message
    /// type (`130` for Query, `143` for Version 2 Report).
    BadType,
    /// The `ICMPv6` Code / Reserved octet at offset 1 is not zero.
    BadCode,
    /// The `ICMPv6` checksum over the pseudo-header and message does not
    /// verify (RFC 3810 sections 5.1.2 and 5.2.2).
    BadChecksum,
    /// The Multicast Address Record Type octet is not in `1..=6` (RFC 3810
    /// section 5.2.12).
    BadRecordType,
}

/// Big-endian 16 bits at `at` and `at + 1` of `p`, which holds them.
const fn be16(p: &[u8], at: usize) -> u16 {
    ((p[at] as u16) << 8) | (p[at + 1] as u16)
}

/// Big-endian 128 bits from `at` to `at + 15` of `p`, which holds them.
const fn be128(p: &[u8], at: usize) -> u128 {
    let mut value = 0u128;
    let mut i = 0;
    while i < 16 {
        value = (value << 8) | (p[at + i] as u128);
        i += 1;
    }
    value
}

/// Writes `value` big-endian at `at` of `out`, which holds it.
fn put16(out: &mut [u8], at: usize, value: u16) {
    out[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian from `at` of `out`, which holds it.
fn put128(out: &mut [u8], at: usize, value: u128) {
    out[at..at + 16].copy_from_slice(&value.to_be_bytes());
}

/// Derives Maximum Response Delay in milliseconds from the 16-bit Maximum
/// Response Code (RFC 3810 section 5.1.3).
#[must_use]
pub const fn max_response_delay_ms(code: u16) -> u32 {
    if code < 32768 {
        code as u32
    } else {
        let exp = ((code >> 12) & 0x7) as u32;
        let mant = (code & 0x0fff) as u32;
        (mant | 0x1000) << (exp + 3)
    }
}

/// Reads an `MLDv2` Multicast Listener Query from `p` without verifying
/// its `ICMPv6` checksum (RFC 3810 section 5.1). Any octets past the last
/// source address are ignored (RFC 3810 section 5.1.12).
///
/// # Errors
///
/// `Truncated` when `p` is shorter than `QUERY_MIN_LEN` or shorter than
/// `QUERY_MIN_LEN + 16 * num_sources`; `BadType` when `p[0]` is not `130`;
/// `BadCode` when `p[1]` is not `0`.
#[inline]
pub const fn decode_query_unchecked(p: &[u8]) -> Result<Query, Error> {
    if p.len() < QUERY_MIN_LEN {
        return Err(Error::Truncated);
    }
    if p[0] != QUERY_TYPE {
        return Err(Error::BadType);
    }
    if p[1] != 0 {
        return Err(Error::BadCode);
    }
    let num_sources = be16(p, 26);
    let needed = QUERY_MIN_LEN + (num_sources as usize) * 16;
    if p.len() < needed {
        return Err(Error::Truncated);
    }
    Ok(Query {
        max_resp_code: be16(p, 4),
        multicast_address: be128(p, 8),
        num_sources,
    })
}

/// Decodes an `MLDv2` Multicast Listener Query from `p`, verifying the
/// `ICMPv6` checksum over the pseudo-header `(src, dst, p.len(), 58)` and
/// all of `p` (RFC 3810 sections 5.1 and 5.1.2).
///
/// # Errors
///
/// `Truncated` when `p` is shorter than `QUERY_MIN_LEN` or its source list;
/// `BadChecksum` when the `ICMPv6` checksum does not verify; `BadType`
/// when `p[0]` is not `130`; `BadCode` when `p[1]` is not `0`.
#[inline]
pub fn decode_query(src: u128, dst: u128, p: &[u8]) -> Result<Query, Error> {
    if p.len() < QUERY_MIN_LEN {
        return Err(Error::Truncated);
    }
    if checksum6(src, dst, p) != 0 {
        return Err(Error::BadChecksum);
    }
    decode_query_unchecked(p)
}

/// Writes an `MLDv2` Multicast Listener Query with zero sources into the
/// first `QUERY_MIN_LEN` octets of `out` (RFC 3810 section 5.1).
///
/// Seals the `ICMPv6` checksum over `(src, dst)` and the query. Gives
/// `false`, and writes nothing, when `out` is shorter than `QUERY_MIN_LEN`
/// or `query.num_sources` is non-zero.
#[inline]
pub fn write_query(src: u128, dst: u128, query: &Query, out: &mut [u8]) -> bool {
    if out.len() < QUERY_MIN_LEN {
        return false;
    }
    if query.num_sources != 0 {
        return false;
    }
    out[0] = QUERY_TYPE;
    out[1] = 0;
    put16(out, 2, 0);
    put16(out, 4, query.max_resp_code);
    put16(out, 6, 0);
    put128(out, 8, query.multicast_address);
    out[24] = 0;
    out[25] = 0;
    put16(out, 26, 0);
    seal6(src, dst, &mut out[..QUERY_MIN_LEN])
}

/// Reads the first Multicast Address Record of a Version 2 Multicast
/// Listener Report from `p` without verifying its `ICMPv6` checksum.
///
/// Auxiliary data and trailing octets are ignored after bounds verification
/// (RFC 3810 sections 5.2, 5.2.10, and 5.2.11).
///
/// # Errors
///
/// `Truncated` when `p` is shorter than `SINGLE_REPORT_LEN`, when the
/// report carries zero records, or when the first record's sources and
/// auxiliary data run past `p`; `BadType` when `p[0]` is not `143`;
/// `BadCode` when `p[1]` is not `0`; `BadRecordType` when the first
/// record's type is not in `1..=6`.
#[inline]
pub const fn decode_v2_report_single_unchecked(p: &[u8]) -> Result<ReportRecord, Error> {
    if p.len() < SINGLE_REPORT_LEN {
        return Err(Error::Truncated);
    }
    if p[0] != V2_REPORT_TYPE {
        return Err(Error::BadType);
    }
    if p[1] != 0 {
        return Err(Error::BadCode);
    }
    if be16(p, 6) == 0 {
        return Err(Error::Truncated);
    }
    let Some(record_type) = RecordType::from_wire_type(p[8]) else {
        return Err(Error::BadRecordType);
    };
    let aux_bytes = (p[9] as usize) * 4;
    let source_bytes = (be16(p, 10) as usize) * 16;
    let record_end = SINGLE_REPORT_LEN + source_bytes + aux_bytes;
    if p.len() < record_end {
        return Err(Error::Truncated);
    }
    Ok(ReportRecord {
        record_type,
        multicast_address: be128(p, 12),
    })
}

/// Decodes the first Multicast Address Record of a Version 2 Multicast
/// Listener Report from `p` (RFC 3810 sections 5.2 and 5.2.2).
///
/// Verifies the `ICMPv6` checksum over the pseudo-header
/// `(src, dst, p.len(), 58)` and all of `p`.
///
/// # Errors
///
/// `Truncated` when `p` is too short or carries zero records; `BadChecksum`
/// when the `ICMPv6` checksum does not verify; `BadType` when `p[0]` is
/// not `143`; `BadCode` when `p[1]` is not `0`; `BadRecordType` when the
/// record type is not in `1..=6`.
#[inline]
pub fn decode_v2_report_single(src: u128, dst: u128, p: &[u8]) -> Result<ReportRecord, Error> {
    if p.len() < SINGLE_REPORT_LEN {
        return Err(Error::Truncated);
    }
    if checksum6(src, dst, p) != 0 {
        return Err(Error::BadChecksum);
    }
    decode_v2_report_single_unchecked(p)
}

/// Writes a Version 2 Multicast Listener Report carrying a single
/// Multicast Address Record into `out` (RFC 3810 section 5.2).
///
/// Uses zero sources and zero auxiliary data, and seals the `ICMPv6`
/// checksum over `(src, dst)`. Gives `false`, and writes nothing, when
/// `out` is shorter than `SINGLE_REPORT_LEN`.
#[inline]
pub fn write_v2_report_single(src: u128, dst: u128, record: &ReportRecord, out: &mut [u8]) -> bool {
    if out.len() < SINGLE_REPORT_LEN {
        return false;
    }
    let record_type = record.record_type;
    out[0] = V2_REPORT_TYPE;
    out[1] = 0;
    put16(out, 2, 0);
    put16(out, 4, 0);
    put16(out, 6, 1);
    out[8] = record_type.wire_type();
    out[9] = 0;
    put16(out, 10, 0);
    put128(out, 12, record.multicast_address);
    seal6(src, dst, &mut out[..SINGLE_REPORT_LEN])
}

#[cfg(test)]
mod tests {
    use super::*;

    const LINK_LOCAL: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    const GROUP: u128 = 0xff02_0000_0000_0000_0000_0000_0000_00fb;

    #[test]
    fn single_report_round_trips_every_record_type() {
        let types = [
            RecordType::ModeIsInclude,
            RecordType::ModeIsExclude,
            RecordType::ChangeToInclude,
            RecordType::ChangeToExclude,
            RecordType::AllowNewSources,
            RecordType::BlockOldSources,
        ];
        for record_type in types {
            let record = ReportRecord {
                record_type,
                multicast_address: GROUP,
            };
            let mut buf = [0xaau8; SINGLE_REPORT_LEN];
            assert!(write_v2_report_single(
                LINK_LOCAL,
                ALL_MLDV2_ROUTERS,
                &record,
                &mut buf
            ));
            assert_eq!(checksum6(LINK_LOCAL, ALL_MLDV2_ROUTERS, &buf), 0);
            assert_eq!(buf[0], V2_REPORT_TYPE);
            assert_eq!(buf[1], 0);
            assert_eq!(&buf[4..6], &[0, 0]);
            assert_eq!(&buf[6..8], &[0, 1]);
            assert_eq!(buf[8], record_type.wire_type());
            assert_eq!(buf[9], 0);
            assert_eq!(&buf[10..12], &[0, 0]);
            assert_eq!(&buf[12..28], &GROUP.to_be_bytes());
            assert_eq!(
                decode_v2_report_single(LINK_LOCAL, ALL_MLDV2_ROUTERS, &buf),
                Ok(record)
            );
            assert_eq!(decode_v2_report_single_unchecked(&buf), Ok(record));
        }
    }

    #[test]
    fn query_round_trips_and_handles_sources_and_additional_data() {
        let general = Query {
            max_resp_code: 10_000,
            multicast_address: 0,
            num_sources: 0,
        };
        let mut buf = [0u8; QUERY_MIN_LEN];
        assert!(write_query(LINK_LOCAL, ALL_NODES, &general, &mut buf));
        assert_eq!(decode_query(LINK_LOCAL, ALL_NODES, &buf), Ok(general));

        // Multicast Address and Source Specific Query with 1 source + 4 bytes
        // of additional data (RFC 3810 section 5.1.12).
        let mut ssm = [0u8; QUERY_MIN_LEN + 16 + 4];
        ssm[0] = QUERY_TYPE;
        put16(&mut ssm, 4, 1_000);
        put128(&mut ssm, 8, GROUP);
        put16(&mut ssm, 26, 1);
        put128(&mut ssm, 28, 0x2001_0db8_0000_0000_0000_0000_0000_0001);
        ssm[44..48].copy_from_slice(&[1, 2, 3, 4]);
        assert!(seal6(LINK_LOCAL, GROUP, &mut ssm));
        assert_eq!(
            decode_query(LINK_LOCAL, GROUP, &ssm),
            Ok(Query {
                max_resp_code: 1_000,
                multicast_address: GROUP,
                num_sources: 1,
            })
        );
        // Truncating into the declared source list fails with Truncated.
        let mut cut = [0u8; QUERY_MIN_LEN + 15];
        cut.copy_from_slice(&ssm[..QUERY_MIN_LEN + 15]);
        assert!(seal6(LINK_LOCAL, GROUP, &mut cut));
        assert_eq!(decode_query(LINK_LOCAL, GROUP, &cut), Err(Error::Truncated));
    }

    #[test]
    fn query_errors_are_checked() {
        let mut buf = [0u8; QUERY_MIN_LEN];
        let q = Query {
            max_resp_code: 500,
            multicast_address: GROUP,
            num_sources: 0,
        };
        assert!(write_query(LINK_LOCAL, GROUP, &q, &mut buf));
        assert_eq!(
            decode_query(LINK_LOCAL, GROUP, &buf[..27]),
            Err(Error::Truncated)
        );
        let mut bad_sum = buf;
        bad_sum[27] ^= 1;
        assert_eq!(
            decode_query(LINK_LOCAL, GROUP, &bad_sum),
            Err(Error::BadChecksum)
        );
        // Wrong pseudo-header destination breaks checksum.
        assert_eq!(
            decode_query(LINK_LOCAL, ALL_NODES, &buf),
            Err(Error::BadChecksum)
        );
        let mut bad_type = buf;
        bad_type[0] = 131;
        assert!(seal6(LINK_LOCAL, GROUP, &mut bad_type));
        assert_eq!(
            decode_query(LINK_LOCAL, GROUP, &bad_type),
            Err(Error::BadType)
        );
        let mut bad_code = buf;
        bad_code[1] = 1;
        assert!(seal6(LINK_LOCAL, GROUP, &mut bad_code));
        assert_eq!(
            decode_query(LINK_LOCAL, GROUP, &bad_code),
            Err(Error::BadCode)
        );
    }

    #[test]
    fn report_errors_and_short_buffers_are_checked() {
        let mut short = [0x5au8; SINGLE_REPORT_LEN - 1];
        let rec = ReportRecord {
            record_type: RecordType::ChangeToExclude,
            multicast_address: GROUP,
        };
        assert!(!write_v2_report_single(
            LINK_LOCAL,
            ALL_MLDV2_ROUTERS,
            &rec,
            &mut short
        ));
        assert_eq!(short, [0x5au8; SINGLE_REPORT_LEN - 1]);

        let mut buf = [0u8; SINGLE_REPORT_LEN];
        assert!(write_v2_report_single(
            LINK_LOCAL,
            ALL_MLDV2_ROUTERS,
            &rec,
            &mut buf
        ));
        assert_eq!(
            decode_v2_report_single(LINK_LOCAL, ALL_MLDV2_ROUTERS, &buf[..27]),
            Err(Error::Truncated)
        );
        let mut zero_recs = buf;
        put16(&mut zero_recs, 6, 0);
        assert!(seal6(LINK_LOCAL, ALL_MLDV2_ROUTERS, &mut zero_recs));
        assert_eq!(
            decode_v2_report_single(LINK_LOCAL, ALL_MLDV2_ROUTERS, &zero_recs),
            Err(Error::Truncated)
        );
        let mut bad_rt = buf;
        bad_rt[8] = 7;
        assert!(seal6(LINK_LOCAL, ALL_MLDV2_ROUTERS, &mut bad_rt));
        assert_eq!(
            decode_v2_report_single(LINK_LOCAL, ALL_MLDV2_ROUTERS, &bad_rt),
            Err(Error::BadRecordType)
        );
        let mut bad_aux = buf;
        bad_aux[9] = 1; // Claims 4 bytes of auxiliary data that are absent.
        assert!(seal6(LINK_LOCAL, ALL_MLDV2_ROUTERS, &mut bad_aux));
        assert_eq!(
            decode_v2_report_single(LINK_LOCAL, ALL_MLDV2_ROUTERS, &bad_aux),
            Err(Error::Truncated)
        );
    }

    #[test]
    fn max_response_delay_matches_rfc_3810_formula() {
        assert_eq!(max_response_delay_ms(0), 0);
        assert_eq!(max_response_delay_ms(10_000), 10_000);
        assert_eq!(max_response_delay_ms(32_767), 32_767);
        // 0x8000: exp=0, mant=0 -> (0x1000) << 3 = 32768.
        assert_eq!(max_response_delay_ms(0x8000), 32_768);
        // 0xffff: exp=7, mant=0x0fff -> 0x1fff << 10 = 8_387_584.
        assert_eq!(max_response_delay_ms(0xffff), 0x1fff << 10);
    }
}
