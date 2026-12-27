//! `IGMPv2` on the wire: Membership Query, Version 1 and Version 2
//! Membership Report, and Leave Group messages (RFC 2236 section 2).
//!
//! `decode` verifies the Internet checksum over the entire IP payload
//! (RFC 2236 sections 2.3 and 2.5) and reads the eight-octet header where
//! its octets lie, ignoring any trailing octets beyond the first eight.
//! `decode_unchecked` reads the same header without verifying the checksum
//! (for hardware checksum offload). `write` writes an eight-octet message
//! and seals its checksum.

use fictionet_codec::checksum::internet;

/// The IPv4 Protocol number for IGMP (RFC 2236 section 2).
pub const PROTOCOL: u8 = 2;
/// The fixed length of an `IGMPv2` message in octets (RFC 2236 section 2).
pub const HEADER_LEN: usize = 8;
/// The all-systems multicast group, `224.0.0.1` (RFC 2236 sections 3 and 6).
pub const ALL_HOSTS: u32 = 0xe000_0001;
/// The all-routers multicast group, `224.0.0.2` (RFC 2236 sections 3 and 6).
pub const ALL_ROUTERS: u32 = 0xe000_0002;
/// Membership Query message type (RFC 2236 section 2.1).
pub const QUERY: u8 = 0x11;
/// Version 1 Membership Report message type (RFC 2236 section 2.1).
pub const V1_REPORT: u8 = 0x12;
/// Version 2 Membership Report message type (RFC 2236 section 2.1).
pub const V2_REPORT: u8 = 0x16;
/// Leave Group message type (RFC 2236 section 2.1).
pub const LEAVE: u8 = 0x17;

/// The four recognized `IGMPv2` message types (RFC 2236 section 2.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Membership Query (`0x11`): General Query when Group Address is zero,
    /// Group-Specific Query otherwise.
    Query,
    /// Version 1 Membership Report (`0x12`), for backwards compatibility
    /// with `IGMPv1`.
    V1Report,
    /// Version 2 Membership Report (`0x16`).
    V2Report,
    /// Leave Group (`0x17`).
    Leave,
}

impl Kind {
    /// The wire Type octet for this message kind (RFC 2236 section 2.1).
    #[must_use]
    pub const fn wire_type(self) -> u8 {
        match self {
            Self::Query => QUERY,
            Self::V1Report => V1_REPORT,
            Self::V2Report => V2_REPORT,
            Self::Leave => LEAVE,
        }
    }

    /// The message kind for a wire Type octet, or `None` for an
    /// unrecognized type (RFC 2236 section 2.1).
    #[must_use]
    pub const fn from_wire_type(byte: u8) -> Option<Self> {
        match byte {
            QUERY => Some(Self::Query),
            V1_REPORT => Some(Self::V1Report),
            V2_REPORT => Some(Self::V2Report),
            LEAVE => Some(Self::Leave),
            _ => None,
        }
    }
}

/// An `IGMPv2` message header (RFC 2236 section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    /// The message type.
    pub kind: Kind,
    /// Maximum allowed response time in tenths of a second for Membership
    /// Query messages; zero in all other messages (RFC 2236 section 2.2).
    pub max_resp_time: u8,
    /// Group Address: zero in a General Query, the queried group in a
    /// Group-Specific Query, and the group being reported or left in a
    /// Report or Leave Group message (RFC 2236 section 2.4).
    pub group: u32,
}

/// Why octets are not a valid `IGMPv2` message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer than eight octets (RFC 2236 section 6).
    Truncated,
    /// The Internet checksum over the IP payload does not verify (RFC 2236
    /// sections 2.3 and 2.5).
    BadChecksum,
    /// The Type octet is not one of the four types recognized by `IGMPv2`
    /// (RFC 2236 section 2.1).
    UnknownType,
}

/// Big-endian 32 bits from `at` to `at + 3` of `p`, which holds them.
const fn be32(p: &[u8], at: usize) -> u32 {
    ((p[at] as u32) << 24)
        | ((p[at + 1] as u32) << 16)
        | ((p[at + 2] as u32) << 8)
        | (p[at + 3] as u32)
}

/// Writes `value` big-endian at `at` of `out`, which holds it.
fn put16(out: &mut [u8], at: usize, value: u16) {
    out[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian from `at` of `out`, which holds it.
fn put32(out: &mut [u8], at: usize, value: u32) {
    out[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

/// Reads an `IGMPv2` message from the front of `p` without verifying its
/// checksum (for paths where the checksum has already been checked).
///
/// Octets past the first eight are ignored (RFC 2236 section 2.5). For
/// messages other than Membership Query, the Max Response Time octet is
/// ignored and returned as zero (RFC 2236 section 2.2).
///
/// # Errors
///
/// `Truncated` when `p` is shorter than eight octets; `UnknownType` when
/// `p[0]` is not a recognized `IGMPv2` message type.
#[inline]
pub const fn decode_unchecked(p: &[u8]) -> Result<Message, Error> {
    if p.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    let Some(kind) = Kind::from_wire_type(p[0]) else {
        return Err(Error::UnknownType);
    };
    let max_resp_time = match kind {
        Kind::Query => p[1],
        Kind::V1Report | Kind::V2Report | Kind::Leave => 0,
    };
    Ok(Message {
        kind,
        max_resp_time,
        group: be32(p, 4),
    })
}

/// Decodes an `IGMPv2` message from `p`, the entire IPv4 payload (RFC 2236
/// sections 2 and 6): checks the minimum length, verifies the Internet
/// checksum over all of `p`, and reads the eight-octet header.
///
/// # Errors
///
/// `Truncated` when `p` is shorter than eight octets; `BadChecksum` when
/// the Internet checksum over `p` is not zero; `UnknownType` when `p[0]`
/// is not a recognized `IGMPv2` message type.
#[inline]
pub fn decode(p: &[u8]) -> Result<Message, Error> {
    if p.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    if internet(p) != 0 {
        return Err(Error::BadChecksum);
    }
    decode_unchecked(p)
}

/// Writes `msg` into the first eight octets of `out` and computes its
/// Internet checksum (RFC 2236 sections 2.2 and 2.3).
///
/// For messages other than Membership Query, Max Response Time is written
/// as zero. Gives `false`, and writes nothing, when `out` is shorter than
/// eight octets.
#[inline]
pub fn write(out: &mut [u8], msg: &Message) -> bool {
    if out.len() < HEADER_LEN {
        return false;
    }
    let kind = msg.kind;
    let max_resp_time = match kind {
        Kind::Query => msg.max_resp_time,
        Kind::V1Report | Kind::V2Report | Kind::Leave => 0,
    };
    out[0] = kind.wire_type();
    out[1] = max_resp_time;
    put16(out, 2, 0);
    put32(out, 4, msg.group);
    let sum = internet(&out[..HEADER_LEN]);
    put16(out, 2, sum);
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_message_kinds_round_trip() {
        let cases = [
            Message {
                kind: Kind::Query,
                max_resp_time: 100,
                group: 0,
            },
            Message {
                kind: Kind::Query,
                max_resp_time: 10,
                group: 0xefff_0102,
            },
            Message {
                kind: Kind::V1Report,
                max_resp_time: 0,
                group: 0xe000_00fb,
            },
            Message {
                kind: Kind::V2Report,
                max_resp_time: 0,
                group: 0xe000_00fb,
            },
            Message {
                kind: Kind::Leave,
                max_resp_time: 0,
                group: 0xe000_00fb,
            },
        ];
        for msg in cases {
            let mut buf = [0xaau8; HEADER_LEN];
            assert!(write(&mut buf, &msg));
            assert_eq!(internet(&buf), 0);
            assert_eq!(decode(&buf), Ok(msg));
            assert_eq!(decode_unchecked(&buf), Ok(msg));
        }
    }

    #[test]
    fn non_query_zeroes_max_resp_time_on_write_and_ignores_on_decode() {
        let mut buf = [0u8; HEADER_LEN];
        let msg = Message {
            kind: Kind::V2Report,
            max_resp_time: 55,
            group: 0xe001_0203,
        };
        assert!(write(&mut buf, &msg));
        assert_eq!(buf[1], 0);
        // Set Max Response Time to a non-zero value and re-seal checksum.
        buf[1] = 0x77;
        put16(&mut buf, 2, 0);
        let sum = internet(&buf);
        put16(&mut buf, 2, sum);
        assert_eq!(
            decode(&buf),
            Ok(Message {
                kind: Kind::V2Report,
                max_resp_time: 0,
                group: 0xe001_0203,
            })
        );
    }

    #[test]
    fn trailing_octets_are_checksummed_and_ignored() {
        // RFC 2236 section 2.5: checksum covers the entire IP payload,
        // octets past the first 8 are ignored.
        let mut extended = [0u8; 12];
        extended[0] = QUERY;
        extended[1] = 100;
        extended[4..8].copy_from_slice(&0xe000_0101u32.to_be_bytes());
        extended[8..12].copy_from_slice(&[0x01, 0x02, 0x03, 0x04]);
        let sum = internet(&extended);
        put16(&mut extended, 2, sum);
        assert_eq!(
            decode(&extended),
            Ok(Message {
                kind: Kind::Query,
                max_resp_time: 100,
                group: 0xe000_0101,
            })
        );
        // Corrupting a trailing octet breaks the checksum.
        extended[11] ^= 1;
        assert_eq!(decode(&extended), Err(Error::BadChecksum));
        // Unchecked decode ignores checksum and trailing octets.
        assert_eq!(
            decode_unchecked(&extended),
            Ok(Message {
                kind: Kind::Query,
                max_resp_time: 100,
                group: 0xe000_0101,
            })
        );
    }

    #[test]
    fn errors_are_reported_in_order() {
        let mut good = [0u8; HEADER_LEN];
        assert!(write(
            &mut good,
            &Message {
                kind: Kind::Leave,
                max_resp_time: 0,
                group: 0xe000_0105,
            }
        ));
        assert_eq!(decode(&good[..7]), Err(Error::Truncated));
        assert_eq!(decode_unchecked(&good[..7]), Err(Error::Truncated));

        let mut bad_sum = good;
        bad_sum[7] ^= 1;
        assert_eq!(decode(&bad_sum), Err(Error::BadChecksum));

        // Unknown type with valid checksum gives UnknownType.
        let mut unknown = [0x22, 0, 0, 0, 0, 0, 0, 0];
        let sum = internet(&unknown);
        put16(&mut unknown, 2, sum);
        assert_eq!(decode(&unknown), Err(Error::UnknownType));
        assert_eq!(decode_unchecked(&unknown), Err(Error::UnknownType));

        // Unknown type with bad checksum fails checksum first (RFC 2236 2.3).
        unknown[2] ^= 1;
        assert_eq!(decode(&unknown), Err(Error::BadChecksum));
    }

    #[test]
    fn short_output_buffer_is_rejected_without_writing() {
        let mut out = [0x5au8; 7];
        let msg = Message {
            kind: Kind::V2Report,
            max_resp_time: 0,
            group: ALL_HOSTS,
        };
        assert!(!write(&mut out, &msg));
        assert_eq!(out, [0x5au8; 7]);
    }

    #[test]
    fn wire_bytes_match_rfc_2236_layout() {
        let mut out = [0u8; HEADER_LEN];
        // General Query: Type=0x11, MaxRespTime=100 (0x64), Group=0.0.0.0.
        // Words: 0x1164 + 0x0000 + 0x0000 + 0x0000 = 0x1164; ~0x1164 = 0xee9b.
        assert!(write(
            &mut out,
            &Message {
                kind: Kind::Query,
                max_resp_time: 100,
                group: 0,
            }
        ));
        assert_eq!(out, [0x11, 0x64, 0xee, 0x9b, 0x00, 0x00, 0x00, 0x00]);
    }
}
