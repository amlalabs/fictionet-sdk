#![allow(dead_code)]

//! What the differential tests share: the option codec driven one byte at a
//! time, the TCP option list and fixed header read by the RFC's layout, and
//! oracles written from the RFC text rather than from the engine.

use fictionet_codec::parse::{Bytewise, Parse, Span};
use fictionet_codec::{Emit, Source};
use fictionet_proto_mptcp::mptcp::{Error, MptcpOption};
use fictionet_proto_tcp::segment::Fields;
use fictionet_proto_tcp::tcp::TcpOption;

/// Parses one complete MPTCP option. The option must end exactly at the last
/// byte of `wire`.
pub fn parse(wire: &[u8]) -> Result<MptcpOption, Error> {
    let mut parser = MptcpOption::parser();
    for (at, &byte) in wire.iter().enumerate() {
        parser.byte(byte);
        if let Some(out) = parser.next() {
            let found = out?.found();
            assert_eq!(at + 1, wire.len(), "option ended before its bytes");
            return Ok(found);
        }
    }
    parser.end()?;
    Err(Error::Cut)
}

/// Writes an option through its emitter; spans refer to `bytes`.
pub fn emit(option: &MptcpOption, bytes: &[u8]) -> Result<Vec<u8>, Error> {
    let mut encoder = option.emitter(bytes)?;
    let mut out = [0; 64];
    let (count, done) = encoder.emit(&mut out);
    assert!(done, "a 64-byte room holds any option");
    Ok(out[..count].to_vec())
}

/// Reads a TCP option area into its ordered options, from the layout of
/// RFC 9293 section 3.1: End of Option List ends the list and only zero
/// padding follows; No-Operation is one octet; every other kind has a
/// Length octet that counts the Kind and Length octets. MSS (kind 2, length
/// 4), Window Scale (3, length 3) and Timestamps (8, length 10, RFC 7323)
/// are read as theirs; every other option's data is its span in `area`.
/// Panics on an area that is not well formed.
pub fn tcp_options(area: &[u8]) -> Vec<TcpOption> {
    let mut options = Vec::new();
    let mut at = 0;
    while at < area.len() {
        let kind = area[at];
        if kind == 0 {
            assert!(
                area[at..].iter().all(|&byte| byte == 0),
                "padding after End"
            );
            break;
        }
        if kind == 1 {
            options.push(TcpOption::Nop);
            at += 1;
            continue;
        }
        let length = usize::from(area[at + 1]);
        assert!(length >= 2 && at + length <= area.len(), "option length");
        let body = &area[at + 2..at + length];
        options.push(match (kind, length) {
            (2, 4) => TcpOption::MaximumSegmentSize(u16::from_be_bytes([body[0], body[1]])),
            (3, 3) => TcpOption::WindowScale(body[0]),
            (8, 10) => TcpOption::Timestamp {
                value: u32::from_be_bytes([body[0], body[1], body[2], body[3]]),
                echo: u32::from_be_bytes([body[4], body[5], body[6], body[7]]),
            },
            (2 | 3 | 8, _) => panic!("a length the kind does not allow"),
            _ => TcpOption::Other {
                kind,
                data: Span {
                    start: at + 2,
                    end: at + length,
                },
            },
        });
        at += length;
    }
    options
}

/// Reads the fixed header of a TCP segment (RFC 9293 section 3.1).
pub fn tcp_header(bytes: &[u8; 20]) -> Fields {
    Fields {
        source_port: u16::from_be_bytes([bytes[0], bytes[1]]),
        destination_port: u16::from_be_bytes([bytes[2], bytes[3]]),
        sequence: u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]),
        acknowledgment: u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]),
        data_offset: bytes[12] >> 4,
        reserved: bytes[12] & 0x0f,
        flags: bytes[13],
        window: u16::from_be_bytes([bytes[14], bytes[15]]),
        checksum: u16::from_be_bytes([bytes[16], bytes[17]]),
        urgent: u16::from_be_bytes([bytes[18], bytes[19]]),
    }
}

/// Builds the 20 header bytes of a TCP segment with no options.
pub fn tcp_header_bytes(sequence: u32, acknowledgment: u32, flags: u8, window: u16) -> [u8; 20] {
    let mut bytes = [0; 20];
    bytes[0..2].copy_from_slice(&40000u16.to_be_bytes());
    bytes[2..4].copy_from_slice(&443u16.to_be_bytes());
    bytes[4..8].copy_from_slice(&sequence.to_be_bytes());
    bytes[8..12].copy_from_slice(&acknowledgment.to_be_bytes());
    bytes[12] = 5 << 4;
    bytes[13] = flags;
    bytes[14..16].copy_from_slice(&window.to_be_bytes());
    bytes
}

/// The one's-complement sum of RFC 1071 over big-endian 16-bit words, with
/// an odd final octet padded by a zero octet. Returned folded, uncomplemented.
pub fn ones_sum(chunks: &[&[u8]]) -> u16 {
    let mut joined = Vec::new();
    for chunk in chunks {
        joined.extend_from_slice(chunk);
    }
    if joined.len() % 2 == 1 {
        joined.push(0);
    }
    let mut sum: u64 = 0;
    for word in joined.chunks(2) {
        sum += u64::from(u16::from_be_bytes([word[0], word[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum as u16
}

/// The pseudo-header of RFC 8684 Figure 10, checksum field zero.
pub fn pseudo_header(dsn: u64, ssn: u32, length: u16) -> [u8; 16] {
    let mut header = [0; 16];
    header[0..8].copy_from_slice(&dsn.to_be_bytes());
    header[8..12].copy_from_slice(&ssn.to_be_bytes());
    header[12..14].copy_from_slice(&length.to_be_bytes());
    header
}

/// RFC 8684 §3.3.1 uses "the standard TCP checksum": a receiver sums the
/// covered data and the pseudo-header with the received checksum in the
/// zero field, and the sum is all ones exactly when the field is valid.
pub fn rfc_checksum_accepts(dsn: u64, ssn: u32, length: u16, payload: &[u8], value: u16) -> bool {
    let mut header = pseudo_header(dsn, ssn, length);
    header[14..16].copy_from_slice(&value.to_be_bytes());
    ones_sum(&[&header, payload]) == 0xffff
}

/// The checksum field a standard sender writes (RFC 1071): the complement
/// of the one's-complement sum with the field zero.
pub fn rfc_checksum(dsn: u64, ssn: u32, length: u16, payload: &[u8]) -> u16 {
    !ones_sum(&[&pseudo_header(dsn, ssn, length), payload])
}

/// A small deterministic generator, so every failure replays.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed ^ 0x9e37_79b9_7f4a_7c15)
    }

    pub fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    pub fn range(&mut self, low: u64, high: u64) -> u64 {
        low + self.below(high - low + 1)
    }

    pub fn flip(&mut self) -> bool {
        self.next() & 1 == 1
    }

    pub fn bytes(&mut self, count: usize) -> Vec<u8> {
        (0..count).map(|_| self.next() as u8).collect()
    }

    /// Between `low` and `high` random bytes, both included.
    pub fn bytes_in(&mut self, low: u64, high: u64) -> Vec<u8> {
        let count = self.range(low, high) as usize;
        self.bytes(count)
    }
}
