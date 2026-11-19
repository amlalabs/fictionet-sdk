#![allow(dead_code)]

//! What the differential tests share: the option codec driven one byte at a
//! time, the TCP option list and header codecs, and oracles written from the
//! RFC text rather than from the engine.

use fictionet_codec::Emit;
use fictionet_codec::layout::Source;
use fictionet_codec::parse::{Bytewise, Fed, Parse};
use fictionet_proto_mptcp::mptcp::{Error, MptcpOption};
use fictionet_proto_tcp::tcp::{self, Header, OptionEvent, Options, TcpOption};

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

/// Parses a TCP option area into its ordered options.
pub fn tcp_options(area: &[u8]) -> Vec<TcpOption> {
    let mut parser = Options::new();
    let mut options = Vec::new();
    let take = |parser: &mut Options, options: &mut Vec<TcpOption>| {
        while let Some(out) = parser.next() {
            if let OptionEvent::Option(option) = out.expect("valid option area").found() {
                options.push(option);
            }
        }
    };
    for &byte in area {
        parser.byte(byte);
        take(&mut parser, &mut options);
    }
    parser
        .end()
        .expect("option area ends on an option boundary");
    take(&mut parser, &mut options);
    options
}

/// Parses a TCP header that has no options.
pub fn tcp_header(bytes: &[u8; 20]) -> Header {
    let mut parser = Header::parser();
    for &byte in bytes {
        parser.byte(byte);
    }
    let out: Option<Result<Fed<Header>, tcp::Error>> = parser.next();
    out.expect("a complete header")
        .expect("a valid header")
        .found()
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
