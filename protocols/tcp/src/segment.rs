//! A whole TCP segment: its octets decoded at once, and a segment encoded,
//! with the checksum over the IP pseudo-header (RFC 9293 section 3.1).
//!
//! `decode` takes exactly the octet strings `rfc/tcp`'s `decode` takes, with
//! the same first error in the same order of checks: length, Data Offset,
//! checksum, options. Its options come as a summary: the first MSS, Window
//! Scale and Timestamps options, whether SACK-Permitted came, and the SACK
//! blocks of every SACK option in order, which is all a connection reads of
//! them. `encode` writes the header and option area `rfc/tcp`'s `encode`
//! writes for a segment with that summary's options, in the order MSS,
//! Window Scale, Timestamps, SACK-Permitted, SACK; the payload follows it
//! where it already is.

use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::parse::Bytewise;

/// The fixed header length in octets (RFC 9293 section 3.1).
pub const FIXED_LEN: usize = 20;
/// The most octets an option area has: a Data Offset of 15 words.
pub const AREA_MAX: usize = 40;
/// The most octets a header has.
pub const HEADER_MAX: usize = 60;
/// The most SACK blocks forty option octets can carry.
pub const SACK_MAX: usize = 4;
/// TCP's protocol number, in the pseudo-header (RFC 9293 section 3.1).
const PROTOCOL: u8 = 6;

/// End of Option List.
const EOL: u8 = 0;
/// No-Operation.
const NOP: u8 = 1;
/// Maximum Segment Size (RFC 9293 section 3.2).
const MSS: u8 = 2;
/// Window Scale (RFC 7323 section 2.2).
const WINDOW_SCALE: u8 = 3;
/// SACK-Permitted (RFC 2018 section 2).
const SACK_PERMITTED: u8 = 4;
/// SACK (RFC 2018 section 3).
const SACK: u8 = 5;
/// Timestamps (RFC 7323 section 3.2).
const TIMESTAMPS: u8 = 8;

/// The IP layer under a segment, with the addresses its pseudo-header uses
/// (`TcpProtoSpec.Network`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Network {
    /// IPv4 source and destination.
    V4 {
        /// The source address.
        source: u32,
        /// The destination address.
        destination: u32,
    },
    /// IPv6 source and destination.
    V6 {
        /// The source address.
        source: u128,
        /// The destination address.
        destination: u128,
    },
}

/// Why octets are not a valid segment (`TcpProtoSpec.DecodeError`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// Fewer than the 20 octets of the fixed header.
    TooShort,
    /// More octets than the IP layer can carry.
    TooLong,
    /// Data Offset below 5.
    DataOffsetTooSmall,
    /// Data Offset past the end of the segment.
    DataOffsetBeyondSegment,
    /// The checksum field does not match the computed checksum (MUST-3).
    BadChecksum,
    /// An option of this kind with an illegal option-length (MUST-7).
    IllegalOptionLength(u8),
    /// An octet after End of Option List that is not zero (MUST-69).
    NonZeroPadding,
}

/// Every field of the fixed header (`TcpProtoSpec.Header`); `flags` is octet
/// 13, CWR its high bit and FIN its low bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fields {
    /// Source Port.
    pub source_port: u16,
    /// Destination Port.
    pub destination_port: u16,
    /// Sequence Number.
    pub sequence: u32,
    /// Acknowledgment Number.
    pub acknowledgment: u32,
    /// Data Offset, in 32-bit words.
    pub data_offset: u8,
    /// The four reserved bits.
    pub reserved: u8,
    /// The eight control bits.
    pub flags: u8,
    /// Window, unsigned (MUST-1).
    pub window: u16,
    /// Checksum, as carried.
    pub checksum: u16,
    /// Urgent Pointer.
    pub urgent: u16,
}

/// One SACK block (RFC 2018 section 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SackBlock {
    /// Left Edge of Block.
    pub left: u32,
    /// Right Edge of Block.
    pub right: u32,
}

/// The two values of a Timestamps option (RFC 7323 section 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timestamps {
    /// The timestamp value, `TSval`.
    pub value: u32,
    /// The timestamp echo reply, `TSecr`.
    pub echo: u32,
}

/// What a connection reads of a segment's options: the first MSS, Window
/// Scale and Timestamps options, whether a SACK-Permitted option came, and
/// the blocks of every SACK option, in order.
#[derive(Copy, Debug)]
#[allow(
    clippy::struct_field_names,
    reason = "`sack` and `sack_len` are the blocks and how many there are."
)]
pub struct Summary {
    /// The first MSS option's value.
    pub mss: Option<u16>,
    /// The first Window Scale option's shift.
    pub window_scale: Option<u8>,
    /// The first Timestamps option.
    pub timestamps: Option<Timestamps>,
    /// A SACK-Permitted option came.
    pub sack_permitted: Permitted,
    /// The SACK blocks; the first `sack_len` count.
    pub sack: [SackBlock; SACK_MAX],
    /// How many SACK blocks.
    pub sack_len: u8,
}

/// Whether a SACK-Permitted option came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Permitted {
    /// No SACK-Permitted option.
    No,
    /// A SACK-Permitted option.
    Yes,
}

impl Summary {
    /// No options.
    #[must_use]
    pub const fn absent() -> Self {
        Self {
            mss: None,
            window_scale: None,
            timestamps: None,
            sack_permitted: Permitted::No,
            sack: [SackBlock { left: 0, right: 0 }; SACK_MAX],
            sack_len: 0,
        }
    }
}

/// A segment's fixed header and the summary of its options. Its data is the
/// octets after `4 * fields.data_offset`.
#[derive(Copy, Debug)]
pub struct Decoded {
    /// The fixed header.
    pub fields: Fields,
    /// The options.
    pub options: Summary,
}

/// The most octets a segment over `network` has (`TcpProtoSpec.maxSegmentLen`):
/// IPv4's Total Length less its 20-octet header, IPv6's Payload Length.
#[must_use]
pub const fn max_segment_len(network: &Network) -> usize {
    match network {
        Network::V4 { .. } => 65515,
        Network::V6 { .. } => 65535,
    }
}

/// Big-endian 16 bits at `at` and `at + 1`.
const fn be16(bytes: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([bytes[at], bytes[at + 1]])
}

/// Big-endian 32 bits from `at` to `at + 3`.
const fn be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

/// The fixed header of `bytes`, which has at least 20 octets.
const fn fields(bytes: &[u8]) -> Fields {
    let offset = bytes[12];
    Fields {
        source_port: be16(bytes, 0),
        destination_port: be16(bytes, 2),
        sequence: be32(bytes, 4),
        acknowledgment: be32(bytes, 8),
        data_offset: offset >> 4,
        reserved: offset & 15,
        flags: bytes[13],
        window: be16(bytes, 14),
        checksum: be16(bytes, 16),
        urgent: be16(bytes, 18),
    }
}

/// The four 32-bit words of `address` added: a number equal, modulo 65535,
/// to the sum of its eight 16-bit words, since 2^16 and 2^32 are each 1
/// more than a multiple of 65535.
const fn quads(address: u128) -> u64 {
    ((address >> 96) as u32) as u64
        + ((address >> 64) as u32) as u64
        + ((address >> 32) as u32) as u64
        + (address as u32) as u64
}

/// The constant part of the pseudo-header over `network`.
///
/// Sums the addresses and TCP's protocol number modulo 65535; adding the
/// segment's length yields `pseudo_sum`.
#[inline]
#[must_use]
pub const fn pseudo_const(network: &Network) -> u64 {
    match network {
        Network::V4 {
            source,
            destination,
        } => (*source as u64) + (*destination as u64) + (PROTOCOL as u64),
        Network::V6 {
            source,
            destination,
        } => quads(*source) + quads(*destination) + (PROTOCOL as u64),
    }
}

/// The pseudo-header of a segment of `length` octets over `network` (RFC
/// 9293 section 3.1, Figure 2; RFC 8200 section 8.1), as a number equal,
/// modulo 65535, to the sum of its 16-bit words: the addresses, the
/// protocol and the length, each added whole. `length` is at most
/// `max_segment_len(network)`.
const fn pseudo_sum(network: &Network, length: usize) -> u64 {
    pseudo_const(network) + (length as u64)
}

/// Whether the checksum field of `bytes` checks over `network`
/// (`TcpProtoSpec.checksumOk`). `bytes` has at least 20 octets and at most
/// `max_segment_len(network)`.
///
/// The ones' complement sum of the pseudo-header and every octet of the
/// segment, its checksum field included, is the sum of the checksum the
/// segment must carry with the one it carries; the two are the same number
/// in ones' complement exactly when that sum is all ones (RFC 1071 section
/// 3). The pseudo-header's protocol makes the sum nonzero, so it is all
/// ones exactly when it is a multiple of 65535. The segment's sum is the
/// complement of its Internet checksum.
fn checksum_ok(network: &Network, bytes: &[u8]) -> bool {
    let sum = pseudo_sum(network, bytes.len()) + u64::from(!internet(bytes));
    Internet::of_total(sum).value() == 0
}

/// An option-length its kind's format does not allow
/// (`TcpProtoSpec.wrongLength`).
pub(crate) const fn wrong_length(kind: u8, length: usize) -> bool {
    match kind {
        MSS => length != 4,
        WINDOW_SCALE => length != 3,
        SACK_PERMITTED => length != 2,
        TIMESTAMPS => length != 10,
        SACK => length < 10 || !(length - 2).is_multiple_of(8),
        _ => false,
    }
}

/// The two octets from `at` of `area`, which holds them, as one
/// big-endian number.
fn be16_in(area: &[u8], at: usize) -> u16 {
    match <[u8; 2]>::try_from(&area[at..at + 2]) {
        Ok(octets) => u16::from_be_bytes(octets),
        Err(_) => 0,
    }
}

/// The eight octets from `at` of `area`, which holds them, as one
/// big-endian number: two 32-bit fields read at once.
fn be64_in(area: &[u8], at: usize) -> u64 {
    match <[u8; 8]>::try_from(&area[at..at + 8]) {
        Ok(octets) => u64::from_be_bytes(octets),
        Err(_) => 0,
    }
}

/// Adds the blocks of a SACK option's data, from `at` up to `end`, to `summary`.
#[inline]
fn sack_blocks(summary: &mut Summary, area: &[u8], at: usize, end: usize) {
    let mut at = at;
    while at + 8 <= end {
        let count = summary.sack_len;
        if (count as usize) < SACK_MAX {
            let edges = be64_in(area, at);
            let block = SackBlock {
                left: (edges >> 32) as u32,
                right: edges as u32,
            };
            match count {
                0 => summary.sack[0] = block,
                1 => summary.sack[1] = block,
                2 => summary.sack[2] = block,
                _ => summary.sack[3] = block,
            }
            summary.sack_len = count + 1;
        }
        at += 8;
    }
}

/// Adds one framed option of kind `kind` whose data runs from `at` up to
/// `end` of `area` to `summary` (`TcpProtoSpec.decodeOption`).
fn record(summary: &mut Summary, kind: u8, area: &[u8], at: usize, end: usize) {
    match kind {
        MSS => {
            if summary.mss.is_none() {
                summary.mss = Some(be16_in(area, at));
            }
        }
        WINDOW_SCALE => {
            if summary.window_scale.is_none() {
                summary.window_scale = Some(area[at]);
            }
        }
        TIMESTAMPS => {
            if summary.timestamps.is_none() {
                let stamps = be64_in(area, at);
                summary.timestamps = Some(Timestamps {
                    value: (stamps >> 32) as u32,
                    echo: stamps as u32,
                });
            }
        }
        SACK_PERMITTED => summary.sack_permitted = Permitted::Yes,
        SACK => sack_blocks(summary, area, at, end),
        _ => {}
    }
}

/// Whether every octet of `area` from `at` on is zero.
#[inline]
const fn zeros(area: &[u8], at: usize) -> bool {
    let mut at = at;
    while at < area.len() {
        if area[at] != 0 {
            return false;
        }
        at += 1;
    }
    true
}

/// The summary of an option area, or its first error in option order
/// (`TcpProtoSpec.parseOptions`).
///
/// # Errors
///
/// The first illegal option-length, or nonzero padding after End of Option
/// List.
#[inline]
pub fn options(area: &[u8]) -> Result<Summary, DecodeError> {
    if area.is_empty() {
        return Ok(Summary::absent());
    }
    if area.len() == 12 {
        // The two standard 12-octet Timestamps-only layouts (RFC 7323):
        // [TIMESTAMPS, 10, TSval(4), TSecr(4), EOL, 0] and
        // [NOP, NOP, TIMESTAMPS, 10, TSval(4), TSecr(4)].
        if (be16(area, 0) == 0x080a) & (be16(area, 10) == 0) {
            let stamps = be64_in(area, 2);
            let mut summary = Summary::absent();
            summary.timestamps = Some(Timestamps {
                value: (stamps >> 32) as u32,
                echo: stamps as u32,
            });
            return Ok(summary);
        }
        if be32(area, 0) == 0x0101_080a {
            let stamps = be64_in(area, 4);
            let mut summary = Summary::absent();
            summary.timestamps = Some(Timestamps {
                value: (stamps >> 32) as u32,
                echo: stamps as u32,
            });
            return Ok(summary);
        }
    }
    options_general(area)
}

/// General TLV walk for any option area not handled by the 0-octet or
/// 12-octet Timestamps-only layouts.
#[cold]
#[inline(never)]
fn options_general(area: &[u8]) -> Result<Summary, DecodeError> {
    let mut summary = Summary::absent();
    let mut at = 0;
    while at < area.len() {
        let kind = area[at];
        if kind == EOL {
            if zeros(area, at + 1) {
                return Ok(summary);
            }
            return Err(DecodeError::NonZeroPadding);
        }
        if kind == NOP {
            at += 1;
        } else {
            if area.len() - at < 2 {
                return Err(DecodeError::IllegalOptionLength(kind));
            }
            let length = area[at + 1] as usize;
            if length < 2 || area.len() - at < length {
                return Err(DecodeError::IllegalOptionLength(kind));
            }
            if wrong_length(kind, length) {
                return Err(DecodeError::IllegalOptionLength(kind));
            }
            record(&mut summary, kind, area, at + 2, at + length);
            at += length;
        }
    }
    Ok(summary)
}

/// Tolerant option-area summary for received segments
/// (`TcpProtoSpec.OptionsTolerated`).
///
/// Stops at EOL without rejecting non-zero padding, skips known options with
/// a wrong length, and stops reading options on an unframeable length (RFC
/// 9293 section 3.1 MUST-7 / MUST-69).
#[inline]
#[must_use]
pub fn options_received(area: &[u8]) -> Summary {
    if area.is_empty() {
        return Summary::absent();
    }
    if area.len() == 12 {
        if (be16(area, 0) == 0x080a) & (area[10] == EOL) {
            let stamps = be64_in(area, 2);
            let mut summary = Summary::absent();
            summary.timestamps = Some(Timestamps {
                value: (stamps >> 32) as u32,
                echo: stamps as u32,
            });
            return summary;
        }
        if be32(area, 0) == 0x0101_080a {
            let stamps = be64_in(area, 4);
            let mut summary = Summary::absent();
            summary.timestamps = Some(Timestamps {
                value: (stamps >> 32) as u32,
                echo: stamps as u32,
            });
            return summary;
        }
    }
    options_received_general(area)
}

/// General tolerant TLV walk for received option areas (`OptionsTolerated`).
#[cold]
#[inline(never)]
fn options_received_general(area: &[u8]) -> Summary {
    let mut summary = Summary::absent();
    let mut at = 0;
    while at < area.len() {
        let kind = area[at];
        if kind == EOL {
            return summary;
        }
        if kind == NOP {
            at += 1;
        } else {
            if area.len() - at < 2 {
                return summary;
            }
            let length = area[at + 1] as usize;
            if length < 2 || area.len() - at < length {
                return summary;
            }
            if !wrong_length(kind, length) {
                record(&mut summary, kind, area, at + 2, at + length);
            }
            at += length;
        }
    }
    summary
}

/// Decodes the octets of one segment over `network` (`TcpProtoSpec.decode`).
///
/// # Errors
///
/// The first error `TcpProtoSpec.decode` finds, in its order: length, Data
/// Offset, checksum, options.
#[inline]
pub fn decode(network: &Network, bytes: &[u8]) -> Result<Decoded, DecodeError> {
    if bytes.len() < FIXED_LEN {
        return Err(DecodeError::TooShort);
    }
    if max_segment_len(network) < bytes.len() {
        return Err(DecodeError::TooLong);
    }
    let data_offset = bytes[12] >> 4;
    if data_offset < 5 {
        return Err(DecodeError::DataOffsetTooSmall);
    }
    let header_len = 4 * (data_offset as usize);
    if bytes.len() < header_len {
        return Err(DecodeError::DataOffsetBeyondSegment);
    }
    if !checksum_ok(network, bytes) {
        return Err(DecodeError::BadChecksum);
    }
    let fields = fields(bytes);
    match options(&bytes[FIXED_LEN..header_len]) {
        Ok(options) => Ok(Decoded { fields, options }),
        Err(error) => Err(error),
    }
}

/// Decodes a received segment over `network` (`TcpProtoSpec.Received`,
/// tolerating option-area anomalies per `OptionsTolerated`).
///
/// # Errors
///
/// Length, Data Offset, or checksum errors (RFC 9293 MUST-3).
#[inline]
pub fn decode_received(network: &Network, bytes: &[u8]) -> Result<Decoded, DecodeError> {
    if bytes.len() < FIXED_LEN {
        return Err(DecodeError::TooShort);
    }
    if max_segment_len(network) < bytes.len() {
        return Err(DecodeError::TooLong);
    }
    let data_offset = bytes[12] >> 4;
    if data_offset < 5 {
        return Err(DecodeError::DataOffsetTooSmall);
    }
    let header_len = 4 * (data_offset as usize);
    if bytes.len() < header_len {
        return Err(DecodeError::DataOffsetBeyondSegment);
    }
    if !checksum_ok(network, bytes) {
        return Err(DecodeError::BadChecksum);
    }
    let fields = fields(bytes);
    let options = options_received(&bytes[FIXED_LEN..header_len]);
    Ok(Decoded { fields, options })
}

/// A header and option area to send: the octets before the payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// The octets; the first `len` count.
    pub bytes: [u8; HEADER_MAX],
    /// How many.
    pub len: u8,
}

/// What a sent segment carries besides its payload. `reserved`, Data Offset
/// and checksum are the encoder's.
#[derive(Copy, Debug)]
pub struct Outgoing {
    /// Source Port.
    pub source_port: u16,
    /// Destination Port.
    pub destination_port: u16,
    /// Sequence Number.
    pub sequence: u32,
    /// Acknowledgment Number.
    pub acknowledgment: u32,
    /// The eight control bits.
    pub flags: u8,
    /// Window.
    pub window: u16,
    /// Urgent Pointer.
    pub urgent: u16,
    /// The options.
    pub options: Summary,
}

/// Writes `value` big-endian at `at`: one store.
fn put16(bytes: &mut [u8], at: usize, value: u16) {
    bytes[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian at `at`: one store.
fn put32(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

/// How many octets the options take before padding: MSS 4, Window Scale 3,
/// Timestamps 10, SACK-Permitted 2, and 2 plus 8 per block for SACK.
#[inline]
const fn options_len(options: &Summary) -> usize {
    let mut length = 0;
    if options.mss.is_some() {
        length += 4;
    }
    if options.window_scale.is_some() {
        length += 3;
    }
    if options.timestamps.is_some() {
        length += 10;
    }
    if matches!(options.sack_permitted, Permitted::Yes) {
        length += 2;
    }
    if options.sack_len > 0 {
        length += 2 + 8 * (options.sack_len as usize);
    }
    length
}

/// Writes the options from octet 20 on, in the order MSS, Window Scale,
/// Timestamps, SACK-Permitted, SACK, and returns where they end.
#[inline]
fn put_options(bytes: &mut [u8], options: &Summary) -> usize {
    let mut at = FIXED_LEN;
    if let Some(mss) = options.mss {
        bytes[at] = MSS;
        bytes[at + 1] = 4;
        put16(bytes, at + 2, mss);
        at += 4;
    }
    if let Some(shift) = options.window_scale {
        bytes[at] = WINDOW_SCALE;
        bytes[at + 1] = 3;
        bytes[at + 2] = shift;
        at += 3;
    }
    if let Some(stamps) = options.timestamps {
        put16(bytes, at, (u16::from(TIMESTAMPS) << 8) + 10);
        put64(
            bytes,
            at + 2,
            (u64::from(stamps.value) << 32) + u64::from(stamps.echo),
        );
        at += 10;
    }
    if matches!(options.sack_permitted, Permitted::Yes) {
        bytes[at] = SACK_PERMITTED;
        bytes[at + 1] = 2;
        at += 2;
    }
    if options.sack_len > 0 {
        let count = options.sack_len as usize;
        bytes[at] = SACK;
        bytes[at + 1] = (2 + 8 * count) as u8;
        at += 2;
        let mut block = 0;
        while block < count {
            put32(bytes, at, options.sack[block].left);
            put32(bytes, at + 4, options.sack[block].right);
            at += 8;
            block += 1;
        }
    }
    at
}

/// The length of the header and option area of `outgoing` over `network`.
///
/// Twenty octets and the options, the option octets `extra` after its own,
/// padded to a multiple of four, before a payload of `payload` octets.
///
/// `None` when the options and `extra` do not fit forty octets, a summary
/// holds more than four blocks, or the segment does not fit the IP layer.
#[inline]
#[must_use]
pub const fn header_len(
    network: &Network,
    outgoing: &Outgoing,
    extra: usize,
    payload: usize,
) -> Option<usize> {
    if outgoing.options.sack_len as usize > SACK_MAX {
        return None;
    }
    let options = options_len(&outgoing.options);
    if options > AREA_MAX {
        return None;
    }
    if AREA_MAX - options < extra {
        return None;
    }
    let header_len = FIXED_LEN + (options + extra).div_ceil(4) * 4;
    if max_segment_len(network) - header_len < payload {
        return None;
    }
    Some(header_len)
}

/// Writes the header and option area of `outgoing`, `extra` after its own
/// options, into the first `header_len` octets of `bytes`, the checksum
/// field zero.
#[inline]
fn put_header(bytes: &mut [u8], outgoing: &Outgoing, extra: &[u8], header_len: usize) {
    // The padding, fewer than four zeros, ends the header: its last word
    // zero first, the options and `extra` written over the rest of it.
    put32(bytes, header_len - 4, 0);
    // The fixed header in three stores: the ports and Sequence Number,
    // then Acknowledgment Number, Data Offset, the control bits and
    // Window, then a zero checksum and Urgent Pointer.
    put64(
        bytes,
        0,
        (u64::from(outgoing.source_port) << 48)
            + (u64::from(outgoing.destination_port) << 32)
            + u64::from(outgoing.sequence),
    );
    put64(
        bytes,
        8,
        (u64::from(outgoing.acknowledgment) << 32)
            + (((header_len / 4) as u64) << 28)
            + (u64::from(outgoing.flags) << 16)
            + u64::from(outgoing.window),
    );
    put32(bytes, 16, u32::from(outgoing.urgent));
    let end = put_options(bytes, &outgoing.options);
    let mut at = 0;
    while at < extra.len() {
        bytes[end + at] = extra[at];
        at += 1;
    }
}

/// Writes `value` big-endian at `at`: one store.
fn put64(bytes: &mut [u8], at: usize, value: u64) {
    bytes[at..at + 8].copy_from_slice(&value.to_be_bytes());
}

/// The fixed header of `outgoing` with a Data Offset of `header_len / 4`
/// and its checksum field zero, as a number equal, modulo 65535, to the sum
/// of its ten 16-bit words: each field added whole, the Data Offset's octet
/// as the high octet of its word and the control bits as the low one.
const fn fixed_sum(outgoing: &Outgoing, header_len: usize) -> u64 {
    let offset = ((header_len / 4) as u8) << 4;
    (outgoing.source_port as u64)
        + (outgoing.destination_port as u64)
        + (outgoing.sequence as u64)
        + (outgoing.acknowledgment as u64)
        + ((offset as u64) << 8)
        + (outgoing.flags as u64)
        + (outgoing.window as u64)
        + (outgoing.urgent as u64)
}

/// `sum` as it adds to a checksum when its words start at octet `at`: as
/// it is from an even octet, and times 256 from an odd one, where each
/// octet moves to the other half of its word, which is a number equal,
/// modulo 65535, to the sum of the words there (RFC 1071 section 2(B):
/// 2^16 is 1 more than a multiple of 65535). `sum` is below 2^48.
const fn weigh(sum: u64, at: usize) -> u64 {
    if at.is_multiple_of(2) { sum } else { sum * 256 }
}

/// The first word of an MSS option: kind 2, length 4.
const MSS_HEAD: u64 = 0x0204;
/// The first word of a Window Scale option: kind 3, length 3.
const WINDOW_SCALE_HEAD: u64 = 0x0303;
/// The first word of a Timestamps option: kind 8, length 10.
const TIMESTAMPS_HEAD: u64 = 0x080a;
/// The only word of a SACK-Permitted option: kind 4, length 2.
const SACK_PERMITTED_HEAD: u64 = 0x0402;
/// The first word of a SACK option less its length: kind 5.
const SACK_HEAD: u64 = 0x0500;

/// The SACK option of `options`, which holds `count` blocks, 1 to 4, as a
/// number equal, modulo 65535, to the sum of its 16-bit words from an even
/// octet: its kind and length, and each block's edges added whole.
#[cold]
#[inline(never)]
const fn sack_sum(options: &Summary, count: usize) -> u64 {
    let mut sum = SACK_HEAD + 2 + 8 * (count as u64);
    let mut block = 0;
    while block < count {
        sum += (options.sack[block].left as u64) + (options.sack[block].right as u64);
        block += 1;
    }
    sum
}

/// The options `put_options` writes for `options`, from octet 20 on, as a
/// number equal, modulo 65535, to the sum of their 16-bit words, and where
/// they end: each option's kind, length and values added whole, as from
/// an even octet, and weighed by where it starts (`weigh`). Nothing is
/// read back from the octets written. `options` holds at most four SACK
/// blocks.
#[inline]
const fn options_sum(options: &Summary) -> (u64, usize) {
    // Each field copied out before it is matched: no borrow of `options`
    // is held across the steps.
    let mss = options.mss;
    let window_scale = options.window_scale;
    let timestamps = options.timestamps;
    let sack_permitted = options.sack_permitted;
    let sack_len = options.sack_len;
    let mut sum = 0;
    let mut at = FIXED_LEN;
    if let Some(mss) = mss {
        sum += MSS_HEAD + (mss as u64);
        at += 4;
    }
    if let Some(shift) = window_scale {
        sum += weigh(WINDOW_SCALE_HEAD + (shift as u64) * 256, at);
        at += 3;
    }
    if let Some(stamps) = timestamps {
        sum += weigh(
            TIMESTAMPS_HEAD + (stamps.value as u64) + (stamps.echo as u64),
            at,
        );
        at += 10;
    }
    if matches!(sack_permitted, Permitted::Yes) {
        sum += weigh(SACK_PERMITTED_HEAD, at);
        at += 2;
    }
    if sack_len > 0 {
        let count = sack_len as usize;
        sum += weigh(sack_sum(options, count), at);
        at += 2 + 8 * count;
    }
    (sum, at)
}

/// The checksum so far of a header of `length` octets `put_header` writes
/// for `outgoing` with the option octets `extra` after its own, before a
/// payload of `payload` octets over `network`: the pseudo-header, the fixed
/// header and the options added as the numbers they hold (`pseudo_sum`,
/// `fixed_sum`, `options_sum`), `extra` summed where it is, and the padding
/// zeros adding nothing. Nothing is read back from the header. `length`
/// is a multiple of 4 below 64 that holds the options and `extra`, and with
/// the payload at most `max_segment_len(network)`.
#[inline]
fn header_sum(
    network: &Network,
    outgoing: &Outgoing,
    extra: &[u8],
    length: usize,
    payload: usize,
) -> Internet {
    let (options, end) = options_sum(&outgoing.options);
    let rest = if extra.is_empty() {
        0
    } else {
        weigh(u64::from(!internet(extra)), end)
    };
    Internet::of_total(
        pseudo_sum(network, length + payload) + fixed_sum(outgoing, length) + options + rest,
    )
}

/// The header and option area of `outgoing` over `network`, its checksum
/// covering `payload` (`TcpProtoSpec.WireRoundTrip.encode`).
///
/// `None` when the options do not fit forty octets, a summary holds more
/// than four blocks, or the segment does not fit the IP layer.
#[must_use]
pub fn encode(network: &Network, outgoing: &Outgoing, payload: &[u8]) -> Option<Header> {
    encode_with(network, outgoing, &[], payload)
}

/// As `encode`, with the option octets `extra` after the summary's options.
///
/// `extra` is whole options of kinds the summary does not hold (RFC 9293
/// section 3.1: "An option may begin on any octet boundary"), written as
/// they are.
///
/// `None` when the options and `extra` do not fit forty octets, a summary
/// holds more than four blocks, or the segment does not fit the IP layer.
#[must_use]
pub fn encode_with(
    network: &Network,
    outgoing: &Outgoing,
    extra: &[u8],
    payload: &[u8],
) -> Option<Header> {
    let Some(header_len) = header_len(network, outgoing, extra.len(), payload.len()) else {
        return None;
    };
    let mut bytes = [0u8; HEADER_MAX];
    put_header(&mut bytes, outgoing, extra, header_len);
    let mut sum = header_sum(network, outgoing, extra, header_len, payload.len());
    sum.run(payload);
    put16(&mut bytes, 16, sum.value());
    Some(Header {
        bytes,
        len: header_len as u8,
    })
}

/// As `encode_with`, written in place in front of a payload not yet there.
///
/// The header goes into `header`, its checksum field zero, and the answer
/// is the checksum so far, over the pseudo-header and the header, for a
/// payload of `payload` octets. The payload's octets are taken into it as
/// they are copied in behind the header (`Internet::copy`), and `seal`
/// writes it.
///
/// `None`, and nothing is written, when `header` is not as long as
/// `outgoing`'s header with `extra` before this payload.
#[inline]
#[must_use]
pub fn begin(
    network: &Network,
    outgoing: &Outgoing,
    extra: &[u8],
    header: &mut [u8],
    payload: usize,
) -> Option<Internet> {
    let length = header.len();
    match header_len(network, outgoing, extra.len(), payload) {
        Some(n) => {
            if n != length {
                return None;
            }
        }
        None => return None,
    }
    put_header(header, outgoing, extra, length);
    Some(header_sum(network, outgoing, extra, length, payload))
}

/// Writes an established (non-SYN, zero-urgent) TCP header in place and
/// returns its RFC 1624 incremental checksum before `payload` octets.
///
/// Uses the precomputed constant `base_sum`
/// (`pseudo_const(network) + source_port + destination_port`) and
/// `max_len` (`max_segment_len(network)`), producing the exact same header
/// octets and checksum state as [`begin`] with `urgent = 0`, `extra = &[]`,
/// and only optional Timestamps in `options`.
#[allow(
    clippy::too_many_arguments,
    reason = "register-only established TCP header writer avoids building Outgoing/Summary"
)]
#[inline]
#[must_use]
pub fn begin_established(
    base_sum: u64,
    max_len: usize,
    source_port: u16,
    destination_port: u16,
    sequence: u32,
    acknowledgment: u32,
    flags: u8,
    window: u16,
    timestamps: Option<(u32, u32)>,
    header: &mut [u8],
    payload: usize,
) -> Option<Internet> {
    let expected = if timestamps.is_some() { 32 } else { 20 };
    if (header.len() != expected) | (max_len < expected) {
        return None;
    }
    if max_len - expected < payload {
        return None;
    }
    put64(
        header,
        0,
        (u64::from(source_port) << 48) + (u64::from(destination_port) << 32) + u64::from(sequence),
    );
    put64(
        header,
        8,
        (u64::from(acknowledgment) << 32)
            + (((expected / 4) as u64) << 28)
            + (u64::from(flags) << 16)
            + u64::from(window),
    );
    put32(header, 16, 0);
    let mut sum = base_sum
        + ((expected + payload) as u64)
        + u64::from(sequence)
        + u64::from(acknowledgment)
        + ((((expected / 4) as u64) << 12) + u64::from(flags))
        + u64::from(window);
    if let Some((value, echo)) = timestamps {
        put64(
            header,
            20,
            (TIMESTAMPS_HEAD << 48) + (u64::from(value) << 16) + u64::from(echo >> 16),
        );
        put32(header, 28, (echo & 0xffff) << 16);
        sum += TIMESTAMPS_HEAD + u64::from(value) + u64::from(echo);
    }
    Some(Internet::of_total(sum))
}

/// Writes the checksum `sum`, over the pseudo-header, the header and the
/// payload (`begin`), into the header `header`.
#[inline]
pub fn seal(header: &mut [u8], sum: &Internet) {
    put16(header, 16, sum.value());
}

/// As `encode_with`, written in place in front of the payload.
///
/// `octets` is the whole segment, the header's `length` octets
/// (`header_len`) and then the payload, which is there already. The header
/// goes in front of the payload with its checksum over both (`begin`, the
/// payload taken in place, `seal`), and nothing is copied.
///
/// `false`, and nothing is written, when `length` is not the length of
/// `outgoing`'s header with `extra` before this payload or the segment is
/// shorter than it.
#[must_use]
pub fn write(
    network: &Network,
    outgoing: &Outgoing,
    extra: &[u8],
    length: usize,
    octets: &mut [u8],
) -> bool {
    if octets.len() < length {
        return false;
    }
    let payload = octets.len() - length;
    let Some(mut sum) = begin(network, outgoing, extra, &mut octets[..length], payload) else {
        return false;
    };
    let _ = sum.run(&octets[length..]);
    seal(octets, &sum);
    true
}

// A derived clone would call `Option`'s clone, which Aeneas's library
// leaves as an axiom.
impl Clone for Summary {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for Decoded {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for Outgoing {
    fn clone(&self) -> Self {
        *self
    }
}
