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

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;

/// The fixed header's length in octets.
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

/// Adds the pseudo-header of a segment of `length` octets over `network`
/// to `sum` (RFC 9293 section 3.1, Figure 2; RFC 8200 section 8.1): for
/// IPv4 its twelve octets in one run, for IPv6 the addresses and then the
/// length and next header.
fn pseudo_header(sum: &mut Internet, network: &Network, length: usize) {
    match network {
        Network::V4 {
            source,
            destination,
        } => {
            let [s0, s1, s2, s3] = source.to_be_bytes();
            let [d0, d1, d2, d3] = destination.to_be_bytes();
            sum.run(&[
                s0,
                s1,
                s2,
                s3,
                d0,
                d1,
                d2,
                d3,
                0,
                PROTOCOL,
                (length >> 8) as u8,
                length as u8,
            ]);
        }
        Network::V6 {
            source,
            destination,
        } => {
            sum.run(&source.to_be_bytes());
            sum.run(&destination.to_be_bytes());
            sum.run(&[
                (length >> 24) as u8,
                (length >> 16) as u8,
                (length >> 8) as u8,
                length as u8,
                0,
                0,
                0,
                PROTOCOL,
            ]);
        }
    }
}

/// The checksum `bytes` must carry over `network`
/// (`TcpProtoSpec.computedChecksum`): pseudo-header, then the segment with its
/// checksum field taken as zero. `bytes` has at least 20 octets. A zero
/// word adds nothing to a ones' complement sum, and the field starts on a
/// word, so the octets around it are summed and it is passed over.
fn computed(network: &Network, bytes: &[u8]) -> u16 {
    let mut sum = Internet::new();
    pseudo_header(&mut sum, network, bytes.len());
    sum.run(&bytes[..16]);
    sum.run(&bytes[18..]);
    sum.value()
}

/// Two 16-bit values that are the same number in ones' complement
/// (`TcpProtoSpec.onesEq`).
const fn ones_eq(a: u16, b: u16) -> bool {
    if a == b {
        return true;
    }
    if a == 0 && b == 0xffff {
        return true;
    }
    a == 0xffff && b == 0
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

/// Adds the blocks of a SACK option's data, from `at` up to `end`, to `summary`.
const fn sack_blocks(summary: &mut Summary, area: &[u8], at: usize, end: usize) {
    let mut at = at;
    while at + 8 <= end {
        let count = summary.sack_len as usize;
        if count < SACK_MAX {
            summary.sack[count] = SackBlock {
                left: be32(area, at),
                right: be32(area, at + 4),
            };
            summary.sack_len += 1;
        }
        at += 8;
    }
}

/// Adds one framed option of kind `kind` whose data runs from `at` up to
/// `end` of `area` to `summary` (`TcpProtoSpec.decodeOption`).
const fn record(summary: &mut Summary, kind: u8, area: &[u8], at: usize, end: usize) {
    match kind {
        MSS => {
            if summary.mss.is_none() {
                summary.mss = Some(be16(area, at));
            }
        }
        WINDOW_SCALE => {
            if summary.window_scale.is_none() {
                summary.window_scale = Some(area[at]);
            }
        }
        TIMESTAMPS => {
            if summary.timestamps.is_none() {
                summary.timestamps = Some(Timestamps {
                    value: be32(area, at),
                    echo: be32(area, at + 4),
                });
            }
        }
        SACK_PERMITTED => summary.sack_permitted = Permitted::Yes,
        SACK => sack_blocks(summary, area, at, end),
        _ => {}
    }
}

/// Whether every octet of `area` from `at` on is zero.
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
pub const fn options(area: &[u8]) -> Result<Summary, DecodeError> {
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

/// Decodes the octets of one segment over `network` (`TcpProtoSpec.decode`).
///
/// # Errors
///
/// The first error `TcpProtoSpec.decode` finds, in its order: length, Data
/// Offset, checksum, options.
pub fn decode(network: &Network, bytes: &[u8]) -> Result<Decoded, DecodeError> {
    if bytes.len() < FIXED_LEN {
        return Err(DecodeError::TooShort);
    }
    if max_segment_len(network) < bytes.len() {
        return Err(DecodeError::TooLong);
    }
    let fields = fields(bytes);
    if fields.data_offset < 5 {
        return Err(DecodeError::DataOffsetTooSmall);
    }
    let header_len = 4 * (fields.data_offset as usize);
    if bytes.len() < header_len {
        return Err(DecodeError::DataOffsetBeyondSegment);
    }
    if !ones_eq(fields.checksum, computed(network, bytes)) {
        return Err(DecodeError::BadChecksum);
    }
    match options(&bytes[FIXED_LEN..header_len]) {
        Ok(options) => Ok(Decoded { fields, options }),
        Err(error) => Err(error),
    }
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

/// Writes `value` big-endian at `at`.
const fn put16(bytes: &mut [u8], at: usize, value: u16) {
    let octets = value.to_be_bytes();
    bytes[at] = octets[0];
    bytes[at + 1] = octets[1];
}

/// Writes `value` big-endian at `at`.
const fn put32(bytes: &mut [u8], at: usize, value: u32) {
    let octets = value.to_be_bytes();
    bytes[at] = octets[0];
    bytes[at + 1] = octets[1];
    bytes[at + 2] = octets[2];
    bytes[at + 3] = octets[3];
}

/// How many octets the options take before padding: MSS 4, Window Scale 3,
/// Timestamps 10, SACK-Permitted 2, and 2 plus 8 per block for SACK.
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
const fn put_options(bytes: &mut [u8], options: &Summary) -> usize {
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
        bytes[at] = TIMESTAMPS;
        bytes[at + 1] = 10;
        put32(bytes, at + 2, stamps.value);
        put32(bytes, at + 6, stamps.echo);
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
const fn put_header(bytes: &mut [u8], outgoing: &Outgoing, extra: &[u8], header_len: usize) {
    put16(bytes, 0, outgoing.source_port);
    put16(bytes, 2, outgoing.destination_port);
    put32(bytes, 4, outgoing.sequence);
    put32(bytes, 8, outgoing.acknowledgment);
    bytes[12] = ((header_len / 4) as u8) << 4;
    bytes[13] = outgoing.flags;
    put16(bytes, 14, outgoing.window);
    bytes[16] = 0;
    bytes[17] = 0;
    put16(bytes, 18, outgoing.urgent);
    let end = put_options(bytes, &outgoing.options);
    let mut at = 0;
    while at < extra.len() {
        bytes[end + at] = extra[at];
        at += 1;
    }
    let mut pad = end + extra.len();
    while pad < header_len {
        bytes[pad] = 0;
        pad += 1;
    }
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
    let mut sum = Internet::new();
    pseudo_header(&mut sum, network, header_len + payload.len());
    sum.run(&bytes[..header_len]);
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
    let mut sum = Internet::new();
    pseudo_header(&mut sum, network, length + payload);
    sum.run(header);
    Some(sum)
}

/// Writes the checksum `sum`, over the pseudo-header, the header and the
/// payload (`begin`), into the header `header`.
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
