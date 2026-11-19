//! Octets: the strict decode of a TCP segment over IP's pseudo-header, the
//! encode of a segment the host sends, and the reading of an ICMP error
//! IP passed up. Written from `TcpProtoSpec.decode`, `TcpProtoSpec.Encodes`
//! and the seam's spec (`TcpIpAgreement`: `segmentOf`, `icmpError`,
//! `quotedPair`), step for step in their order.

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_core::net::Address;
use fictionet_engine_tcp::host::{Socket, SocketPair};
use fictionet_engine_tcp::{IcmpError, MAX_SACK, Options, SackBlock, Segment, Timestamps};

/// RFC 9293 section 3.1: the fixed header.
pub const HEADER: usize = 20;
/// RFC 9293 section 3.1: the most option octets a header holds.
pub const MAX_OPTIONS: usize = 40;
/// The protocol number of TCP, the PTCL of the pseudo-header.
pub const TCP: u8 = 6;
/// The protocol number of UDP.
pub const UDP: u8 = 17;

/// Option kinds the spec gives a meaning to (RFC 9293 3.2, RFC 7323 2.2
/// and 3.2, RFC 2018 2 and 3).
const EOL: u8 = 0;
const NOP: u8 = 1;
const MSS: u8 = 2;
const WINDOW_SCALE: u8 = 3;
const SACK_PERMITTED: u8 = 4;
const SACK: u8 = 5;
const TIMESTAMPS: u8 = 8;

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
    /// MUST-3: the checksum field does not match the computed checksum.
    BadChecksum,
    /// MUST-7: an option of this kind with an illegal length.
    IllegalOptionLength(u8),
    /// MUST-69: an octet after End of Option List that is not zero.
    NonZeroPadding,
}

/// A segment that decoded: the header's fields, the options as the engine
/// reads them, and where the data starts.
pub struct Decoded {
    /// Source port.
    pub source_port: u16,
    /// Destination port.
    pub destination_port: u16,
    /// The segment as the TCP engine takes it, with no data yet.
    pub seq: u32,
    /// Acknowledgment number.
    pub ack: u32,
    /// Control bits.
    pub flags: u8,
    /// Window field.
    pub window: u16,
    /// Urgent field.
    pub urgent: u16,
    /// The options.
    pub options: Options,
    /// The first data octet, counted from the segment's first octet.
    pub data: usize,
}

/// The octet at `at`, or zero past the end (`IpProtoSpec.byteAt`).
pub fn byte_at(bytes: &[u8], at: usize) -> u8 {
    match bytes.get(at) {
        Some(b) => *b,
        None => 0,
    }
}

/// The 16-bit number at `at`, most significant octet first.
pub fn be16(bytes: &[u8], at: usize) -> u16 {
    (u16::from(byte_at(bytes, at)) << 8) | u16::from(byte_at(bytes, at + 1))
}

/// The 32-bit number at `at`, most significant octet first.
pub fn be32(bytes: &[u8], at: usize) -> u32 {
    (u32::from(be16(bytes, at)) << 16) | u32::from(be16(bytes, at + 2))
}

/// The most octets the IP layer carries in one segment
/// (`TcpProtoSpec.maxSegmentLen`): IPv4's Total Length less its 20-octet
/// header, IPv6's Payload Length.
pub const fn max_segment(ipv6: bool) -> usize {
    if ipv6 { 65535 } else { 65535 - 20 }
}

fn add_word(sum: &mut Internet, word: u16) {
    let [high, low] = word.to_be_bytes();
    sum.byte(high);
    sum.byte(low);
}

fn add_address(sum: &mut Internet, address: &Address) {
    match address {
        Address::V4(a) => {
            add_word(sum, (*a >> 16) as u16);
            add_word(sum, *a as u16);
        }
        Address::V6(a) => {
            let mut shift = 128u32;
            while shift > 0 {
                shift -= 16;
                add_word(sum, (*a >> shift) as u16);
            }
        }
    }
}

/// RFC 9293 section 3.1 and RFC 8200 8.1: the sum of the pseudo-header for
/// a segment of `length` octets (`TcpProtoSpec.pseudoHeader`). IPv4:
/// source, destination, zero, PTCL, 16-bit TCP Length. IPv6: source,
/// destination, 32-bit length, three zero octets, Next Header.
fn pseudo(source: &Address, destination: &Address, length: usize) -> Internet {
    let mut sum = Internet::new();
    add_address(&mut sum, source);
    add_address(&mut sum, destination);
    if source.is_v4() {
        add_word(&mut sum, u16::from(TCP));
        add_word(&mut sum, length as u16);
    } else {
        add_word(&mut sum, (length >> 16) as u16);
        add_word(&mut sum, length as u16);
        add_word(&mut sum, 0);
        add_word(&mut sum, u16::from(TCP));
    }
    sum
}

/// `TcpProtoSpec.onesEq`: the same number in ones' complement.
const fn ones_eq(a: u16, b: u16) -> bool {
    (a == b) | ((a == 0) & (b == 0xffff)) | ((a == 0xffff) & (b == 0))
}

/// RFC 9293 section 3.1 (`TcpProtoSpec.computedChecksum`): the checksum a
/// segment must carry, with its checksum field read as zero. `bytes` holds
/// at least the fixed header.
fn computed(source: &Address, destination: &Address, bytes: &[u8]) -> u16 {
    let mut sum = pseudo(source, destination, bytes.len());
    sum.run(&bytes[..16]);
    add_word(&mut sum, 0);
    sum.run(&bytes[18..]);
    sum.value()
}

/// RFC 2018 section 3, RFC 9293 3.2, RFC 7323 2.2 and 3.2: whether an option
/// of kind `kind` may have length `length` (`TcpProtoSpec.wrongLength`).
const fn wrong_length(kind: u8, length: usize) -> bool {
    match kind {
        MSS => length != 4,
        WINDOW_SCALE => length != 3,
        SACK_PERMITTED => length != 2,
        TIMESTAMPS => length != 10,
        SACK => (length < 10) | (length % 8 != 2),
        _ => false,
    }
}

/// Adds one framed option, its data `data`, to what the engine reads
/// (`TcpProtoSpec.decodeOption`, then the engine's reading of the list:
/// the first MSS, Window Scale and Timestamps, SACK-Permitted when any is,
/// and every SACK block in order; `TcpSpec.Segment.mss`, `windowScale`,
/// `timestamps`, `peerSackBlocks`). Forty option octets hold at most
/// `MAX_SACK` blocks.
fn record(options: &mut Options, kind: u8, data: &[u8]) {
    match kind {
        MSS => {
            if options.mss.is_none() {
                options.mss = Some(be16(data, 0));
            }
        }
        WINDOW_SCALE => {
            if options.window_scale.is_none() {
                options.window_scale = Some(byte_at(data, 0));
            }
        }
        SACK_PERMITTED => options.sack_permitted = true,
        TIMESTAMPS => {
            if options.timestamps.is_none() {
                options.timestamps = Some(Timestamps {
                    value: be32(data, 0),
                    echo: be32(data, 4),
                });
            }
        }
        SACK => {
            let mut at = 0usize;
            while at + 8 <= data.len() {
                let count = options.sack_len as usize;
                if count < MAX_SACK {
                    options.sack[count] = SackBlock {
                        left: be32(data, at),
                        right: be32(data, at + 4),
                    };
                    options.sack_len += 1;
                }
                at += 8;
            }
        }
        _ => {}
    }
}

/// RFC 9293 sections 3.1 and 3.2 (`TcpProtoSpec.parseOptions`): the strict
/// reading of an option area, with the first error in option order.
fn parse_options(area: &[u8]) -> Result<Options, DecodeError> {
    let mut options = Options::absent();
    let n = area.len();
    let mut at = 0usize;
    let mut error = None;
    while at < n {
        let kind = area[at];
        if kind == EOL {
            if !zeros(area, at + 1) {
                error = Some(DecodeError::NonZeroPadding);
            }
            at = n;
        } else if kind == NOP {
            at += 1;
        } else {
            let length = if at + 1 < n { area[at + 1] as usize } else { 0 };
            if (length < 2) | (at + length > n) | wrong_length(kind, length) {
                error = Some(DecodeError::IllegalOptionLength(kind));
                at = n;
            } else {
                record(&mut options, kind, &area[at + 2..at + length]);
                at += length;
            }
        }
    }
    match error {
        Some(e) => Err(e),
        None => Ok(options),
    }
}

/// Whether every octet of `area` from `from` is zero.
const fn zeros(area: &[u8], from: usize) -> bool {
    let mut all = true;
    let mut at = from;
    while at < area.len() {
        if area[at] != 0 {
            all = false;
        }
        at += 1;
    }
    all
}

/// RFC 9293 section 3.1 (`TcpProtoSpec.decode`): the strict decode of
/// `bytes` received from `source` to `destination`, checked in the spec's
/// order: length, data offset, checksum (MUST-2, MUST-3), options.
///
/// # Errors
///
/// The first check the octets fail.
pub fn decode(
    source: &Address,
    destination: &Address,
    bytes: &[u8],
) -> Result<Decoded, DecodeError> {
    let n = bytes.len();
    if n < HEADER {
        return Err(DecodeError::TooShort);
    }
    if max_segment(!source.is_v4()) < n {
        return Err(DecodeError::TooLong);
    }
    let words = (bytes[12] >> 4) as usize;
    if words < 5 {
        return Err(DecodeError::DataOffsetTooSmall);
    }
    let length = 4 * words;
    if n < length {
        return Err(DecodeError::DataOffsetBeyondSegment);
    }
    if !ones_eq(be16(bytes, 16), computed(source, destination, bytes)) {
        return Err(DecodeError::BadChecksum);
    }
    match parse_options(&bytes[HEADER..length]) {
        Ok(options) => Ok(Decoded {
            source_port: be16(bytes, 0),
            destination_port: be16(bytes, 2),
            seq: be32(bytes, 4),
            ack: be32(bytes, 8),
            flags: bytes[13],
            window: be16(bytes, 14),
            urgent: be16(bytes, 18),
            options,
            data: length,
        }),
        Err(e) => Err(e),
    }
}

/// Puts `bytes` into `area` from `at`, those that fit. Returns where they
/// end.
const fn put(area: &mut [u8; MAX_OPTIONS], at: usize, bytes: &[u8]) -> usize {
    let mut i = 0usize;
    while i < bytes.len() {
        if at + i < MAX_OPTIONS {
            area[at + i] = bytes[i];
        }
        i += 1;
    }
    at + bytes.len()
}

/// The SACK blocks a segment's options send: at most `MAX_SACK`.
const fn sack_count(options: &Options) -> usize {
    if (options.sack_len as usize) < MAX_SACK {
        options.sack_len as usize
    } else {
        MAX_SACK
    }
}

/// The octets the options of a segment take before padding: MSS 4,
/// Window Scale 3, Timestamps 10, SACK-Permitted 2, SACK 2 and 8 a block.
const fn option_octets(options: &Options) -> usize {
    let mut n = 0usize;
    if options.mss.is_some() {
        n += 4;
    }
    if options.window_scale.is_some() {
        n += 3;
    }
    if options.timestamps.is_some() {
        n += 10;
    }
    if options.sack_permitted {
        n += 2;
    }
    let count = sack_count(options);
    if count > 0 {
        n += 2 + 8 * count;
    }
    n
}

/// The option area of a segment the engine made, and its length.
///
/// The options go in the order of the engine's option list: MSS, Window
/// Scale, Timestamps, SACK-Permitted, then one SACK option with every
/// block. Zeros pad the area to a whole number of words; they decode as End
/// of Option List and its padding (MUST-69), so the area decodes to that
/// list. `None` when the options pass the forty octets a header holds.
pub const fn option_area(options: &Options) -> Option<([u8; MAX_OPTIONS], usize)> {
    let padded = (option_octets(options) + 3) / 4 * 4;
    if padded > MAX_OPTIONS {
        return None;
    }
    let mut area = [0u8; MAX_OPTIONS];
    let mut at = 0usize;
    if let Some(mss) = options.mss {
        let [a, b] = mss.to_be_bytes();
        at = put(&mut area, at, &[MSS, 4, a, b]);
    }
    if let Some(shift) = options.window_scale {
        at = put(&mut area, at, &[WINDOW_SCALE, 3, shift]);
    }
    if let Some(t) = options.timestamps {
        let [v0, v1, v2, v3] = t.value.to_be_bytes();
        let [e0, e1, e2, e3] = t.echo.to_be_bytes();
        at = put(
            &mut area,
            at,
            &[TIMESTAMPS, 10, v0, v1, v2, v3, e0, e1, e2, e3],
        );
    }
    if options.sack_permitted {
        at = put(&mut area, at, &[SACK_PERMITTED, 2]);
    }
    let count = sack_count(options);
    if count > 0 {
        at = put(&mut area, at, &[SACK, (2 + 8 * count) as u8]);
        let mut i = 0usize;
        while i < count {
            let [l0, l1, l2, l3] = options.sack[i].left.to_be_bytes();
            let [r0, r1, r2, r3] = options.sack[i].right.to_be_bytes();
            at = put(&mut area, at, &[l0, l1, l2, l3, r0, r1, r2, r3]);
            i += 1;
        }
    }
    let _ = at;
    Some((area, padded))
}

/// The fixed header of `segment` on `pair`, with the checksum field zero
/// (RFC 9293 section 3.1; reserved bits zero, "Must be zero in generated
/// segments").
pub const fn fixed_header<B>(
    pair: &SocketPair,
    segment: &Segment<B>,
    options: usize,
) -> [u8; HEADER] {
    let [s0, s1] = pair.local.port.to_be_bytes();
    let [d0, d1] = pair.remote.port.to_be_bytes();
    let [q0, q1, q2, q3] = segment.seq.to_be_bytes();
    let [a0, a1, a2, a3] = segment.ack.to_be_bytes();
    let [w0, w1] = segment.window.to_be_bytes();
    let [u0, u1] = segment.urgent.to_be_bytes();
    let words = ((HEADER + options) / 4) as u8;
    [
        s0,
        s1,
        d0,
        d1,
        q0,
        q1,
        q2,
        q3,
        a0,
        a1,
        a2,
        a3,
        words << 4,
        segment.flags,
        w0,
        w1,
        0,
        0,
        u0,
        u1,
    ]
}

/// RFC 9293 section 3.1 (MUST-2): the checksum of a segment from `source`
/// to `destination` whose octets are `parts` in order, its checksum field
/// zero, `length` octets in all.
pub fn checksum(
    source: &Address,
    destination: &Address,
    length: usize,
    header: &[u8],
    options: &[u8],
    first: &[u8],
    second: &[u8],
) -> u16 {
    let mut sum = pseudo(source, destination, length);
    sum.run(header);
    sum.run(options);
    sum.run(first);
    sum.run(second);
    sum.value()
}

/// RFC 3168 section 5: whether the ECN field of a received header is CE.
/// It is the two low bits of the IPv4 TOS octet and of the IPv6 Traffic
/// Class, which is the low four bits of octet 0 and the high four of octet
/// 1 (RFC 8200 3).
pub fn congestion(ipv6: bool, header: &[u8]) -> bool {
    let octet = byte_at(header, 1);
    if ipv6 {
        (octet >> 4) & 3 == 3
    } else {
        octet & 3 == 3
    }
}

/// RFC 9293 section 3.9.2.2 and RFC 1122 4.2.3.9: the type, code and
/// Next-Hop MTU of an ICMP error for TCP, read from its octets (RFC 792,
/// RFC 1191 4, RFC 4443 3; the seam spec's `icmpError` over IP's
/// `icmp4Message` and `icmp6Message`). A message that is not an error
/// gives none.
pub fn icmp_error(ipv6: bool, message: &[u8]) -> Option<IcmpError> {
    let kind = byte_at(message, 0);
    let code = byte_at(message, 1);
    if ipv6 {
        match kind {
            1 | 3 | 4 => Some(IcmpError {
                ipv6,
                kind,
                code,
                mtu: None,
            }),
            2 => Some(IcmpError {
                ipv6,
                kind,
                code: 0,
                mtu: Some(be32(message, 4)),
            }),
            _ => {
                if kind < 128 {
                    Some(IcmpError {
                        ipv6,
                        kind,
                        code,
                        mtu: None,
                    })
                } else {
                    None
                }
            }
        }
    } else {
        match kind {
            3 => {
                let mtu = if code == 4 {
                    Some(u32::from(be16(message, 6)))
                } else {
                    None
                };
                Some(IcmpError {
                    ipv6,
                    kind,
                    code,
                    mtu,
                })
            }
            4 | 5 | 11 | 12 => Some(IcmpError {
                ipv6,
                kind,
                code,
                mtu: None,
            }),
            _ => None,
        }
    }
}

/// The address of the family in `header` from `at` (4 or 16 octets), when
/// the header holds all of it (`IpProtoSpec.slice`).
pub fn address_at(ipv6: bool, header: &[u8], at: usize) -> Option<Address> {
    if ipv6 {
        if header.len() < at + 16 {
            return None;
        }
        let high = u128::from(be32(header, at)) << 96 | u128::from(be32(header, at + 4)) << 64;
        let low = u128::from(be32(header, at + 8)) << 32 | u128::from(be32(header, at + 12));
        Some(Address::V6(high | low))
    } else {
        if header.len() < at + 4 {
            return None;
        }
        Some(Address::V4(be32(header, at)))
    }
}

/// RFC 9293 section 3.9.2.2 (the seam spec's `quotedPair`): the connection
/// an ICMP error is about. The quoted datagram is one this host sent, so
/// its source is the local socket and its destination the remote one, and
/// the first four quoted transport octets are the two ports (RFC 792: "64
/// bits of Original Data Datagram").
pub fn quoted_pair(ipv6: bool, header: &[u8], quoted: &[u8]) -> Option<SocketPair> {
    let (from, to) = if ipv6 { (8, 24) } else { (12, 16) };
    let Some(local) = address_at(ipv6, header, from) else {
        return None;
    };
    let Some(remote) = address_at(ipv6, header, to) else {
        return None;
    };
    if quoted.len() < 4 {
        return None;
    }
    Some(SocketPair {
        local: Socket {
            address: local,
            port: be16(quoted, 0),
        },
        remote: Socket {
            address: remote,
            port: be16(quoted, 2),
        },
    })
}
