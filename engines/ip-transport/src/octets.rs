//! Numbers read from octets, and the fields of a received IP header the
//! seam reads: where its options start and its traffic class.

/// The octet at `at`, or zero past the end (`IpProtoSpec.byteAt`).
pub fn byte_at(bytes: &[u8], at: usize) -> u8 {
    match bytes.get(at) {
        Some(b) => *b,
        None => 0,
    }
}

/// The 16-bit number at `at`, most significant octet first; octets past
/// the end read as zero.
pub fn be16(bytes: &[u8], at: usize) -> u16 {
    (u16::from(byte_at(bytes, at)) << 8) | u16::from(byte_at(bytes, at + 1))
}

/// The 32-bit number at `at`, most significant octet first; octets past
/// the end read as zero.
pub fn be32(bytes: &[u8], at: usize) -> u32 {
    (u32::from(be16(bytes, at)) << 16) | u32::from(be16(bytes, at + 2))
}

/// The octets of IP's fixed header, after which its options start
/// (RFC 791 3.1, RFC 8200 3).
pub const fn fixed_header(ipv6: bool) -> usize {
    if ipv6 { 40 } else { 20 }
}

/// The type of service of a received IP header (RFC 2474 3, RFC 8200 7).
/// IPv4: octet 1. IPv6: the Traffic Class, the low four bits of octet 0
/// and the high four of octet 1.
pub fn traffic_class(ipv6: bool, header: &[u8]) -> u8 {
    if ipv6 {
        ((byte_at(header, 0) & 15) << 4) | (byte_at(header, 1) >> 4)
    } else {
        byte_at(header, 1)
    }
}

/// RFC 3168 section 5: whether the ECN field of a received IP header is
/// CE, the two low bits of its traffic class both set.
pub fn congestion(ipv6: bool, header: &[u8]) -> bool {
    traffic_class(ipv6, header) & 3 == 3
}
