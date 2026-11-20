//! The IP address, and the one thing the network reads from a packet: its
//! destination.

/// An IPv4 or IPv6 address, as the number its bytes spell big-endian
/// (RFC 791 3.1, RFC 4291 2). Every part of Fictionet that names a host by
/// its IP address uses this one type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    /// An IPv4 address.
    V4(u32),
    /// An IPv6 address.
    V6(u128),
}

/// The destination of a whole IPv4 or IPv6 packet, or `None` when the outer
/// header's version or lengths do not hold the packet exactly.
///
/// Only the version, the lengths and the destination are read. Options,
/// extension headers, source routes, fragments, checksums and what the
/// packet carries never change the answer: the network routes on the outer
/// destination alone. Checking the rest is the receiving host's IP layer.
pub(super) const fn destination(bytes: &[u8]) -> Option<Address> {
    let length = bytes.len();
    if length == 0 {
        return None;
    }
    let version = bytes[0] >> 4;
    if version == 4 {
        return ipv4(bytes);
    }
    if version == 6 {
        return ipv6(bytes);
    }
    None
}

/// RFC 791 section 3.1: the header length is at least 20 bytes and at most
/// the total length, which is the packet's length.
const fn ipv4(bytes: &[u8]) -> Option<Address> {
    let length = bytes.len();
    if length < 20 {
        return None;
    }
    let header = (bytes[0] & 15) as usize * 4;
    let total = bytes[2] as usize * 256 + bytes[3] as usize;
    if header < 20 {
        return None;
    }
    if total < header {
        return None;
    }
    if total != length {
        return None;
    }
    let mut value: u32 = 0;
    let mut at = 16;
    while at < 20 {
        value = value * 256 + bytes[at] as u32;
        at += 1;
    }
    Some(Address::V4(value))
}

/// RFC 8200 section 3: a 40-byte fixed header, then exactly the payload
/// length.
const fn ipv6(bytes: &[u8]) -> Option<Address> {
    let length = bytes.len();
    if length < 40 {
        return None;
    }
    let payload = bytes[4] as usize * 256 + bytes[5] as usize;
    if length - 40 != payload {
        return None;
    }
    let mut value: u128 = 0;
    let mut at = 24;
    while at < 40 {
        value = value * 256 + bytes[at] as u128;
        at += 1;
    }
    Some(Address::V6(value))
}
