//! The one thing the network reads from a packet: its destination.

/// An IPv4 or IPv6 address, as the number its bytes spell big-endian.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4(u32),
    V6(u128),
}

/// The addresses whose first `length` bits are those of `address`. A length
/// of zero covers every address of its family: a default route.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    address: Address,
    pub(super) length: u8,
}

impl Prefix {
    /// The prefix, or `None` when `length` is longer than the address.
    pub fn new(address: Address, length: u8) -> Option<Self> {
        let width = match address {
            Address::V4(_) => 32,
            Address::V6(_) => 128,
        };
        if length > width {
            return None;
        }
        Some(Self { address, length })
    }

    /// Whether `wanted` is in this prefix. An address of the other family
    /// never is.
    pub(super) fn covers(&self, wanted: Address) -> bool {
        match self.address {
            Address::V4(network) => match wanted {
                Address::V4(value) => same_v4(network, value, self.length),
                Address::V6(_) => false,
            },
            Address::V6(network) => match wanted {
                Address::V6(value) => same_v6(network, value, self.length),
                Address::V4(_) => false,
            },
        }
    }
}

/// Whether the first `length` bits of two IPv4 addresses agree.
fn same_v4(network: u32, value: u32, length: u8) -> bool {
    if length == 0 {
        return true;
    }
    if length > 32 {
        return false;
    }
    let shift = 32 - length as u32;
    network >> shift == value >> shift
}

/// Whether the first `length` bits of two IPv6 addresses agree.
fn same_v6(network: u128, value: u128, length: u8) -> bool {
    if length == 0 {
        return true;
    }
    if length > 128 {
        return false;
    }
    let shift = 128 - length as u32;
    network >> shift == value >> shift
}

/// The destination of a whole IPv4 or IPv6 packet, or `None` when the outer
/// header's version or lengths do not hold the packet exactly.
///
/// Only the version, the lengths and the destination are read. Options,
/// extension headers, source routes, fragments, checksums and what the
/// packet carries never change the answer: the network routes on the outer
/// destination alone. Checking the rest is the receiving host's IP layer.
pub(super) fn destination(bytes: &[u8]) -> Option<Address> {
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
fn ipv4(bytes: &[u8]) -> Option<Address> {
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
fn ipv6(bytes: &[u8]) -> Option<Address> {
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
