//! The IP address and the address prefix: the two small types every part
//! that names a host or a network by IP address shares.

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

/// The addresses whose first `length` bits are those of `address`
/// (RFC 4632 3.1, RFC 4291 2.3). The bits after `length` are kept but never
/// read. A length of zero covers every address of its family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    address: Address,
    length: u8,
}

/// The number of bits of an address of this family.
const fn width(address: Address) -> u8 {
    match address {
        Address::V4(_) => 32,
        Address::V6(_) => 128,
    }
}

impl Prefix {
    /// The prefix, or `None` when `length` is longer than the address.
    #[must_use]
    pub const fn new(address: Address, length: u8) -> Option<Self> {
        if length > width(address) {
            return None;
        }
        Some(Self { address, length })
    }

    /// The address the prefix was made from.
    #[must_use]
    pub const fn address(&self) -> Address {
        self.address
    }

    /// The number of leading bits that count.
    #[must_use]
    pub const fn length(&self) -> u8 {
        self.length
    }
}
