//! Addresses and prefixes of either family.

use fictionet_core::Address;
use fictionet_layer_ip::{Cidr4, Cidr6, Ip, is_unicast4, mask4, mask6};
use fictionet_net::memory::{STANDARD_MESSAGES, STANDARD_REASSEMBLY};
use fictionet_stack::IpArena;

/// Whether `a` and `b` are the same address.
pub const fn same(a: Address, b: Address) -> bool {
    match (a, b) {
        (Address::V4(a), Address::V4(b)) => u32::from_be_bytes(a) == u32::from_be_bytes(b),
        (Address::V6(a), Address::V6(b)) => u128::from_be_bytes(a) == u128::from_be_bytes(b),
        _ => false,
    }
}

/// Whether `a` and `b` are of one family.
pub const fn same_family(a: Address, b: Address) -> bool {
    matches!(
        (a, b),
        (Address::V4(_), Address::V4(_)) | (Address::V6(_), Address::V6(_))
    )
}

/// Whether the prefix of `length` bits of `prefix` covers `address`.
pub const fn covers(prefix: Address, length: u8, address: Address) -> bool {
    match (prefix, address) {
        (Address::V4(a), Address::V4(b)) => {
            (u32::from_be_bytes(a) ^ u32::from_be_bytes(b)) & mask4(length) == 0
        }
        (Address::V6(a), Address::V6(b)) => {
            (u128::from_be_bytes(a) ^ u128::from_be_bytes(b)) & mask6(length) == 0
        }
        _ => false,
    }
}

/// Whether `address` is the broadcast address of the IPv4 network of `own`
/// with a prefix of `length` bits, in its present form or the older one of all
/// zeros (RFC 1812 section 5.3.5). A network of two addresses or one has none
/// (RFC 3021).
pub const fn is_broadcast_of(own: Address, length: u8, address: Address) -> bool {
    match (own, address) {
        (Address::V4(own), Address::V4(a)) => {
            let host = u32::from_be_bytes(a) & !mask4(length);
            (length < 31)
                & (u32::from_be_bytes(own) & mask4(length) == u32::from_be_bytes(a) & mask4(length))
                & ((host == 0) | (host == !mask4(length)))
        }
        _ => false,
    }
}

pub const fn is_v4(address: Address) -> bool {
    matches!(address, Address::V4(_))
}

/// Whether `address` is good on one link only (RFC 3927 section 2.7, RFC
/// 4291 section 2.5.6).
pub const fn is_link_local(address: Address) -> bool {
    match address {
        Address::V4(a) => (a[0] == 169) & (a[1] == 254),
        Address::V6(a) => (a[0] == 0xfe) & (a[1] & 0xc0 == 0x80),
    }
}

/// Whether `address` is a group every router is in: all nodes of the link, or
/// all routers of the link or the site (RFC 4291 section 2.8).
pub const fn is_group_of_routers(address: Address) -> bool {
    match address {
        Address::V4(_) => false,
        Address::V6(a) => matches!(
            u128::from_be_bytes(a),
            0xff02_0000_0000_0000_0000_0000_0000_0001
                | 0xff02_0000_0000_0000_0000_0000_0000_0002
                | 0xff05_0000_0000_0000_0000_0000_0000_0002
        ),
    }
}

/// The Subnet-Router anycast address of the network of `own` with a prefix of
/// `length` bits (RFC 4291 section 2.6.1). A network of two addresses or one
/// has none (RFC 6164).
pub const fn anycast_of(own: Address, length: u8) -> Option<Address> {
    match own {
        Address::V6(a) if length < 127 => Some(Address::v6(u128::from_be_bytes(a) & mask6(length))),
        _ => None,
    }
}

/// Whether `address` is that of many machines: a group, or IPv4's limited
/// broadcast address.
pub const fn is_group(address: Address) -> bool {
    match address {
        Address::V4(a) => (a[0] >> 4 == 14) | (u32::from_be_bytes(a) == u32::MAX),
        Address::V6(a) => a[0] == 0xff,
    }
}

/// Whether a machine may hold these addresses, by the rule of the IP layer.
pub const fn may_hold(addrs4: &[Cidr4], addrs6: &[Cidr6]) -> bool {
    Ip::<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>::addrs_valid(addrs4, addrs6)
}

/// Whether `address` is that of one machine (RFC 1812 section 5.3.7, RFC
/// 4291 sections 2.5.2 and 2.5.3).
pub const fn is_unicast(address: Address) -> bool {
    match address {
        Address::V4(a) => is_unicast4(u32::from_be_bytes(a)),
        Address::V6(a) => may_hold(
            &[],
            &[Cidr6 {
                address: u128::from_be_bytes(a),
                prefix: 128,
            }],
        ),
    }
}

/// Whether the group `address` ends at the link it is on (RFC 5771 section
/// 4, RFC 4291 section 2.7), as the limited broadcast address does.
pub const fn is_group_of_link(address: Address) -> bool {
    match address {
        Address::V4(a) => (a[0] == 255) | ((a[0] == 224) & (a[1] == 0) & (a[2] == 0)),
        Address::V6(a) => a[1] & 15 <= 2,
    }
}
