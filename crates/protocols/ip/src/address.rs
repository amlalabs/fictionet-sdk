//! The forms of an address a host tells apart before it takes or sends a
//! datagram: the IPv4 address classes and special forms of RFC 1122 section
//! 3.2.1.3 and 3.3.6, and the IPv6 All-Nodes addresses of RFC 4291 section
//! 2.7.1. An IPv4 address `addr` is its 32 bits in network order read as a number.

/// Class D, `224.0.0.0/4`: "Class D addresses are used for IP multicasting"
/// (RFC 1122 3.2.1.3).
#[must_use]
pub const fn is_multicast4(addr: u32) -> bool {
    addr >> 28 == 14
}

/// `{ -1, -1 }`, `255.255.255.255`: "Limited broadcast. It MUST NOT be used
/// as a source address" (RFC 1122 3.2.1.3 (c)).
#[must_use]
pub const fn is_limited_broadcast4(addr: u32) -> bool {
    addr == u32::MAX
}

/// `{ 127, <any> }`: "Internal host loopback address. Addresses of this form
/// MUST NOT appear outside a host" (RFC 1122 3.2.1.3 (g)).
#[must_use]
pub const fn is_loopback4(addr: u32) -> bool {
    addr >> 24 == 127
}

/// Class E, `240.0.0.0/4` without the limited broadcast: "Class E addresses
/// are reserved for experimental use" (RFC 1122 3.2.1.3).
#[must_use]
pub const fn is_class_e4(addr: u32) -> bool {
    (addr >> 28 == 15) & (addr != u32::MAX)
}

/// `{ 0, 0 }` and `{ 0, <Host-number> }`, `0.0.0.0/8`: "this network" (RFC
/// 1122 3.2.1.3 (a), (b)).
#[must_use]
pub const fn is_this_network4(addr: u32) -> bool {
    addr >> 24 == 0
}

/// `0.0.0.0` as a destination: the broadcast of hosts "substituting 0 for
/// -1" (RFC 1122 3.3.6).
#[must_use]
pub const fn is_zero_broadcast4(addr: u32) -> bool {
    addr == 0
}

/// The interface-local All-Nodes address `ff01::1` (RFC 4291 2.7.1).
pub const ALL_NODES_INTERFACE: u128 = 0xff01_0000_0000_0000_0000_0000_0000_0001;

/// The link-local All-Nodes address `ff02::1` (RFC 4291 2.7.1).
pub const ALL_NODES_LINK: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

/// The All-Nodes addresses `ff01::1` and `ff02::1`: "the group of all IPv6
/// nodes, within scope 1 (interface-local) or 2 (link-local)" (RFC 4291
/// 2.7.1).
#[must_use]
pub const fn is_all_nodes6(addr: u128) -> bool {
    (addr == ALL_NODES_INTERFACE) | (addr == ALL_NODES_LINK)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ipv4_forms() {
        assert!(is_multicast4(0xe000_0001));
        assert!(is_multicast4(0xefff_ffff));
        assert!(!is_multicast4(0xf000_0000));
        assert!(is_limited_broadcast4(u32::MAX));
        assert!(!is_limited_broadcast4(0xffff_fffe));
        assert!(is_loopback4(0x7f00_0001));
        assert!(!is_loopback4(0x8000_0001));
        assert!(is_class_e4(0xf000_0000));
        assert!(is_class_e4(0xffff_fffe));
        assert!(!is_class_e4(u32::MAX));
        assert!(is_this_network4(0));
        assert!(is_this_network4(0x00ff_ffff));
        assert!(!is_this_network4(0x0100_0000));
        assert!(is_zero_broadcast4(0));
        assert!(!is_zero_broadcast4(1));
    }

    #[test]
    fn ipv6_all_nodes() {
        assert!(is_all_nodes6(ALL_NODES_INTERFACE));
        assert!(is_all_nodes6(ALL_NODES_LINK));
        assert!(!is_all_nodes6(0xff02_0000_0000_0000_0000_0000_0000_0002));
        assert!(!is_all_nodes6(1));
    }
}
