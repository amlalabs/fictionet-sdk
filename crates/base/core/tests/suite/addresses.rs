//! An address with the length of its prefix.

use core::net::Ipv6Addr;

use fictionet_core::{Address, Cidr, PrefixTooLong};

const V4: Address = Address::V4([10, 1, 2, 3]);
const V6: Address = Address::V6(Ipv6Addr::new(0xfd00, 0, 0, 1, 0, 0, 0, 9).octets());

#[test]
fn a_prefix_longer_than_the_address_is_refused() {
    for (address, width) in [(V4, 32), (V6, 128)] {
        assert_eq!(address.byte_len() * 8, usize::from(width));
        assert_eq!(Cidr::new(address, width).unwrap().length(), width);
        assert_eq!(Cidr::new(address, width + 1), Err(PrefixTooLong));
    }
}

/// A network has its own address with one bit changed exactly when the bit is
/// behind the prefix.
#[test]
fn a_network_has_the_addresses_that_share_its_prefix() {
    let v4 = |bit| Address::v4(0x0a01_0203 ^ (1_u32 << 31 >> bit));
    let v6 = |bit| Address::v6((0xfd00_0000_0000_0001 << 64 | 9) ^ (1_u128 << 127 >> bit));
    for bit in 0..128 {
        for length in 0..=128 {
            if let (true, Ok(network)) = (bit < 32, Cidr::new(V4, length)) {
                assert_eq!(network.contains(v4(bit)), bit >= length, "{network} {bit}");
            }
            let network = Cidr::new(V6, length).unwrap();
            assert_eq!(network.contains(v6(bit)), bit >= length, "{network} {bit}");
        }
    }
    assert!(Cidr::ANY_V4.contains(V4) && !Cidr::ANY_V4.contains(V6));
    assert!(Cidr::ANY_V6.contains(V6) && !Cidr::ANY_V6.contains(V4));
}

#[test]
fn it_keeps_the_address_and_prints_it() {
    let host = Cidr::new(V4, 24).unwrap();
    assert_eq!(host.address(), V4);
    assert_eq!(host.to_string(), "10.1.2.3/24");
    assert_eq!(Cidr::new(V6, 64).unwrap().to_string(), "fd00:0:0:1::9/64");
    assert_eq!(Cidr::ANY_V6.to_string(), "::/0");
}
