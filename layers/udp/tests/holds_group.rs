//! `holds` takes no broadcast or multicast address as one of the host's
//! own, wherever it is found: a source address "MUST be one of its own IP
//! addresses (but not a broadcast or multicast address)" (RFC 1122 section
//! 3.2.1.3; section 4.1.3.6). amlalabs/fictionet-sdk-build#854.

use fictionet_core::Address;
use fictionet_layer_udp::{Addresses, holds};

const UNICAST4: u32 = 0x0a00_0001;
const UNICAST6: u128 = 0xfd00 << 112 | 1;

/// The host's addresses: `v4` and `v6` in the list, no interface source.
const fn listed(v4: u32, v6: u128) -> Addresses<[u32; 2], [u128; 2]> {
    Addresses {
        v4: [UNICAST4, v4],
        v6: [UNICAST6, v6],
        any_ip: false,
    }
}

#[test]
fn a_group_address_in_the_list_is_not_held() {
    for (v4, v6) in [
        (0xe000_0001, 0xff02 << 112 | 1),
        (u32::MAX, 0xff05 << 112 | 2),
    ] {
        let a = listed(v4, v6);
        assert!(!holds(0, 0, &a, &Address::V4(v4.to_be_bytes())), "{v4:x}");
        assert!(!holds(0, 0, &a, &Address::V6(v6.to_be_bytes())), "{v6:x}");
        assert!(holds(0, 0, &a, &Address::V4(UNICAST4.to_be_bytes())));
        assert!(holds(0, 0, &a, &Address::V6(UNICAST6.to_be_bytes())));
    }
}
