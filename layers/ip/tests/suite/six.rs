//! IP's IPv6 addresses as the link reports them: a build holds no address
//! it does not configure (`CONFIGURED6`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Takes;
use fictionet_interface_packets::{AddressReport, ToIp};
use fictionet_layer_ip::{
    Arenas, CONFIGURED6, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<fictionet_layer_ip::Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

fn heap(limits: &Limits) -> Arenas<Heap> {
    let need = layout(limits);
    Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    }
}

/// `2001:db8::n/64`.
const fn at(n: u128) -> Cidr6 {
    Cidr6 {
        address: 0x2001_0db8_0000_0000_0000_0000_0000_0000 + n,
        prefix: 64,
    }
}

/// `Ip::build` holds no IPv6 address it does not configure: with
/// `Limits::addresses6` above `CONFIGURED6`, a build with more IPv6
/// addresses than `CONFIGURED6` is refused, so no link report can drop an
/// address the host was built with (RFC 4862 5.4: an address stays
/// assigned until the link finds otherwise).
#[test]
fn a_build_with_more_ipv6_addresses_than_it_configures_is_refused() {
    let limits = Limits {
        addresses6: CONFIGURED6 + 1,
        ..Limits::new(1500, 1504)
    };
    let nine: Vec<Cidr6> = (1..=CONFIGURED6 as u128 + 1).map(at).collect();
    let built = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &nine,
        &[],
        &[],
    );
    assert!(
        built.is_none(),
        "a build holding {} IPv6 addresses with {} configured",
        nine.len(),
        CONFIGURED6
    );
    let mut l = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &nine[..CONFIGURED6],
        &[],
        &[],
    )
    .expect("eight addresses, all configured");
    assert_eq!(l.host.addresses6(), &nine[..CONFIGURED6]);
    let _ = l.arrive(
        0,
        ToIp::Address(AddressReport::Duplicate {
            address: nine[0].address,
            ipv6_disabled: false,
        }),
    );
    assert_eq!(
        l.host.addresses6(),
        &nine[1..CONFIGURED6],
        "a report drops only the duplicate"
    );
}
