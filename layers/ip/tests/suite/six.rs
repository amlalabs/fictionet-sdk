//! IP's IPv6 addresses as the link reports them: a build holds no address
//! it does not configure (`CONFIGURED6`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Takes};
use fictionet_interface_packets::{AddressReport, ToIp};
use fictionet_layer_ip::{
    Arenas, CONFIGURED6, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, SLOTS, Slot, reassembly_bytes,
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

/// Arenas of vectors with the places and octets `limits` name, as the stack
/// sizes IP's arenas (`fictionet_stack::ip_layer`): the reassembly octets
/// for `limits.slots` = `SLOTS` slots of `limits.data_max` data octets.
fn heap(limits: &Limits) -> Arenas<Heap> {
    assert_eq!(limits.slots, SLOTS);
    Arenas {
        addresses4: vec![NO_CIDR4; limits.addresses4],
        addresses6: vec![NO_CIDR6; limits.addresses6],
        routes4: vec![NO_ROUTE4; limits.routes4],
        routes6: vec![NO_ROUTE6; limits.routes6],
        slots: vec![FREE; limits.slots],
        reassembly: vec![0; reassembly_bytes(limits.data_max)],
        messages: vec![NO_MESSAGE; limits.messages],
        message_bytes: vec![0; limits.messages * limits.message_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; limits.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; limits.path_mtu_entries.1],
    }
}

/// The IPv6 addresses IP holds, in its order, read as the stack reads them
/// (`fictionet_stack`'s `first_addresses` and `all_addresses`).
fn held6(l: &Ip<Heap>) -> &[Cidr6] {
    &l.host.v6[..l.host.v6_len]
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

/// IP holds no IPv6 address it does not configure, as the stack configures
/// it: of more addresses than `CONFIGURED6`, `configure6` takes the first
/// `CONFIGURED6`, a report that the one past them is unique holds nothing,
/// and a Duplicate report drops only the duplicate (RFC 4862 5.4: an
/// address stays assigned until the link finds otherwise).
#[test]
fn ipv6_addresses_past_the_configured_ones_are_never_held() {
    let limits = Limits {
        addresses6: CONFIGURED6 + 1,
        ..Limits::new(1500, 1504)
    };
    let nine: Vec<Cidr6> = (1..=CONFIGURED6 as u128 + 1).map(at).collect();
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    l.configure6(0, &nine, 0);
    for a in &nine {
        assert!(matches!(
            l.arrive(0, ToIp::Address(AddressReport::Assigned(a.address))),
            Arrival::Done
        ));
    }
    assert_eq!(l.host.configured6().len, CONFIGURED6);
    assert_eq!(held6(&l), &nine[..CONFIGURED6]);
    assert!(!l.host.holds6(nine[CONFIGURED6].address));
    let _ = l.arrive(
        0,
        ToIp::Address(AddressReport::Duplicate {
            address: nine[0].address,
            ipv6_disabled: false,
        }),
    );
    assert_eq!(
        held6(&l),
        &nine[1..CONFIGURED6],
        "a report drops only the duplicate"
    );
}

#[test]
fn construction_refuses_invalid_default_gateways() {
    let limits = Limits::new(1500, 1504);
    for (gateway4, gateway6) in [
        (0x7f00_0001, 0),
        (0xe000_0001, 0),
        (0, 1),
        (0, 0xff02_0000_0000_0000_0000_0000_0000_0001),
    ] {
        let config = Config {
            gateway4,
            gateway6,
            ..Config::new(1500)
        };
        assert!(Ip::new(config, &limits, heap(&limits)).is_none());
        assert!(Ip::build(config, &limits, heap(&limits), &[], &[], &[], &[]).is_none());
    }

    let own = at(2);
    let config = Config {
        gateway6: own.address,
        ..Config::new(1500)
    };
    assert!(Ip::build(config, &limits, heap(&limits), &[], &[own], &[], &[]).is_none());
    assert!(Ip::new(Config::new(1500), &limits, heap(&limits)).is_some());
}
