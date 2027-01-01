//! IP's IPv6 addresses as the link reports them: a build holds no address
//! it does not configure (`CONFIGURED6`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Sending, Takes};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, SendRefusal};
use fictionet_interface_packets::{AddressReport, ToIp};
use fictionet_layer_ip::{
    Arenas, CONFIGURED6, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, SLOTS, Slot, layout, reassembly_bytes,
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
        message_bytes: vec![0; layout(limits).messages_bytes],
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
        ..Limits::new(1504)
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
        ..Limits::new(1504)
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

/// Under `any_ip`, a static route to the host itself does not make a duplicate
/// IPv6 address usable as a source or destination (RFC 4862 section 5.4.5),
/// whereas an address whose valid lifetime ended (`Invalid`) may still be
/// taken in like any other unheld address.
#[test]
fn any_ip_refuses_a_duplicate_but_still_takes_an_invalid_address() {
    let limits = Limits::new(1504);
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    let held = at(1);
    let dup = Cidr6 {
        address: 0x2001_0db8_0001_0000_0000_0000_0000_0002,
        prefix: 64,
    };
    let expired = Cidr6 {
        address: 0x2001_0db8_0002_0000_0000_0000_0000_0003,
        prefix: 64,
    };
    let peer = 0x2001_0db8_0000_0000_0000_0000_0000_0099;
    l.configure6(0, &[held, dup, expired], 0);
    let _ = l.arrive(0, ToIp::Address(AddressReport::Assigned(held.address)));
    let _ = l.arrive(0, ToIp::Address(AddressReport::Assigned(expired.address)));
    l.set_any_ip(0, true);
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: dup.address,
            prefix_len: 128,
            gateway: held.address,
            expires_at: u64::MAX,
        }
    ));
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: expired.address,
            prefix_len: 128,
            gateway: held.address,
            expires_at: u64::MAX,
        }
    ));
    let _ = l.arrive(
        0,
        ToIp::Address(AddressReport::Duplicate {
            address: dup.address,
            ipv6_disabled: false,
        }),
    );
    let _ = l.arrive(0, ToIp::Address(AddressReport::Invalid(expired.address)));

    let send_from = |source: u128| IpSend {
        source: Address::v6(source),
        destination: Address::v6(peer),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Dont,
        options: Leading::NONE,
        payload: 4,
        receiver_limit: None,
        initializing: false,
    };

    assert!(!l.host.for_us6(dup.address));
    assert!(matches!(
        l.header(&send_from(dup.address)),
        Sending::Never(SendRefusal::Arguments)
    ));
    assert!(l.host.for_us6(expired.address));
    assert!(matches!(
        l.header(&send_from(expired.address)),
        Sending::Now(_)
    ));
}
