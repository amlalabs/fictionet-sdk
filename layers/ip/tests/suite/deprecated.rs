//! RFC 4862 section 5.5.4: "A deprecated address SHOULD continue to be used
//! as a source address in existing communications, but SHOULD NOT be used
//! to initiate new communications if an alternate (non-deprecated) address
//! of sufficient scope can easily be used instead." The rule IP chooses
//! sources by is RFC 6724 section 5, Rule 3: "Avoid deprecated addresses".
//! The addresses are installed as a user configures them and their status
//! arrives as the link hands it up (`ToIp::Address`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Takes};
use fictionet_interface_packets::{AddressReport, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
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

/// IP with no addresses yet; the user then configures `addresses` and the
/// link reports each one unique (RFC 4862 5.4).
fn assigned(addresses: &[Cidr6]) -> Ip<Heap> {
    let limits = Limits::new(1500, 1504);
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    l.configure6(0, addresses, 0);
    assert!(l.host.addresses6().is_empty(), "tentative until reported");
    for a in addresses {
        report(&mut l, AddressReport::Assigned(a.address));
    }
    assert_eq!(l.host.addresses6().len(), addresses.len());
    l
}

/// The link hands up what became of an address.
fn report(l: &mut Ip<Heap>, r: AddressReport) {
    assert!(matches!(l.arrive(0, ToIp::Address(r)), Arrival::Done));
}

/// 2001:db8:2::1/64, which shares more leading bits with `REMOTE` than
/// `OTHER` does, so RFC 6724 Rule 8 alone would choose it.
const NEAR: Cidr6 = Cidr6 {
    address: 0x2001_0db8_0002_0000_0000_0000_0000_0001,
    prefix: 64,
};
/// 2001:db8:1::1/64.
const OTHER: Cidr6 = Cidr6 {
    address: 0x2001_0db8_0001_0000_0000_0000_0000_0001,
    prefix: 64,
};
/// A global destination off the link, for which both are of sufficient
/// scope.
const REMOTE: u128 = 0x2001_0db8_0002_0001_0000_0000_0000_0042;

/// A deprecated address is not the source of new communications while a
/// preferred one suits the destination (Rule 3 before Rule 8), and a
/// Preferred report makes it a candidate like any other again.
#[test]
fn a_preferred_address_is_chosen_over_a_deprecated_one() {
    let mut l = assigned(&[NEAR, OTHER]);
    assert_eq!(
        l.host.source_for6(REMOTE),
        Some(NEAR.address),
        "both preferred: Rule 8, the longer matching prefix"
    );
    let before = l.host.configured6().changes;
    report(&mut l, AddressReport::Deprecated(NEAR.address));
    assert_eq!(
        l.host.source_for6(REMOTE),
        Some(OTHER.address),
        "RFC 6724 Rule 3: avoid deprecated addresses"
    );
    assert_eq!(
        l.host.addresses6().first().map(|c| c.address),
        Some(OTHER.address),
        "the first held address, the source a transport takes, is a preferred one"
    );
    assert!(
        l.host.holds6(NEAR.address),
        "RFC 4862 5.5.4: a deprecated address stays assigned"
    );
    assert_ne!(l.host.configured6().changes, before, "IP was reconfigured");
    report(&mut l, AddressReport::Preferred(NEAR.address));
    assert_eq!(
        l.host.source_for6(REMOTE),
        Some(NEAR.address),
        "preferred again (RFC 4862 5.5.3 e)): Rule 8 decides again"
    );
    assert_eq!(l.host.addresses6(), &[NEAR, OTHER], "the order configured");
}

/// With no preferred address that suits the destination, the deprecated
/// one is still used (RFC 4862 5.5.4 forbids it only when "an alternate
/// (non-deprecated) address of sufficient scope can easily be used").
#[test]
fn a_deprecated_address_is_used_when_no_preferred_one_suits() {
    let mut alone = assigned(&[NEAR]);
    report(&mut alone, AddressReport::Deprecated(NEAR.address));
    assert_eq!(alone.host.source_for6(REMOTE), Some(NEAR.address));

    // A link-local destination: the global address is of a larger scope
    // than it needs, so Rule 2 keeps the deprecated link-local source.
    let link_local = Cidr6 {
        address: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
        prefix: 64,
    };
    let neighbour = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
    let mut l = assigned(&[link_local, OTHER]);
    report(&mut l, AddressReport::Deprecated(link_local.address));
    assert_eq!(l.host.source_for6(neighbour), Some(link_local.address));
    assert_eq!(l.host.source_for6(REMOTE), Some(OTHER.address));
}

/// An address configured again keeps what the link reported of it, and a
/// new one beside it is tentative (RFC 4862 5.4).
#[test]
fn configuring_an_address_again_keeps_what_the_link_reported() {
    let mut l = assigned(&[NEAR, OTHER]);
    report(&mut l, AddressReport::Deprecated(NEAR.address));
    let new = Cidr6 {
        address: OTHER.address + 1,
        prefix: 64,
    };
    l.configure6(0, &[new, NEAR, OTHER], 0);
    assert_eq!(
        l.host.addresses6(),
        &[OTHER, NEAR],
        "the preferred one first, the deprecated one behind, the new one not yet"
    );
    l.configure6(0, &[new, OTHER], 0);
    l.configure6(0, &[new, NEAR, OTHER], 0);
    assert_eq!(l.host.addresses6(), &[OTHER], "left out once, tested again");
}
