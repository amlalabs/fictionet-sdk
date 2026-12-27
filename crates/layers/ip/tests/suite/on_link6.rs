//! Which IPv6 destinations are on the link, compared at every edge of a
//! prefix with the rule written out in numbers: those on the network of a
//! configured address, whatever the link reported of the address (RFC 5942
//! section 1), beside multicast and link-local ones.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::Takes;
use fictionet_interface_packets::{AddressReport, ToIp};
use fictionet_layer_ip::{CONFIGURED6, Cidr6, Ip};

use super::answers::{Heap, on_link};

/// 2001:db8:0:1::5.
const OWN: u128 = 0x2001_0db8_0000_0001_0000_0000_0000_0005;

/// The configured default router, on no network of the host.
const ROUTER: u128 = 0xfe80 << 112 | 1;

/// What the link reported of the address, one after the other.
fn reports() -> [Vec<AddressReport>; 5] {
    let unique = AddressReport::Assigned(OWN);
    [
        vec![],
        vec![unique],
        vec![unique, AddressReport::Deprecated(OWN)],
        vec![AddressReport::Duplicate {
            address: OWN,
            ipv6_disabled: false,
        }],
        vec![unique, AddressReport::Invalid(OWN)],
    ]
}

/// The number the first `prefix` bits of `address` make.
fn network(address: u128, prefix: u8) -> u128 {
    address.checked_shr(128 - u32::from(prefix)).unwrap_or(0)
}

/// A rule: whether `destination` is on the network of `cidr`, given whether
/// IP holds the address and its place among the configured ones.
type Rule = fn(cidr: Cidr6, held: bool, place: usize, destination: u128) -> bool;

fn as_the_rfc(cidr: Cidr6, _: bool, _: usize, destination: u128) -> bool {
    network(cidr.address, cidr.prefix) == network(destination, cidr.prefix)
}

/// The destinations at the edges of the network of `cidr`, and one far away.
fn destinations(cidr: Cidr6) -> Vec<u128> {
    let ones = u128::MAX.checked_shr(cidr.prefix.into()).unwrap_or(0);
    let (first, last) = (cidr.address & !ones, cidr.address | ones);
    let far = 0x2001_0db8_ffff << 80 | 9;
    vec![
        first.wrapping_sub(1),
        first,
        cidr.address,
        cidr.address ^ 1,
        last,
        last.wrapping_add(1),
        far,
        0xff05 << 112 | 9,
        0xfe80 << 112 | 9,
    ]
}

/// The first run whose next hop is not the one `rule` gives: the prefix,
/// the reports and the destination.
fn first_other_answer(rule: Rule) -> Option<(u8, usize, u128)> {
    for prefix in [0, 1, 63, 64, 65, 127, 128] {
        for place in [0, CONFIGURED6 - 1] {
            for (nth, reported) in reports().into_iter().enumerate() {
                let cidr = Cidr6 {
                    address: OWN,
                    prefix,
                };
                let mut all: Vec<Cidr6> = (0..place as u128)
                    .map(|n| Cidr6 {
                        address: (0x2001_0db8_0001 << 80) + (n << 64) + 5,
                        prefix: 128,
                    })
                    .collect();
                all.push(cidr);
                let mut ip: Ip<Heap> = on_link(1500);
                ip.configure6(0, &all, ROUTER);
                for report in reported {
                    let _done = ip.arrive(0, ToIp::Address(report));
                }
                let held = ip.host.holds6(OWN);
                for destination in destinations(cidr) {
                    let direct = destination >> 120 == 0xff
                        || destination >> 118 == 0x3fa
                        || all.contains(&Cidr6 {
                            address: destination,
                            prefix: 128,
                        })
                        || rule(cidr, held, place, destination);
                    let hop = if direct { destination } else { ROUTER };
                    if ip.host.next_hop6(destination) != Some(Address::v6(hop)) {
                        return Some((prefix, nth, destination));
                    }
                }
            }
        }
    }
    None
}

#[test]
fn the_network_of_a_configured_address_is_on_the_link() {
    assert_eq!(first_other_answer(as_the_rfc), None);
    // The runs reach each edge: a rule that is off there does not pass.
    let wrong: [Rule; 6] = [
        // Only the networks of the addresses IP holds.
        |cidr, held, place, to| held && as_the_rfc(cidr, held, place, to),
        // Only the networks of the addresses IP does not hold.
        |cidr, held, place, to| !held && as_the_rfc(cidr, held, place, to),
        // No network at all.
        |_, _, _, _| false,
        // One bit of the prefix less.
        |cidr, _, _, to| {
            let prefix = cidr.prefix.saturating_sub(1);
            network(cidr.address, prefix) == network(to, prefix)
        },
        // One bit of the prefix more.
        |cidr, _, _, to| {
            let prefix = (cidr.prefix + 1).min(128);
            network(cidr.address, prefix) == network(to, prefix)
        },
        // Not the last place.
        |cidr, held, place, to| place + 1 < CONFIGURED6 && as_the_rfc(cidr, held, place, to),
    ];
    for (nth, rule) in wrong.into_iter().enumerate() {
        assert!(first_other_answer(rule).is_some(), "wrong rule {nth}");
    }
}
