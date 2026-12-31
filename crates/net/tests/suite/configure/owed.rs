//! The ICMP messages the host owes when its addresses or routes change,
//! held by a router that has not answered yet or by a full device: one from
//! an address the host no longer holds is dropped (RFC 1122 section 3.2.1.3:
//! "When a host sends any datagram, the IP source address MUST be one of its
//! own IP addresses"), and the others go by the new routes.

use fictionet_core::Address;
use fictionet_net::address::Ipv6Address;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::time::Instant;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{
    Family, Host, R1, R2, V4, V6, both, cidr, datagram, default_route, echo, far, near, route,
};

/// The host's two addresses.
const A: u8 = 1;
const B: u8 = 3;

#[derive(Clone, Copy, Debug)]
enum Held {
    Neighbor,
    Device,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case {
    Nothing,
    Same,
    OneAddressRemoved,
    AddressReplaced,
    EveryAddressRemoved,
    AddressAdded,
    RouterChanged,
    RouterRemoved,
    StaticRouteChanged,
    StaticRouteExpired,
}

const CASES: [Case; 10] = [
    Case::Nothing,
    Case::Same,
    Case::OneAddressRemoved,
    Case::AddressReplaced,
    Case::EveryAddressRemoved,
    Case::AddressAdded,
    Case::RouterChanged,
    Case::RouterRemoved,
    Case::StaticRouteChanged,
    Case::StaticRouteExpired,
];

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Reply,
    Unreachable,
}

/// The echo replies and port unreachables that left: kind, source, station.
fn left<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &Host<TM, UM, LM, IM>,
) -> Vec<(Kind, Address, u8)> {
    let kind = |s: &super::Sent| {
        if s.is_echo_reply() {
            Some(Kind::Reply)
        } else {
            s.is_icmp(3, 1).then_some(Kind::Unreachable)
        }
    };
    h.sent
        .iter()
        .filter_map(|s| kind(s).map(|k| (k, s.src, s.station)))
        .collect()
}

fn owed_across<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
    held: Held,
    case: Case,
) {
    let (a, b) = (near(family, A), near(family, B));
    h.addresses(&[cidr(family, A), cidr(family, B)]);
    let mut first = if matches!(case, Case::StaticRouteChanged | Case::StaticRouteExpired) {
        route(family, R1)
    } else {
        default_route(family, R1)
    };
    if case == Case::StaticRouteExpired {
        first.expires_at = Some(Instant::from_millis(3100));
    }
    h.routes(&[first]);
    h.run(3000);
    let ask = |h: &Host<TM, UM, LM, IM>, seq| {
        h.arrives(echo(family, (R1, far(family)), a, seq));
        h.arrives(datagram((R1, far(family)), a, 9, seq));
        h.arrives(datagram((R1, far(family)), b, 9, seq));
    };
    match held {
        Held::Neighbor => h.answer = false,
        // The router is known, so that only the device holds them.
        Held::Device => {
            ask(&h, 0);
            h.run(20);
            assert_eq!(left(&h).len(), 3, "answered before the change");
            h.wire.full.set(true);
        }
    }
    h.sent.clear();
    ask(&h, 1);
    h.run(20);
    assert_eq!(left(&h), [], "held");
    match case {
        Case::Nothing => {}
        Case::Same => {
            h.addresses(&[cidr(family, A), cidr(family, B)]);
            h.routes(&[first]);
        }
        Case::OneAddressRemoved => h.addresses(&[cidr(family, B)]),
        Case::AddressReplaced => h.addresses(&[cidr(family, 4), cidr(family, B)]),
        Case::EveryAddressRemoved => h.addresses(&[]),
        Case::AddressAdded => {
            h.addresses(&[cidr(family, A), cidr(family, B), cidr(family, 4)]);
        }
        Case::RouterChanged => h.routes(&[default_route(family, R2)]),
        Case::RouterRemoved => h.routes(&[]),
        Case::StaticRouteChanged => h.routes(&[route(family, R2)]),
        Case::StaticRouteExpired => {}
    }
    h.run(200);
    h.answer = true;
    h.wire.full.set(false);
    h.run(3000);
    let all = |router| {
        vec![
            (Kind::Reply, a, router),
            (Kind::Unreachable, a, router),
            (Kind::Unreachable, b, router),
        ]
    };
    let expected = match case {
        Case::Nothing | Case::Same | Case::AddressAdded | Case::StaticRouteExpired => all(R1),
        Case::OneAddressRemoved | Case::AddressReplaced => vec![(Kind::Unreachable, b, R1)],
        Case::EveryAddressRemoved | Case::RouterRemoved => vec![],
        Case::RouterChanged | Case::StaticRouteChanged => all(R2),
    };
    assert_eq!(left(&h), expected, "{family:?} {held:?} {case:?}");
}

fn across_every_case(family: Family) {
    for held in [Held::Neighbor, Held::Device] {
        for case in CASES {
            both!(owed_across(family, held, case));
        }
    }
}

#[test]
fn owed_ipv4_messages_follow_the_addresses_and_routes() {
    across_every_case(V4);
}

#[test]
fn owed_ipv6_messages_follow_the_addresses_and_routes() {
    across_every_case(V6);
}

/// The group the host joins while its device is full.
fn group(family: Family) -> Address {
    match family {
        V4 => Address::V4([239, 1, 2, 3]),
        V6 => Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 1, 3)),
    }
}

/// The source of each membership report that left.
fn reports_from<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &Host<TM, UM, LM, IM>,
) -> Vec<Address> {
    let reports = |s: &&super::Sent| (s.protocol == 2) | s.is_icmp(255, 143);
    h.sent.iter().filter(reports).map(|s| s.src).collect()
}

/// A membership report is made when it leaves, so its source is one of the
/// addresses held then, or the unspecified one while the host has none for it
/// (RFC 3810 section 5.2.13).
fn a_report_waits<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
) {
    let unspecified = match family {
        V4 => Address::V4([0; 4]),
        V6 => Address::V6([0; 16]),
    };
    // MLDv2 sends from link-local addresses only, and the host has none.
    let from = |host| {
        if family == V4 {
            near(V4, host)
        } else {
            unspecified
        }
    };
    let both = [cidr(family, A), cidr(family, B)];
    let one = |host| vec![cidr(family, host)];
    for (before, after, source) in [
        (vec![], vec![], unspecified),
        (vec![], one(A), from(A)),
        (both.to_vec(), one(A), from(A)),
        (both.to_vec(), one(B), from(B)),
        (both.to_vec(), vec![], unspecified),
    ] {
        h.addresses(&before);
        h.run(5);
        h.wire.full.set(true);
        h.sent.clear();
        assert!(h.net.join_multicast_group(group(family)).is_ok());
        h.run(5);
        h.addresses(&after);
        h.run(5);
        h.wire.full.set(false);
        h.run(5);
        assert_eq!(
            reports_from(&h),
            [source],
            "{family:?} {before:?} {after:?}"
        );
        assert!(h.net.leave_multicast_group(group(family)).is_ok());
        h.run(5);
    }
}

#[test]
fn a_report_is_from_an_address_held_when_it_leaves() {
    for family in [V4, V6] {
        both!(a_report_waits(family));
    }
}
