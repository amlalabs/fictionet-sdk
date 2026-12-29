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

/// A membership report from the unspecified address, as a host sends before
/// it holds an address (RFC 3810 section 5.2.13), stays across a change.
fn unspecified_report_stays<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
) {
    h.wire.full.set(true);
    assert!(h.net.join_multicast_group(group(family)).is_ok());
    h.run(5);
    h.addresses(&[cidr(family, A)]);
    h.routes(&[default_route(family, R1)]);
    h.run(5);
    h.wire.full.set(false);
    h.run(5);
    let unspecified = match family {
        V4 => Address::V4([0, 0, 0, 0]),
        V6 => Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 0)),
    };
    let reports = h
        .sent
        .iter()
        .filter(|s| (s.protocol == 2) | s.is_icmp(255, 143))
        .filter(|s| s.src == unspecified);
    assert_eq!(reports.count(), 1, "{family:?}");
}

/// A report from an address of the host's follows the same rule as the rest.
fn report_goes_with_its_address<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let reports = |h: &Host<TM, UM, LM, IM>| h.sent.iter().filter(|s| s.protocol == 2).count();
    h.addresses(&[cidr(V4, A), cidr(V4, B)]);
    h.run(5);
    for (kept, count) in [(A, 1), (B, 0)] {
        h.wire.full.set(true);
        h.sent.clear();
        assert!(h.net.join_multicast_group(group(V4)).is_ok());
        h.run(5);
        h.addresses(&[cidr(V4, kept)]);
        h.run(5);
        h.wire.full.set(false);
        h.run(5);
        assert_eq!(reports(&h), count, "the host keeps .{kept}");
        let _ = h.net.leave_multicast_group(group(V4));
        h.addresses(&[cidr(V4, A), cidr(V4, B)]);
        h.run(5);
    }
}

#[test]
fn a_report_from_the_unspecified_address_stays() {
    for family in [V4, V6] {
        both!(unspecified_report_stays(family));
    }
}

#[test]
fn a_report_from_an_address_goes_with_it() {
    both!(report_goes_with_its_address());
}

/// Under `any_ip` the host answers from an address it does not hold; the
/// answer stays while it takes datagrams for that address, and goes when it
/// does not.
fn any_ip_reply<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
    kept: bool,
) {
    let (site, prefix) = match family {
        V4 => (Address::V4([198, 51, 100, 5]), 24),
        V6 => (
            Address::from(Ipv6Address::new(0x2001, 0xdba, 0, 0, 0, 0, 0, 5)),
            32,
        ),
    };
    h.net.set_any_ip(true);
    h.addresses(&[cidr(family, A)]);
    let mut ours = route(family, A);
    ours.cidr = fictionet_core::Cidr::new(site, prefix).unwrap();
    let routes = [default_route(family, R1), ours];
    h.routes(&routes);
    h.run(3000);
    h.wire.full.set(true);
    h.arrives(echo(family, (R1, far(family)), site, 1));
    h.run(5);
    if kept {
        h.addresses(&[cidr(family, A), cidr(family, B)]);
    } else {
        h.net.set_any_ip(false);
    }
    h.run(5);
    h.wire.full.set(false);
    h.run(50);
    let expected = if kept {
        vec![(Kind::Reply, site, R1)]
    } else {
        vec![]
    };
    assert_eq!(left(&h), expected, "{family:?}");
}

#[test]
fn a_reply_from_an_any_ip_address_stays_while_the_host_takes_it() {
    for family in [V4, V6] {
        for kept in [true, false] {
            both!(any_ip_reply(family, kept));
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Expired {
    Nothing,
    /// The route that makes the site's address the host's.
    Site,
    /// The route to the sender.
    Sender,
}

/// `packet` without its IPv4 Identification, which no two replies share, and
/// the header checksum over it.
fn unnumbered(family: Family, packet: &[u8]) -> Vec<u8> {
    let mut packet = packet.to_vec();
    if family == V4 {
        packet[4..6].fill(0);
        packet[10..12].fill(0);
    }
    packet
}

/// An Echo Request that comes in the first poll after a route expired is
/// answered only from an address the host sends from at that poll, and only
/// over a route that lives then.
fn reply_after_expiry<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
    to_site: bool,
    expired: Expired,
) {
    let (site, prefix) = match family {
        V4 => (Address::V4([198, 51, 100, 5]), 24),
        V6 => (
            Address::from(Ipv6Address::new(0x2001, 0xdba, 0, 0, 0, 0, 0, 5)),
            32,
        ),
    };
    let to = if to_site { site } else { near(family, A) };
    let end = Some(Instant::from_millis(3100));
    h.net.set_any_ip(true);
    h.addresses(&[cidr(family, A)]);
    let mut ours = route(family, A);
    ours.cidr = fictionet_core::Cidr::new(site, prefix).unwrap();
    let mut back = route(family, R1);
    match expired {
        Expired::Nothing => {}
        Expired::Site => ours.expires_at = end,
        Expired::Sender => back.expires_at = end,
    }
    h.routes(&[back, ours]);
    h.run(3000);
    h.arrives(echo(family, (R1, far(family)), to, 0));
    h.run(5);
    assert_eq!(left(&h), [(Kind::Reply, to, R1)], "before the expiry");
    let first = h.sent.pop().unwrap().packet;
    h.sent.clear();
    h.now = 3200;
    h.arrives(echo(family, (R1, far(family)), to, 0));
    h.run(5);
    let goes = match expired {
        Expired::Nothing => true,
        Expired::Site => !to_site,
        Expired::Sender => false,
    };
    let expected = if goes {
        vec![(Kind::Reply, to, R1)]
    } else {
        vec![]
    };
    assert_eq!(
        left(&h),
        expected,
        "{family:?} to_site={to_site} {expired:?}"
    );
    if goes {
        // The same octets as before, so the same TTL and TOS.
        assert_eq!(
            unnumbered(family, &h.sent[0].packet),
            unnumbered(family, &first),
            "{family:?} {expired:?}"
        );
    }
}

#[test]
fn a_reply_is_made_only_from_an_address_the_host_sends_from_then() {
    for family in [V4, V6] {
        for to_site in [true, false] {
            for expired in [Expired::Nothing, Expired::Site, Expired::Sender] {
                both!(reply_after_expiry(family, to_site, expired));
            }
        }
    }
}
