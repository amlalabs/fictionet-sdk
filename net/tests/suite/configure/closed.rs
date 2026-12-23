//! A UDP socket closed with datagrams queued, and a change of the addresses
//! or routes before they go: they fare as an open socket's do. Each goes
//! once, by the new routes, unless the host gave up the address it goes from:
//! the one the socket is bound to, or the one chosen at the send. Either way the closed socket's row is free after, and the
//! port's next socket is told nothing.

use fictionet_net::socket::udp::{SendRefusal, UdpError};
use fictionet_net::wire::{IpAddress, IpEndpoint};
use fictionet_net::{Error, UdpMetadata, UdpSocket};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{Family, Host, R1, R2, UDP, V4, V6, both, cidr, default_route, far, near, route};

const A: u8 = 1;
const B: u8 = 3;
const PORT: u16 = 4000;

#[derive(Clone, Copy, Debug)]
enum Held {
    Neighbor,
    Device,
}

/// Where the datagrams are from: the address the socket is bound to, the one
/// the host chooses at the send when it names none, or, when it names the
/// unspecified address, one the host chooses as each goes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Source {
    Bound,
    Chosen,
    Unspecified,
}

impl Source {
    /// A datagram to `to` that names its source so.
    fn to(self, family: Family, to: IpEndpoint) -> UdpMetadata {
        let zero = match family {
            V4 => IpAddress::v4(0, 0, 0, 0),
            V6 => IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 0),
        };
        UdpMetadata::new(to, (self == Self::Unspecified).then_some(zero))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case {
    Same,
    AddressAdded,
    OtherAddressRemoved,
    SourceRemoved,
    SourceReplaced,
    RouterChanged,
    RouterRemoved,
    StaticRouteAdded,
}

const CASES: [Case; 8] = [
    Case::Same,
    Case::AddressAdded,
    Case::OtherAddressRemoved,
    Case::SourceRemoved,
    Case::SourceReplaced,
    Case::RouterChanged,
    Case::RouterRemoved,
    Case::StaticRouteAdded,
];

/// The datagrams that left: source, station and data.
fn left<TM: TcpMemory, UM: UdpMemory>(h: &Host<TM, UM>) -> Vec<(u8, u8, Vec<u8>)> {
    let last = |s: &super::Sent| *super::octets(s.src).last().unwrap();
    h.sent
        .iter()
        .filter(|s| s.protocol == UDP)
        .map(|s| {
            let length = u16::from_be_bytes([s.payload[4], s.payload[5]]);
            let data = s.payload[8..length.into()].to_vec();
            (last(s), s.station, data)
        })
        .collect()
}

/// Both rows take a socket, so no closed one keeps a row; the sockets stay.
fn rows_are_free<TM: TcpMemory, UM: UdpMemory>(h: &mut Host<TM, UM>, case: &str) {
    let one = h.net.bind_udp(0).unwrap();
    let two = h.net.bind_udp(0);
    assert!(two.is_ok(), "{case}: {two:?}");
    h.net.close(one).unwrap();
    h.net.close(two.unwrap()).unwrap();
}

fn closed_across<TM: TcpMemory, UM: UdpMemory>(
    mut h: Host<TM, UM>,
    family: Family,
    held: Held,
    source: Source,
    case: Case,
    closed: bool,
) {
    let name = format!("{family:?} {held:?} {source:?} {case:?} closed: {closed}");
    let (a, b, c) = (cidr(family, A), cidr(family, B), cidr(family, 4));
    h.addresses(&[a, b]);
    h.routes(&[default_route(family, R1)]);
    h.run(3000);
    let to = source.to(family, IpEndpoint::new(far(family), 5000));
    let open = |h: &mut Host<TM, UM>| -> Result<UdpSocket, Error> {
        match source {
            Source::Bound => h.net.bind_udp(IpEndpoint::new(near(family, A), PORT)),
            Source::Chosen | Source::Unspecified => h.net.bind_udp(PORT),
        }
    };
    let u = open(&mut h).unwrap();
    match held {
        Held::Neighbor => h.answer = false,
        Held::Device => {
            h.net.udp_mut(&u).send_to(&[0], to).unwrap();
            h.run(20);
            assert_eq!(left(&h).len(), 1, "{name}: the router is known");
            h.wire.full.set(true);
        }
    }
    for q in 1..4 {
        h.net.udp_mut(&u).send_to(&[q], to).unwrap();
    }
    h.run(5);
    h.sent.clear();
    let u = if closed {
        h.net.close(u).unwrap();
        None
    } else {
        Some(u)
    };
    h.run(5);
    match case {
        Case::Same => {
            h.addresses(&[a, b]);
            h.routes(&[default_route(family, R1)]);
        }
        Case::AddressAdded => h.addresses(&[a, b, c]),
        Case::OtherAddressRemoved => h.addresses(&[a]),
        Case::SourceRemoved => h.addresses(&[b]),
        Case::SourceReplaced => h.addresses(&[c, b]),
        Case::RouterChanged => h.routes(&[default_route(family, R2)]),
        Case::RouterRemoved => h.routes(&[]),
        Case::StaticRouteAdded => h.routes(&[default_route(family, R1), route(family, R2)]),
    }
    let next = closed.then(|| h.net.bind_udp(PORT).expect("the port is free at close"));
    h.run(200);
    assert_eq!(left(&h), [], "{name}: held");
    h.answer = true;
    h.wire.full.set(false);
    h.run(3000);
    let all = |from, router| (1..4).map(|q| (from, router, vec![q])).collect::<Vec<_>>();
    // A new IPv6 address is tested before it is chosen.
    let another = match (family, case) {
        (V4, Case::SourceReplaced) => 4,
        _ => B,
    };
    let expected = match (case, source) {
        (Case::Same | Case::AddressAdded | Case::OtherAddressRemoved, _) => all(A, R1),
        (Case::RouterChanged | Case::StaticRouteAdded, _) => all(A, R2),
        (Case::SourceRemoved | Case::SourceReplaced, Source::Unspecified) => all(another, R1),
        (Case::SourceRemoved | Case::SourceReplaced, Source::Bound | Source::Chosen) => vec![],
        (Case::RouterRemoved, _) => vec![],
    };
    assert_eq!(left(&h), expected, "{name}");
    if let Some(next) = next {
        assert_eq!(h.net.udp_mut(&next).take_error(), Ok(None), "{name}");
        h.net.close(next).unwrap();
    }
    if let Some(u) = u {
        if matches!(case, Case::SourceRemoved | Case::SourceReplaced) {
            let lost = UdpError::Refused(SendRefusal::Arguments);
            let told = (source != Source::Unspecified).then_some(lost);
            assert_eq!(h.net.udp_mut(&u).take_error(), Ok(told), "{name}");
        }
        h.net.close(u).unwrap();
    }
    rows_are_free(&mut h, &name);
}

#[test]
fn a_closed_sockets_datagrams_follow_the_addresses_and_routes() {
    for family in [V4, V6] {
        for held in [Held::Neighbor, Held::Device] {
            for source in [Source::Bound, Source::Chosen, Source::Unspecified] {
                for case in CASES {
                    for closed in [false, true] {
                        both!(closed_across(family, held, source, case, closed));
                    }
                }
            }
        }
    }
}

/// A socket sends before the host's first IPv6 address has passed its
/// duplicate test: the send is refused at the call, as Linux refuses it,
/// and the socket closed after leaves no row taken. A change during the
/// test, of the routes or of nothing, does not start it again. Once it ends
/// a send goes, from the address that replaced the first when one did.
fn closed_during_the_test<TM: TcpMemory, UM: UdpMemory>(mut h: Host<TM, UM>, replaced: bool) {
    h.addresses(&[cidr(V6, A)]);
    h.routes(&[default_route(V6, R1)]);
    h.run(2);
    let u = h.net.bind_udp(PORT).unwrap();
    let to = IpEndpoint::new(far(V6), 5000);
    let early = h.net.udp_mut(&u).send_to(&[1], to);
    assert_eq!(early, Err(Error::Unaddressable));
    h.run(2);
    h.net.close(u).unwrap();
    rows_are_free(&mut h, "during the test");
    h.run(500);
    assert_eq!(left(&h), [], "no address to go from yet");
    if replaced {
        h.addresses(&[cidr(V6, B)]);
    } else {
        h.addresses(&[cidr(V6, A)]);
    }
    h.routes(&[default_route(V6, R2)]);
    h.run(3000);
    let from = if replaced { B } else { A };
    let tests = if replaced { vec![A, B] } else { vec![A] };
    let tested = tests.iter().map(|&l| near(V6, l)).collect::<Vec<_>>();
    assert_eq!(h.tested(), tested);
    assert_eq!(left(&h), [], "the refused datagram never goes");
    let u = h.net.bind_udp(PORT).unwrap();
    h.net.udp_mut(&u).send_to(&[2], to).unwrap();
    h.net.close(u).unwrap();
    h.run(3000);
    assert_eq!(left(&h), [(from, R2, vec![2])]);
    rows_are_free(&mut h, "after the test");
}

/// A socket queues a datagram, the host gives up its only address before the
/// datagram goes, and the socket closes. One that named the unspecified
/// address waits, and goes from the address the host is given next, once
/// that one has passed its duplicate test when it is IPv6. One that named no
/// source was to go from the address given up, and never goes, from that
/// address given again neither (RFC 1122 section 3.2.1.3).
fn closed_awaiting_an_address<TM: TcpMemory, UM: UdpMemory>(
    mut h: Host<TM, UM>,
    family: Family,
    next: u8,
    source: Source,
) {
    let name = format!("{family:?} {next} {source:?}");
    h.addresses(&[cidr(family, A)]);
    h.routes(&[default_route(family, R1)]);
    h.run(3000);
    let u = h.net.bind_udp(PORT).unwrap();
    let to = source.to(family, IpEndpoint::new(far(family), 5000));
    h.net.udp_mut(&u).send_to(&[1], to).unwrap();
    h.addresses(&[]);
    h.run(5);
    h.net.close(u).unwrap();
    h.run(500);
    assert_eq!(left(&h), [], "{name}: no address to go from yet");
    h.addresses(&[cidr(family, next)]);
    h.routes(&[default_route(family, R1)]);
    h.run(3000);
    let expected = match source {
        Source::Unspecified => vec![(next, R1, vec![1])],
        Source::Bound | Source::Chosen => vec![],
    };
    assert_eq!(left(&h), expected, "{name}");
    rows_are_free(&mut h, &name);
}

#[test]
fn a_closed_sockets_datagram_waits_for_the_hosts_next_address() {
    for family in [V4, V6] {
        for next in [A, B] {
            for source in [Source::Chosen, Source::Unspecified] {
                both!(closed_awaiting_an_address(family, next, source));
            }
        }
    }
}

/// A socket on a held address closes while a second address is tested, and
/// the neighbor answers only after the test.
fn closed_beside_the_test<TM: TcpMemory, UM: UdpMemory>(mut h: Host<TM, UM>) {
    h.addresses(&[cidr(V6, A)]);
    h.routes(&[default_route(V6, R1)]);
    h.run(3000);
    h.answer = false;
    let u = h.net.bind_udp(IpEndpoint::new(near(V6, A), PORT)).unwrap();
    let to = IpEndpoint::new(far(V6), 5000);
    h.addresses(&[cidr(V6, B), cidr(V6, A)]);
    h.net.udp_mut(&u).send_to(&[1], to).unwrap();
    h.run(2);
    h.net.close(u).unwrap();
    h.run(1500);
    assert_eq!(left(&h), [], "the router has not answered");
    h.answer = true;
    h.run(3000);
    assert_eq!(left(&h), [(A, R1, vec![1])]);
    rows_are_free(&mut h, "beside the test");
}

#[test]
fn a_send_during_the_duplicate_test_is_refused_and_one_after_it_goes() {
    for replaced in [false, true] {
        both!(closed_during_the_test(replaced));
    }
    both!(closed_beside_the_test());
}
