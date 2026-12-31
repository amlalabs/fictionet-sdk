//! The network of a configured IPv6 address is on the link from the moment
//! the address is configured, before its duplicate test ends and after it
//! failed (RFC 5942 section 1: "The on-link determination is separate from
//! the address assignment."). The address itself is no source and is not
//! answered for (RFC 4862 sections 5.4 and 5.4.5).

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::Ipv6Address;
use fictionet_net::error::BindError;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::socket::udp::UdpOptions;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{
    Host, ICMP6, OWN, PEER, R1, TCP, TCP_SIZES, UDP, UDP_SIZES, V6, both, default_route, echo,
    frame, mac, near, octets,
};

/// What became of the second address.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Second {
    UnderTest,
    Duplicate,
}

const SECOND: [Second; 2] = [Second::UnderTest, Second::Duplicate];

/// The address that ends in `last` on the network 2001:db8:`net`::/64.
fn on(net: u16, last: u8) -> Address {
    Address::from(Ipv6Address::new(
        0x2001,
        0xdb8,
        net,
        0,
        0,
        0,
        0,
        last.into(),
    ))
}

/// The host's address on the network `net`.
fn own(net: u16) -> Cidr {
    Cidr::new(on(net, OWN), 64).unwrap()
}

/// The host with its address on network 1 tested, and the one on network 2
/// as `second` says; with a default router if `router`.
fn start<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    second: Second,
    router: bool,
) {
    h.addresses(&[own(1)]);
    if router {
        h.routes(&[default_route(V6, R1)]);
    }
    h.run(3000);
    h.addresses(&[own(1), own(2)]);
    if second == Second::Duplicate {
        h.run(2);
        // Another station has the address (RFC 4862 section 5.4.4).
        let mut m = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
        m.extend(octets(on(2, OWN)));
        m.extend([2, 1]);
        m.extend(mac(PEER));
        let all_nodes = Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, 1));
        h.arrives(frame(PEER, (on(2, OWN), all_nodes), ICMP6, 255, m));
        h.run(3000);
    }
    h.sent.clear();
}

/// The host starts a connection and sends a datagram from its tested
/// address to `to`; the stations its SYN and its datagram went to.
fn sends_to<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    to: Address,
) -> [Option<u8>; 2] {
    h.sent.clear();
    let from = |port: u16| Endpoint::new(on(1, OWN), port);
    let _connection = h.net.connect(
        Endpoint::new(to, 80),
        from(50000),
        TCP_SIZES,
        TcpOptions::new(),
    );
    let socket = h
        .net
        .bind_udp(from(4000), UDP_SIZES, UdpOptions::new())
        .unwrap();
    let _queued = h
        .net
        .udp_mut(&socket)
        .send_to(b"data", Endpoint::new(to, 9));
    h.run(5);
    h.net.close(socket).unwrap();
    [TCP, UDP].map(|protocol| {
        let sent = h.sent.iter().find(|s| s.protocol == protocol)?;
        assert_eq!((sent.src, sent.dst), (on(1, OWN), to));
        Some(sent.station)
    })
}

/// Whether the host asked for the link address of `target`.
fn asked<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &Host<TM, UM, LM, IM>,
    target: Address,
) -> bool {
    h.sent.iter().any(|s| {
        s.is_icmp(255, 135) && s.tested().is_none() && (s.payload[8..24] == octets(target))
    })
}

fn a_neighbour_is_reached<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    second: Second,
    router: bool,
) {
    start(&mut h, second, router);
    let neighbour = on(2, PEER);
    let went = sends_to(&mut h, neighbour);
    assert!(asked(&h, neighbour), "{second:?}: a solicitation goes out");
    assert_eq!(went, [Some(PEER); 2], "{second:?}: straight to it");
}

fn reached(second: Second) {
    for router in [false, true] {
        both!(a_neighbour_is_reached(second, router));
    }
}

#[test]
fn a_neighbour_on_the_network_of_an_address_under_test_is_reached() {
    reached(Second::UnderTest);
}

#[test]
fn a_neighbour_on_the_network_of_a_duplicate_is_reached() {
    reached(Second::Duplicate);
}

fn not_an_address<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    second: Second,
) {
    start(&mut h, second, false);
    let untested = on(2, OWN);
    // RFC 6724 section 4: the candidate sources are the assigned addresses.
    assert_eq!(
        h.net.source_address(on(2, PEER)),
        Some(on(1, OWN)),
        "{second:?}: the source for its network"
    );
    assert_eq!(
        h.net
            .bind_udp((untested, 4001), UDP_SIZES, UdpOptions::new())
            .err(),
        Some(BindError::NotLocal)
    );
    let _sent = sends_to(&mut h, on(2, PEER));
    h.arrives(echo(V6, (PEER, near(V6, PEER)), untested, 1));
    let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
    m.extend(octets(untested));
    m.extend([1, 1]);
    m.extend(mac(PEER));
    h.arrives(frame(PEER, (on(2, PEER), untested), ICMP6, 255, m));
    h.run(20);
    assert!(
        h.sent.iter().all(|s| s.src != untested),
        "{second:?}: nothing goes from it"
    );
    assert!(
        !h.sent
            .iter()
            .any(|s| s.is_echo_reply()
                || (s.is_icmp(255, 136) && s.payload[8..24] == octets(untested))),
        "{second:?}: nothing answers for it"
    );
}

#[test]
fn an_untested_address_is_no_source_and_is_not_answered_for() {
    for second in SECOND {
        both!(not_an_address(second));
    }
}

fn other_networks<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    second: Second,
    router: bool,
) {
    let next = router.then_some(R1);
    start(&mut h, second, router);
    let elsewhere = on(3, PEER);
    assert_eq!(sends_to(&mut h, elsewhere), [next; 2], "{second:?}");
    assert!(!asked(&h, elsewhere));
    // The network leaves with its address.
    h.addresses(&[own(1)]);
    h.run(1);
    let left = on(2, PEER);
    assert_eq!(sends_to(&mut h, left), [next; 2], "{second:?}");
    assert!(!asked(&h, left));
}

#[test]
fn a_destination_on_no_network_of_the_host_goes_to_the_router_or_nowhere() {
    for second in SECOND {
        for router in [false, true] {
            both!(other_networks(second, router));
        }
    }
}
