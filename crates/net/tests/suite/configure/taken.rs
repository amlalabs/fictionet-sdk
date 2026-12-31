//! Where a host sends from an IPv4 address it does not hold but takes in
//! under `any_ip`: to the station it would send to from an address it
//! holds, and never from a broadcast address of its own networks.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::UdpMetadata;
use fictionet_net::UdpSocket;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::udp::UdpOptions;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{
    Host, ICMP, OWN, PEER, R1, R2, Sent, UDP, UDP_SIZES, V4, both_on_each_link, cidr, datagram,
    default_route, echo, far, frame, near, octets,
};

/// An address of the network the host takes in.
const SITE: Address = Address::V4([198, 51, 100, 5]);

/// The route that makes every address in `network` the host's.
fn ours(network: Address, prefix: u8) -> Route {
    Route {
        cidr: Cidr::new(network, prefix).unwrap(),
        ..default_route(V4, OWN)
    }
}

/// `any_ip` on, the host's address, `routes`, and a socket on port 4000.
fn start<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    routes: &[Route],
) -> UdpSocket {
    h.net.set_any_ip(true);
    h.addresses(&[cidr(V4, OWN)]);
    h.routes(routes);
    h.run(20);
    h.net.bind_udp(4000, UDP_SIZES, UdpOptions::new()).unwrap()
}

/// The host's station that a packet went to; bare IP has none.
fn station<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &Host<TM, UM, LM, IM>,
    last: u8,
) -> u8 {
    if h.wire.bare { 0 } else { last }
}

/// Sends a datagram from `from` to `to`; what left for it.
fn send<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    u: &UdpSocket,
    from: Address,
    to: Address,
) -> Option<Sent> {
    h.sent.clear();
    let to = UdpMetadata::new(Endpoint::new(to, 5000), Some(from));
    let _ = h.net.udp_mut(u).send_to(&[9; 100], to);
    h.run(20);
    let _ = h.net.udp_mut(u).take_error();
    h.sent.iter().find(|s| s.protocol == UDP).cloned()
}

/// What left for a ping of `to` by `from`, and where it went.
fn ping<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    from: (u8, Address),
    to: Address,
) -> Vec<(Address, u8)> {
    h.sent.clear();
    h.arrives(echo(V4, from, to, 1));
    h.run(20);
    let replies = h.sent.iter().filter(|s| s.is_echo_reply());
    replies.map(|s| (s.src, s.station)).collect()
}

/// The broadcast address of a network the host is on is no source (RFC 1122
/// section 3.2.1.3 (d) and (e): "It MUST NOT be used as a source address"),
/// whether the route that covers it is for every address or for that
/// network. The socket goes on.
fn no_send_from_a_broadcast<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    route: Route,
) {
    let u = start(&mut h, &[route, ours(SITE, 24)]);
    let broadcast = Address::V4([10, 0, 0, 255]);
    assert!(send(&mut h, &u, broadcast, near(V4, PEER)).is_none());
    assert!(send(&mut h, &u, broadcast, near(V4, PEER)).is_none());
    let sent = send(&mut h, &u, SITE, near(V4, PEER)).expect("the socket goes on");
    assert_eq!((sent.src, sent.dst), (SITE, near(V4, PEER)));
    // It is no source with `any_ip` off either.
    h.net.set_any_ip(false);
    assert!(send(&mut h, &u, broadcast, near(V4, PEER)).is_none());
}

#[test]
fn a_broadcast_address_of_the_hosts_network_is_no_source() {
    both_on_each_link!(no_send_from_a_broadcast(default_route(V4, OWN)));
    both_on_each_link!(no_send_from_a_broadcast(ours(near(V4, 0), 24)));
}

/// The last address of a network the host is not on, and of a `/31` it is
/// on, is an address like any other (RFC 3021 section 2.1).
fn sends_from_an_address_that_is_no_broadcast<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let u = start(&mut h, &[default_route(V4, OWN)]);
    let last = Address::V4([198, 51, 100, 255]);
    let peer = near(V4, PEER);
    assert_eq!(send(&mut h, &u, last, peer).expect("sent").src, last);
    let pair = Cidr::new(near(V4, 4), 31).unwrap();
    h.addresses(&[cidr(V4, OWN), pair]);
    assert_eq!(
        send(&mut h, &u, near(V4, 5), peer).expect("sent").src,
        near(V4, 5)
    );
}

#[test]
fn a_last_address_that_is_no_broadcast_is_a_source() {
    both_on_each_link!(sends_from_an_address_that_is_no_broadcast());
}

/// A neighbor is reached directly (RFC 1122 section 3.3.1.1: "If the
/// destination is on a connected network, the datagram is sent directly to
/// the destination host"), by a datagram, an Echo Reply and a Port
/// Unreachable, with a default router and without.
fn neighbor_is_direct<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    routes: &[Route],
) {
    let u = start(&mut h, routes);
    let (peer, direct) = (near(V4, PEER), station(&h, PEER));
    for own in [near(V4, OWN), SITE] {
        assert_eq!(ping(&mut h, (PEER, peer), own), [(own, direct)], "{own}");
        let sent = send(&mut h, &u, own, peer).expect("sent");
        assert_eq!((sent.src, sent.station), (own, direct));
        h.sent.clear();
        h.arrives(datagram((PEER, peer), own, 9, 1));
        h.run(20);
        let error = h.sent.iter().find(|s| s.is_icmp(3, 1)).expect("no port");
        assert_eq!((error.src, error.station), (own, direct));
    }
}

#[test]
fn a_neighbor_is_reached_directly_from_an_address_taken_in() {
    both_on_each_link!(neighbor_is_direct(&[ours(SITE, 24)]));
    both_on_each_link!(neighbor_is_direct(&[default_route(V4, R1), ours(SITE, 24)]));
}

/// The router `R1` sends the path of `sent` to `R2`.
fn redirect(sent: &Sent) -> Vec<u8> {
    let mut m = vec![5, 1, 0, 0];
    m.extend(octets(near(V4, R2)));
    m.extend(&sent.packet[..28]);
    frame(R1, (near(V4, R1), sent.src), ICMP, 64, m)
}

/// A path off the link goes by the router, and by the one a Redirect named
/// (RFC 1122 section 3.2.2.2: "A host receiving a Redirect message MUST
/// update its routing information accordingly").
fn redirect_is_followed<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    own: Address,
) {
    let u = start(&mut h, &[default_route(V4, R1), ours(SITE, 24)]);
    let first = send(&mut h, &u, own, far(V4)).expect("sent");
    assert_eq!((first.src, first.station), (own, station(&h, R1)));
    h.arrives(redirect(&first));
    h.run(2);
    let next = send(&mut h, &u, own, far(V4)).expect("sent");
    assert_eq!((next.src, next.station), (own, station(&h, R2)), "{own}");
    let by = station(&h, R2);
    assert_eq!(ping(&mut h, (R1, far(V4)), own), [(own, by)], "{own}");
}

#[test]
fn a_redirect_is_followed_from_an_address_taken_in() {
    both_on_each_link!(redirect_is_followed(near(V4, OWN)));
    both_on_each_link!(redirect_is_followed(SITE));
}

/// A datagram from a link-local address goes to no router (RFC 3927 section
/// 2.7: a packet whose source is in `169.254/16` "MUST NOT be sent to any
/// router for forwarding"), and reaches a neighbor.
fn link_local_goes_to_no_router<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let own = Address::V4([169, 254, 7, 7]);
    let u = start(&mut h, &[default_route(V4, R1), ours(own, 16)]);
    let sent = send(&mut h, &u, own, near(V4, PEER)).expect("sent");
    assert_eq!((sent.src, sent.station), (own, station(&h, PEER)));
    let far = send(&mut h, &u, own, far(V4));
    assert!(h.wire.bare || far.is_none(), "{far:?}");
}

#[test]
fn a_link_local_address_taken_in_goes_to_no_router() {
    both_on_each_link!(link_local_goes_to_no_router());
}

/// An address no route gives to the host stays no source, and one the host
/// takes in stays one while its route lives.
fn only_what_is_taken_in_is_a_source<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let routes = [default_route(V4, R1), ours(SITE, 24)];
    let u = start(&mut h, &routes);
    let other = Address::V4([203, 0, 113, 9]);
    assert!(send(&mut h, &u, other, near(V4, PEER)).is_none());
    assert!(send(&mut h, &u, SITE, near(V4, PEER)).is_some());
    h.routes(&routes[..1]);
    assert!(send(&mut h, &u, SITE, near(V4, PEER)).is_none());
}

#[test]
fn an_address_no_route_gives_the_host_is_no_source() {
    both_on_each_link!(only_what_is_taken_in_is_a_source());
}

/// `any_ip` turned on or off after the sockets took the host's addresses
/// reaches them at the next poll: UDP sends from an address the host takes
/// in while it is on, and from none while it is off.
fn a_later_change_reaches_the_sockets<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
) {
    h.addresses(&[cidr(V4, OWN)]);
    h.routes(&[ours(SITE, 24)]);
    h.run(20);
    let u = h.net.bind_udp(4000, UDP_SIZES, UdpOptions::new()).unwrap();
    let peer = near(V4, PEER);
    assert!(send(&mut h, &u, near(V4, OWN), peer).is_some());
    let mut seen = vec![send(&mut h, &u, SITE, peer).is_some()];
    for on in [true, false, true] {
        h.net.set_any_ip(on);
        h.run(20);
        seen.push(send(&mut h, &u, SITE, peer).is_some());
    }
    assert_eq!(seen, [false, true, false, true]);
}

#[test]
fn any_ip_changed_after_the_sockets_synced_reaches_udp() {
    both_on_each_link!(a_later_change_reaches_the_sockets());
}

/// The last of four IPv4 addresses goes from 10.0.0.100/16 to 10.0.3.228/16: the
/// sockets follow, and UDP sends from the new address and not from the old one.
fn the_last_of_four_addresses_changes<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let v4 = |c: u8, d: u8| Address::V4([10, 0, c, d]);
    let table = |last: Address| {
        [v4(0, 11), v4(0, 12), v4(0, 13), last].map(|at| Cidr::new(at, 16).unwrap())
    };
    let (old, new, peer) = (v4(0, 100), v4(3, 228), v4(0, PEER));
    h.addresses(&table(old));
    h.run(20);
    let u = h.net.bind_udp(4000, UDP_SIZES, UdpOptions::new()).unwrap();
    let mut seen = Vec::new();
    // Whatever count of address changes the host is at, the next one reaches UDP.
    for _ in 0..8 {
        for (held, gone) in [(new, old), (old, new)] {
            h.addresses(&table(held));
            h.run(20);
            seen.push((
                send(&mut h, &u, held, peer).is_some(),
                send(&mut h, &u, gone, peer).is_some(),
            ));
        }
    }
    assert_eq!(seen, [(true, false); 16]);
}

#[test]
fn a_change_of_the_last_of_four_addresses_reaches_udp() {
    both_on_each_link!(the_last_of_four_addresses_changes());
}
