//! What the host learned of a path stays across a change that does not
//! concern it: the path MTU (RFC 1191 section 3: no larger datagram "less
//! than 5 minutes after a Datagram Too Big message"), and a Redirect (RFC
//! 1122 section 3.2.2.2) while its path still goes through the router that
//! sent it and its gateway is on a connected network.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::UdpSocket;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::socket::udp::UdpOptions;
use fictionet_net::time::Instant;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::held::{CHANGES, Change, apply, start};
use super::{
    Family, Host, ICMP, ICMP6, OWN, PEER, R1, R2, TCP, TCP_SIZES, UDP, UDP_SIZES, V4, V6, both,
    cidr, default_route, far, frame, near, octets, read, route,
};

/// Sends a datagram of `len` octets past the routers; the station the one
/// that left went to, and the packet.
fn send<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    u: &UdpSocket,
    family: Family,
    len: usize,
) -> Option<(u8, Vec<u8>)> {
    h.sent.clear();
    let _ = h
        .net
        .udp_mut(u)
        .send_to(&vec![9; len], Endpoint::new(far(family), 5000));
    h.run(20);
    let _ = h.net.udp_mut(u).take_error();
    let sent = h.sent.iter().find(|s| s.protocol == UDP)?;
    assert_eq!(sent.dst, far(family));
    Some((sent.station, sent.packet.clone()))
}

fn limit<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &Host<TM, UM, LM, IM>,
    family: Family,
    own: u8,
) -> usize {
    h.net.udp_max_sizes(near(family, own), far(family), 0).1
}

/// The router `R1` reports that `packet` does not fit a link of `mtu`.
fn too_big(family: Family, packet: &[u8], mtu: u16) -> Vec<u8> {
    let [a, b] = mtu.to_be_bytes();
    let (protocol, mut m, quote) = match family {
        V4 => (ICMP, vec![3, 4, 0, 0, 0, 0, a, b], 28),
        V6 => (ICMP6, vec![2, 0, 0, 0, 0, 0, a, b], 1200),
    };
    m.extend(&packet[..quote]);
    frame(R1, (near(family, R1), near(family, OWN)), protocol, 64, m)
}

/// The router `R1` sends the datagram `packet` quotes to `gateway`.
fn redirect(gateway: Address, packet: &[u8]) -> Vec<u8> {
    let mut m = vec![5, 1, 0, 0];
    m.extend(octets(gateway));
    m.extend(&packet[..28]);
    frame(R1, (near(V4, R1), near(V4, OWN)), ICMP, 64, m)
}

fn path_mtu_stays<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    family: Family,
    change: Change,
) {
    start(&mut h);
    let u = h.net.bind_udp(4000, UDP_SIZES, UdpOptions::new()).unwrap();
    let whole = send(&mut h, &u, family, 1400).expect("fits the link").1;
    let mtu = if family == V4 { 700 } else { 1300 };
    h.arrives(too_big(family, &whole, mtu));
    h.run(2);
    let learned = limit(&h, family, OWN);
    assert!(learned < 1400, "learned {learned}");
    apply(&mut h, change);
    h.run(2);
    let own = if (change == Change::Ipv4AddressReplaced) & (family == V4) {
        3
    } else {
        OWN
    };
    assert_eq!(limit(&h, family, own), learned, "{family:?} {change:?}");
    assert_eq!(
        send(&mut h, &u, family, 1400),
        None,
        "{family:?} {change:?}"
    );
}

/// The host follows a Redirect from `R1` to `gateway`.
fn redirected<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    gateway: Address,
) -> UdpSocket {
    let u = h.net.bind_udp(4000, UDP_SIZES, UdpOptions::new()).unwrap();
    let (first, packet) = send(h, &u, V4, 100).expect("sent");
    assert_eq!(first, R1);
    h.arrives(redirect(gateway, &packet));
    h.run(2);
    u
}

fn redirect_stays<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    change: Change,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2, "followed");
    apply(&mut h, change);
    // A datagram from the address that replaced the Redirect's is on a
    // path of its own.
    let expected = if change == Change::Ipv4AddressReplaced {
        R1
    } else {
        R2
    };
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, expected, "{change:?}");
}

#[test]
fn the_path_mtu_stays_across_a_change() {
    for change in CHANGES {
        for family in [V4, V6] {
            both!(path_mtu_stays(family, change));
        }
    }
}

#[test]
fn the_redirect_stays_across_a_change() {
    for change in CHANGES {
        both!(redirect_stays(change));
    }
}

fn redirect_goes_with_its_route<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    const OTHER_ROUTER: u8 = 0xfc;
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    h.routes(&[
        default_route(V4, R1),
        default_route(V6, R1),
        route(V4, OTHER_ROUTER),
    ]);
    h.run(2);
    // The other router is the first hop now; back on R1's route nothing is
    // left of the Redirect.
    h.routes(&[default_route(V4, R1), default_route(V6, R1)]);
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R1);
}

fn redirect_goes_with_its_route_out<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    h.routes(&[default_route(V6, R1)]);
    assert_eq!(send(&mut h, &u, V4, 100), None, "no route is left");
}

fn redirect_goes_with_its_network<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    let other = |last| Address::V4([10, 1, 0, last]);
    start(&mut h);
    let second = Cidr::new(other(OWN), 24).unwrap();
    h.addresses(&[cidr(V6, OWN), cidr(V4, OWN), second]);
    let u = redirected(&mut h, other(R2));
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2, "followed");
    h.addresses(&[cidr(V6, OWN), cidr(V4, OWN)]);
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R1);
}

#[test]
fn a_redirect_goes_when_its_path_has_another_first_hop() {
    both!(redirect_goes_with_its_route());
    both!(redirect_goes_with_its_route_out());
}

#[test]
fn a_redirect_goes_when_its_gateway_is_on_no_connected_network() {
    both!(redirect_goes_with_its_network());
}

fn redirect_stays_while_others_are_sent<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2, "followed");
    // One datagram to another host past the same router.
    let other = Endpoint::new(Address::V4([192, 0, 2, 200]), 5000);
    h.sent.clear();
    h.net.udp_mut(&u).send_to(&[9; 100], other).unwrap();
    h.run(20);
    let elsewhere = h.sent.iter().find(|s| s.protocol == UDP).expect("sent");
    assert_eq!((elsewhere.station, elsewhere.dst), (R1, other.address));
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2, "still followed");
}

/// RFC 1122 section 3.2.2.2: "A host receiving a Redirect message MUST
/// update its routing information accordingly."
#[test]
fn a_redirect_stays_while_datagrams_go_elsewhere() {
    both!(redirect_stays_while_others_are_sent());
}

/// An on-link address no station answers for.
const SILENT: u8 = 0xfc;
/// Longer than a lookup of a station that never answers, in milliseconds.
const LOOKUP: i64 = 5000;

/// With `elsewhere`, another socket sends past `R1` while the lookup runs.
fn redirect_ends_with_a_silent_router<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
    elsewhere: bool,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, SILENT));
    assert_eq!(send(&mut h, &u, V4, 100), None, "waits for the router");
    if elsewhere {
        let other = Endpoint::new(Address::V4([192, 0, 2, 200]), 5000);
        let v = h.net.bind_udp(4001, UDP_SIZES, UdpOptions::new()).unwrap();
        h.net.udp_mut(&v).send_to(&[9; 100], other).unwrap();
        h.run(20);
        let sent = h.sent.iter().find(|s| s.protocol == UDP).expect("sent");
        assert_eq!((sent.station, sent.dst), (R1, other.address));
    }
    h.run(LOOKUP);
    let _ = h.net.udp_mut(&u).take_error();
    let (station, _) = send(&mut h, &u, V4, 100).expect("goes by the default router");
    assert_eq!(station, R1);
}

/// RFC 1122 section 3.3.1.4: "The IP layer MUST be able to detect the failure
/// of a "next-hop" gateway that is listed in its route cache and to choose an
/// alternate gateway".
#[test]
fn a_redirect_ends_when_its_router_never_answers() {
    for elsewhere in [false, true] {
        both!(redirect_ends_with_a_silent_router(elsewhere));
    }
}

fn a_later_redirect_is_followed<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    h.answer = false;
    assert_eq!(send(&mut h, &u, V4, 100), None, "waits for the router");
    h.run(2 * LOOKUP);
    let _ = h.net.udp_mut(&u).take_error();
    let (station, packet) = send(&mut h, &u, V4, 100).expect("goes by the default router");
    assert_eq!(station, R1);
    h.answer = true;
    h.arrives(redirect(near(V4, R2), &packet));
    h.run(2);
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2);
}

#[test]
fn a_redirect_to_a_router_that_answers_again_is_followed() {
    both!(a_later_redirect_is_followed());
}

fn redirect_stays_when_another_station_is_silent<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut h: Host<TM, UM, LM, IM>,
) {
    start(&mut h);
    let u = redirected(&mut h, near(V4, R2));
    let v = h.net.bind_udp(4001, UDP_SIZES, UdpOptions::new()).unwrap();
    let silent = Endpoint::new(near(V4, SILENT), 5000);
    h.net.udp_mut(&v).send_to(&[9; 100], silent).unwrap();
    h.run(LOOKUP);
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2);
}

#[test]
fn a_redirect_stays_when_a_station_other_than_its_router_never_answers() {
    both!(redirect_stays_when_another_station_is_silent());
}

/// A SYN waits for the gateway a Redirect named, which answers no ARP. With
/// another TOS it is on a path the Redirect says nothing of, and goes by R1.
fn new_tos_frees_a_waiting_syn<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    const SILENT: u8 = 0xfc;
    start(&mut h);
    let _ = redirected(&mut h, near(V4, SILENT));
    h.sent.clear();
    let c = h
        .net
        .connect(
            Endpoint::new(far(V4), 80),
            49152,
            TCP_SIZES,
            TcpOptions::new(),
        )
        .unwrap();
    h.run(2);
    assert!(h.sent.iter().all(|s| s.protocol != TCP), "the SYN waits");
    let options = h.net.tcp(&c).options().unwrap().tos(0x20);
    h.net.tcp_mut(&c).set_options(options).unwrap();
    let now = Instant::from_millis(h.now);
    assert_eq!(h.net.poll_at(now), Some(now));
    h.net.poll(now, &mut h.wire);
    let frame = h.wire.tx.borrow_mut().pop_front().expect("the SYN");
    let syn = read(&frame).unwrap();
    assert_eq!((syn.protocol, syn.station), (TCP, R1));
}

#[test]
fn poll_at_says_now_when_another_tos_gives_a_waiting_syn_another_hop() {
    both!(new_tos_frees_a_waiting_syn());
}

/// `R1`'s route to the far network ends at 5000 ms, after a Redirect from
/// `R1` to `R2` was followed. `left` are the routes that stay, and `next`
/// the router the path then goes through. With `set_again` the program sets
/// the same routes once more after the end.
fn redirect_ends_with_its_route<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    left: &[Route],
    next: Option<u8>,
    set_again: bool,
) {
    let mut routes = left.to_vec();
    routes.push(Route {
        expires_at: Some(Instant::from_millis(5000)),
        ..route(V4, R1)
    });
    h.addresses(&[cidr(V6, OWN), cidr(V4, OWN)]);
    h.routes(&routes);
    h.run(3000);
    let u = redirected(&mut h, near(V4, R2));
    assert_eq!(send(&mut h, &u, V4, 100).unwrap().0, R2, "followed");
    h.run(3000);
    if set_again {
        h.routes(&routes);
    }
    let station = send(&mut h, &u, V4, 100).map(|sent| sent.0);
    assert_eq!(station, next, "a datagram, routes set again: {set_again}");
    h.sent.clear();
    let dialed = h.net.connect(
        Endpoint::new(far(V4), 80),
        49152,
        TCP_SIZES,
        TcpOptions::new(),
    );
    assert_eq!(dialed.is_ok(), next.is_some(), "a connect");
    h.run(20);
    let syn = h.sent.iter().find(|s| s.protocol == TCP);
    assert_eq!(syn.map(|s| s.station), next, "a SYN");
}

/// A Redirect names another router in the place of one a route gave: once
/// that route has ended, the path goes by the routes left.
#[test]
fn a_redirect_ends_with_the_route_it_was_taken_for() {
    for set_again in [false, true] {
        both!(redirect_ends_with_its_route(&[], None, set_again));
        both!(redirect_ends_with_its_route(
            &[default_route(V4, PEER)],
            Some(PEER),
            set_again
        ));
    }
}
