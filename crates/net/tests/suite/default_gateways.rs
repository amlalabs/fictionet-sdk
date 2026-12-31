//! Several default gateways the program sets. The host uses the first, and
//! another one when that fails (RFC 1122 sections 3.3.1.2, 3.3.1.4 and
//! 3.3.1.5; for IPv6 as Linux does).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Route, UdpSocket};

use super::neighbour_given_up::{self, ROUTERS, answer as answer6, behind, silent};
use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(64).bytes(2048);

const DATA: [u8; 64] = [7; 64];

#[derive(Clone, Copy, Debug)]
enum Family {
    V4,
    V6,
}

/// The default route through the router whose address ends in `router`.
fn through(family: Family, router: u8) -> Route {
    match family {
        Family::V4 => Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, router)),
        Family::V6 => {
            Route::new_ipv6_gateway(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, router.into()))
        }
    }
}

/// The router the ARP request or Neighbor Solicitation `frame` asks for, and
/// its answer.
fn asks(frame: &[u8]) -> Option<(u8, Vec<u8>)> {
    if frame[12..14] == [8, 6] && frame[38..41] == [10, 0, 0] {
        let router = frame[41];
        let mut reply = frame[6..12].to_vec();
        let mac = [2, 0, 0, 0, 1, router];
        reply.extend(mac);
        reply.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 2]);
        reply.extend(mac);
        reply.extend([10, 0, 0, router]);
        reply.extend(&frame[22..32]);
        return Some((router, reply));
    }
    let solicits = frame[12..14] == [0x86, 0xdd] && frame[20] == 58 && frame[54] == 135;
    solicits.then(|| (frame[77], answer6(frame, true)))
}

struct Host {
    net: OwnedNet,
    port: FixedPipe,
    wire: FixedPipe,
    socket: UdpSocket,
    far: Endpoint,
    now: i64,
}

impl Host {
    fn new(family: Family, routes: &[Route]) -> Self {
        let (mut port, mut wire) = FixedPipe::pair();
        let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(8)
            .udp_capacity(2)
            .build(&mut port, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[
            Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
            Cidr::new(
                Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
                64,
            )
            .unwrap(),
        ])
        .unwrap();
        net.set_routes(routes).unwrap();
        for ms in (0..5000).step_by(10) {
            net.poll(Instant::from_millis(ms), &mut port);
            frames(&mut wire);
        }
        let far = match family {
            Family::V4 => Address::V4([203, 0, 113, 9]),
            Family::V6 => Address::from(Ipv6Address::new(0x2001, 0xdb8, 0xff, 0, 0, 0, 0, 9)),
        };
        let socket = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        Self {
            net,
            port,
            wire,
            socket,
            far: Endpoint::new(far, 9),
            now: 5000,
        }
    }

    /// Sends a datagram off the link each 100 ms for `seconds`, while the
    /// routers in `silent` say nothing. Each router asked for or sent to, in
    /// order, one entry for many in a row, and how many datagrams each got.
    fn run(&mut self, seconds: i64, silent: &[u8]) -> (Vec<u8>, [usize; 5]) {
        let mut order = Vec::new();
        let mut got = [0; 5];
        let end = self.now + seconds * 1000;
        while self.now < end {
            if self.now % 100 == 0 {
                let _ = self.net.udp_mut(&self.socket).send_to(&DATA, self.far);
            }
            self.net
                .poll(Instant::from_millis(self.now), &mut self.port);
            let _ = self.net.udp_mut(&self.socket).take_error();
            for frame in frames(&mut self.wire) {
                let router = if let Some((router, reply)) = asks(&frame) {
                    if !silent.contains(&router) {
                        put(&mut self.wire, &reply);
                    }
                    router
                } else if frame.ends_with(&DATA) {
                    got[usize::from(frame[5])] += 1;
                    frame[5]
                } else {
                    continue;
                };
                if order.last() != Some(&router) {
                    order.push(router);
                }
            }
            self.now += 10;
        }
        (order, got)
    }
}

const BOTH: [Family; 2] = [Family::V4, Family::V6];

/// Default routes through the routers 2, 3 and so on, `count` of them.
fn routes(family: Family, count: u8) -> Vec<Route> {
    (2..2 + count)
        .map(|router| through(family, router))
        .collect()
}

#[test]
fn a_gateway_that_never_answers_gives_way_to_the_next() {
    for family in BOTH {
        let mut host = Host::new(family, &routes(family, 2));
        let (order, got) = host.run(20, &[2]);
        assert_eq!(order, [2, 3], "{family:?}");
        assert!(got[3] > 160, "{family:?}: {got:?}");
    }
}

#[test]
fn a_gateway_that_stops_answering_gives_way_to_the_next() {
    for family in BOTH {
        let mut host = Host::new(family, &routes(family, 3));
        assert_eq!(host.run(20, &[]), (vec![2], [0, 0, 200, 0, 0]));
        let (order, got) = host.run(100, &[2]);
        assert_eq!(order, [2, 3], "{family:?}");
        assert!(got[3] > 400, "{family:?}: {got:?}");
    }
}

/// The host comes back to a gateway that failed only when each of the others
/// has failed too.
#[test]
fn the_gateway_that_failed_longest_ago_is_tried_again() {
    for family in BOTH {
        let mut host = Host::new(family, &routes(family, 3));
        assert_eq!(host.run(20, &[2]).0, [2, 3], "{family:?}");
        assert_eq!(host.run(100, &[2, 3]).0, [3, 4], "{family:?}");
        assert_eq!(host.run(100, &[3, 4]).0, [4, 2], "{family:?}");
    }
}

#[test]
fn a_route_with_a_lifetime_gives_way_as_well() {
    for family in BOTH {
        let mut routes = routes(family, 2);
        routes[0].expires_at = Some(Instant::from_secs(1000));
        let mut host = Host::new(family, &routes);
        let (order, got) = host.run(20, &[2]);
        assert_eq!(order, [2, 3], "{family:?}");
        assert!(got[3] > 160, "{family:?}: {got:?}");
    }
}

/// The lookup of a gateway in use gives its place up to that of a router on
/// the Default Router List. The gateway did not fail, so the host asks for it
/// again, and not for the next one.
#[test]
fn a_gateway_whose_lookup_gives_its_place_up_stays_in_use() {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = neighbour_given_up::host(&mut port, &mut wire);
    let mut routes = routes(Family::V6, 2);
    routes.extend(ROUTERS.map(|router| Route {
        cidr: Cidr::new(behind(router), 48).unwrap(),
        via_router: Address::from(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, router)),
        preferred_until: None,
        expires_at: None,
    }));
    net.set_routes(&routes).unwrap();
    let far = Address::from(Ipv6Address::new(0x2001, 0xdb8, 0xff, 0, 0, 0, 0, 9));
    let mut poll = |net: &mut OwnedNet, ms: i64| {
        net.poll(Instant::from_millis(ms), &mut port);
        let sent = frames(&mut wire);
        let asked = sent.iter().filter_map(|frame| asks(frame));
        asked.map(|(last, _)| last).collect::<Vec<_>>()
    };
    let _ = neighbour_given_up::send(&mut net, far);
    assert_eq!(poll(&mut net, 5000), [2]);
    for host in 0..6 {
        let _ = neighbour_given_up::send(&mut net, silent(host));
    }
    assert_eq!(poll(&mut net, 5001).len(), 6, "control: every place taken");
    for router in ROUTERS {
        let _ = neighbour_given_up::send(&mut net, behind(router));
        assert_eq!(poll(&mut net, 5002), [router as u8], "control");
    }
    // The lookups under way end, so that the gateway finds a place.
    for ms in (5010..20_000).step_by(10) {
        let asked = poll(&mut net, ms);
        assert!(!asked.contains(&2), "control: its lookup lost its place");
    }
    let _ = neighbour_given_up::send(&mut net, far);
    assert_eq!(poll(&mut net, 20_000), [2]);
}

/// Which gateway is used is the host's choice; the routes read back as they
/// were set.
#[test]
fn the_routes_stay_in_the_order_asked_when_a_gateway_is_passed_over() {
    for family in BOTH {
        let asked = routes(family, 3);
        let mut host = Host::new(family, &asked);
        assert_eq!(host.run(20, &[2]).0, [2, 3], "{family:?}");
        assert_eq!(host.net.routes()[..], asked, "{family:?}");
    }
}

/// "When there are several routes to everything, the first is used": also when a later one goes
/// through an address of the host, as a route for `any_ip` does.
#[test]
fn a_later_default_route_through_an_own_address_does_not_come_first() {
    for family in BOTH {
        let own = match family {
            Family::V4 => through(family, 1),
            Family::V6 => Route::new_ipv6_gateway(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
        };
        for any_ip in [false, true] {
            let mut host = Host::new(family, &[through(family, 2), own]);
            host.net.set_any_ip(any_ip);
            assert_eq!(
                host.run(3, &[]),
                (vec![2], [0, 0, 30, 0, 0]),
                "{family:?}, any_ip {any_ip}"
            );
        }
    }
}
