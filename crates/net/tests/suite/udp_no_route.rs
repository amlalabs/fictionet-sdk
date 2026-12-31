//! A UDP send to a remote no route leads to is refused at the call, as
//! Linux's `sendto` fails with `ENETUNREACH`, and queues nothing. A route that
//! goes away later ends a datagram that waits: the next poll drops it, and
//! `take_error` tells.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{ConnectError, UdpSendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{SendRefusal, UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Route, UdpMetadata, UdpSocket};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

/// A bare IP link that counts the packets sent.
#[derive(Default)]
struct Link {
    frame: Vec<u8>,
    sent: usize,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent += 1;
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

fn v4(a: [u8; 4]) -> Address {
    Address::V4(a)
}

fn v6(first: u16, last: u16) -> Address {
    Address::from(Ipv6Address::new(first, 0, 0, 0, 0, 0, 0, last))
}

/// Off every network of the host, of each family.
fn far() -> [Address; 2] {
    [v4([192, 0, 2, 1]), v6(0x2001, 1)]
}

/// A router for each family.
fn routers() -> [Route; 2] {
    [
        Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2)),
        Route::new_ipv6_gateway(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
    ]
}

/// A host with 10.0.0.1/24 and fd00::1/64, no route and one socket.
fn host() -> (OwnedNet, Link, UdpSocket) {
    let mut link = Link::default();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .build(&mut link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(v4([10, 0, 0, 1]), 24).unwrap(),
        Cidr::new(v6(0xfd00, 1), 64).unwrap(),
    ])
    .unwrap();
    for ms in 0..3 {
        net.poll(Instant::from_millis(ms), &mut link);
    }
    link.sent = 0;
    let socket = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    (net, link, socket)
}

/// What each send call answers for a datagram to `to`; one it takes is queued.
fn sends(net: &mut OwnedNet, socket: &UdpSocket, to: Endpoint) -> [Result<(), UdpSendError>; 3] {
    let mut udp = net.udp_mut(socket);
    let direct = udp.send_to(b"x", to);
    let filled = udp.send_to_with(1, to, |room| {
        room.fill(b'x');
        Some(())
    });
    let placed = match udp.reserve(1, to) {
        Ok(room) => {
            room.fill(b'x');
            udp.commit()
        }
        Err(e) => Err(e),
    };
    [direct, filled.map(|_| ()), placed]
}

fn queued(net: &OwnedNet, socket: &UdpSocket) -> usize {
    net.udp(socket).status().unwrap().send_queue
}

const REFUSED: [Result<(), UdpSendError>; 3] = [Err(UdpSendError::Unaddressable); 3];

#[test]
fn a_send_without_a_route_is_refused_and_queues_nothing() {
    for remote in far() {
        let (mut net, mut link, socket) = host();
        let to = Endpoint::new(remote, 9);
        assert_eq!(sends(&mut net, &socket, to), REFUSED, "{remote}");
        assert_eq!(queued(&net, &socket), 0);
        net.poll(Instant::from_millis(3), &mut link);
        assert_eq!(net.udp_mut(&socket).take_error(), Ok(None));
        assert_eq!(link.sent, 0);
    }
}

/// The routes are those of the last `set_routes`, with no poll between.
#[test]
fn a_send_reads_the_routes_the_program_last_set() {
    let (mut net, mut link, socket) = host();
    for remote in far() {
        let to = Endpoint::new(remote, 9);
        net.set_routes(&routers()).unwrap();
        assert_eq!(sends(&mut net, &socket, to), [Ok(()); 3], "{remote}");
        net.poll(Instant::from_millis(3), &mut link);
        assert_eq!(core::mem::take(&mut link.sent), 3, "{remote}");
        // It goes where the last datagram went, and the router is gone.
        net.set_routes(&[]).unwrap();
        assert_eq!(sends(&mut net, &socket, to), REFUSED, "{remote}");
    }
    assert_eq!(queued(&net, &socket), 0);
}

/// A route counts through the millisecond it ends in.
#[test]
fn a_send_after_the_end_of_the_route_is_refused() {
    let (mut net, mut link, socket) = host();
    let ends = routers().map(|route| Route {
        expires_at: Some(Instant::from_millis(500)),
        ..route
    });
    net.set_routes(&ends).unwrap();
    for (ms, answer) in [(499, [Ok(()); 3]), (501, REFUSED)] {
        net.poll(Instant::from_millis(ms), &mut link);
        for remote in far() {
            let to = Endpoint::new(remote, 9);
            assert_eq!(sends(&mut net, &socket, to), answer, "{remote} at {ms}");
            net.poll(Instant::from_millis(ms), &mut link);
        }
    }
}

/// On the link no route is asked for: a neighbor, a broadcast, a group, and a
/// link-local address.
#[test]
fn a_send_on_the_link_needs_no_route() {
    let (mut net, mut link, socket) = host();
    for remote in [
        v4([10, 0, 0, 2]),
        v4([10, 0, 0, 255]),
        v4([255, 255, 255, 255]),
        v4([224, 0, 0, 251]),
        v4([169, 254, 1, 1]),
        v6(0xfd00, 2),
        v6(0xff02, 0xfb),
        v6(0xfe80, 2),
    ] {
        let to = Endpoint::new(remote, 9);
        assert_eq!(sends(&mut net, &socket, to), [Ok(()); 3], "{remote}");
        net.poll(Instant::from_millis(3), &mut link);
        assert_eq!(core::mem::take(&mut link.sent), 3, "{remote}");
    }
}

/// A datagram that waits when its route goes away was taken: the next poll
/// drops it, and the socket is told once.
#[test]
fn a_route_that_goes_away_after_the_send_is_told_at_take_error() {
    for remote in far() {
        let (mut net, mut link, socket) = host();
        net.set_routes(&routers()).unwrap();
        let to = Endpoint::new(remote, 9);
        net.udp_mut(&socket).send_to(b"x", to).unwrap();
        net.set_routes(&[]).unwrap();
        assert_eq!(queued(&net, &socket), 1);
        assert_eq!(net.udp_mut(&socket).take_error(), Ok(None));
        net.poll(Instant::from_millis(3), &mut link);
        assert_eq!((queued(&net, &socket), link.sent), (0, 0));
        assert_eq!(
            net.udp_mut(&socket).take_error(),
            Ok(Some(UdpError::Refused(SendRefusal::NoRoute))),
            "{remote}"
        );
        assert_eq!(net.udp_mut(&socket).take_error(), Ok(None));
    }
}

/// A source the host does not hold has no way of its own over the link, and a
/// datagram that went to the same remote from the host's address changes
/// nothing about that.
#[test]
fn a_datagram_sent_before_makes_no_way_from_another_source() {
    let (mut net, mut link, socket) = host();
    let neighbor = Endpoint::new(v4([10, 0, 0, 2]), 80);
    let foreign = Endpoint::new(v4([203, 0, 113, 7]), 4000);
    let refused = Err(ConnectError::Unaddressable);
    assert_eq!(
        net.connect(neighbor, foreign, TcpBuffers::new(), TcpOptions::new())
            .map(|_| ()),
        refused
    );
    net.udp_mut(&socket).send_to(b"x", neighbor).unwrap();
    net.poll(Instant::from_millis(3), &mut link);
    assert_eq!(link.sent, 1);
    assert_eq!(
        net.connect(neighbor, foreign, TcpBuffers::new(), TcpOptions::new())
            .map(|_| ()),
        refused
    );
}

/// So it is for a datagram, from a source the host may name under `any_ip`.
#[test]
fn a_datagram_sent_before_makes_no_way_from_another_source_under_any_ip() {
    let (mut net, mut link, socket) = host();
    net.set_any_ip(true);
    let neighbor = Endpoint::new(v4([10, 0, 0, 2]), 9);
    let from = UdpMetadata::new(neighbor, Some(v4([203, 0, 113, 7])));
    let refused = Err(UdpSendError::Unaddressable);
    assert_eq!(net.udp_mut(&socket).send_to(b"x", from), refused);
    net.udp_mut(&socket).send_to(b"x", neighbor).unwrap();
    net.poll(Instant::from_millis(3), &mut link);
    assert_eq!(link.sent, 1);
    assert_eq!(net.udp_mut(&socket).send_to(b"x", from), refused);
}

/// A place that waits when the route goes away is given up at the commit.
#[test]
fn a_commit_after_the_route_went_away_is_refused() {
    for remote in far() {
        let (mut net, _, socket) = host();
        net.set_routes(&routers()).unwrap();
        let to = Endpoint::new(remote, 9);
        net.udp_mut(&socket).reserve(1, to).unwrap().fill(b'x');
        net.set_routes(&[]).unwrap();
        let mut udp = net.udp_mut(&socket);
        assert_eq!(udp.commit(), Err(UdpSendError::Unaddressable), "{remote}");
        assert_eq!(udp.commit(), Err(UdpSendError::InvalidCount));
        assert_eq!(queued(&net, &socket), 0);
    }
}

/// A source of the host's own route, under `any_ip`, has the host's networks on
/// the link while that route stands, and no way after its end.
#[test]
fn a_source_under_any_ip_has_a_way_as_long_as_its_route() {
    let (mut net, mut link, socket) = host();
    net.set_any_ip(true);
    let own = Route {
        cidr: Cidr::new(v4([203, 0, 113, 0]), 24).unwrap(),
        expires_at: Some(Instant::from_millis(100)),
        ..Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 1))
    };
    net.set_routes(&[own]).unwrap();
    let to = |host| UdpMetadata::new(Endpoint::new(v4(host), 9), Some(v4([203, 0, 113, 7])));
    let refused = Err(UdpSendError::Unaddressable);
    assert_eq!(
        net.udp_mut(&socket).send_to(b"x", to([10, 0, 0, 2])),
        Ok(())
    );
    assert_eq!(
        net.udp_mut(&socket).send_to(b"x", to([192, 0, 2, 1])),
        refused
    );
    net.poll(Instant::from_millis(3), &mut link);
    assert_eq!(link.sent, 1);
    net.poll_ingress_single(Instant::from_millis(200), &mut link);
    assert_eq!(
        net.udp_mut(&socket).send_to(b"x", to([10, 0, 0, 2])),
        refused
    );
}

/// A loopback or this-network address is no remote, for a datagram as for a
/// connection, with a route to it or without.
#[test]
fn a_send_to_an_address_of_no_other_machine_is_refused_as_connect_refuses_it() {
    let (mut net, _, socket) = host();
    net.set_routes(&routers()).unwrap();
    for remote in [v4([127, 0, 0, 1]), v4([0, 1, 2, 3]), v6(0, 1)] {
        let to = Endpoint::new(remote, 9);
        let refused = Err(ConnectError::Unaddressable);
        assert_eq!(
            net.connect(to, 4000, TcpBuffers::new(), TcpOptions::new())
                .map(|_| ()),
            refused,
            "{remote}"
        );
        assert_eq!(sends(&mut net, &socket, to), REFUSED, "{remote}");
        assert_eq!(queued(&net, &socket), 0);
    }
}
