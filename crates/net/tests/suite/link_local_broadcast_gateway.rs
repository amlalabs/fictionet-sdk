//! No unicast datagram goes to all stations by a gateway of 169.254.255.255,
//! "the broadcast address for the Link-Local prefix" (RFC 3927 section
//! 2.6.2). RFC 1122 section 3.3.6: "When a host sends a datagram to a
//! link-layer broadcast address, the IP destination address MUST be a legal
//! IP broadcast or IP multicast address." The host treats it as it treats
//! its other broadcast addresses: a route by one is taken and leads nowhere,
//! and a Redirect that names one is dropped.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{Wire, sum};
use fictionet_core::{Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const HOST_STATION: [u8; 6] = [2, 0, 0, 0, 0, 1];
const ROUTER_STATION: [u8; 6] = [2, 0, 0, 0, 0, 2];
/// On 169/8, which 169.254.255.255 is on and is not the broadcast of.
const HOST: [u8; 4] = [169, 1, 0, 1];
const ROUTER: [u8; 4] = [169, 1, 0, 2];
const FAR: [u8; 4] = [198, 51, 100, 5];
const LINK_LOCAL_BROADCAST: [u8; 4] = [169, 254, 255, 255];
/// The broadcast addresses a host on 169/8 has, that of 169.254/16 last.
const BROADCASTS: [[u8; 4]; 3] = [[255; 4], [169, 255, 255, 255], LINK_LOCAL_BROADCAST];

struct Host {
    net: OwnedNet,
    wire: Wire,
    socket: UdpSocket,
    now: i64,
}

fn cidr(address: [u8; 4], prefix: u8) -> Cidr {
    Cidr::new(Ipv4Address::from(address).into(), prefix).unwrap()
}

fn route(to: [u8; 4], prefix: u8, by: [u8; 4]) -> Route {
    Route {
        cidr: cidr(to, prefix),
        via_router: Ipv4Address::from(by).into(),
        preferred_until: None,
        expires_at: None,
    }
}

/// An ICMP message of `kind` and `code` from the station `ROUTER_STATION`.
fn icmp(from: [u8; 4], kind: [u8; 2], rest: &[u8]) -> Vec<u8> {
    let mut message = [&kind[..], &[0, 0], rest].concat();
    let check = sum(&[&message]).to_be_bytes();
    message[2..4].copy_from_slice(&check);
    let mut packet = vec![0x45, 0, 0, 20 + message.len() as u8];
    packet.extend([0, 0, 0, 0, 64, 1, 0, 0]);
    packet.extend(from);
    packet.extend(HOST);
    let check = sum(&[&packet]).to_be_bytes();
    packet[10..12].copy_from_slice(&check);
    let mut frame = [
        &HOST_STATION[..],
        &ROUTER_STATION,
        &[8, 0],
        &packet,
        &message,
    ]
    .concat();
    frame.resize(frame.len().max(60), 0);
    frame
}

impl Host {
    fn new(routes: &[Route]) -> Self {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_STATION));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .tcp_capacity(2)
            .udp_capacity(1)
            .build(&mut wire, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[cidr(HOST, 8)]).unwrap();
        net.set_routes(routes).unwrap();
        net.learn_neighbor(Ipv4Address::from(ROUTER), EthernetAddress(ROUTER_STATION));
        let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
        Self {
            net,
            wire,
            socket,
            now: 0,
        }
    }

    /// The frames of the next poll. None takes an IPv4 packet for the unicast
    /// address `FAR` to all stations.
    fn poll(&mut self) -> Vec<Vec<u8>> {
        self.now += 1;
        self.net
            .poll(Instant::from_millis(self.now), &mut self.wire);
        let frames = std::mem::take(&mut self.wire.tx);
        for frame in &frames {
            assert!(
                frame[..6] != [0xff; 6] || frame[12..14] != [8, 0] || frame[30..34] != FAR,
                "a unicast datagram to all stations: {frame:02x?}"
            );
        }
        frames
    }

    /// The frames of a poll with a datagram to `FAR` queued.
    fn datagram(&mut self) -> Vec<Vec<u8>> {
        let to = Endpoint::new(Ipv4Address::from(FAR).into(), 53);
        let _ = self.net.udp_mut(&self.socket).send_to(b"four", to);
        self.poll()
    }

    /// A datagram, a SYN and an Echo Reply for `FAR` have no first hop: not
    /// one frame goes, an ARP request for the gateway included.
    fn reaches_nobody(&mut self, by: [u8; 4]) {
        assert_eq!(self.datagram(), [[0; 0]; 0], "a datagram by {by:?}");
        let to = Endpoint::new(Ipv4Address::from(FAR).into(), 80);
        let _stream = self.net.connect(to, LocalPort::Any, TCP, TcpOptions::new());
        assert_eq!(self.poll(), [[0; 0]; 0], "a SYN by {by:?}");
        self.wire.rx.push(icmp(FAR, [8, 0], &[0, 1, 0, 1]));
        assert_eq!(self.poll(), [[0; 0]; 0], "an Echo Reply by {by:?}");
    }

    /// A datagram to `FAR` goes to the router.
    fn goes_by_the_router(&mut self) -> Vec<u8> {
        let mut frames = self.datagram();
        assert_eq!(frames.len(), 1, "{frames:02x?}");
        assert_eq!(frames[0][..6], ROUTER_STATION, "{frames:02x?}");
        assert_eq!(frames[0][30..34], FAR);
        frames.remove(0)
    }
}

#[test]
fn a_route_by_a_broadcast_address_leads_nowhere() {
    for by in BROADCASTS {
        Host::new(&[route([198, 51, 100, 0], 24, by)]).reaches_nobody(by);
    }
}

#[test]
fn a_default_router_that_is_a_broadcast_address_leads_nowhere() {
    for by in BROADCASTS {
        Host::new(&[route([0; 4], 0, by)]).reaches_nobody(by);
    }
}

/// The Redirect is dropped, and stays so when the routes and then the
/// addresses change.
#[test]
fn a_redirect_to_a_broadcast_address_is_dropped() {
    for by in BROADCASTS {
        let default = route([0; 4], 0, ROUTER);
        let mut host = Host::new(&[default]);
        let sent = host.goes_by_the_router();
        let redirect = [&by[..], &sent[14..42]].concat();
        host.wire.rx.push(icmp(ROUTER, [5, 1], &redirect));
        assert_eq!(host.poll(), [[0; 0]; 0], "{by:?}");
        host.goes_by_the_router();
        let other = route([203, 0, 113, 0], 24, ROUTER);
        host.net.set_routes(&[default, other]).unwrap();
        host.goes_by_the_router();
        host.net
            .set_ip_addrs(&[cidr(HOST, 8), cidr([10, 0, 1, 1], 24)])
            .unwrap();
        host.goes_by_the_router();
    }
}

/// A Redirect to another router of the network is followed, so the ones
/// above are not dropped for their form.
#[test]
fn a_redirect_to_a_router_is_followed() {
    let other = [169, 1, 0, 3];
    let mut host = Host::new(&[route([0; 4], 0, ROUTER)]);
    host.net.learn_neighbor(
        Ipv4Address::from(other),
        EthernetAddress([2, 0, 0, 0, 0, 3]),
    );
    let sent = host.goes_by_the_router();
    let redirect = [&other[..], &sent[14..42]].concat();
    host.wire.rx.push(icmp(ROUTER, [5, 1], &redirect));
    host.poll();
    assert_eq!(host.datagram()[0][..6], [2, 0, 0, 0, 0, 3]);
}
