//! A datagram to 169.254.255.255, "the broadcast address for the Link-Local
//! prefix" (RFC 3927 section 2.6.2), goes to the broadcast Ethernet address
//! (RFC 894), from a host with a routable address too. No ARP request asks
//! for it, and no pair for it in the ARP table changes where it goes.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const HOST: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const TO_ALL: [u8; 4] = [169, 254, 255, 255];

/// 10.0.1.1/24, the device it sends by and the other end of the wire.
fn host() -> (OwnedNet, FixedPipe, FixedPipe) {
    let (mut port, wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST));
    let mut net = Net::builder(hardware, super::secrets_of(1263, 1))
        .udp_capacity(1)
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 1, 1]), 24).unwrap()])
        .unwrap();
    (net, port, wire)
}

/// The frames of a poll that sends one datagram to 169.254.255.255.
fn sent(net: &mut OwnedNet, port: &mut FixedPipe, wire: &mut FixedPipe) -> Vec<Vec<u8>> {
    let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::new(Address::from(Ipv4Address::from(TO_ALL)), 53);
    net.udp_mut(&socket).send_to(b"four", to).unwrap();
    net.poll(Instant::from_millis(1), port);
    frames(wire)
}

/// One frame, the datagram, to all stations.
fn goes_to_all(frames: &[Vec<u8>]) {
    assert_eq!(frames.len(), 1, "{frames:?}");
    assert_eq!(frames[0][..6], [0xff; 6]);
    assert_eq!(frames[0][12..14], [8, 0]);
    assert_eq!(frames[0][30..34], TO_ALL);
}

#[test]
fn the_link_local_broadcast_is_not_asked_for() {
    let (mut net, mut port, mut wire) = host();
    goes_to_all(&sent(&mut net, &mut port, &mut wire));
}

#[test]
fn a_taught_pair_does_not_take_the_link_local_broadcast() {
    let (mut net, mut port, mut wire) = host();
    net.learn_neighbor(Ipv4Address::from(TO_ALL), EthernetAddress(PEER));
    goes_to_all(&sent(&mut net, &mut port, &mut wire));
}

/// A peer that says it is 169.254.255.255 asks for the host's address.
#[test]
fn a_peers_arp_packet_does_not_take_the_link_local_broadcast() {
    let (mut net, mut port, mut wire) = host();
    let mut request = [0xff; 6].to_vec();
    request.extend(PEER);
    request.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
    request.extend(PEER);
    request.extend(TO_ALL);
    request.extend([0; 6]);
    request.extend([10, 0, 1, 1]);
    request.resize(60, 0);
    put(&mut wire, &request);
    net.poll(Instant::ZERO, &mut port);
    let answers = frames(&mut wire);
    assert_eq!(answers.len(), 1, "{answers:?}");
    assert_eq!(answers[0][12..14], [8, 6]);
    goes_to_all(&sent(&mut net, &mut port, &mut wire));
}
