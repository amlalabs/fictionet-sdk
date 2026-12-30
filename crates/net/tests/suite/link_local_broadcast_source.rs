//! 169.254.255.255 is "the broadcast address for the Link-Local prefix" (RFC
//! 3927 section 2.6.2), and RFC 1122 section 3.2.1.3 lets no broadcast address
//! be a source: "A host MUST silently discard an incoming datagram containing
//! an IP source address that is invalid by the rules of this section."

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Route};

use super::no_neighbour_place_free::{frames, put};
use super::own_address::{HOST_MAC, fold, frame_v4, sum, udp_packet_v4, v4_packet};
use super::support::fixed_pipe::FixedPipe;

const HOST: [u8; 4] = [10, 0, 1, 1];
const NEIGHBOR: [u8; 4] = [10, 0, 1, 2];
const LINK_LOCAL_BROADCAST: [u8; 4] = [169, 254, 255, 255];

/// Whether a new host with a socket on port 7000 sends a frame when `packet`
/// comes, and whether the socket has a datagram then.
fn answers_and_takes(packet: Vec<u8>) -> (bool, bool) {
    let (mut port, mut wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .udp_capacity(1)
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4(HOST), 24).unwrap()])
        .unwrap();
    let socket = net
        .bind_udp(7000, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    put(&mut wire, &frame_v4(Medium::Ethernet, packet));
    net.poll(Instant::from_millis(1), &mut port);
    let taken = net.udp_mut(&socket).recv_from(&mut [0; 16]).is_ok();
    (!frames(&mut wire).is_empty(), taken)
}

/// `answers_and_takes` of an Echo Request, of a datagram to the socket and of
/// one to a port without a socket, each from `source`.
fn each_from(source: [u8; 4]) -> [(bool, bool); 3] {
    let mut echo = vec![8, 0, 0, 0, 0, 7, 0, 1];
    let check = fold(sum(0, &echo));
    echo[2..4].copy_from_slice(&check.to_be_bytes());
    [
        v4_packet(source, HOST, 1, &echo),
        udp_packet_v4(source, HOST, 53, 7000),
        udp_packet_v4(source, HOST, 53, 7001),
    ]
    .map(answers_and_takes)
}

#[test]
fn a_datagram_from_the_link_local_broadcast_address_is_dropped() {
    // A neighbor's are taken: the host asks for the hardware address to
    // answer the first and the last, and the socket has the second.
    let taken = [(true, false), (false, true), (true, false)];
    assert_eq!(each_from(NEIGHBOR), taken);
    assert_eq!(each_from(LINK_LOCAL_BROADCAST), [(false, false); 3]);
}

#[test]
fn no_host_has_the_link_local_broadcast_address() {
    let (mut port, _) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .build(&mut port, Instant::ZERO)
        .unwrap();
    for prefix in [16, 24, 31, 32] {
        let own = Cidr::new(Address::V4(LINK_LOCAL_BROADCAST), prefix).unwrap();
        assert!(net.set_ip_addrs(&[own]).is_err(), "prefix {prefix}");
    }
}

/// Whether a host that acquires its address takes a datagram to `destination`
/// that came to its own link address.
fn acquiring_host_takes(destination: [u8; 4]) -> bool {
    let (mut port, mut wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .udp_capacity(1)
        .acquiring()
        .build(&mut port, Instant::ZERO)
        .unwrap();
    let socket = net
        .bind_udp(68, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    let socket = net.start_bootstrap(socket).unwrap();
    let answer = udp_packet_v4(NEIGHBOR, destination, 67, 68);
    put(&mut wire, &frame_v4(Medium::Ethernet, answer));
    net.poll(Instant::from_millis(1), &mut port);
    net.udp_mut(&socket).recv_from(&mut [0; 16]).is_ok()
}

#[test]
fn a_host_that_acquires_its_address_is_not_given_the_link_local_broadcast_address() {
    assert!(acquiring_host_takes([10, 0, 1, 9]));
    assert!(!acquiring_host_takes(LINK_LOCAL_BROADCAST));
}

/// How long a datagram to `destination` may be after a router said that the
/// path there takes 576 octets.
fn longest_after_a_report(destination: [u8; 4]) -> usize {
    let (mut port, mut wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .udp_capacity(1)
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4(HOST), 24).unwrap()])
        .unwrap();
    let _socket = net
        .bind_udp(7000, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    let mut sent = vec![0x1b, 0x58, 0, 9, 2, 0xbc, 0, 0];
    sent.resize(700, 0);
    let mut report = vec![3, 4, 0, 0, 0, 0, 2, 0x40];
    report.extend(v4_packet(HOST, destination, 17, &sent));
    let check = fold(sum(0, &report));
    report[2..4].copy_from_slice(&check.to_be_bytes());
    let report = v4_packet(NEIGHBOR, HOST, 1, &report);
    put(&mut wire, &frame_v4(Medium::Ethernet, report));
    net.poll(Instant::from_millis(1), &mut port);
    net.udp_max_sizes(Address::V4(HOST), Address::V4(destination), 0)
        .1
}

#[test]
fn no_path_leads_to_the_link_local_broadcast_address() {
    assert_eq!(longest_after_a_report([10, 9, 0, 1]), 556);
    assert_eq!(longest_after_a_report(LINK_LOCAL_BROADCAST), 1480);
}

/// Whether a host answers an Echo Request to `destination` when a route
/// names the host for it, under `any_ip`.
fn taken_in(destination: [u8; 4]) -> bool {
    let (mut port, mut wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(HOST_MAC));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4(HOST), 24).unwrap()])
        .unwrap();
    net.set_routes(&[Route {
        cidr: Cidr::new(Address::V4(destination), 32).unwrap(),
        via_router: Address::V4(HOST),
        preferred_until: None,
        expires_at: None,
    }])
    .unwrap();
    net.set_any_ip(true);
    let mut echo = vec![8, 0, 0, 0, 0, 7, 0, 1];
    let check = fold(sum(0, &echo));
    echo[2..4].copy_from_slice(&check.to_be_bytes());
    let echo = v4_packet(NEIGHBOR, destination, 1, &echo);
    put(&mut wire, &frame_v4(Medium::Ethernet, echo));
    net.poll(Instant::from_millis(1), &mut port);
    !frames(&mut wire).is_empty()
}

#[test]
fn any_ip_takes_in_no_link_local_broadcast_address() {
    assert!(taken_in([169, 254, 1, 9]));
    assert!(!taken_in(LINK_LOCAL_BROADCAST));
}
