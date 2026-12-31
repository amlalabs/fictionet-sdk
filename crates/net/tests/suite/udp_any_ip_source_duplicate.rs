//! Under `any_ip`, a datagram naming the host's own IPv6 address, which the
//! duplicate test finds held by another node, is refused as one naming any
//! other address the host does not hold, and the socket's later datagrams
//! go. RFC 4862 section 5.4.5: a duplicate "MUST NOT be assigned to an
//! interface".
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Route, UdpMetadata};

use super::no_neighbour_place_free::frames;
use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

fn address(last: u8) -> Address {
    Address::v6(0xfd00 << 112 | u128::from(last))
}

fn hold(net: &mut OwnedNet, held: &[u8]) {
    let cidrs: Vec<Cidr> = held
        .iter()
        .map(|&a| Cidr::new(address(a), 64).unwrap())
        .collect();
    net.set_ip_addrs(&cidrs).unwrap();
}

fn host(last: u8, held: &[u8], device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let secrets = super::secrets_of(u64::from(last), last);
    let mut net = Net::builder(hardware, secrets)
        .udp_capacity(2)
        .build(device, Instant::ZERO)
        .unwrap();
    hold(&mut net, held);
    net
}

/// A host sends one datagram from fd00::77 and one that names no source, to
/// a peer that holds fd00::77 too, `wait` milliseconds after it was given
/// the address; with `behind`, after one to a neighbor that never answers.
/// With `routed`, a static route to fd00::77 leads to the host itself.
/// Answers the data that arrived, the octets still queued and the socket's
/// error.
fn sends(wait: i64, behind: bool, routed: bool) -> (Vec<Vec<u8>>, usize, Option<UdpError>) {
    let (mut port_a, mut port_b) = FixedPipe::pair();
    let mut b = host(2, &[2, 77], &mut port_b);
    // The peer's own test ends before the host is there.
    for now in (0..3000).step_by(10) {
        b.poll(Instant::from_millis(now), &mut port_b);
    }
    frames(&mut port_a);
    let mut a = host(1, &[1], &mut port_a);
    a.set_any_ip(true);
    if routed {
        a.set_routes(&[Route {
            cidr: Cidr::new(address(77), 128).unwrap(),
            via_router: address(1),
            expires_at: None,
        }])
        .unwrap();
    }
    let mut poll = |a: &mut OwnedNet, b: &mut OwnedNet, from: i64, to: i64| {
        for now in (from..to).step_by(10) {
            a.poll(Instant::from_millis(now), &mut port_a);
            b.poll(Instant::from_millis(now), &mut port_b);
        }
    };
    poll(&mut a, &mut b, 3000, 6000);
    hold(&mut a, &[1, 77]);
    poll(&mut a, &mut b, 6000, 6000 + wait);
    let to = b.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
    let from = a.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let peer = Endpoint::new(address(2), 2000);
    let silent = Endpoint::new(address(9), 2000);
    for (meta, data) in [
        (silent.into(), b"lost"),
        (UdpMetadata::new(peer, Some(address(77))), b"from"),
        (peer.into(), b"next"),
    ]
    .into_iter()
    .skip(usize::from(!behind))
    {
        a.udp_mut(&from)
            .send_to_with(data.len(), meta, |room| {
                room.copy_from_slice(data);
                Some(())
            })
            .unwrap();
    }
    poll(&mut a, &mut b, 6000 + wait, 66_000 + wait);
    let mut arrived = Vec::new();
    let mut room = [0; 64];
    while let Ok((len, _)) = b.udp_mut(&to).recv_from(&mut room) {
        arrived.push(room[..len].to_vec());
    }
    let left = a.udp(&from).status().unwrap().send_queue;
    (arrived, left, a.udp_mut(&from).take_error().unwrap())
}

/// Only the datagram that names no source arrives, nothing stays queued, and
/// the socket has an error to report.
fn refused(wait: i64, behind: bool, routed: bool) {
    let (arrived, left, error) = sends(wait, behind, routed);
    assert_eq!((arrived, left), (vec![b"next".to_vec()], 0), "{error:?}");
    assert!(error.is_some());
}

#[test]
fn a_send_from_an_address_found_to_be_a_duplicate_is_refused() {
    refused(5000, false, false);
}

#[test]
fn a_send_that_waits_for_the_duplicate_test_is_refused_when_it_fails() {
    refused(0, false, false);
}

#[test]
fn a_send_from_a_duplicate_is_refused_behind_one_that_waits_for_its_neighbor() {
    refused(5000, true, false);
}

#[test]
fn a_send_from_a_duplicate_is_refused_with_a_route_for_it_to_the_host_itself() {
    refused(5000, false, true);
}

#[test]
fn a_packet_to_a_duplicate_is_not_taken_with_a_route_for_it_to_the_host_itself() {
    let dup = Address::v6(0xfd01 << 112 | 77);
    let (mut port_a, mut port_b) = FixedPipe::pair();
    let mut b = host(2, &[2], &mut port_b);
    b.set_ip_addrs(&[
        Cidr::new(address(2), 64).unwrap(),
        Cidr::new(dup, 64).unwrap(),
    ])
    .unwrap();
    for now in (0..3000).step_by(10) {
        b.poll(Instant::from_millis(now), &mut port_b);
    }
    frames(&mut port_a);
    let mut a = host(1, &[1], &mut port_a);
    a.set_any_ip(true);
    let to_a = [Route {
        cidr: Cidr::new(dup, 128).unwrap(),
        via_router: address(1),
        expires_at: None,
    }];
    a.set_routes(&to_a).unwrap();
    let mut poll = |a: &mut OwnedNet, b: &mut OwnedNet, from: i64, to: i64| {
        for now in (from..to).step_by(10) {
            a.poll(Instant::from_millis(now), &mut port_a);
            b.poll(Instant::from_millis(now), &mut port_b);
        }
    };
    poll(&mut a, &mut b, 3000, 6000);
    a.set_ip_addrs(&[
        Cidr::new(address(1), 64).unwrap(),
        Cidr::new(dup, 64).unwrap(),
    ])
    .unwrap();
    poll(&mut a, &mut b, 6000, 11_000);
    // The peer drops the duplicate's prefix and routes traffic for it to the
    // host's link address, so the packet arrives on the host's link addressed
    // to the duplicate.
    hold(&mut b, &[2]);
    b.set_routes(&to_a).unwrap();
    let on_a = a.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
    let on_b = b.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    for (dst, data) in [(dup, b"dup!"), (address(1), b"held")] {
        let meta = UdpMetadata::from(Endpoint::new(dst, 2000));
        b.udp_mut(&on_b)
            .send_to_with(data.len(), meta, |room| {
                room.copy_from_slice(data);
                Some(())
            })
            .unwrap();
    }
    poll(&mut a, &mut b, 11_000, 16_000);
    let mut arrived = Vec::new();
    let mut room = [0; 64];
    while let Ok((len, _)) = a.udp_mut(&on_a).recv_from(&mut room) {
        arrived.push(room[..len].to_vec());
    }
    assert_eq!(arrived, vec![b"held".to_vec()]);
}
