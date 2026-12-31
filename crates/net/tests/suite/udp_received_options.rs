//! "UDP MUST pass any IP option that it receives from the IP layer transparently to the
//! application layer" (RFC 1122 4.1.3.2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Cidr;
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::UdpRecvError;
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

use super::accept_wire::{Wire, sum};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

const PORT: u16 = 4000;
const HOST4: [u8; 4] = [10, 0, 0, 1];
const PEER4: [u8; 4] = [10, 0, 0, 9];
const HOST6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];
/// Router Alert (RFC 2113).
const ROUTER_ALERT: [u8; 4] = [148, 4, 0, 0];
/// Record Route with room for one address (RFC 791 3.1), which the peer filled, and the end of the list.
const RECORD_ROUTE: [u8; 8] = [7, 7, 8, 10, 0, 0, 9, 0];

/// A UDP datagram that carries `data` to `PORT`, its checksum over `pseudo` too.
fn udp(pseudo: &[&[u8]], data: &[u8]) -> Vec<u8> {
    let len = (8 + data.len()) as u16;
    let mut u = 5000u16.to_be_bytes().to_vec();
    u.extend(PORT.to_be_bytes());
    u.extend(len.to_be_bytes());
    u.extend([0, 0]);
    u.extend(data);
    let mut parts = pseudo.to_vec();
    let tail = [0, 17, u[4], u[5]];
    parts.extend([&tail[..], &u]);
    let check = sum(&parts);
    u[6..8].copy_from_slice(&check.to_be_bytes());
    u
}

/// An IPv4 packet of the peer whose header has `options`.
fn packet4(options: &[u8], data: &[u8]) -> Vec<u8> {
    let head = 20 + options.len();
    let mut p = vec![0x40 | (head / 4) as u8, 0];
    p.extend(((head + 8 + data.len()) as u16).to_be_bytes());
    p.extend([0, 0, 0, 0, 64, 17, 0, 0]);
    p.extend(PEER4);
    p.extend(HOST4);
    p.extend(options);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(udp(&[&PEER4, &HOST4], data));
    p
}

/// An IPv6 packet of the peer with a Hop-by-Hop Options header of padding (RFC 8200 4.2, 4.3).
fn packet6(data: &[u8]) -> Vec<u8> {
    let mut p = vec![0x60, 0, 0, 0];
    p.extend(((16 + data.len()) as u16).to_be_bytes());
    p.extend([0, 64]);
    p.extend(PEER6);
    p.extend(HOST6);
    p.extend([17, 0, 1, 4, 0, 0, 0, 0]);
    p.extend(udp(&[&PEER6, &HOST6], data));
    p
}

fn host() -> (Wire, OwnedNet) {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(1)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Ipv4Address::from(HOST4).into(), 24).unwrap(),
        Cidr::new(Ipv6Address::from(HOST6).into(), 64).unwrap(),
    ])
    .unwrap();
    (wire, net)
}

/// The octets of the oldest datagram stand as they came, and go with it.
#[test]
fn the_options_of_the_oldest_datagram_reach_the_program() {
    let (mut wire, mut net) = host();
    let socket = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        net.udp(&socket).peek_options(),
        Err(UdpRecvError::WouldBlock)
    );
    wire.rx.extend([
        packet4(&ROUTER_ALERT, b"alert"),
        packet4(&RECORD_ROUTE, b"route"),
        packet4(&[], b"plain"),
    ]);
    net.poll(Instant::ZERO, &mut wire);

    let mut out = [0; 16];
    for (options, data) in [
        (&ROUTER_ALERT[..], b"alert"),
        (&RECORD_ROUTE, b"route"),
        (&[], b"plain"),
    ] {
        assert_eq!(net.udp(&socket).peek_options(), Ok(options));
        assert_eq!(net.udp(&socket).peek().unwrap().0, data);
        assert_eq!(net.udp(&socket).peek_options(), Ok(options), "after a peek");
        assert_eq!(net.udp_mut(&socket).recv_from(&mut out).unwrap().0, 5);
        assert_eq!(&out[..5], data);
    }
    assert_eq!(
        net.udp(&socket).peek_options(),
        Err(UdpRecvError::WouldBlock)
    );
}

/// The extension headers of IPv6 are not IP options of RFC 791.
#[test]
fn an_ipv6_datagram_with_an_extension_header_has_no_options() {
    let (mut wire, mut net) = host();
    let socket = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    wire.rx.push(packet6(b"six"));
    net.poll(Instant::ZERO, &mut wire);
    assert_eq!(net.udp(&socket).peek().unwrap().0, b"six");
    assert_eq!(net.udp(&socket).peek_options(), Ok(&[][..]));
}
