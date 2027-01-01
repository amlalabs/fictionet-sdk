//! A datagram with IPv4 options that the host sends to its own address.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::UdpRecvError;
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{Ipv4Options, UdpBuffers, UdpOptions};

use super::accept_wire::Wire;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);
const HOST: Address = Address::V4([10, 0, 0, 1]);
const PORT: u16 = 4000;

/// It comes back with its options. One with a source route does not, as from the link, and the
/// dial that waits for a link address the while leaves the poll nothing to do at once.
#[test]
fn a_source_route_keeps_a_datagram_from_its_own_host() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mac =
        HardwareAddress::Ethernet(fictionet_net::address::EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(mac, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(1)
        .build(&mut wire, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(HOST, 24).unwrap()]).unwrap();
    let socket = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let silent = Endpoint::new(Address::V4([10, 0, 0, 9]), 80);
    let now = Time::from_millis(3_000);
    net.poll(now, &mut wire);
    let _dial = net
        .connect(silent, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    net.poll(now, &mut wire);
    let routed = [131, 7, 4, 10, 0, 0, 9, 0];
    for options in [&[][..], &[148, 4, 0, 0], &routed] {
        let given = UdpOptions::new().ip_options(Ipv4Options::new(options).unwrap());
        net.udp_mut(&socket).set_options(given).unwrap();
        net.udp_mut(&socket).send_to(b"me", (HOST, PORT)).unwrap();
    }
    net.poll(now, &mut wire);
    assert!(net.poll_at(now).is_none_or(|at| at > now));
    for options in [&[][..], &[148, 4, 0, 0]] {
        assert_eq!(net.udp(&socket).peek_options(), Ok(options));
        net.udp_mut(&socket).recv_from(&mut [0; 2]).unwrap();
    }
    let left = net.udp_mut(&socket).recv_from(&mut []);
    assert_eq!(left.unwrap_err(), UdpRecvError::WouldBlock);
}
