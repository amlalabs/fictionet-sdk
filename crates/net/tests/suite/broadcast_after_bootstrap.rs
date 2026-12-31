//! A broadcast through a clone of a bootstrap socket's handle after
//! `end_bootstrap`. It goes from the network's own address: 0.0.0.0 "MUST NOT
//! be sent, except as a source address as part of an initialization procedure
//! by which the host learns its own IP address" (RFC 1122 section 3.2.1.3
//! (a)), and that procedure has ended.

use fictionet_core::{Address, Cidr};
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::UdpSendError;
use fictionet_net::phy::Device;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;

use super::memory::links;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// The answer to a broadcast after the end on a network that holds `own`, and
/// the source of each datagram that left.
fn after_the_end(own: &[Cidr]) -> (Result<(), UdpSendError>, Vec<[u8; 4]>) {
    let (mut wire, mut peer) = links();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(1)
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    let socket = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let socket = net.start_bootstrap(socket).unwrap();
    let clone = socket.clone();
    net.set_ip_addrs(own).unwrap();
    let _socket = net.end_bootstrap(socket).unwrap();
    let answer = net.send_broadcast(&clone, 67, b"after the end");
    let mut sources = Vec::new();
    for second in 0..5 {
        net.poll(Instant::from_millis(second * 1000), &mut wire);
        while let Some(packet) = peer.receive(Instant::ZERO) {
            if packet[0] >> 4 == 4 && packet[9] == 17 {
                assert_eq!(packet[16..20], [255; 4]);
                sources.push(packet[12..16].try_into().unwrap());
            }
            peer.release();
        }
    }
    (answer, sources)
}

#[test]
fn a_broadcast_after_the_end_goes_from_the_address_of_the_network() {
    let own = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    assert_eq!(after_the_end(&[own]), (Ok(()), vec![[10, 0, 0, 1]]));
}

#[test]
fn a_broadcast_after_the_end_is_refused_without_an_address() {
    let refused = Err(UdpSendError::Unaddressable);
    assert_eq!(after_the_end(&[]), (refused, Vec::new()));
}
