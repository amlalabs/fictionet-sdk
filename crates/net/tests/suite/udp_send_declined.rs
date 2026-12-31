//! A send whose `fill` answers `None` queues nothing, and no later `commit`
//! queues it.

use core::net::Ipv4Addr;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::UdpSendError;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{AcquiringOwnedNet, Net};

use super::no_neighbour_place_free::frames;
use super::support::fixed_pipe::FixedPipe;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// A network that may acquire its address, and the wire it is on.
fn host() -> (AcquiringOwnedNet, FixedPipe, FixedPipe) {
    let (mut port, wire) = FixedPipe::pair();
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let net = Net::builder(hardware, super::secrets_of(1, 1))
        .udp_capacity(1)
        .acquiring()
        .build(&mut port, Instant::ZERO)
        .unwrap();
    (net, port, wire)
}

const fn to(port: u16) -> Endpoint {
    Endpoint::new(Address::V4([10, 0, 0, 2]), port)
}

/// The place of a declined send is given up, and with it the place reserved
/// before it, whose octets `fill` may have written over.
#[test]
fn a_declined_send_leaves_nothing_to_commit() {
    for reserved in [false, true] {
        let (mut net, mut port, mut wire) = host();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
        let mut udp = net.udp_mut(&socket);
        if reserved {
            udp.reserve(3, to(2000)).unwrap().copy_from_slice(b"one");
        }
        assert_eq!(udp.send_to_with(5, to(3000), |_| None::<()>), Ok(None));
        assert_eq!(udp.commit(), Err(UdpSendError::InvalidCount), "{reserved}");
        net.poll(Instant::ZERO, &mut port);
        assert_eq!(frames(&mut wire), [] as [Vec<u8>; 0], "{reserved}");
    }
}

/// The same for a broadcast from 0.0.0.0, once the socket is an ordinary one
/// again and has `commit`.
#[test]
fn a_declined_broadcast_leaves_nothing_to_commit() {
    let (mut net, mut port, mut wire) = host();
    let socket = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let socket = net.start_bootstrap(socket).unwrap();
    let sent = net.send_broadcast_with(&socket, 67, 5, |_| None::<()>);
    assert_eq!(sent, Ok(None));
    let socket = net.end_bootstrap(socket).unwrap();
    net.set_ip_addrs(&[Cidr::new(Ipv4Addr::new(10, 0, 0, 1).into(), 24).unwrap()])
        .unwrap();
    assert_eq!(
        net.udp_mut(&socket).commit(),
        Err(UdpSendError::InvalidCount)
    );
    net.poll(Instant::ZERO, &mut port);
    assert_eq!(frames(&mut wire), [] as [Vec<u8>; 0]);
}
