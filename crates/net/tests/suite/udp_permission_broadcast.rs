//! A socket that acquires the host's IPv4 address sends from 0.0.0.0 to
//! 255.255.255.255 alone: 0.0.0.0 "MUST NOT be sent, except as a source
//! address as part of an initialization procedure" (RFC 1122 section
//! 3.2.1.3 (a)). A send from 0.0.0.0 to another address is refused at the
//! call.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::UdpSendError;
use fictionet_net::phy::Loopback;
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, UdpMetadata};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

#[test]
fn a_send_from_the_unspecified_address_goes_to_the_broadcast_address_alone() {
    let mut link = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(1)
        .acquiring()
        .build(&mut link, Instant::ZERO)
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    let zero = Some(Address::V4([0, 0, 0, 0]));
    let to = |last| UdpMetadata::new(Endpoint::new(last, 67), zero);
    let other = to(Address::V4([10, 0, 0, 5]));
    assert_eq!(
        net.udp_mut(&s).send_to(b"other", other),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        net.udp_mut(&s).reserve(5, other).map(|room| room.len()),
        Err(UdpSendError::Unaddressable)
    );
    let broadcast = to(Address::V4([255, 255, 255, 255]));
    assert_eq!(net.udp_mut(&s).send_to(b"discover", broadcast), Ok(()));
}
