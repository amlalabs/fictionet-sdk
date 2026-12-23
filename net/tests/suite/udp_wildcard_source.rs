//! The source of a datagram from a socket bound to no address, on a host
//! with two addresses: the address chosen for its destination, as
//! `Net::source_address` gives it (RFC 1122 sections 3.3.4.3 and 4.1.3.5,
//! RFC 6724 section 5; Linux takes the route's preferred source at
//! `sendmsg`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv6Address};
use fictionet_net::{Limits, Net, OwnedNet};

struct Sink {
    sent: VecDeque<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Sink {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let frame = core::mem::take(&mut self.frame);
        self.sent.push_back(frame);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// A net on `device` holding `addresses`, settled for 3 s.
fn host(device: &mut Sink, addresses: &[IpCidr]) -> OwnedNet {
    let config = super::net_config_of(HardwareAddress::Ip, 1, 5);
    let mut net = Net::builder(config)
        .limits(Limits::new().tcp(1, 2048, 2048).udp(2, 4, 4096))
        .build(device, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(addresses).unwrap();
    let mut t = 0;
    while t <= 3000 {
        let _ = net.poll(Instant::from_millis(t), device);
        t += 100;
    }
    device.sent.clear();
    net
}

/// The packet a socket bound to port 4000 and no address sends to `peer`.
fn sent_to(net: &mut OwnedNet, device: &mut Sink, peer: IpAddress) -> Vec<u8> {
    let socket = net.bind_udp(4000).unwrap();
    let queued = net
        .udp_mut(&socket)
        .send_to_with(5, IpEndpoint::new(peer, 5000), |room| {
            room.copy_from_slice(b"hello");
            Some(())
        });
    assert_eq!(queued, Ok(Some(())));
    let _ = net.poll(Instant::from_millis(3100), device);
    let _ = net.poll(Instant::from_millis(3200), device);
    let error = net.udp_mut(&socket).take_error().unwrap();
    assert_eq!(error, None);
    device.sent.pop_front().expect("the datagram leaves")
}

#[test]
fn ipv4_datagram_to_the_second_subnet_goes_from_the_address_on_it() {
    let mut device = Sink {
        sent: VecDeque::new(),
        frame: Vec::new(),
    };
    let mut net = host(
        &mut device,
        &[
            IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap(),
            IpCidr::new(IpAddress::v4(192, 168, 1, 1), 24).unwrap(),
        ],
    );
    let peer = IpAddress::v4(192, 168, 1, 2);
    assert_eq!(
        net.source_address(peer),
        Some(IpAddress::v4(192, 168, 1, 1))
    );
    let packet = sent_to(&mut net, &mut device, peer);
    assert_eq!(&packet[12..16], &[192, 168, 1, 1]);
}

#[test]
fn ipv6_datagram_to_a_global_destination_goes_from_the_global_address() {
    let link_local = 0xfe80_0000_0000_0000_0000_0000_0000_0001u128;
    let global = 0x2001_0db8_0000_0000_0000_0000_0000_0001u128;
    let v6 = |a: u128| IpAddress::Ipv6(Ipv6Address::from_bits(a));
    let mut device = Sink {
        sent: VecDeque::new(),
        frame: Vec::new(),
    };
    let mut net = host(
        &mut device,
        &[
            IpCidr::new(v6(link_local), 64).unwrap(),
            IpCidr::new(v6(global), 64).unwrap(),
        ],
    );
    let peer = v6(0x2001_0db8_0000_0000_0000_0000_0000_0002);
    assert_eq!(net.source_address(peer), Some(v6(global)));
    let packet = sent_to(&mut net, &mut device, peer);
    assert_eq!(&packet[8..24], &global.to_be_bytes());
}
