//! The source of a datagram from a socket bound to no address, on a host
//! with two addresses: the address chosen for its destination, as
//! `Net::source_address` gives it (RFC 1122 sections 3.3.4.3 and 4.1.3.5,
//! RFC 6724 section 5; Linux takes the route's preferred source at
//! `sendmsg`). A send that names the unspecified address leaves the source to
//! the host too. On a socket bound to an address, one that names 0.0.0.0 still
//! does, as on Linux, and one that names `::` goes from the bound address (RFC
//! 3542 section 6.2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::Address;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::{Endpoint, ListenEndpoint};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr, Ipv6Address};
use fictionet_net::{Error, Limits, Net, OwnedNet, UdpMetadata};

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
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 5),
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048)
            .udp_sockets(2)
            .udp_datagrams(4)
            .udp_queue_bytes(4096),
    )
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

/// The packet a socket bound to `at` sends to `peer`, its source named as
/// `source`.
fn sent_to(
    net: &mut OwnedNet,
    device: &mut Sink,
    at: impl Into<ListenEndpoint>,
    peer: Address,
    source: Option<Address>,
) -> Vec<u8> {
    let socket = net.bind_udp(at).unwrap();
    let to = UdpMetadata::new(Endpoint::new(peer, 5000), source);
    let queued = net.udp_mut(&socket).send_to_with(5, to, |room| {
        room.copy_from_slice(b"hello");
        Some(())
    });
    assert_eq!(queued, Ok(Some(())));
    let _ = net.poll(Instant::from_millis(3100), device);
    let _ = net.poll(Instant::from_millis(3200), device);
    let error = net.udp_mut(&socket).take_error().unwrap();
    assert_eq!(error, None);
    net.close(socket).unwrap();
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
            IpCidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
            IpCidr::new(Address::V4([192, 168, 1, 1]), 24).unwrap(),
        ],
    );
    let peer = Address::V4([192, 168, 1, 2]);
    assert_eq!(
        net.source_address(peer),
        Some(Address::V4([192, 168, 1, 1]))
    );
    let zero = Some(Address::V4([0, 0, 0, 0]));
    let first = Endpoint::new(Address::V4([10, 0, 0, 1]), 4000);
    for packet in [
        sent_to(&mut net, &mut device, 4000, peer, None),
        sent_to(&mut net, &mut device, 4000, peer, zero),
        sent_to(&mut net, &mut device, first, peer, zero),
    ] {
        assert_eq!(&packet[12..16], &[192, 168, 1, 1]);
    }
}

#[test]
fn ipv6_datagram_to_a_global_destination_goes_from_the_global_address() {
    let link_local = 0xfe80_0000_0000_0000_0000_0000_0000_0001u128;
    let global = 0x2001_0db8_0000_0000_0000_0000_0000_0001u128;
    let v6 = |a: u128| Address::v6(a);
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
    let first = Endpoint::new(v6(link_local), 4000);
    for (packet, source) in [
        (sent_to(&mut net, &mut device, 4000, peer, None), global),
        (
            sent_to(&mut net, &mut device, 4000, peer, Some(v6(0))),
            global,
        ),
        (
            sent_to(&mut net, &mut device, first, peer, Some(v6(0))),
            link_local,
        ),
    ] {
        assert_eq!(&packet[8..24], &source.to_be_bytes());
    }
}

/// An unspecified address of the other family is no source for the
/// destination: the send is refused at the call and nothing is queued.
#[test]
fn an_unspecified_address_of_the_other_family_is_refused() {
    let mut device = Sink {
        sent: VecDeque::new(),
        frame: Vec::new(),
    };
    let four = Address::V4([10, 0, 0, 1]);
    let six = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    let mut net = host(
        &mut device,
        &[
            IpCidr::new(four, 24).unwrap(),
            IpCidr::new(six, 64).unwrap(),
        ],
    );
    let peer4 = Address::V4([10, 0, 0, 2]);
    let peer6 = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2));
    let zero4 = Address::V4([0, 0, 0, 0]);
    let zero6 = Address::from(Ipv6Address::new(0, 0, 0, 0, 0, 0, 0, 0));
    for (peer, own, zero) in [(peer4, four, zero6), (peer6, six, zero4)] {
        for at in [ListenEndpoint::from(4000), Endpoint::new(own, 4000).into()] {
            let socket = net.bind_udp(at).unwrap();
            let to = UdpMetadata::new(Endpoint::new(peer, 5000), Some(zero));
            let sent = net.udp_mut(&socket).send_to(b"hello", to);
            assert_eq!(sent, Err(Error::Unaddressable));
            assert_eq!(net.udp(&socket).status().unwrap().send_queue, 0);
            net.close(socket).unwrap();
        }
    }
}
