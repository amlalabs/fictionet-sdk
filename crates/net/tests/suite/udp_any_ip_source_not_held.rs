//! Under `any_ip` with no static route pointing at the host, a datagram
//! naming a source the host does not hold does not hold back the socket's
//! later datagrams: each family ends as IPv4 does, the first refused (IP's
//! refusal read at `take_error`) and the second, with no source named,
//! sent from the host's address. RFC 1122 section 3.2.1.3: a host's source "MUST be one of its
//! own IP addresses"; RFC 1122 section 4.1.4: UDP passes up the errors it
//! gets from IP. Linux refuses such a `sendmsg` at the call (EINVAL with no
//! IP_FREEBIND / IP_TRANSPARENT; ip6_datagram_send_ctl and
//! ipv6_chk_addr for IPv6) and later sends go; this test asks only that
//! IPv6 end as IPv4 does here.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::UdpSendError;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Route, UdpMetadata};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

/// A bare IP link that keeps the packets sent.
#[derive(Default)]
struct Link {
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

fn address(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

fn hold(net: &mut OwnedNet, v6: bool, held: &[u8]) {
    let prefix = if v6 { 64 } else { 24 };
    let cidrs: Vec<Cidr> = held
        .iter()
        .map(|&last| Cidr::new(address(v6, last), prefix).unwrap())
        .collect();
    net.set_ip_addrs(&cidrs).unwrap();
}

fn run(net: &mut OwnedNet, link: &mut Link, now: &mut i64, polls: usize) {
    for _ in 0..polls {
        net.poll(Instant::from_millis(*now), link);
        *now += 1;
    }
}

/// The sources and data of the UDP datagrams among the packets sent, taken.
fn datagrams(v6: bool, link: &mut Link) -> Vec<(Address, Vec<u8>)> {
    link.sent
        .drain(..)
        .filter(|p| {
            if v6 {
                p[0] >> 4 == 6 && p[6] == 17
            } else {
                p[0] >> 4 == 4 && p[9] == 17
            }
        })
        .map(|p| {
            if v6 {
                let w: Vec<u16> = p[8..24]
                    .chunks(2)
                    .map(|w| u16::from_be_bytes([w[0], w[1]]))
                    .collect();
                let source = Address::from(Ipv6Address::new(
                    w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7],
                ));
                (source, p[48..].to_vec())
            } else {
                (Address::V4([p[12], p[13], p[14], p[15]]), p[28..].to_vec())
            }
        })
        .collect()
}

fn host(link: &mut Link) -> OwnedNet {
    Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(link, Instant::ZERO)
        .unwrap()
}

/// How the two sends ended.
#[derive(Debug, PartialEq)]
struct End {
    /// What the send naming the source not held answered.
    first: Result<Option<()>, UdpSendError>,
    /// What the send naming no source answered.
    second: Result<Option<()>, UdpSendError>,
    /// The sources and data of the datagrams sent.
    sent: Vec<(Address, Vec<u8>)>,
    /// Octets still queued.
    left: usize,
    /// The socket's error.
    error: Option<UdpError>,
}

fn two_sends(v6: bool) -> End {
    let mut link = Link::default();
    let mut net = host(&mut link);
    net.set_any_ip(true);
    let mut now = 0;
    hold(&mut net, v6, &[1]);
    // The way to the peer from an address that is on no network of the host.
    net.set_routes(&[
        Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 3)),
        Route::new_ipv6_gateway(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 3)),
    ])
    .unwrap();
    run(&mut net, &mut link, &mut now, 10);
    link.sent.clear();
    let s = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let peer = Endpoint::new(address(v6, 2), 2000);
    let send = |net: &mut OwnedNet, to: UdpMetadata, data: &[u8]| {
        net.udp_mut(&s).send_to_with(data.len(), to, |room| {
            room.copy_from_slice(data);
            Some(())
        })
    };
    let first = send(
        &mut net,
        UdpMetadata::new(peer, Some(address(v6, 77))),
        b"from",
    );
    let second = send(&mut net, peer.into(), b"next");
    // Sixty seconds of polls, one each 10 ms.
    for _ in 0..6000 {
        net.poll(Instant::from_millis(now), &mut link);
        now += 10;
    }
    let sent = datagrams(v6, &mut link);
    let left = net.udp(&s).status().unwrap().send_queue;
    let error = net.udp_mut(&s).take_error().unwrap();
    End {
        first,
        second,
        sent,
        left,
        error,
    }
}

#[test]
fn under_any_ip_a_source_not_held_does_not_hold_back_the_next_datagram() {
    let v4 = two_sends(false);
    let v6 = two_sends(true);
    println!("IPv4: {v4:?}\nIPv6: {v6:?}");
    assert_eq!(
        v4.sent,
        [(address(false, 1), b"next".to_vec())],
        "IPv4 sends the second"
    );
    let as_v4 = End {
        sent: vec![(address(true, 1), b"next".to_vec())],
        ..v4
    };
    assert_eq!(v6, as_v4, "IPv6 ends as IPv4");
}
