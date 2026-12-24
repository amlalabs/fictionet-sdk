//! A datagram queued from an address the host holds, when the host gives
//! that address up and is given it back before the next poll, is sent from
//! it, or the program reads why it was not at `take_error`. RFC 1122
//! section 4.1.3.6 lets a host send only from an address it holds: it holds
//! this one again when the datagram goes. RFC 1122 section 4.1.4: UDP passes
//! up to the application the errors it gets from IP, so a datagram it does
//! not send is not lost silently. Linux sends the datagram at the call
//! (`sendmsg` from a held address), so it is never lost. IPv4 sends it here.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet, UdpMetadata};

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

fn address(v6: bool, last: u8) -> IpAddress {
    if v6 {
        IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last))
    } else {
        IpAddress::v4(10, 0, 0, last)
    }
}

fn hold(net: &mut OwnedNet, v6: bool, held: &[u8]) {
    let prefix = if v6 { 64 } else { 24 };
    let cidrs: Vec<IpCidr> = held
        .iter()
        .map(|&last| IpCidr::new(address(v6, last), prefix).unwrap())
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
fn datagrams(v6: bool, link: &mut Link) -> Vec<(IpAddress, Vec<u8>)> {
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
                let source = IpAddress::v6(w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]);
                (source, p[48..].to_vec())
            } else {
                (IpAddress::v4(p[12], p[13], p[14], p[15]), p[28..].to_vec())
            }
        })
        .collect()
}

fn host(link: &mut Link) -> OwnedNet {
    Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(Limits::new().udp(2, 4, 4096))
        .build(link, Instant::ZERO)
        .unwrap()
}

/// How the source is named: by the socket's bind, or by the send.
#[derive(Clone, Copy, Debug)]
enum Named {
    Bind,
    Send,
}

#[test]
fn a_datagram_whose_source_is_given_back_before_a_poll_is_sent_or_reported() {
    let mut lost = Vec::new();
    for v6 in [false, true] {
        for named in [Named::Bind, Named::Send] {
            let mut link = Link::default();
            let mut net = host(&mut link);
            let mut now = 0;
            hold(&mut net, v6, &[1]);
            run(&mut net, &mut link, &mut now, 10);
            link.sent.clear();
            let (s, to) = match named {
                Named::Bind => (
                    net.bind_udp((address(v6, 1), 1000)).unwrap(),
                    UdpMetadata::from(IpEndpoint::new(address(v6, 2), 2000)),
                ),
                Named::Send => (
                    net.bind_udp(1000).unwrap(),
                    UdpMetadata::new(IpEndpoint::new(address(v6, 2), 2000), Some(address(v6, 1))),
                ),
            };
            let answer = net.udp_mut(&s).send_to_with(4, to, |room| {
                room.copy_from_slice(b"ping");
                Some(())
            });
            assert_eq!(answer, Ok(Some(())), "IPv6 {v6} {named:?}");
            hold(&mut net, v6, &[]);
            hold(&mut net, v6, &[1]);
            run(&mut net, &mut link, &mut now, 50);
            let sent = datagrams(v6, &mut link);
            let left = net.udp(&s).status().unwrap().send_queue;
            let error = net.udp_mut(&s).take_error().unwrap();
            let line = format!(
                "{} {named:?}: sent {sent:?}, {left} octets queued, take_error {error:?}",
                if v6 { "IPv6" } else { "IPv4" }
            );
            println!("{line}");
            if !(sent == [(address(v6, 1), b"ping".to_vec())] || error.is_some()) {
                lost.push(line);
            }
        }
    }
    assert!(lost.is_empty(), "lost without a report: {lost:#?}");
}
