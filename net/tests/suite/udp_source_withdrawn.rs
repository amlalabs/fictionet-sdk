//! A datagram queued from an address the host then gives up is not sent
//! (RFC 1122 section 4.1.3.6: a host sends only from an address it holds),
//! and the program reads why at `take_error`, as it does when IP refuses a
//! queued datagram (RFC 1122 section 4.1.4: UDP passes up to the
//! application the errors it gets from IP).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{SendRefusal, UdpError};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet};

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

fn hold(net: &mut OwnedNet, v6: bool, last: u8) {
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[IpCidr::new(address(v6, last), prefix).unwrap()])
        .unwrap();
}

fn run(net: &mut OwnedNet, link: &mut Link, now: &mut i64, polls: usize) {
    for _ in 0..polls {
        net.poll(Instant::from_millis(*now), link);
        *now += 1;
    }
}

#[test]
fn a_datagram_whose_source_is_given_up_is_reported() {
    for v6 in [false, true] {
        let mut link = Link::default();
        let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
            .limits(Limits::new().udp(2, 4, 4096))
            .build(&mut link, Instant::ZERO)
            .unwrap();
        let mut now = 0;
        hold(&mut net, v6, 1);
        run(&mut net, &mut link, &mut now, 10);
        link.sent.clear();
        let s = net.bind_udp((address(v6, 1), 1000)).unwrap();
        let to = IpEndpoint::new(address(v6, 2), 2000);
        let queued = net.udp_mut(&s).send_to_with(6, to, |room| {
            room.copy_from_slice(b"queued");
            Some(())
        });
        assert_eq!(queued, Ok(Some(())));
        hold(&mut net, v6, 9);
        run(&mut net, &mut link, &mut now, 50);
        let left = net.udp(&s).status().unwrap().send_queue;
        let sent = link.sent.len();
        let error = net.udp_mut(&s).take_error().unwrap();
        assert_eq!(
            (sent, left, error),
            (0, 0, Some(UdpError::Refused(SendRefusal::Arguments))),
            "IPv6 {v6}: nothing leaves from the address given up, and the program reads why"
        );
    }
}
