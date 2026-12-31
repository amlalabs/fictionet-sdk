//! An ICMP error waits for a full link while the address it goes to becomes
//! one of the host's own. The host then delivers it to itself, as Linux
//! does: an address of the host is found in the `local` table before any
//! route is asked (`net/ipv4/route.c`, `ip_route_output_key_hash_rcu`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Route};

use super::own_address::{HOST_MAC, Link, OWN4, frame_v4, own, udp_packet_v4};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(128).bytes(8192);
const UDP_4_4096: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

/// An IP link that takes no packet and brings the one it is given.
struct FullLink(Option<Vec<u8>>);

impl Device for FullLink {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.0.as_deref()
    }
    fn release(&mut self) {
        self.0 = None;
    }
    fn transmit(&mut self, _: Instant, _: usize) -> Option<&mut [u8]> {
        None
    }
    fn send(&mut self) {
        unreachable!("the link lends no room");
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

#[test]
fn an_owed_error_goes_to_the_host_once_it_holds_the_destination() {
    let held = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    let far = Cidr::new(Address::V4([198, 51, 100, 5]), 24).unwrap();
    // UDP from 198.51.100.5 port 5000 to 10.0.0.1 port 9999, where no socket is.
    let datagram = vec![
        0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0x46, 0x97, 198, 51, 100, 5, 10, 0, 0, 1, //
        0x13, 0x88, 0x27, 0x0f, 0, 8, 0, 0,
    ];
    let mut link = FullLink(None);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(2)
        .build(&mut link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[held]).unwrap();
    net.set_routes(&[Route {
        cidr: Cidr::new(Address::V4([0, 0, 0, 0]), 0).unwrap(),
        via_router: Address::V4([10, 0, 0, 254]),
        preferred_until: None,
        expires_at: None,
    }])
    .unwrap();
    let socket = net.bind_udp(5000, UDP_4_4096, UdpOptions::new()).unwrap();
    net.poll(Instant::from_millis(1), &mut link);
    link.0 = Some(datagram);
    net.poll(Instant::from_millis(2), &mut link);
    assert!(link.0.is_none(), "the datagram is taken");
    assert_eq!(net.udp_mut(&socket).take_error(), Ok(None));

    net.set_ip_addrs(&[held, far]).unwrap();
    net.set_routes(&[]).unwrap();
    net.poll(Instant::from_millis(3), &mut link);
    let error = net.udp_mut(&socket).take_error().unwrap();
    assert!(error.is_some(), "the Port Unreachable is dropped");
}

/// An error for the host itself stands behind one that waits for a router. It
/// waits for no neighbor, so `poll_at` says now, and one poll delivers it.
/// One poll delivers at most 64 packets of the sockets inside the host. With
/// 100 of them `poll_at` says now once more, and the second poll delivers the
/// rest. After that `poll_at` names a later time.
#[test]
fn an_error_for_the_host_behind_one_that_waits_is_due_until_it_is_delivered() {
    for (queued, polls) in [(0, 1), (100, 2)] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut net = Net::builder(
            HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
            super::secrets_of(1, 1),
        )
        .udp_capacity(3)
        .build(&mut link, Instant::ZERO)
        .unwrap();
        net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
            .unwrap();
        // The site 198.51.100.0/24 is the host itself, the rest is behind a
        // router that does not answer.
        let route = |to: [u8; 4], len, via_router| Route {
            cidr: Cidr::new(Address::V4(to), len).unwrap(),
            via_router,
            preferred_until: None,
            expires_at: None,
        };
        net.set_routes(&[
            route([198, 51, 100, 0], 24, own(false)),
            route([0, 0, 0, 0], 0, Address::V4([10, 0, 0, 254])),
        ])
        .unwrap();
        net.set_any_ip(true);
        let hears = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        let sender = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
        let receiver = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
        let to_no_socket = |source| {
            let packet = udp_packet_v4(source, OWN4, 5000, 9999);
            frame_v4(Medium::Ethernet, packet)
        };
        let start = Instant::from_millis(10);
        link.rx.push_back(to_no_socket([203, 0, 113, 9]));
        net.poll(start, &mut link);
        assert_eq!(link.sent.len(), 1, "the host asks for the router");
        assert!(net.poll_at(start) > Some(start));

        let now = Instant::from_millis(11);
        for _ in 0..queued {
            net.udp_mut(&sender)
                .send_to(b"hi", Endpoint::new(own(false), 4001))
                .unwrap();
        }
        link.rx.push_back(to_no_socket([198, 51, 100, 5]));
        net.poll_ingress_single(now, &mut link);
        for poll in 0..polls {
            assert_eq!(net.poll_at(now), Some(now), "queued={queued} poll={poll}");
            net.poll(now, &mut link);
            let mut buffer = [0; 8];
            let mut came = 0;
            while net.udp_mut(&receiver).recv_from(&mut buffer).is_ok() {
                came += 1;
            }
            let error = net.udp_mut(&hears).take_error().unwrap();
            assert_eq!(error.is_some(), poll == 0, "queued={queued} poll={poll}");
            assert_eq!(came, (queued - 64 * poll).min(64));
        }
        assert!(net.poll_at(now) > Some(now), "queued={queued}");
        assert_eq!(link.sent.len(), 1, "nothing else goes on the link");
    }
}
