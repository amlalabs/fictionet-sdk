//! How long a datagram to an address of the host itself may be. It crosses no
//! link, so no link's MTU bounds it, neither one that a router names (RFC 4861
//! section 6.3.4) nor the estimate of a path (RFC 1191 section 3): it is as
//! long as the host receives, `EMTU_R` (RFC 1122 section 3.3.2).

use std::collections::VecDeque;

use super::own_address::{
    HOST_MAC, Link, OWN4, OWN6, PEER6, fold, frame_v4, frame_v6, own, router_advertisement_eth,
    sum, v4_packet, v6_packet,
};
use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::UdpSendError;
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{DfMode, UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Route};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(20_000);

/// A host with the addresses of `own` on a device for packets of 1,500 octets,
/// which puts packets of `packet_bytes` octets together.
fn host(packet_bytes: usize) -> (OwnedNet, Link) {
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
    .udp_capacity(2)
    .packet_bytes(packet_bytes)
    .build(&mut link, Instant::ZERO)
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(own(true), 64).unwrap(),
    ])
    .unwrap();
    for ms in 0..3_000 {
        net.poll(Instant::from_millis(ms), &mut link);
    }
    (net, link)
}

/// Sends `most` octets from the host to itself, which must arrive and leave no
/// frame, and one more, which must be refused.
fn takes_at_most(net: &mut OwnedNet, link: &mut Link, mode: DfMode, v6: bool, most: usize) {
    let from = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    let to = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&from)
        .set_options(UdpOptions::new().df_mode(mode))
        .unwrap();
    link.sent.clear();
    let data: Vec<u8> = (0..=most).map(|at| at as u8).collect();
    assert_eq!(
        net.udp_mut(&from).send_to(&data[..most], (own(v6), 4001)),
        Ok(())
    );
    assert_eq!(
        net.udp_mut(&from).send_to(&data, (own(v6), 4001)),
        Err(UdpSendError::TooLarge)
    );
    net.poll(Instant::from_millis(4_000), link);
    assert_eq!(net.udp_mut(&from).take_error(), Ok(None));
    let mut got = vec![0; most + 1];
    let (len, _) = net.udp_mut(&to).recv_from(&mut got).unwrap();
    assert!(got[..len] == data[..most]);
    assert_eq!(link.sent.len(), 0);
    assert_eq!(net.udp_max_sizes(own(v6), own(v6), 0), (most + 8, most + 8));
    net.close(from).unwrap();
    net.close(to).unwrap();
}

#[test]
fn a_datagram_to_an_own_address_is_as_long_as_the_host_receives() {
    for (packet_bytes, most) in [(1_500, 1_472), (4_000, 3_976), (8_028, 8_000)] {
        let (mut net, mut link) = host(packet_bytes);
        for v6 in [false, true] {
            for mode in [DfMode::Want, DfMode::Do, DfMode::Dont] {
                takes_at_most(&mut net, &mut link, mode, v6, most);
            }
        }
    }
}

#[test]
fn an_mtu_from_a_router_bounds_no_datagram_to_an_own_address() {
    let (mut net, mut link) = host(1_500);
    link.rx.push_back(router_advertisement_eth(64, 1280));
    net.poll(Instant::from_millis(3_500), &mut link);
    for mode in [DfMode::Want, DfMode::Do, DfMode::Dont] {
        takes_at_most(&mut net, &mut link, mode, true, 1_472);
    }
}

/// Another host says that a datagram the host sent to itself was too big. UDP
/// takes it, for the quoted datagram has its port, and the estimate goes to
/// that path; no datagram goes there on a link.
#[test]
fn a_path_estimate_bounds_no_datagram_to_an_own_address() {
    let (mut net, mut link) = host(1_500);
    let socket = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    let mut unit = vec![0x0f, 0xa0, 0x0f, 0xa1, 0x05, 0x14, 0, 0];
    unit.resize(1_300, 0);
    let mut told = vec![3, 4, 0, 0, 0, 0, 5, 0];
    told.extend(v4_packet(OWN4, OWN4, 17, &unit));
    let check = fold(sum(0, &told));
    told[2..4].copy_from_slice(&check.to_be_bytes());
    link.rx.push_back(frame_v4(
        Medium::Ethernet,
        v4_packet([10, 0, 0, 2], OWN4, 1, &told),
    ));
    let mut told = vec![2, 0, 0, 0, 0, 0, 5, 0];
    told.extend(v6_packet(OWN6, OWN6, 17, &unit, None));
    link.rx.push_back(frame_v6(
        Medium::Ethernet,
        v6_packet(PEER6, OWN6, 58, &told, Some(2)),
    ));
    net.poll(Instant::from_millis(3_500), &mut link);
    net.close(socket).unwrap();
    for v6 in [false, true] {
        for mode in [DfMode::Want, DfMode::Do, DfMode::Dont] {
            takes_at_most(&mut net, &mut link, mode, v6, 1_472);
        }
    }
}

/// A datagram for another host is still bounded by the link.
#[test]
fn a_datagram_to_a_neighbor_is_as_long_as_the_link_takes() {
    let (mut net, _) = host(4_000);
    let from = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    for (to, most) in [
        (Address::V4([10, 0, 0, 9]), 1_472),
        (
            Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]),
            1_452,
        ),
    ] {
        assert_eq!(net.udp_mut(&from).send_to(&vec![0; most], (to, 9)), Ok(()));
        assert_eq!(
            net.udp_mut(&from).send_to(&vec![0; most + 1], (to, 9)),
            Err(UdpSendError::TooLarge)
        );
        assert_eq!(net.udp_max_sizes(own(false), to, 0).1, most + 8);
    }
}

/// Under `any_ip` a route to an own address keeps a datagram inside the host.
/// Which route a destination has is judged at the time of the last call that
/// gave one, also when that call had nothing for IP to do.
#[test]
fn a_route_that_ended_no_longer_says_whether_a_datagram_stays_inside() {
    for v6 in [false, true] {
        for stays in [false, true] {
            let (mut net, mut link) = host(4_000);
            let far = |net| {
                if v6 {
                    Address::V6([0xfd, 9, 0, 0, 0, net, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5])
                } else {
                    Address::V4([10, 9, net, 5])
                }
            };
            let other = if v6 {
                Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])
            } else {
                Address::V4([10, 0, 0, 2])
            };
            let (short, long) = if v6 { (32, 48) } else { (16, 24) };
            let (first, then) = if stays {
                (other, own(v6))
            } else {
                (own(v6), other)
            };
            let route = |prefix, via_router, expires_at| Route {
                cidr: Cidr::new(far(0), prefix).unwrap(),
                via_router,
                expires_at,
            };
            net.set_any_ip(true);
            net.set_routes(&[
                route(long, first, Some(Instant::from_millis(3_500))),
                route(short, then, None),
            ])
            .unwrap();
            net.poll(Instant::from_millis(3_400), &mut link);
            let socket = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
            net.poll_ingress_single(Instant::from_millis(3_600), &mut link);
            let sent = net.udp_mut(&socket).send_to(&[0; 3_000], (far(0), 9));
            let want = if stays {
                Ok(())
            } else {
                Err(UdpSendError::TooLarge)
            };
            assert_eq!(sent, want, "IPv6 {v6}, stays inside {stays}");
        }
    }
}
