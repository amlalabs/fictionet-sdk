//! The native run beside `StackAccept.ProgramMeetsRfc`: the settings of the interface, the
//! link address questions, the polls that do one half, and the calls refused for a named reason.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{Wire, sum};
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{
    BindError, ConnectError, RecvError, SendError, UdpRecvError, UdpSendError,
};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, UdpMetadata};
use fictionet_net::{PollIngressSingleResult, Route};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const OUR_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 9];

const fn ms(t: u64) -> Time {
    Time::from_millis(t)
}

const fn v4(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

const fn v6(last: u16) -> Address {
    Address::V6(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, last).octets())
}

fn host(medium: Medium, own: &[(Address, u8)]) -> (OwnedNet, Wire) {
    let mut wire = Wire::new(medium);
    let hardware = match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(OUR_MAC)),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .neighbors(8)
        .tcp_capacity(4)
        .udp_capacity(2)
        .build(&mut wire, ms(0))
        .unwrap();
    net.set_ip_addrs(&cidrs(own)).unwrap();
    (net, wire)
}

fn cidrs(own: &[(Address, u8)]) -> Vec<Cidr> {
    own.iter().map(|a| Cidr::new(a.0, a.1).unwrap()).collect()
}

fn poll(net: &mut OwnedNet, wire: &mut Wire, at: u64) -> Vec<Vec<u8>> {
    wire.refused.clear();
    net.poll(ms(at), wire);
    if wire.refused.is_empty()
        && let Some(due) = net.poll_at(ms(at))
    {
        assert!(due >= ms(at + 1), "at {at} ms the next poll is needed now");
    }
    std::mem::take(&mut wire.tx)
}

fn arp(kind: u8, from: (u8, [u8; 6]), to: (u8, [u8; 6])) -> Vec<u8> {
    let mut f = vec![0xff; 6];
    f.extend(from.1);
    f.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, kind]);
    f.extend(from.1);
    f.extend([10, 0, 0, from.0]);
    f.extend(to.1);
    f.extend([10, 0, 0, to.0]);
    f
}

/// The kind of ARP packet, and the last octets of the sender's address and of the target's.
fn arps(frames: &[Vec<u8>]) -> Vec<(u8, u8, u8)> {
    frames
        .iter()
        .filter(|f| f[12..14] == [8, 6])
        .map(|f| (f[21], f[31], f[41]))
        .collect()
}

/// The link address and the last octet of the address of each IPv4 packet.
fn ipv4s(frames: &[Vec<u8>]) -> Vec<([u8; 6], u8)> {
    frames
        .iter()
        .filter(|f| f[12..14] == [8, 0])
        .map(|f| (f[..6].try_into().unwrap(), f[33]))
        .collect()
}

fn send(net: &mut OwnedNet, to: Address) -> Result<(), UdpSendError> {
    let socket = net
        .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
        .unwrap();
    let sent = net.udp_mut(&socket).send_to(b"four", Endpoint::new(to, 53));
    net.close(socket).unwrap();
    sent
}

#[test]
fn accept_settings_groups() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        let (mut net, _) = host(medium, &[(v4(1), 24), (v6(1), 64)]);
        for no in [
            Address::V4([224, 0, 0, 1]),
            v4(7),
            Address::V4([240, 0, 0, 1]),
            Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, 1)),
            Address::from(Ipv6Address::new(0xff01, 0, 0, 0, 0, 0, 0, 5)),
            Address::from(Ipv6Address::new(0xff00, 0, 0, 0, 0, 0, 0, 5)),
            v6(7),
        ] {
            assert!(
                net.join_multicast_group(no).is_err(),
                "{medium:?} joined {no}"
            );
            assert!(
                net.leave_multicast_group(no).is_err(),
                "{medium:?} left {no}"
            );
        }
        let four = |n: u8| Address::V4([224, 1, 1, n]);
        let six = |n: u8| Address::from(Ipv6Address::new(0xff05, 0, 0, 0, 0, 0, 1, u16::from(n)));
        let mut both = |join: bool, n| {
            if join {
                (
                    net.join_multicast_group(four(n)).is_ok(),
                    net.join_multicast_group(six(n)).is_ok(),
                )
            } else {
                (
                    net.leave_multicast_group(four(n)).is_ok(),
                    net.leave_multicast_group(six(n)).is_ok(),
                )
            }
        };
        for n in 1..=8 {
            assert_eq!(both(true, n), (true, true), "{medium:?} join {n}");
        }
        assert_eq!(both(true, 9), (false, false), "{medium:?}: no place");
        assert_eq!(both(true, 1), (true, true), "{medium:?}: joined already");
        assert_eq!(both(false, 1), (true, true), "{medium:?} leave");
        assert_eq!(both(false, 1), (false, false), "{medium:?} leave again");
        assert_eq!(both(true, 9), (true, true), "{medium:?}: a place is free");
    }
}

#[test]
fn accept_settings_named_neighbours() {
    let learn = |net: &mut OwnedNet, last: u8, mac: [u8; 6]| {
        net.learn_neighbor(Ipv4Address::new(10, 0, 0, last), EthernetAddress(mac));
    };
    for (what, mac) in [
        ("one station", PEER_MAC),
        ("a group", [1, 0, 0, 0, 0, 9]),
        ("zero", [0; 6]),
        ("our own", OUR_MAC),
    ] {
        let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24)]);
        learn(&mut net, 9, mac);
        send(&mut net, v4(9)).unwrap();
        let sent = poll(&mut net, &mut wire, 0);
        assert_eq!(
            (arps(&sent), ipv4s(&sent)),
            (vec![], vec![(mac, 9)]),
            "{what}"
        );
    }
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24)]);
    for last in 11..=19 {
        learn(&mut net, last, [2, 0, 0, 0, 0, last]);
    }
    // There are eight places: one of the nine is asked for.
    let mut asked = 0;
    for last in (11..=19).rev() {
        send(&mut net, v4(last)).unwrap();
        asked += arps(&poll(&mut net, &mut wire, 0)).len();
    }
    assert!(asked >= 1);
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24)]);
    poll(&mut net, &mut wire, 0);
    learn(&mut net, 9, PEER_MAC);
    // Another hardware address replaces the held one at once.
    for (at, mac) in [
        (0, [2, 0, 0, 0, 1, 9]),
        (1, [2, 0, 0, 0, 2, 9]),
        (999, PEER_MAC),
    ] {
        poll(&mut net, &mut wire, at);
        learn(&mut net, 9, mac);
        send(&mut net, v4(9)).unwrap();
        let sent = ipv4s(&poll(&mut net, &mut wire, at));
        assert_eq!(sent, vec![(mac, 9)], "at {at} ms");
    }
}

#[test]
fn accept_settings_arp() {
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24), (v4(3), 24)]);
    for (asked, answered) in [(1, true), (3, true), (4, false), (255, false), (0, false)] {
        wire.rx.push(arp(1, (9, PEER_MAC), (asked, [0; 6])));
        let sent = arps(&poll(&mut net, &mut wire, 0));
        assert_eq!(
            sent,
            if answered {
                vec![(2, asked, 9)]
            } else {
                vec![]
            },
            "asked for {asked}"
        );
    }
    // The device has no room for the reply, and the address goes before it does.
    wire.rx.push(arp(1, (9, PEER_MAC), (3, [0; 6])));
    wire.refuses = |_| true;
    assert!(poll(&mut net, &mut wire, 1).is_empty());
    assert!(!wire.refused.is_empty());
    net.set_ip_addrs(&cidrs(&[(v4(1), 24)])).unwrap();
    wire.refuses = |_| false;
    let sent = arps(&poll(&mut net, &mut wire, 2));
    assert!(sent.is_empty(), "a reply for an address given up: {sent:?}");
}

/// The broadcast address of the network goes to all, with no question; and nobody else's.
#[test]
fn accept_settings_directed_broadcast() {
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24)]);
    let to = |net: &mut OwnedNet, last| send(net, v4(last));
    to(&mut net, 255).unwrap();
    let sent = poll(&mut net, &mut wire, 0);
    assert_eq!((arps(&sent), ipv4s(&sent)), (vec![], vec![([255; 6], 255)]));
    net.set_ip_addrs(&cidrs(&[(v4(1), 25)])).unwrap();
    to(&mut net, 127).unwrap();
    let sent = poll(&mut net, &mut wire, 1);
    assert_eq!((arps(&sent), ipv4s(&sent)), (vec![], vec![([255; 6], 127)]));
    // It is on no network now, and there is no route.
    assert_eq!(to(&mut net, 255), Err(UdpSendError::Unaddressable));
    let sent = poll(&mut net, &mut wire, 2);
    assert_eq!((arps(&sent), ipv4s(&sent)), (vec![], vec![]));
}

#[test]
fn accept_settings_routes() {
    let (mut net, _) = host(Medium::Ip, &[(v4(1), 24)]);
    let route = |n: u8| Route {
        cidr: Cidr::new(Address::V4([20, n, 0, 0]), 16).unwrap(),
        via_router: v4(9),
        expires_at: None,
    };
    for count in 0..=12u8 {
        let all: Vec<_> = (0..count).map(route).collect();
        assert_eq!(net.set_routes(&all).is_ok(), count <= 8, "{count} routes");
    }
}

/// A poll that takes one frame sends nothing, and one that sends takes nothing.
#[test]
fn accept_settings_half_polls() {
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v4(1), 24)]);
    let _socket = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let mut datagram = vec![
        0x45, 0, 0, 32, 0, 0, 0, 0, 64, 17, 0, 0, 10, 0, 0, 9, 10, 0, 0, 1,
    ];
    let check = sum(&[&datagram]);
    datagram[10..12].copy_from_slice(&check.to_be_bytes());
    datagram.extend([0, 7, 0, 53, 0, 12, 0, 0, 1, 2, 3, 4]);
    let mut frame = OUR_MAC.to_vec();
    frame.extend(PEER_MAC);
    frame.extend([8, 0]);
    frame.extend(datagram);
    wire.rx.push(arp(1, (9, PEER_MAC), (1, [0; 6])));
    wire.rx.push(frame);
    assert_eq!(
        net.poll_ingress_single(ms(1), &mut wire),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!((wire.rx.len(), wire.tx.len()), (1, 0));
    net.poll_egress(ms(1), &mut wire);
    assert_eq!((wire.rx.len(), arps(&wire.tx)), (1, vec![(2, 1, 9)]));
    assert_eq!(
        net.poll_ingress_single(ms(1), &mut wire),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(
        net.poll_ingress_single(ms(1), &mut wire),
        PollIngressSingleResult::None
    );
    // The clock does not go back.
    let _ = net.poll_ingress_single(ms(5), &mut super::NoFrames);
    let _ = net.poll_ingress_single(ms(3), &mut super::NoFrames);
    assert_eq!(net.poll_at(ms(0)), None);
}

/// The next header, the ICMPv6 type and the source of an IPv6 packet.
fn sixes(medium: Medium, frames: &[Vec<u8>]) -> Vec<(u8, u8, [u8; 16])> {
    let skip = if medium == Medium::Ethernet { 14 } else { 0 };
    frames
        .iter()
        .map(|f| &f[skip..])
        .filter(|p| p[0] >> 4 == 6)
        .map(|p| (p[6], p[40], p[8..24].try_into().unwrap()))
        .collect()
}

/// RFC 4862 5.4: an address under test is not the host's yet. On Ethernet the test takes a second,
/// and what waits for the address goes on after it: first the question for the peer.
#[test]
fn accept_settings_ipv6_address() {
    const TESTED: [u8; 16] = [0; 16];
    let own = [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    for medium in [Medium::Ethernet, Medium::Ip] {
        let (mut net, mut wire) = host(medium, &[(v4(1), 24), (v6(1), 64)]);
        let socket = net
            .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
            .unwrap();
        let to = Endpoint::new(v6(9), 53);
        // A datagram that names no source has none yet, so its send is refused.
        let unnamed = net.udp_mut(&socket).send_to(b"four", to);
        if medium == Medium::Ethernet {
            assert_eq!(unnamed, Err(UdpSendError::Unaddressable));
        } else {
            assert_eq!(unnamed, Ok(()));
        }
        // So has a connection that names none; one that names it waits.
        let peer = Endpoint::new(v6(9), 80);
        let chosen = net.connect(peer, LocalPort::Any, TCP, TcpOptions::new());
        if medium == Medium::Ethernet {
            assert_eq!(chosen.err(), Some(ConnectError::Unaddressable));
            let _stream = net
                .connect(peer, (v6(1), LocalPort::Any), TCP, TcpOptions::new())
                .unwrap();
        } else {
            assert!(chosen.is_ok());
        }
        let tested = if medium == Medium::Ethernet { 1000 } else { 0 };
        for t in 0..=tested {
            let sent = sixes(medium, &poll(&mut net, &mut wire, t));
            for (next, kind, source) in &sent {
                let ours = t == tested;
                assert_eq!(*source, if ours { own } else { TESTED }, "at {t} ms");
                assert!(!ours || medium == Medium::Ip || (*next, *kind) == (58, 135));
            }
            assert!(!sent.is_empty() || (t != 0 && t != tested), "at {t} ms");
            let named = UdpMetadata::new(to, Some(v6(1)));
            let told = net.udp_mut(&socket).send_to(b"four", named);
            let unnamed = net.udp_mut(&socket).send_to(b"four", to);
            let bound = net.bind_udp((v6(1), 99), UDP, UdpOptions::new());
            if t < tested {
                assert!(matches!(told, Err(UdpSendError::Unaddressable)), "{told:?}");
                assert_eq!(unnamed, Err(UdpSendError::Unaddressable));
                assert!(matches!(bound, Err(BindError::NotLocal)), "{bound:?}");
            } else {
                assert!(told.is_ok() && unnamed.is_ok() && bound.is_ok());
            }
        }
    }
}

/// The program polls late in the middle of the address test: the address is the host's then, and
/// the Router Solicitation goes (RFC 4861 6.3.7).
#[test]
fn accept_settings_ipv6_late_poll() {
    let (mut net, mut wire) = host(Medium::Ethernet, &[(v6(1), 64)]);
    assert_eq!(
        sixes(Medium::Ethernet, &poll(&mut net, &mut wire, 0)).len(),
        1
    );
    let sent = sixes(Medium::Ethernet, &poll(&mut net, &mut wire, 5000));
    assert!(net.bind_udp((v6(1), 99), UDP, UdpOptions::new()).is_ok());
    assert!(
        sent.iter().any(|p| (p.0, p.1) == (58, 133)),
        "no Router Solicitation: {sent:?}, next poll {:?}",
        net.poll_at(ms(5000))
    );
}

/// The permission to send from 0.0.0.0 ends with a datagram in the queue.
#[test]
fn accept_settings_permission_ends() {
    for ends in [false, true] {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(OUR_MAC));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(8)
            .tcp_capacity(1)
            .udp_capacity(2)
            .acquiring()
            .build(&mut wire, ms(0))
            .unwrap();
        let socket = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
        let socket = net.start_bootstrap(socket).unwrap();
        net.send_broadcast(&socket, 67, b"four").unwrap();
        if ends {
            let _ = net.end_bootstrap(socket).unwrap();
        }
        net.poll(ms(0), &mut wire);
        assert_eq!(ipv4s(&wire.tx).len(), usize::from(!ends));
    }
}

#[test]
fn accept_settings_calls_with_nothing_to_give() {
    let (mut net, mut wire) = host(Medium::Ip, &[(v4(1), 24)]);
    let socket = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let mut out = [0; 8];
    assert!(matches!(
        net.udp_mut(&socket).recv_from(&mut out),
        Err(UdpRecvError::WouldBlock)
    ));
    let stream = net
        .connect(
            Endpoint::new(v4(9), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let local = net.tcp(&stream).status().unwrap().local.unwrap();
    assert_eq!(local.address, Address::V4([10, 0, 0, 1]));
    assert_eq!(net.tcp_mut(&stream).send(&[1; 5000]), Ok(4096));
    assert_eq!(net.tcp_mut(&stream).send(&[1]), Err(SendError::WouldBlock));
    assert_eq!(net.tcp_mut(&stream).send(&[]), Ok(0));
    // The connection is not open yet: the read finds nothing (RFC 9293 3.10.3, "Queue for processing").
    assert_eq!(
        net.tcp_mut(&stream).recv(&mut out),
        Err(RecvError::WouldBlock)
    );
    // Nothing goes from an address the interface does not hold, or gave up.
    net.set_routes(&[Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 9))])
        .unwrap();
    let _other = net
        .connect(
            Endpoint::new(v4(9), 80),
            (v4(77), 5),
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let sent = poll(&mut net, &mut wire, 0);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0][12..16], [10, 0, 0, 1]);
    net.set_ip_addrs(&cidrs(&[(v4(2), 24)])).unwrap();
    for t in [1, 1000, 3000] {
        assert!(poll(&mut net, &mut wire, t).is_empty(), "at {t} ms");
    }
}
