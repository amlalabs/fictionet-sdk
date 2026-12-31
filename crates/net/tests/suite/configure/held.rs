//! A configured IPv6 address that stays configured stays in use: its
//! duplicate test does not start again (RFC 4862 section 5.4), and no
//! packet to or from it is lost. A new address is tested, and one left out
//! is withdrawn.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::Ipv6Address;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::socket::udp::UdpOptions;
use fictionet_net::{Net, OwnedNet};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{
    Family, Host, OWN, PEER, R1, R2, TCP, TCP_SIZES, UDP, UDP_SIZES, V4, V6, Wire, both, cidr,
    datagram, default_route, echo, frame, near, route, secrets, station,
};

const SECOND: u8 = 0x77;

/// A change that leaves the host's IPv6 address configured.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Change {
    Nothing,
    Ipv4Route,
    Ipv6Route,
    Ipv4AddressAdded,
    Ipv4AddressReplaced,
    Ipv6AddressAdded,
    SameAddresses,
    SameRoutes,
    SameBoth,
}

pub(super) const CHANGES: [Change; 9] = [
    Change::Nothing,
    Change::Ipv4Route,
    Change::Ipv6Route,
    Change::Ipv4AddressAdded,
    Change::Ipv4AddressReplaced,
    Change::Ipv6AddressAdded,
    Change::SameAddresses,
    Change::SameRoutes,
    Change::SameBoth,
];

/// The host with its addresses tested and its default routes through `R1`.
pub(super) fn start<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
) {
    h.addresses(&[cidr(V6, OWN), cidr(V4, OWN)]);
    h.routes(&[default_route(V4, R1), default_route(V6, R1)]);
    h.run(3000);
    assert_eq!(h.tested(), [near(V6, OWN)], "tested once at the start");
    h.sent.clear();
}

pub(super) fn apply<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    change: Change,
) {
    let defaults = [default_route(V4, R1), default_route(V6, R1)];
    let unrelated = |family| {
        let mut r = route(family, R2);
        r.cidr = match family {
            V4 => Cidr::new(Address::V4([30, 0, 0, 0]), 8).unwrap(),
            V6 => Cidr::new(
                Address::from(Ipv6Address::new(0x2001, 0xdba, 0, 0, 0, 0, 0, 0)),
                32,
            )
            .unwrap(),
        };
        r
    };
    let with = |family: Family| [defaults[0], defaults[1], unrelated(family)];
    match change {
        Change::Nothing => {}
        Change::Ipv4Route => h.routes(&with(V4)),
        Change::Ipv6Route => h.routes(&with(V6)),
        Change::Ipv4AddressAdded => h.addresses(&[cidr(V6, OWN), cidr(V4, OWN), cidr(V4, 3)]),
        Change::Ipv4AddressReplaced => h.addresses(&[cidr(V6, OWN), cidr(V4, 3)]),
        Change::Ipv6AddressAdded => h.addresses(&[cidr(V6, OWN), cidr(V6, SECOND), cidr(V4, OWN)]),
        Change::SameAddresses => h.addresses(&[cidr(V6, OWN), cidr(V4, OWN)]),
        Change::SameRoutes => h.routes(&defaults),
        Change::SameBoth => {
            h.addresses(&[cidr(V6, OWN), cidr(V4, OWN)]);
            h.routes(&defaults);
        }
    }
}

fn echo_requests_are_answered<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    change: Change,
) {
    start(&mut h);
    apply(&mut h, change);
    for seq in 0..150 {
        h.arrives(echo(V6, (PEER, near(V6, PEER)), near(V6, OWN), seq));
        h.run(10);
    }
    let got: Vec<u16> = h
        .sent
        .iter()
        .filter(|s| s.is_echo_reply())
        .map(super::Sent::seq)
        .collect();
    assert_eq!(got, (0..150).collect::<Vec<_>>(), "{change:?}");
    let new = if change == Change::Ipv6AddressAdded {
        vec![near(V6, SECOND)]
    } else {
        vec![]
    };
    assert_eq!(h.tested(), new, "{change:?}: only a new address is tested");
}

fn solicitations_are_answered<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    change: Change,
) {
    start(&mut h);
    apply(&mut h, change);
    for at in 0..150 {
        let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
        m.extend(super::octets(near(V6, OWN)));
        m.extend([1, 1]);
        m.extend(super::mac(PEER));
        h.arrives(frame(
            PEER,
            (near(V6, PEER), near(V6, OWN)),
            super::ICMP6,
            255,
            m,
        ));
        h.sent.clear();
        h.run(10);
        assert!(
            h.sent.iter().any(|s| s.is_icmp(255, 136)),
            "{change:?}: no answer {} ms after it",
            at * 10
        );
    }
}

fn datagrams_go_both_ways<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    change: Change,
) {
    start(&mut h);
    let peer = Endpoint::new(near(V6, PEER), 5000);
    let local = Endpoint::new(near(V6, OWN), 4000);
    let u = h.net.bind_udp(local, UDP_SIZES, UdpOptions::new()).unwrap();
    h.net.udp_mut(&u).send_to(&[0xff, 0xff], peer).unwrap();
    h.run(10);
    h.sent.clear();
    for q in 0..5 {
        h.net.udp_mut(&u).send_to(&[0xee, q], peer).unwrap();
    }
    apply(&mut h, change);
    let mut received = Vec::new();
    for seq in 0..150 {
        h.arrives(datagram((PEER, near(V6, PEER)), near(V6, OWN), 4000, seq));
        h.run(10);
        let mut buf = [0; 8];
        while let Ok((2, _)) = h.net.udp_mut(&u).recv_from(&mut buf) {
            received.push(u16::from_be_bytes([buf[0], buf[1]]));
        }
        assert_eq!(h.net.udp_mut(&u).take_error(), Ok(None), "{change:?}");
        h.net.udp_mut(&u).send_to(&seq.to_be_bytes(), peer).unwrap();
    }
    h.run(10);
    assert_eq!(received, (0..150).collect::<Vec<_>>(), "{change:?}");
    let sent: Vec<u16> = h
        .sent
        .iter()
        .filter(|s| s.protocol == UDP)
        .map(|s| u16::from_be_bytes([s.payload[8], s.payload[9]]))
        .collect();
    let queued = (0..5).map(|q| 0xee00 + q);
    assert_eq!(sent, queued.chain(0..150).collect::<Vec<_>>(), "{change:?}");
}

fn a_connection_does_not_stall<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    change: Change,
) {
    let mut wire = Wire::default();
    let mut peer: OwnedNet = Net::builder(station(PEER), secrets(PEER))
        .build(&mut wire, fictionet_net::time::Instant::ZERO)
        .unwrap();
    peer.set_ip_addrs(&[cidr(V6, PEER)]).unwrap();
    h.peer = Some((peer, wire));
    start(&mut h);
    let mut listener = h.net.listen(80, 1, TCP_SIZES, TcpOptions::new()).unwrap();
    let to = Endpoint::new(near(V6, OWN), 80);
    let client = h
        .peer
        .as_mut()
        .unwrap()
        .0
        .connect(to, LocalPort::Any, TCP_SIZES, TcpOptions::new())
        .unwrap();
    h.run(50);
    let server = h.net.accept(&mut listener).unwrap().expect("accepted");
    let mut buf = [0; 4096];
    let mut exchange = |h: &mut Host<TM, UM, LM, IM>| {
        h.net.tcp_mut(&server).send(&[1; 100]).unwrap();
        let peer = &mut h.peer.as_mut().unwrap().0;
        peer.tcp_mut(&client).send(&[2; 100]).unwrap();
        h.run(10);
        let host_read = h.net.tcp_mut(&server).recv(&mut buf).unwrap();
        let peer = &mut h.peer.as_mut().unwrap().0;
        (host_read, peer.tcp_mut(&client).recv(&mut buf).unwrap())
    };
    for _ in 0..50 {
        exchange(&mut h);
    }
    h.sent.clear();
    apply(&mut h, change);
    for at in 0..150 {
        assert_eq!(
            exchange(&mut h),
            (100, 100),
            "{change:?}: {at}0 ms after it"
        );
    }
    assert!(
        h.sent
            .iter()
            .all(|s| (s.protocol != TCP) || (s.payload[13] & 4 == 0)),
        "{change:?}: no reset"
    );
}

#[test]
fn every_echo_request_is_answered_across_a_change() {
    for change in CHANGES {
        both!(echo_requests_are_answered(change));
    }
}

#[test]
fn every_solicitation_is_answered_across_a_change() {
    for change in CHANGES {
        both!(solicitations_are_answered(change));
    }
}

#[test]
fn no_datagram_is_lost_across_a_change() {
    for change in CHANGES {
        both!(datagrams_go_both_ways(change));
    }
}

#[test]
fn a_connection_runs_on_across_a_change() {
    for change in CHANGES {
        both!(a_connection_does_not_stall(change));
    }
}

fn answers<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
    last: u8,
) -> bool {
    h.sent.clear();
    h.arrives(echo(V6, (PEER, near(V6, PEER)), near(V6, last), 0));
    h.run(5);
    h.sent.iter().any(super::Sent::is_echo_reply)
}

fn replaced<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
) {
    // As many addresses as the link has places: the new ones take the
    // places of the ones left out.
    let set = |from: u8| [0, 1, 2, 3].map(|i| cidr(V6, from + i));
    h.addresses(&set(0x10));
    h.run(3000);
    h.sent.clear();
    h.addresses(&set(0x12));
    h.run(2);
    assert!(!answers(&mut h, 0x10), "withdrawn at once");
    assert!(answers(&mut h, 0x12), "still held");
    assert!(!answers(&mut h, 0x14), "not used before its test ends");
    h.run(1500);
    for last in 0x12..0x16 {
        assert!(answers(&mut h, last), "{last:x} is held");
    }
    // One taken out and configured again is a new address.
    h.addresses(&set(0x12)[1..]);
    h.run(5);
    h.sent.clear();
    h.addresses(&set(0x12));
    h.run(5);
    assert_eq!(h.tested(), [near(V6, 0x12)]);
}

#[test]
fn addresses_left_out_are_withdrawn_and_new_ones_tested() {
    both!(replaced());
}
