//! A router's lookup takes the place of another neighbour's while the poll
//! sends. Whatever waited for that neighbour hears of it in the same poll
//! (RFC 4861 section 7.2.2: the sender returns an address unreachable for
//! each packet queued awaiting the resolution), and the poll leaves nothing
//! to do at its own time.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpSocket};

use super::no_neighbour_place_free::{frames, put};
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// One neighbour place is a router's alone, so this many other lookups fill
/// the rest.
const SILENT: u16 = 7;
pub const ROUTERS: [u16; 2] = [0xa1, 0xa2];

/// A neighbour that does not answer.
pub const fn silent(host: u16) -> Address {
    Address::V6(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 100 + host).octets())
}

const fn link_local(last: u16) -> Address {
    Address::V6(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, last).octets())
}

/// An off-link host behind the router `router`.
pub const fn behind(router: u16) -> Address {
    Address::V6(Ipv6Address::new(0x2001, 0xdb8, router, 0, 0, 0, 0, 1).octets())
}

/// A Router Advertisement from `router` that does not tell its link address.
pub fn advertisement(router: u16) -> Vec<u8> {
    let from = 0xfe80 << 112 | u128::from(router);
    let mut advert = vec![134, 0, 0, 0, 64, 0, 7, 8];
    advert.extend_from_slice(&[0; 8]);
    let to = [0x33, 0x33, 0, 0, 0, 1];
    eth_icmpv6(
        to,
        [2, 0, 0, 0, 0, router as u8],
        from,
        0xff02 << 112 | 1,
        advert,
    )
}

/// A host at 5000 ms that knows two default routers, neither one's link
/// address, and a route through each.
pub fn host(port: &mut FixedPipe, wire: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .neighbors(8)
        .tcp_capacity(8)
        .udp_capacity(20)
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(link_local(1), 64).unwrap(),
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1)),
            64,
        )
        .unwrap(),
        Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap(),
    ])
    .unwrap();
    net.set_routes(&ROUTERS.map(|router| Route {
        cidr: Cidr::new(behind(router), 48).unwrap(),
        via_router: link_local(router),
        preferred_until: None,
        expires_at: None,
    }))
    .unwrap();
    for ms in (0..5000).step_by(10) {
        net.poll(Instant::from_millis(ms), port);
        frames(wire);
    }
    for router in ROUTERS {
        put(wire, &advertisement(router));
    }
    net.poll(Instant::from_millis(5000), port);
    frames(wire);
    net
}

pub fn send(net: &mut OwnedNet, to: Address) -> UdpSocket {
    let socket = net
        .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
        .unwrap();
    net.udp_mut(&socket)
        .send_to(b"anyone", Endpoint::new(to, 9000))
        .unwrap();
    socket
}

/// What goes through the second router: a socket's datagram, or the answer
/// to an Echo Request.
#[derive(Clone, Copy)]
enum Asks {
    Datagram,
    EchoReply,
}

/// An Echo Request to the host from `from`, with `mac` as its link address.
fn echo_request(from: Address, mac: u16) -> Vec<u8> {
    let Address::V6(from) = from else {
        panic!("an IPv6 host");
    };
    eth_icmpv6(
        [2, 0, 0, 0, 0, 1],
        [2, 0, 0, 0, 0, mac as u8],
        u128::from_be_bytes(from),
        0xfd00 << 112 | 1,
        vec![128, 0, 0, 0, 0, 1, 0, 1],
    )
}

/// Every place taken, asks for the second router: its lookup needs a place,
/// and the oldest lookup under way gives its own up. The poll leaves nothing
/// to do at its own time.
fn second_router_asked(net: &mut OwnedNet, port: &mut FixedPipe, wire: &mut FixedPipe, asks: Asks) {
    let now = Instant::from_millis(5000);
    let _ = send(net, behind(ROUTERS[0]));
    net.poll(now, port);
    let lookups = frames(wire).len();
    assert_eq!(lookups, usize::from(SILENT) + 1, "control: one a place");
    match asks {
        Asks::Datagram => drop(send(net, behind(ROUTERS[1]))),
        Asks::EchoReply => put(wire, &echo_request(behind(ROUTERS[1]), ROUTERS[1])),
    }
    net.poll(now, port);
    let again = net.poll_at(now);
    assert!(
        again.is_some_and(|at| at > now),
        "asks for {again:?} after a poll at {now:?}"
    );
}

#[test]
fn a_datagram_whose_neighbour_gives_its_place_up_is_refused_in_the_same_poll() {
    for asks in [Asks::Datagram, Asks::EchoReply] {
        let (mut port, mut wire) = FixedPipe::pair();
        let mut net = host(&mut port, &mut wire);
        let waiting: Vec<_> = (0..SILENT).map(|h| send(&mut net, silent(h))).collect();
        second_router_asked(&mut net, &mut port, &mut wire, asks);
        let refused = Some(UdpError::Icmp(IcmpMessage::ADDRESS_UNREACHABLE6));
        for (host, socket) in waiting.iter().enumerate() {
            let left = net.udp(socket).status().unwrap().send_queue;
            let error = net.udp_mut(socket).take_error().unwrap();
            let expected = if host == 0 { (0, refused) } else { (6, None) };
            assert_eq!((left, error), expected, "the datagram to host {host}");
        }
    }
}

#[test]
fn a_connect_whose_neighbour_gives_its_place_up_reads_it_after_the_same_poll() {
    for asks in [Asks::Datagram, Asks::EchoReply] {
        let (mut port, mut wire) = FixedPipe::pair();
        let mut net = host(&mut port, &mut wire);
        let stream = net
            .connect(
                Endpoint::new(silent(0), 80),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        for host in 1..SILENT {
            let _ = send(&mut net, silent(host));
        }
        second_router_asked(&mut net, &mut port, &mut wire, asks);
        let error = net.tcp_mut(&stream).take_error().unwrap();
        assert_eq!(error, Some(IcmpMessage::ADDRESS_UNREACHABLE6));
    }
}

/// A Neighbor Advertisement from the on-link host `target`, solicited by the
/// Neighbor Solicitation `asked`; the Router flag is `router`.
pub fn answer(asked: &[u8], router: bool) -> Vec<u8> {
    let target = u128::from_be_bytes(asked[62..78].try_into().unwrap());
    let mac = [2, 0, 0, 0, 1, target as u8];
    let flags = if router { 0xe0 } else { 0x60 };
    let mut advert = vec![136, 0, 0, 0, flags, 0, 0, 0];
    advert.extend_from_slice(&target.to_be_bytes());
    advert.extend_from_slice(&[2, 1]);
    advert.extend_from_slice(&mac);
    let asker = u128::from_be_bytes(asked[22..38].try_into().unwrap());
    eth_icmpv6([2, 0, 0, 0, 0, 1], mac, target, asker, advert)
}

fn octets(address: Address) -> [u8; 16] {
    let Address::V6(address) = address else {
        panic!("not IPv6");
    };
    address
}

/// Every place holds a neighbour that answered. In one poll a silent host's
/// lookup starts, a router's takes its place, and a second datagram for the
/// silent host starts its lookup again: only the datagram of the lookup that
/// lost its place is refused, for the other's still runs.
#[test]
fn a_datagram_waits_for_the_lookup_after_the_one_that_gave_its_place_up() {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    let now = Instant::from_millis(5000);
    for host in 1..=8 {
        let _ = send(&mut net, silent(host));
        net.poll(now, &mut port);
        for asked in frames(&mut wire) {
            put(&mut wire, &answer(&asked, false));
        }
        net.poll(now, &mut port);
        frames(&mut wire);
    }
    let first = send(&mut net, silent(0));
    let _ = send(&mut net, behind(ROUTERS[0]));
    let second = send(&mut net, silent(0));
    net.poll(now, &mut port);
    let asked: Vec<_> = frames(&mut wire)
        .iter()
        .map(|f| u128::from_be_bytes(f[62..78].try_into().unwrap()) as u16)
        .collect();
    let status = |net: &mut OwnedNet, socket| {
        let left = net.udp(socket).status().unwrap().send_queue;
        (left, net.udp_mut(socket).take_error().unwrap())
    };
    let refused = Some(UdpError::Icmp(IcmpMessage::ADDRESS_UNREACHABLE6));
    let both = [status(&mut net, &first), status(&mut net, &second)];
    assert_eq!(both, [(0, refused), (6, None)], "asked for {asked:x?}");

    // The lookup it waits for asks, when a second has passed since the last
    // solicitation (RFC 4861 section 7.2.2), at a time `poll_at` names.
    let mut at = now;
    let question = loop {
        at = net.poll_at(at).expect("a lookup runs");
        assert!(at <= Instant::from_millis(6000), "silent until {at:?}");
        net.poll(at, &mut port);
        let mut sent = frames(&mut wire).into_iter();
        if let Some(asked) = sent.find(|f| f.len() >= 78 && f[62..78] == octets(silent(0))) {
            break asked;
        }
    };
    put(&mut wire, &answer(&question, false));
    net.poll(at, &mut port);
    assert_eq!(status(&mut net, &second), (0, None), "it went");
    let went = frames(&mut wire);
    assert!(went.iter().any(|f| f.ends_with(b"anyone")), "{went:x?}");
}

/// ARP looks up as many hosts as its table has places, and the Neighbor Cache
/// is full of lookups. A listed router's still takes a place at once.
#[test]
fn a_routers_lookup_takes_a_place_beside_a_full_arp_table() {
    for arp in [0, 7, 8] {
        let (mut port, mut wire) = FixedPipe::pair();
        let mut net = host(&mut port, &mut wire);
        for host in 0..arp {
            let _ = send(&mut net, Address::V4([10, 0, 0, 100 + host]));
        }
        for host in 0..SILENT {
            let _ = send(&mut net, silent(host));
        }
        let _ = send(&mut net, behind(ROUTERS[0]));
        let now = Instant::from_millis(5000);
        net.poll(now, &mut port);
        let lookups = frames(&mut wire).len();
        assert_eq!(lookups, usize::from(arp) + 8, "control: one a place");
        let _ = send(&mut net, behind(ROUTERS[1]));
        net.poll(now, &mut port);
        let asked: Vec<_> = frames(&mut wire)
            .iter()
            .map(|f| f[62..78].to_vec())
            .collect();
        let router = 0xfe80 << 112 | u128::from(ROUTERS[1]);
        assert_eq!(asked, [router.to_be_bytes()], "beside {arp} ARP lookups");
    }
}

/// `host` says its link address, asked for or not.
fn neighbour_advertisement(host: u16) -> Vec<u8> {
    let from = 0xfd00 << 112 | u128::from(100 + host);
    let mac = [2, 0, 0, 0, 0, 100 + host as u8];
    let mut told = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    told.extend_from_slice(&from.to_be_bytes());
    told.extend_from_slice(&[2, 1]);
    told.extend_from_slice(&mac);
    eth_icmpv6([2, 0, 0, 0, 0, 1], mac, from, 0xfd00 << 112 | 1, told)
}

/// The Echo Reply to a host that lost its place is dropped, and its wait for
/// the lookup ends with it. The host pings again, so it is looked up again, and
/// its answer to the first solicitation, late as it is, completes that lookup
/// (RFC 4861 section 7.2.5: an advertisement counts for an entry that is
/// there). The second reply goes then, and waits for no other solicitation.
#[test]
fn a_late_answer_lets_the_next_echo_reply_to_a_host_that_lost_its_place_go() {
    let (mut port, mut wire) = FixedPipe::pair();
    let mut net = host(&mut port, &mut wire);
    let now = Instant::from_millis(5000);
    let known = 1..=SILENT;
    for host in known.clone() {
        let _ = send(&mut net, silent(host));
    }
    net.poll(now, &mut port);
    for host in known {
        put(&mut wire, &neighbour_advertisement(host));
    }
    net.poll(now, &mut port);
    frames(&mut wire);
    put(&mut wire, &echo_request(silent(0), 100));
    net.poll(now, &mut port);
    assert_eq!(frames(&mut wire).len(), 1, "control: the host is asked for");
    let _ = send(&mut net, behind(ROUTERS[1]));
    net.poll(now, &mut port);
    assert_eq!(
        frames(&mut wire).len(),
        1,
        "control: the router is asked for"
    );
    put(&mut wire, &echo_request(silent(0), 100));
    net.poll(now, &mut port);
    assert!(
        frames(&mut wire).is_empty(),
        "control: not asked for again yet"
    );
    let late = Instant::from_millis(5200);
    put(&mut wire, &neighbour_advertisement(0));
    net.poll(late, &mut port);
    // An Echo Reply (RFC 4443 section 4.2).
    let replies = frames(&mut wire).iter().filter(|f| f[54] == 129).count();
    assert_eq!(replies, 1);
}
