//! The native run beside `NetAccept.NetworkCallsMeet`: the polls, the
//! address and route lists and the settings of a network, each arm of each call, and after each that
//! what it does not name is as it was.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::{
    AddressRefused, BindError, HardwareAddrRefused, RouteTableFull, UdpSendError,
};
use fictionet_net::memory::{IpMemory, LinkMemory, TcpMemory, UdpMemory};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet, UdpMetadata};
use fictionet_net::{PollIngressSingleResult, PollResult, Route};

use super::accept_socket_calls::{Wire, World, host, v4};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const fn ms(t: i64) -> Instant {
    Instant::from_millis(t)
}

/// All a program reads of the interface, but for what the call under test sets.
fn shown<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &Net<TM, UM, LM, IM>,
) -> Vec<String> {
    vec![
        format!("{:?}", net.ip_addrs()),
        format!("{:?}", &net.routes()[..]),
        format!("{:?}", net.hardware_addr()),
        format!("{:?}", net.any_ip()),
        format!("{:?}", net.receive_limit()),
        format!("{:?}", net.reassembly_timeout()),
        format!("{:?}", net.has_multicast_group(Address::V4([224, 1, 2, 3]))),
    ]
}

/// Runs `call`, and checks that of what `shown` reads only the places `may` may differ.
fn sets<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory, T>(
    net: &mut Net<TM, UM, LM, IM>,
    may: &[usize],
    call: impl FnOnce(&mut Net<TM, UM, LM, IM>) -> T,
) -> T {
    let before = shown(net);
    let answer = call(net);
    for (at, (old, new)) in before.iter().zip(shown(net)).enumerate() {
        assert!(may.contains(&at) || *old == new, "{at}: {old} became {new}");
    }
    answer
}

#[test]
fn accept_network_calls_polls() {
    let mut w = World::new();
    // The SYN waits: the next poll is now.
    assert_eq!(w.a.poll_at(ms(5)), Some(ms(5)));
    assert_eq!(w.a.poll_delay(ms(5)), Some(Duration::ZERO));
    assert!(w.wa.tx.is_empty(), "asking sends nothing");

    // One frame at most is taken, and nothing sent.
    assert_eq!(
        w.b.poll_ingress_single(ms(5), &mut w.wb),
        PollIngressSingleResult::None
    );
    // Egress sends the SYN, and reads nothing.
    w.wa.rx.push(vec![0; 20]);
    w.a.poll_egress(ms(5), &mut w.wa);
    assert_eq!((w.wa.tx.len(), w.wa.rx.len()), (1, 1));
    w.wa.rx.clear();
    // The SYN is in flight: the next poll is later, and the two reads agree.
    let at = w.a.poll_at(ms(5)).unwrap();
    assert!(at > ms(5), "{at:?}");
    assert_eq!(
        w.a.poll_delay(ms(5)).unwrap().total_micros() as i64,
        at.total_micros() - ms(5).total_micros()
    );

    // Two frames wait at host 2: noise, then the SYN. A poll before them tells of its listen.
    w.b.poll(ms(5), &mut w.wb);
    w.wb.rx.push(vec![0; 20]);
    w.wb.rx.append(&mut w.wa.tx);
    assert_eq!(
        w.b.poll_ingress_single(ms(6), &mut w.wb),
        PollIngressSingleResult::PacketProcessed
    );
    assert_eq!((w.wb.rx.len(), w.wb.tx.len()), (1, 0));
    assert_eq!(
        w.b.poll_ingress_single(ms(6), &mut w.wb),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!((w.wb.rx.len(), w.wb.tx.len()), (0, 0));

    // A whole poll takes what waits and sends what is owed.
    w.b.poll(ms(6), &mut w.wb);
    assert_eq!(w.wb.tx.len(), 1);
    w.wa.rx.append(&mut w.wb.tx);
    assert_eq!(w.a.poll(ms(7), &mut w.wa), PollResult::SocketStateChanged);
    assert!(w.wa.rx.is_empty());
    assert_eq!(w.wa.tx.len(), 1, "the ACK");
    assert_eq!(w.a.poll(ms(7), &mut w.wa), PollResult::None);

    // With nothing to do no poll is ever due.
    let (mut quiet, mut wire) = host(7);
    quiet.poll(ms(1), &mut wire);
    assert_eq!(quiet.poll_at(ms(1)), None);
    assert_eq!(quiet.poll_delay(ms(1)), None);
}

fn cidr(a: u8, b: u8, c: u8, d: u8, len: u8) -> Cidr {
    Cidr::new(Address::V4([a, b, c, d]), len).unwrap()
}

fn six(last: u16) -> Address {
    Address::from(Ipv6Address::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, last))
}

#[test]
fn accept_network_calls_addresses() {
    let (mut net, mut wire) = host(1);
    let list: Vec<Cidr> = (1..=4)
        .map(|n| cidr(10, 0, n, 1, 24))
        .chain((1..=4).map(|n| Cidr::new(six(n), 64).unwrap()))
        .collect();
    for n in [0, 1, 5, 8] {
        sets(&mut net, &[0], |net| net.set_ip_addrs(&list[..n])).unwrap();
        assert_eq!(net.ip_addrs(), &list[..n], "in the order given");
    }
    net.poll(ms(1), &mut wire);
    assert_eq!(
        net.source_address(Address::V4([10, 0, 3, 9])),
        Some(Address::V4([10, 0, 3, 1]))
    );

    // Nine, and every address a host may not hold. The list stays as it was.
    let nine: Vec<Cidr> = (1..=9).map(|n| cidr(10, 0, n, 1, 24)).collect();
    let bad = [
        nine,
        vec![cidr(0, 1, 2, 3, 8)],
        vec![cidr(127, 0, 0, 1, 8)],
        vec![cidr(224, 0, 0, 5, 4)],
        vec![cidr(255, 255, 255, 255, 32)],
        vec![cidr(10, 0, 0, 1, 24), cidr(10, 0, 0, 255, 24)],
        vec![
            Cidr::new(
                Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, 1)),
                64,
            )
            .unwrap(),
        ],
        vec![Cidr::new(Address::from(Ipv6Address::UNSPECIFIED), 64).unwrap()],
        vec![Cidr::new(Address::from(Ipv6Address::LOCALHOST), 128).unwrap()],
    ];
    for cidrs in bad {
        assert_eq!(
            sets(&mut net, &[], |net| net.set_ip_addrs(&cidrs)),
            Err(AddressRefused),
            "{cidrs:?}"
        );
    }
}

#[test]
fn accept_network_calls_routes() {
    let (mut net, mut wire) = host(1);
    let route = |n: u8| Route {
        cidr: cidr(172, 16, n, 0, 24),
        via_router: v4(200 + n),
        preferred_until: n.is_multiple_of(2).then(|| ms(i64::from(n))),
        expires_at: n.is_multiple_of(3).then(|| ms(1_000_000)),
    };
    let nine: Vec<Route> = (1..=9).map(route).collect();
    for n in [1, 8] {
        sets(&mut net, &[1], |net| net.set_routes(&nine[..n])).unwrap();
        assert_eq!(&net.routes()[..], &nine[..n], "in the order given");
    }
    assert_eq!(
        sets(&mut net, &[], |net| net.set_routes(&nine)),
        Err(RouteTableFull)
    );
    net.poll(ms(1), &mut wire);
    assert_eq!(&net.routes()[..], &nine[..8]);
    sets(&mut net, &[1], |net| net.set_routes(&[])).unwrap();
    assert!(net.routes().is_empty());
}

#[test]
fn accept_network_calls_settings() {
    let mut w = World::new();
    let streams = |w: &World| format!("{:?}", w.a.tcp(&w.client).status());
    let before = streams(&w);
    let net = &mut w.a;
    for on in [true, false] {
        sets(net, &[3], |net| net.set_any_ip(on));
        assert_eq!(net.any_ip(), on);
    }
    for limit in [0, 20, usize::MAX] {
        sets(net, &[4], |net| net.set_receive_limit(limit));
        assert_eq!(net.receive_limit(), limit);
    }
    for secs in [1, 15, 60] {
        sets(net, &[5], |net| {
            net.set_reassembly_timeout(Duration::from_secs(secs));
        });
        assert_eq!(net.reassembly_timeout(), Duration::from_secs(secs));
    }
    // Under a millisecond the timeout stays as it was.
    sets(net, &[], |net| {
        net.set_reassembly_timeout(Duration::from_micros(999));
    });
    assert_eq!(before, streams(&w), "no socket changed");

    // The limit is in force: a longer frame is not read.
    w.a.poll(ms(1), &mut w.wa);
    w.b.set_receive_limit(w.wa.tx[0].len() - 1);
    w.wb.rx.extend(w.wa.tx.clone());
    w.b.poll(ms(1), &mut w.wb);
    assert!(w.wb.rx.is_empty() && w.wb.tx.is_empty());
    w.b.set_receive_limit(w.wa.tx[0].len());
    w.wb.rx.append(&mut w.wa.tx);
    w.b.poll(ms(1), &mut w.wb);
    assert_eq!(w.wb.tx.len(), 1, "the SYN+ACK");
}

#[test]
fn accept_network_calls_groups() {
    let (mut net, mut wire) = host(1);
    let group = Ipv4Address::new(224, 1, 2, 3);
    assert!(!net.has_multicast_group(group));
    assert!(!sets(&mut net, &[], |net| net
        .leave_multicast_group(group)
        .is_ok()));
    assert!(sets(&mut net, &[6], |net| net
        .join_multicast_group(group)
        .is_ok()));
    assert!(net.has_multicast_group(group));
    net.poll(ms(1), &mut wire);
    let report = wire.tx.iter().find(|p| p[9] == 2).expect("the report");
    assert_eq!(report[16..20], [224, 1, 2, 3]);
    assert!(sets(&mut net, &[6], |net| net
        .leave_multicast_group(group)
        .is_ok()));
    assert!(!net.has_multicast_group(group));
    for none in [v4(1), Address::V4([224, 0, 0, 1]), six(1)] {
        assert!(!sets(&mut net, &[], |net| net
            .join_multicast_group(none)
            .is_ok()));
        assert!(!net.has_multicast_group(none));
    }
    let group = Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 1, 2);
    assert!(sets(&mut net, &[], |net| net
        .join_multicast_group(group)
        .is_ok()));
    assert!(net.has_multicast_group(group));
    assert!(sets(&mut net, &[], |net| net
        .leave_multicast_group(group)
        .is_ok()));
    assert!(!net.has_multicast_group(group));
}

#[test]
fn accept_network_calls_reads() {
    let (mut net, mut wire) = host(1);
    net.poll(ms(1), &mut wire);
    assert_eq!(net.source_address(v4(9)), Some(v4(1)));
    assert_eq!(net.source_address(six(9)), None, "no IPv6 address is held");
    let (receive, send) = net.udp_max_sizes(v4(1), v4(9), 0);
    assert_eq!((receive, send), (1480, 1480), "a device of 1500 octets");
    // The longest datagram goes; one octet more is refused.
    let socket = net.bind_udp(9, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::new(v4(9), 9);
    let mut sizes = Vec::new();
    for len in [send - 8, send - 7] {
        sizes.push(net.udp_mut(&socket).send_to(&vec![0; len], to).is_ok());
    }
    assert_eq!(sizes, [true, false], "{send}");
}

/// Bare Ethernet, with what waits to be read and what was sent.
#[derive(Default)]
struct Link(Wire);

impl Device for Link {
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.0.receive(now)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        self.0.transmit(now, len)
    }
    fn send(&mut self) {
        self.0.send();
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

#[test]
fn accept_network_calls_hardware() {
    let mut wire = Link::default();
    let mut net = Net::builder(station(1), super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(1)
        .build(&mut wire, ms(0))
        .unwrap();
    net.set_ip_addrs(&[cidr(10, 0, 0, 1, 24)]).unwrap();
    sets(&mut net, &[2], |net| net.set_hardware_addr(station(5))).unwrap();
    assert_eq!(net.hardware_addr(), station(5));
    for bad in [
        HardwareAddress::Ip,
        HardwareAddress::Ethernet(EthernetAddress([0; 6])),
        HardwareAddress::Ethernet(EthernetAddress([3, 0, 0, 0, 0, 1])),
    ] {
        assert_eq!(
            sets(&mut net, &[], |net| net.set_hardware_addr(bad)),
            Err(HardwareAddrRefused)
        );
    }
    // A learned neighbour is asked nothing: the datagram goes to it at once, from the new address.
    sets(&mut net, &[], |net| {
        net.learn_neighbor(
            Ipv4Address::new(10, 0, 0, 9),
            EthernetAddress([2, 0, 0, 0, 0, 9]),
        );
    });
    let socket = net.bind_udp(9, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&socket)
        .send_to(b"x", Endpoint::new(v4(9), 9))
        .unwrap();
    net.poll(ms(1), &mut wire);
    let frame = wire.0.tx.iter().find(|f| f[12..14] == [8, 0]).unwrap();
    assert_eq!(frame[..12], [2, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 5]);

    let (mut bare, _) = host(1);
    assert_eq!(
        sets(&mut bare, &[], |net| net.set_hardware_addr(station(1))),
        Err(HardwareAddrRefused)
    );
    sets(&mut bare, &[], |net| {
        net.set_hardware_addr(HardwareAddress::Ip)
    })
    .unwrap();
}

const fn station(last: u8) -> HardwareAddress {
    HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]))
}

/// A network on `medium` with no address, made at `now`, and its device.
fn blank<D: Device + Default>(medium: HardwareAddress, now: Instant) -> (OwnedNet, D) {
    let mut wire = D::default();
    let net = Net::builder(medium, super::secrets_of(7, 7))
        .tcp_capacity(1)
        .udp_capacity(4)
        .build(&mut wire, now)
        .unwrap();
    (net, wire)
}

fn below(draw: &mut u64, n: u64) -> u64 {
    *draw ^= *draw << 13;
    *draw ^= *draw >> 7;
    *draw ^= *draw << 17;
    *draw % n
}

/// Whether a bind to `own` is taken and whether a send that names it is, on a copy of `net`.
fn uses(net: &OwnedNet, own: Address, peer: Address) -> (bool, bool) {
    let mut copy = net.clone();
    let bound = match copy.bind_udp((own, 600), UDP, UdpOptions::new()) {
        Ok(_) => true,
        Err(BindError::NotLocal) => false,
        Err(e) => panic!("bind to {own:?}: {e:?}"),
    };
    let socket = copy.bind_udp(601, UDP, UdpOptions::new()).unwrap();
    let to = UdpMetadata::new(Endpoint::new(peer, 9), Some(own));
    let sent = match copy.udp_mut(&socket).send_to(b"x", to) {
        Ok(()) => true,
        Err(UdpSendError::Unaddressable) => false,
        Err(e) => panic!("send from {own:?}: {e:?}"),
    };
    (bound, sent)
}

/// `set_ip_addrs` answers Ok: the program reads the list it gave, and from the call on it can bind to and send
/// from each IPv4 address of it, and each IPv6 one on a link with no address test. It can do neither from an
/// address left out, nor from an IPv6 address that is new on a link with a test.
fn at_once<D: Device + Default>(medium: HardwareAddress) -> (u32, u32, u32) {
    let four = |n: u8| (cidr(10, 0, n, 1, 24), Address::V4([10, 0, n, 9]));
    let six = |n: u16| {
        let at = |last| Address::from(Ipv6Address::new(0x2001, 0xdb8, n, 0, 0, 0, 0, last));
        (Cidr::new(at(1), 64).unwrap(), at(9))
    };
    let pool: Vec<(Cidr, Address)> = (1..=6).map(four).chain((1..=6).map(six)).collect();
    let (mut held, mut gone, mut tested) = (0, 0, 0);
    for seed in 1..=60u64 {
        let mut draw = seed * 0x9e37_79b9;
        let (mut net, mut wire) = blank::<D>(medium, ms(0));
        let mut now = 0;
        let mut old: Vec<Cidr> = Vec::new();
        for _ in 0..60 {
            let mut list: Vec<Cidr> = Vec::new();
            for family in [0, 6] {
                let first = below(&mut draw, 6) as usize;
                for k in 0..below(&mut draw, 5) as usize {
                    list.push(pool[family + (first + k) % 6].0);
                }
            }
            net.set_ip_addrs(&list).unwrap();
            assert_eq!(net.ip_addrs(), list);
            for (own, peer) in &pool {
                let six = matches!(own.address(), Address::V6(_));
                let can = uses(&net, own.address(), *peer);
                if !list.contains(own) {
                    gone += 1;
                    assert_eq!(can, (false, false), "{own:?} was left out");
                } else if !six || medium == HardwareAddress::Ip {
                    held += 1;
                    assert_eq!(can, (true, true), "{own:?} is in the list");
                } else if !old.contains(own) {
                    tested += 1;
                    assert_eq!(can, (false, false), "{own:?} is not tested yet");
                }
            }
            old = list;
            match below(&mut draw, 6) {
                0 | 1 => {}
                2 => {
                    now += 1500;
                    net.poll(ms(now), &mut wire);
                }
                3 => {
                    now += below(&mut draw, 3) as i64;
                    net.poll(ms(now), &mut wire);
                }
                4 => {
                    now += 700;
                    let _ = net.poll_at(ms(now));
                    let _ = net.poll_ingress_single(ms(now), &mut wire);
                }
                _ => {
                    now += 1100;
                    let _ = net.poll_egress(ms(now), &mut wire);
                }
            }
        }
    }
    (held, gone, tested)
}

#[test]
fn accept_network_calls_addresses_are_the_hosts_at_once() {
    let bare = at_once::<Wire>(HardwareAddress::Ip);
    let tests = at_once::<Link>(station(1));
    println!("held, left out, not tested yet: bare IP {bare:?}, Ethernet {tests:?}");
    assert!(bare.0 > 1000 && bare.1 > 1000 && bare.2 == 0);
    assert!(tests.0 > 1000 && tests.1 > 1000 && tests.2 > 1000);
}

/// A datagram waits for a neighbour that does not answer. The program names the neighbour: `poll_at` says now,
/// and the next poll sends the datagram there with no ARP request. So it is for each datagram that waits.
#[test]
fn accept_network_calls_a_taught_neighbour_is_asked_nothing() {
    for waits in [1u8, 2] {
        let (mut net, mut wire) = blank::<Link>(station(1), ms(0));
        net.set_ip_addrs(&[cidr(10, 0, 0, 1, 24)]).unwrap();
        let sockets: Vec<_> = (0..waits)
            .map(|n| {
                net.bind_udp(700 + u16::from(n), UDP, UdpOptions::new())
                    .unwrap()
            })
            .collect();
        for (n, socket) in (0..).zip(&sockets) {
            let to = Endpoint::new(v4(9 + n), 9);
            net.udp_mut(socket).send_to(b"x", to).unwrap();
        }
        net.poll(ms(5), &mut wire);
        let arp = |wire: &Link| wire.0.tx.iter().filter(|f| f[12..14] == [8, 6]).count();
        assert_eq!(arp(&wire), usize::from(waits), "it asks");
        assert!(
            net.poll_at(ms(5)).is_none_or(|at| at > ms(5)),
            "it waits for an answer"
        );
        net.learn_neighbor(
            Ipv4Address::new(10, 0, 0, 9),
            EthernetAddress([2, 0, 0, 0, 0, 9]),
        );
        assert_eq!(net.poll_at(ms(5)), Some(ms(5)));
        wire.0.tx.clear();
        net.poll(ms(5), &mut wire);
        let sent: Vec<_> = wire.0.tx.iter().filter(|f| f[12..14] == [8, 0]).collect();
        assert_eq!(sent.len(), 1);
        assert_eq!(sent[0][..6], [2, 0, 0, 0, 0, 9]);
        assert_eq!(arp(&wire), 0);
    }
}

/// The same of a SYN that waits: `poll_at` says now, and the next poll sends it to the neighbour named.
#[test]
fn accept_network_calls_a_taught_neighbour_gets_the_waiting_syn() {
    let (mut net, mut wire) = blank::<Link>(station(1), ms(0));
    net.set_ip_addrs(&[cidr(10, 0, 0, 1, 24)]).unwrap();
    let stream = net
        .connect(Endpoint::new(v4(9), 80), 4000, TCP, TcpOptions::new())
        .unwrap();
    net.poll(ms(5), &mut wire);
    assert!(
        wire.0.tx.iter().all(|f| f[12..14] == [8, 6]),
        "it asks, and the SYN waits"
    );
    assert!(net.poll_at(ms(5)).is_none_or(|at| at > ms(5)));
    net.learn_neighbor(
        Ipv4Address::new(10, 0, 0, 9),
        EthernetAddress([2, 0, 0, 0, 0, 9]),
    );
    assert_eq!(net.poll_at(ms(5)), Some(ms(5)));
    wire.0.tx.clear();
    net.poll(ms(5), &mut wire);
    assert_eq!(wire.0.tx.len(), 1);
    assert_eq!(wire.0.tx[0][..6], [2, 0, 0, 0, 0, 9]);
    assert_eq!(wire.0.tx[0][12..14], [8, 0]);
    net.close(stream).unwrap();
}

/// The stack counts a time below zero as zero, so `poll_at` answers no later than the time asked, or 0 for one
/// below it: with a datagram that waits, and with a SYN.
#[test]
fn accept_network_calls_a_taught_neighbour_below_zero() {
    let start = [-2_000_000, -5000, -1000, -999, -5, -1, 0, 1, 999, 1000];
    for made in start {
        for later in [0, 1, 4, 999, 1000, 6000] {
            for syn in [false, true] {
                let made = Instant::from_micros(made);
                let asked = Instant::from_micros(made.total_micros() + later);
                let (mut net, mut wire) = blank::<Link>(station(1), made);
                net.set_ip_addrs(&[cidr(10, 0, 0, 1, 24)]).unwrap();
                let socket = net.bind_udp(700, UDP, UdpOptions::new()).unwrap();
                if syn {
                    let _ = net
                        .connect(Endpoint::new(v4(9), 80), 4000, TCP, TcpOptions::new())
                        .unwrap();
                } else {
                    let to = Endpoint::new(v4(9), 9);
                    net.udp_mut(&socket).send_to(b"x", to).unwrap();
                }
                net.poll(made, &mut wire);
                assert!(
                    wire.0.tx.iter().all(|f| f[12..14] == [8, 6]),
                    "it asks, and the packet waits"
                );
                net.learn_neighbor(
                    Ipv4Address::new(10, 0, 0, 9),
                    EthernetAddress([2, 0, 0, 0, 0, 9]),
                );
                let due = net.poll_at(asked).unwrap();
                println!("made {made:?}, asked {asked:?}, SYN {syn}: {due:?}");
                assert!(due <= asked.max(ms(0)), "{due:?} for {asked:?}");
            }
        }
    }
}
