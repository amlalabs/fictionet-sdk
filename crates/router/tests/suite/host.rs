//! The router as a host: echo replies, and a `Net` of its own.

use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Net, Secrets};

use super::*;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

#[test]
fn an_echo_request_to_any_of_its_addresses_is_answered() {
    let mut r = rig(&[IP, IP], vec![]);
    let request = echo_request(packet4(A, [10, 0, 1, 1], 1400, 0, 1));
    let sent = r.answers(0, &request);
    let [(0, reply)] = &sent[..] else {
        panic!("{sent:x?}");
    };
    assert_eq!((checksum(&reply[..20]), checksum(&reply[20..])), (0, 0));
    assert_eq!(reply[12..20], [10, 0, 1, 1, 10, 0, 0, 9]);
    assert_eq!(reply[20..22], [0, 0]);
    assert_eq!(reply[24..], request[24..]);

    let mut request = packet6(A6, ula(1, 1), 100, 1);
    // A Traffic Class, which the reply keeps, and a Flow Label.
    request[..4].copy_from_slice(&[0x6b, 0x91, 2, 3]);
    let request = echo_request(request);
    let sent = r.answers(0, &request);
    let [(0, reply)] = &sent[..] else {
        panic!("{sent:x?}");
    };
    assert_eq!(checksum6(&reply[8..24], &reply[24..40], &reply[40..]), 0);
    assert_eq!(reply[..4], [0x6b, 0x90, 0, 0]);
    assert_eq!(
        (&reply[8..24], &reply[24..40]),
        (&request[24..40], &request[8..24])
    );
    assert_eq!(reply[40..42], [129, 0]);
    assert_eq!(reply[44..], request[44..]);
}

#[test]
fn an_ipv6_echo_request_to_its_groups_is_answered_from_its_own_address() {
    // The Subnet-Router anycast address, all nodes and all routers.
    for to in [ula(0, 0), 0xff02 << 112 | 1, 0xff02 << 112 | 2] {
        let mut r = rig(&[IP, IP], vec![]);
        let request = echo_request(packet6(A6, to, 100, 1));
        let sent = r.answers(0, &request);
        let [(0, reply)] = &sent[..] else {
            panic!("{to:x}: {sent:x?}");
        };
        assert_eq!(checksum6(&reply[8..24], &reply[24..40], &reply[40..]), 0);
        assert_eq!(reply[8..24], ula(0, 1).to_be_bytes());
        assert_eq!(reply[24..40], A6.to_be_bytes());
        assert_eq!(reply[40..42], [129, 0]);
        assert_eq!(reply[44..], request[44..]);
    }
}

#[test]
fn an_echo_request_with_the_reserved_flag_is_answered() {
    let mut r = rig(&[IP, IP], vec![]);
    let request = echo_request(packet4(A, [10, 0, 0, 1], 100, 0x8000, 1));
    assert_eq!(r.answers(0, &request).len(), 1);
}

#[test]
fn an_echo_request_from_the_link_local_broadcast_address_is_not_answered() {
    let mut r = rig(&[IP, IP], vec![]);
    let own = [10, 0, 1, 1];
    let normal = echo_request(packet4(A, own, 60, 0, 1));
    assert_eq!(r.answers(0, &normal).len(), 1);
    let link_local = echo_request(packet4([169, 254, 0, 9], own, 60, 0, 1));
    let sent = r.answers(0, &link_local);
    let [(0, reply)] = &sent[..] else {
        panic!("{sent:x?}");
    };
    assert_eq!(reply[12..20], [10, 0, 1, 1, 169, 254, 0, 9]);
    let broadcast = echo_request(packet4([169, 254, 255, 255], own, 60, 0, 1));
    assert_eq!(r.answers(0, &broadcast), []);
    // Neither does a router with a Net hand it up or answer it.
    assert_eq!(r.router.receive(at_ms(0)), None);
    assert_eq!(r.answers(0, &broadcast), []);
    assert_eq!(r.router.receive(at_ms(0)), None);
}

#[test]
fn an_echo_request_from_an_invalid_or_broadcast_source_is_not_answered() {
    #[derive(Default)]
    struct Seen(usize);
    impl Rule for Seen {
        fn received(
            &mut self,
            _: &mut fictionet_router::Packet<'_>,
        ) -> Result<(), fictionet_router::Refusal> {
            self.0 += 1;
            Ok(())
        }
    }
    struct ToLinkLocalBroadcast([u8; 4]);
    impl Rule for ToLinkLocalBroadcast {
        fn received(
            &mut self,
            packet: &mut fictionet_router::Packet<'_>,
        ) -> Result<(), fictionet_router::Refusal> {
            let mut flow = packet.flow()?.unwrap();
            if flow.source.address == v4(self.0) {
                flow.destination.address = v4([169, 254, 255, 255]);
                packet.set_flow(flow)?;
            }
            Ok(())
        }
    }
    let all = [10, 0, 1, 255];
    let group4 = [239, 1, 2, 3];
    let group6 = 0xff0e << 112 | 9;
    let routes = vec![
        route(1, cidr(v4(all), 32), v4(all)),
        route(1, cidr(v4([224, 0, 0, 0]), 4), v4(B)),
        route(1, cidr(v6(0xff00 << 112), 8), v6(B6)),
    ];
    let mut r = rig_with(&[IP, IP], routes, Seen::default());
    let own4 = [10, 0, 1, 1];
    let own6 = ula(1, 1);
    for (n, request) in [
        echo_request(packet4(all, own4, 60, 0, 1)),
        echo_request(packet4(group4, own4, 60, 0, 1)),
        echo_request(packet4([0; 4], own4, 60, 0, 1)),
        echo_request(packet4([169, 254, 255, 255], own4, 60, 0, 1)),
        echo_request(packet6(group6, own6, 100, 1)),
        echo_request(packet6(0, own6, 100, 1)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(r.answers(0, &request), []);
        // No reply is constructed or shown to the rule.
        assert_eq!(r.router.rule().0, n + 1);
    }
    // Nor can a rule redirect a reply to the link-local broadcast address.
    let mut r = rig_with(&[IP, IP], vec![], ToLinkLocalBroadcast(own4));
    let normal = echo_request(packet4(A, own4, 60, 0, 1));
    assert_eq!(r.answers(0, &normal), []);
}

#[test]
fn without_a_net_what_is_for_the_router_takes_no_room() {
    let mut r = rig(&[IP, IP], vec![]);
    for _ in 0..20 {
        assert_eq!(r.answers(0, &packet4(A, [10, 0, 0, 1], 60, 0, 9)), []);
    }
    let counts = r.router.counts(0).unwrap();
    assert_eq!((counts.no_port, counts.full), (20, 0));
}

/// Has the router send `p` as if its `Net` did.
fn sends(r: &mut Rig, p: &[u8]) {
    r.router
        .transmit(at_ms(0), p.len())
        .unwrap()
        .copy_from_slice(p);
    r.router.send();
}

#[test]
fn a_net_gets_each_packet_once() {
    let mut r = rig(&[IP, IP], vec![]);
    assert_eq!(r.router.receive(at_ms(0)), None);
    let [first, second] = [60, 61].map(|len| packet4(A, [10, 0, 0, 1], len, 0, 9));
    r.answers(0, &first);
    assert_eq!(r.router.receive(at_ms(0)), Some(&first[..]));
    // What comes in before the first is released is not lost with it.
    r.answers(0, &second);
    r.router.release();
    assert_eq!(r.router.receive(at_ms(0)), Some(&second[..]));
    assert_eq!(r.router.receive(at_ms(0)), None);
}

#[test]
fn what_follows_a_packet_of_the_net_is_left_out() {
    let mut r = rig(&[IP, IP], vec![]);
    let whole = [
        packet4([10, 0, 1, 1], B, 1000, 0x4000, 9),
        packet6(ula(1, 1), B6, 1000, 9),
    ];
    for p in whole {
        let mut longer = p.clone();
        longer.resize(1500, 0);
        sends(&mut r, &longer);
        assert_eq!(r.poll(0), [(1, p)]);
    }
}

#[test]
fn errors_to_the_net_are_limited_in_rate_too() {
    let mut r = rig(&[IP, IP], vec![]);
    assert_eq!(r.router.receive(at_ms(0)), None);
    let nowhere = packet4([10, 0, 0, 1], [192, 0, 2, 1], 60, 0, 9);
    let mut errors = 0;
    for _ in 0..100 {
        sends(&mut r, &nowhere);
        errors += usize::from(r.router.receive(at_ms(0)).is_some());
        r.router.release();
    }
    assert_eq!(errors, 10);
}

pub const fn secrets(n: u8) -> Secrets {
    Secrets {
        tcp_sequence_numbers: [n; 32],
        tcp_ports: [n; 32],
        udp_ports: [n; 32],
        ipv4_identifications: [n; 32],
        neighbor_times: [n; 32],
        duplicate_address_nonces: [n + 100; 32],
    }
}

#[test]
fn a_net_on_the_router_takes_connections_through_every_port() {
    let mut now = 0;
    let mut r = rig(&[IP, IP], vec![]);
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1))
        .tcp_capacity(4)
        .build(&mut r.router, at_ms(0))
        .unwrap();
    r.router.attach(&mut net).unwrap();
    let mut listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    net.poll(at_ms(now), &mut r.router);

    // A machine on port 1 connects to the router's address on port 0.
    let mut cable = Wire::new(Medium::Ip, 1500);
    let mut far = Net::builder(HardwareAddress::Ip, secrets(2))
        .tcp_capacity(4)
        .build(&mut cable, at_ms(0))
        .unwrap();
    far.set_ip_addrs(&[cidr(v4(B), 24)]).unwrap();
    far.set_routes(&[Route::new_ipv4_gateway([10, 0, 1, 1].into())])
        .unwrap();
    let _stream = far
        .connect(
            (v4([10, 0, 0, 1]), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let mut accepted = None;
    while accepted.is_none() {
        far.poll(at_ms(now), &mut cable);
        r.wire(1).received.extend(cable.sent.drain(..));
        r.router.poll(at_ms(now));
        net.poll(at_ms(now), &mut r.router);
        accepted = net.accept(&mut listener).unwrap();
        r.router.poll(at_ms(now));
        cable.received.extend(r.wire(1).sent.drain(..));
        now += 1;
        assert!(now < 1000, "no connection");
    }
}

#[test]
fn the_net_hears_a_routers_own_address_when_it_asks_an_anycast_one() {
    let mut r = rig(&[IP, IP], vec![]);
    assert_eq!(r.router.receive(at_ms(0)), None);
    let request = echo_request(packet6(ula(0, 1), ula(1, 0), 100, 64));
    sends(&mut r, &request);
    let reply = r.router.receive(at_ms(0)).unwrap().to_vec();
    assert_eq!(reply[40..42], [129, 0]);
    assert_eq!(reply[8..24], ula(0, 1).to_be_bytes());
}

#[test]
fn errors_about_what_the_net_sends_come_back_to_it() {
    // The Net's link takes 1500 octets and port 1 only 576.
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    assert!(r.router.receive(at_ms(0)).is_none());
    let p = packet4([10, 0, 0, 1], B, 1000, 0x4000, 64);
    r.router
        .transmit(at_ms(0), p.len())
        .unwrap()
        .copy_from_slice(&p);
    Device::send(&mut r.router);
    assert_eq!(r.poll(0), []);
    let error = r.router.receive(at_ms(0)).unwrap().to_vec();
    r.router.release();
    assert_eq!(error[20..22], [3, 4]);
    assert_eq!(error[26..28], 576u16.to_be_bytes());
    assert!(r.router.receive(at_ms(0)).is_none());
    // What may go goes as the Net wrote it, its hops included.
    let p = packet4([10, 0, 0, 1], B, 500, 0x4000, 64);
    r.router
        .transmit(at_ms(0), p.len())
        .unwrap()
        .copy_from_slice(&p);
    Device::send(&mut r.router);
    assert_eq!(r.poll(0), [(1, p)]);
}

#[test]
fn a_refused_length_leaves_nothing_to_send() {
    let mut r = rig(&[IP, IP], vec![]);
    let stranger = packet4(A, B, 60, 0, 9);
    assert_eq!(r.answers(0, &stranger).len(), 1);
    // The slot the packet had is lent, then a longer packet is refused.
    assert!(r.router.transmit(at_ms(0), 60).is_some());
    assert!(r.router.transmit(at_ms(0), 1501).is_none());
    r.router.send();
    assert_eq!(r.answers(0, &[]), []);
}
