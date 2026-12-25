//! `Net::learn_neighbour4` while lookups hold all eight places of the ARP
//! table: a lookup has its place once its request is written, not before. And
//! what becomes of a lookup that waits for the device.

use std::collections::VecDeque;

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{SendRefusal, UdpError};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet};

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const NINTH_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const NINTH: u8 = 9;
/// The last octet of the first host looked up.
const FIRST: u8 = 100;
/// Room for every frame.
const ALL: usize = usize::MAX;

/// An Ethernet device that takes `room` more frames, keeps the ones sent,
/// and gives the stack the frames in `rx`.
struct Port {
    room: usize,
    rx: VecDeque<Vec<u8>>,
    held: Vec<u8>,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.held = self.rx.pop_front()?;
        Some(&self.held)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        if self.room != ALL {
            self.room -= 1;
        }
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

const fn t(ms: i64) -> Instant {
    Instant::from_millis(ms)
}

const fn on_link(host: u8) -> IpAddress {
    IpAddress::v4(10, 0, 0, host)
}

/// The last octet of the address an ARP request asks for.
fn asked_for(frame: &[u8]) -> Option<u8> {
    (frame.len() >= 42 && frame[12..14] == [0x08, 0x06] && frame[20..22] == [0, 1])
        .then(|| frame[41])
}

/// The reply of the host 10.0.0.`host`, at the link address `mac`.
fn reply(host: u8, mac: [u8; 6]) -> Vec<u8> {
    let mut frame = [&MAC[..], &mac, &[8, 6, 0, 1, 8, 0, 6, 4, 0, 2], &mac].concat();
    frame.extend([10, 0, 0, host]);
    frame.extend(MAC);
    frame.extend([10, 0, 0, 1]);
    frame.resize(60, 0);
    frame
}

/// Whether `frame` carries `payload` to the link address `mac`.
fn carries(frame: &[u8], payload: &[u8], mac: [u8; 6]) -> bool {
    frame[..6] == mac && frame.windows(payload.len()).any(|w| w == payload)
}

/// `lookups` sockets each send to an on-link host of its own that has not
/// answered, in one poll at 10 ms on a device that takes `room` frames; then
/// `learn_neighbour4` names a ninth host, a datagram for it is queued, and the
/// device has room again. Answers the hosts asked for. The ninth host's
/// socket has the turn after the first lookup's, so no later lookup takes
/// the learned place first.
fn learn_a_ninth(port: &mut Port, room: usize, lookups: u8) -> (OwnedNet, Vec<u8>) {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(super::net_config_of(hardware, 1346, 1))
        .limits(Limits::new().udp(10, 4, 2048))
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(on_link(1), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), port);
    }
    port.sent.clear();
    port.room = room;
    let mut ninth = None;
    for n in 0..lookups {
        if n == 1 {
            ninth = Some(net.bind_udp(42_000).unwrap());
        }
        let socket = net.bind_udp(41_000 + u16::from(n)).unwrap();
        net.udp_mut(&socket)
            .send_to(b"anyone", IpEndpoint::new(on_link(FIRST + n), 9))
            .unwrap();
    }
    net.poll(t(10), port);
    let asked: Vec<u8> = port.sent.iter().filter_map(|f| asked_for(f)).collect();
    assert_eq!(asked.len(), port.sent.len(), "only ARP requests left");
    net.learn_neighbour4([10, 0, 0, NINTH].into(), EthernetAddress(NINTH_MAC));
    port.sent.clear();
    port.room = ALL;
    net.udp_mut(&ninth.unwrap())
        .send_to(b"to-ninth", IpEndpoint::new(on_link(NINTH), 9))
        .unwrap();
    (net, asked)
}

const fn port() -> Port {
    Port {
        room: ALL,
        rx: VecDeque::new(),
        held: Vec::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    }
}

/// How many ARP requests the device had taken when the ninth host was named,
/// and whether the table took it: a datagram to it then leaves to the link
/// address given, with no request for it.
fn learned(room: usize, lookups: u8) -> (usize, bool) {
    let mut port = port();
    let (mut net, asked) = learn_a_ninth(&mut port, room, lookups);
    net.poll(t(10), &mut port);
    let learned = port.sent.iter().any(|f| carries(f, b"to-ninth", NINTH_MAC));
    let ninth_asked = port.sent.iter().any(|f| asked_for(f) == Some(NINTH));
    assert!(!ninth_asked, "no request for the ninth host");
    (asked.len(), learned)
}

/// With no request written one lookup starts and the ninth host is learned;
/// with seven lookups it is learned; with eight requests written it is not.
#[test]
fn a_neighbour_is_learned_with_a_place_free_and_not_with_every_request_written() {
    assert_eq!(learned(0, 8), (0, true));
    assert_eq!(learned(ALL, 7), (7, true));
    assert_eq!(learned(6, 7), (6, true));
    assert_eq!(learned(ALL, 8), (8, false));
}

/// The device takes seven frames of the poll: seven lookups have a place,
/// and the eighth, whose request is not written, has none.
#[test]
fn a_neighbour_is_learned_in_the_place_of_a_lookup_whose_request_was_not_written() {
    assert_eq!(learned(7, 8), (7, true));
}

/// The lookup that had no place yet is made at the next poll the network
/// asks for. Once every host has answered, every datagram arrives.
#[test]
fn a_lookup_that_had_no_place_yet_is_still_made() {
    let mut port = port();
    let (mut net, asked) = learn_a_ninth(&mut port, 7, 8);
    let late: Vec<u8> = (FIRST..FIRST + 8).filter(|h| !asked.contains(h)).collect();
    assert_eq!(late.len(), 1, "one request was not written");

    let mut at = t(10);
    let mut sent = Vec::new();
    for poll in 0.. {
        assert!(poll < 100, "{poll} polls by {at:?}");
        let Some(then) = net.poll_at(at) else { break };
        if then > t(900) {
            break;
        }
        at = at.max(then);
        net.poll(at, &mut port);
        sent.append(&mut port.sent);
    }
    let requests: Vec<u8> = sent.iter().filter_map(|f| asked_for(f)).collect();
    assert_eq!(requests, late, "the request goes, once, by {at:?}");

    for host in FIRST..FIRST + 8 {
        port.rx.push_back(reply(host, [2, 0, 0, 0, 1, host]));
    }
    for ms in 900..910 {
        net.poll(t(ms), &mut port);
    }
    sent.append(&mut port.sent);
    let to = |payload: &[u8], mac| sent.iter().filter(|f| carries(f, payload, mac)).count();
    for host in FIRST..FIRST + 8 {
        assert_eq!(to(b"anyone", [2, 0, 0, 0, 1, host]), 1, "to host {host}");
    }
    assert_eq!(to(b"to-ninth", NINTH_MAC), 1, "to the ninth host");
}

/// `n` sockets have each a datagram for a host of its own at 10 ms, on a
/// device that takes no frame.
fn waiting(port: &mut Port, n: u8) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(super::net_config_of(hardware, 1346, 1))
        .limits(Limits::new().udp(12, 4, 2048))
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(on_link(1), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), port);
    }
    port.sent.clear();
    port.room = 0;
    for k in 0..n {
        let socket = net.bind_udp(41_000 + u16::from(k)).unwrap();
        net.udp_mut(&socket)
            .send_to(b"anyone", IpEndpoint::new(on_link(FIRST + k), 9))
            .unwrap();
    }
    net.poll(t(10), port);
    net
}

/// The hosts asked for at `ms`, polled while the network asks for that time.
fn asked_at(net: &mut OwnedNet, port: &mut Port, ms: i64) -> Vec<u8> {
    for _ in 0..50 {
        net.poll(t(ms), port);
        if net.poll_at(t(ms)).is_none_or(|then| then > t(ms)) {
            break;
        }
    }
    port.sent.drain(..).filter_map(|f| asked_for(&f)).collect()
}

/// While the device takes no frame the network asks to be polled again.
/// Once it does, every host is asked for, one after another, and once.
#[test]
fn every_lookup_goes_after_the_device_was_full_for_a_while() {
    let mut port = port();
    let mut net = waiting(&mut port, 8);
    for ms in (10..2000).step_by(10) {
        net.poll(t(ms), &mut port);
        let then = net.poll_at(t(ms));
        assert!(then.is_some_and(|then| then <= t(ms + 1)), "{then:?}");
    }
    let mut asked = Vec::new();
    for ms in 2000..2010 {
        port.room = 1;
        asked.extend(asked_at(&mut net, &mut port, ms));
    }
    asked.sort_unstable();
    assert_eq!(asked, (FIRST..FIRST + 8).collect::<Vec<_>>());
}

/// The host whose request waits for the device is named by the program: its
/// datagram goes to the link address given, with no request.
#[test]
fn a_host_named_while_its_request_waits_is_not_asked_for() {
    let mut port = port();
    let mut net = waiting(&mut port, 1);
    net.learn_neighbour4([10, 0, 0, FIRST].into(), EthernetAddress(NINTH_MAC));
    port.room = ALL;
    net.poll(t(10), &mut port);
    let sent = &port.sent;
    assert_eq!(sent.len(), 1, "one frame");
    assert!(carries(&sent[0], b"anyone", NINTH_MAC));
}

/// The address whose request waits for the device becomes a broadcast
/// address: it is not asked for, and the datagram goes to every host.
#[test]
fn an_address_that_becomes_a_broadcast_while_its_request_waits_is_not_asked_for() {
    let mut port = port();
    let mut net = waiting(&mut port, 4);
    let addresses = [
        IpCidr::new(on_link(1), 24).unwrap(),
        IpCidr::new(on_link(97), 29).unwrap(),
    ];
    // 10.0.0.103 is the broadcast address of 10.0.0.96/29.
    let socket = net.bind_udp(42_000).unwrap();
    net.udp_mut(&socket)
        .send_to(b"to-103", IpEndpoint::new(on_link(103), 9))
        .unwrap();
    net.set_ip_addrs(&addresses).unwrap();
    port.room = ALL;
    let mut asked = Vec::new();
    for ms in 10..20 {
        asked.extend(asked_at(&mut net, &mut port, ms));
    }
    asked.retain(|host| (FIRST..FIRST + 8).contains(host));
    asked.sort_unstable();
    assert_eq!(asked, [100, 101, 102]);
}

/// The host loses its address while a request waits for the device: nothing
/// is asked for until it has one again.
#[test]
fn a_waiting_request_is_not_sent_without_an_address() {
    let mut port = port();
    let mut net = waiting(&mut port, 2);
    net.set_ip_addrs(&[]).unwrap();
    port.room = ALL;
    for ms in 10..20 {
        assert_eq!(asked_at(&mut net, &mut port, ms), [] as [u8; 0]);
    }
}

#[test]
fn a_teaching_after_displacement_reuses_its_failed_arp_slot() {
    let mut port = port();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(super::net_config_of(hardware, 1346, 1))
        .limits(Limits::new().udp(1, 4, 2048))
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(on_link(1), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), &mut port);
    }
    let socket = net.bind_udp(41_000).unwrap();
    let x = [10, 0, 0, NINTH];
    let destination = IpEndpoint::new(on_link(NINTH), 9);
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"will-fail", destination)
        .unwrap();
    for ms in [10, 1010, 2010, 3010, 3011] {
        net.poll(t(ms), &mut port);
    }
    let requests: Vec<_> = port.sent.iter().filter_map(|f| asked_for(f)).collect();
    assert_eq!(requests, [NINTH; 3]);
    assert!(net.udp_mut(&socket).take_error().unwrap().is_some());

    net.learn_neighbour4(x.into(), EthernetAddress(NINTH_MAC));
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"first-teaching", destination)
        .unwrap();
    net.poll(t(3012), &mut port);
    assert!(
        port.sent
            .iter()
            .any(|frame| carries(frame, b"first-teaching", NINTH_MAC))
    );

    for offset in 0..7 {
        let host = FIRST + offset;
        let at = 3020 + i64::from(offset) * 3;
        let link = [2, 0, 0, 0, 1, host];
        port.sent.clear();
        net.udp_mut(&socket)
            .send_to(b"local-lookup", IpEndpoint::new(on_link(host), 9))
            .unwrap();
        net.poll(t(at), &mut port);
        assert!(port.sent.iter().any(|frame| asked_for(frame) == Some(host)));
        port.sent.clear();
        net.learn_neighbour4([10, 0, 0, host].into(), EthernetAddress(link));
        net.poll(t(at + 1), &mut port);
        assert!(
            port.sent
                .iter()
                .any(|frame| carries(frame, b"local-lookup", link))
        );
    }

    net.poll(t(4100), &mut port);
    let new_link = [2, 0, 0, 0, 2, NINTH];
    net.learn_neighbour4(x.into(), EthernetAddress(new_link));
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"after-teaching", destination)
        .unwrap();
    net.poll(t(4100), &mut port);
    assert!(
        !port
            .sent
            .iter()
            .any(|frame| asked_for(frame) == Some(NINTH))
    );
    assert!(
        port.sent
            .iter()
            .any(|frame| carries(frame, b"after-teaching", new_link))
    );
}

#[test]
fn a_new_request_can_follow_a_learned_pair_that_left_during_its_old_hold() {
    let mut port = port();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(super::net_config_of(hardware, 1346, 1))
        .limits(Limits::new().udp(1, 4, 2048))
        .build(&mut port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(on_link(1), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), &mut port);
    }
    let socket = net.bind_udp(41_000).unwrap();
    let x = [10, 0, 0, NINTH];
    let destination = IpEndpoint::new(on_link(NINTH), 9);
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"will-fail", destination)
        .unwrap();
    for ms in [10, 1010, 2010, 3010, 3011] {
        net.poll(t(ms), &mut port);
    }
    let requests: Vec<_> = port.sent.iter().filter_map(|f| asked_for(f)).collect();
    assert_eq!(requests, [NINTH; 3]);
    println!("X {NINTH} requested at 10, 1010 and 2010 ms; failure observed by 3011 ms");
    assert!(net.udp_mut(&socket).take_error().unwrap().is_some());

    net.learn_neighbour4(x.into(), EthernetAddress(NINTH_MAC));
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"first-teaching", destination)
        .unwrap();
    net.poll(t(3012), &mut port);
    assert!(
        port.sent
            .iter()
            .any(|frame| carries(frame, b"first-teaching", NINTH_MAC))
    );

    println!("3012 ms: X payload used the taught MAC");
    for offset in 0..8 {
        let host = FIRST + offset;
        let at = 3020 + i64::from(offset) * 3;
        let link = [2, 0, 0, 0, 1, host];
        port.sent.clear();
        net.udp_mut(&socket)
            .send_to(b"local-lookup", IpEndpoint::new(on_link(host), 9))
            .unwrap();
        net.poll(t(at), &mut port);
        assert!(port.sent.iter().any(|frame| asked_for(frame) == Some(host)));
        println!("{at} ms: own request for host {host}");
        port.sent.clear();
        net.learn_neighbour4([10, 0, 0, host].into(), EthernetAddress(link));
        net.poll(t(at + 1), &mut port);
        assert!(
            port.sent
                .iter()
                .any(|frame| carries(frame, b"local-lookup", link))
        );
    }

    net.poll(t(4100), &mut port);
    port.sent.clear();
    net.udp_mut(&socket)
        .send_to(b"after-displacement", destination)
        .unwrap();
    net.poll(t(4100), &mut port);
    let asked: Vec<_> = port
        .sent
        .iter()
        .filter_map(|frame| asked_for(frame))
        .collect();
    let payload = port
        .sent
        .iter()
        .any(|frame| carries(frame, b"after-displacement", NINTH_MAC));
    println!("4100 ms: ARP requests {asked:?}; payload to X's taught MAC: {payload}");
    assert_eq!(asked, [NINTH]);
    assert!(!payload);
    assert_eq!(net.udp_mut(&socket).take_error().unwrap(), None);

    for ms in [5100, 6100] {
        port.sent.clear();
        net.poll(t(ms), &mut port);
        let asked: Vec<_> = port
            .sent
            .iter()
            .filter_map(|frame| asked_for(frame))
            .collect();
        println!("{ms} ms: ARP requests {asked:?}");
        assert_eq!(asked, [NINTH]);
        assert_eq!(net.udp_mut(&socket).take_error().unwrap(), None);
    }

    port.sent.clear();
    net.poll(t(7100), &mut port);
    let error = net.udp_mut(&socket).take_error().unwrap();
    println!("7100 ms: UDP error {error:?}");
    assert_eq!(error, Some(UdpError::Refused(SendRefusal::LocalNetwork)));
    assert_eq!(net.udp_mut(&socket).take_error().unwrap(), None);
    assert!(
        !port
            .sent
            .iter()
            .any(|frame| asked_for(frame) == Some(NINTH))
    );
}
