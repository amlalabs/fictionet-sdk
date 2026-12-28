//! What a poll answers and leaves behind: one that hands a socket a report,
//! or takes a datagram back from its queue, does not answer `None`, and a
//! refusal is at its socket when the poll returns.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr};
use fictionet_net::error::SendError;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{State, TcpOptions};
use fictionet_net::socket::{Endpoint, LocalPort};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::{Limits, Net, OwnedNet, UdpMetadata};
use fictionet_net::{PollIngressSingleResult, PollResult};

/// An Ethernet device that takes `room` more frames, keeps the ones sent,
/// and gives the stack the frames in `rx`.
struct Port {
    room: usize,
    refused: usize,
    rx: VecDeque<Vec<u8>>,
    held: Vec<u8>,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

/// Room for every frame.
const ALL: usize = usize::MAX;

impl Port {
    fn new() -> Self {
        Self {
            room: ALL,
            refused: 0,
            rx: VecDeque::new(),
            held: Vec::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        }
    }
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.held = self.rx.pop_front()?;
        Some(&self.held)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            self.refused += 1;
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

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const PEER: Ipv4Address = Ipv4Address::new(10, 0, 0, 2);
/// The entries of a UDP send queue here, and the octets of each datagram.
const ENTRIES: usize = 4;
const OCTETS: usize = 8;

fn t(ms: i64) -> Instant {
    Instant::from_millis(ms)
}

/// 10.0.0.`mac[5]`/24 on `port`, polled a few times, with nothing sent kept.
fn host(port: &mut Port, mac: [u8; 6], limits: Limits) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(mac[5]), 1), limits)
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, mac[5]]), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), port);
    }
    port.sent.clear();
    net
}

/// A host of `rows` TCP rows just after the poll that gave its connection to
/// a silent peer up, with that poll's time and answer.
fn at_the_give_up(
    rows: usize,
) -> (
    OwnedNet,
    Port,
    fictionet_net::TcpStream,
    Instant,
    PollResult,
) {
    let mut port = Port::new();
    let mut net = host(
        &mut port,
        MAC,
        Limits::new()
            .tcp_sockets(rows)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048),
    );
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let c = net
        .connect(Endpoint::new(PEER.into(), 80), LocalPort::Any)
        .unwrap();
    let mut now = t(10);
    loop {
        let answer = net.poll(now, &mut port);
        if net.tcp(&c).status().unwrap().state == State::Closed {
            println!("rows={rows}: given up at {now:?}, that poll answered {answer:?}");
            return (net, port, c, now, answer);
        }
        now = net
            .poll_at(now)
            .unwrap()
            .max(now + Duration::from_millis(1));
    }
}

/// The answers of the polls from the one in which a connection to a
/// silent peer is given up, and the answer of a poll after an unrelated
/// `learn_neighbour4` once the stack is quiet.
fn given_up(rows: usize) -> (Vec<PollResult>, PollResult, PollResult) {
    let (mut net, mut port, c, now, answer) = at_the_give_up(rows);
    let mut answers = vec![answer];
    for _ in 0..3 {
        answers.push(net.poll(now, &mut port));
    }
    assert_eq!(net.tcp_mut(&c).take_error().unwrap(), None);
    net.learn_neighbour4(Ipv4Address::new(10, 0, 0, 77), EthernetAddress(PEER_MAC));
    let after_learn = net.poll(now, &mut port);
    net.learn_neighbour4(Ipv4Address::new(10, 0, 0, 78), EthernetAddress(PEER_MAC));
    let after_another = net.poll(now, &mut port);
    println!(
        "rows={rows}: polls from the one that gave up: {answers:?}; after a learn_neighbour4: {after_learn:?}; after another: {after_another:?}"
    );
    (answers, after_learn, after_another)
}

/// TCP gives a connection up at its timeout (no segment arrives). The poll
/// in which it does hands the report up and does not answer `None`, with one
/// TCP row as with two; the polls after it do, and so does a later poll
/// after an unrelated `learn_neighbour4`: the end is told once.
#[test]
fn the_poll_that_gives_a_connection_up_says_a_socket_changed_and_no_later_poll_does() {
    const TOLD_ONCE: [PollResult; 4] = [
        PollResult::SocketStateChanged,
        PollResult::None,
        PollResult::None,
        PollResult::None,
    ];
    let (two, after_learn, _) = given_up(2);
    assert_eq!(two, TOLD_ONCE, "two rows");
    assert_eq!(
        after_learn,
        PollResult::None,
        "control: a learn_neighbour4 alone changes no socket"
    );
    let (one, after_learn, after_another) = given_up(1);
    assert_eq!(
        after_another,
        PollResult::None,
        "control: a learn_neighbour4 alone changes no socket"
    );
    assert_eq!(
        one, TOLD_ONCE,
        "one row; a poll after an unrelated learn_neighbour4 answered {after_learn:?}"
    );
}

/// A host of two TCP rows with a connection to a peer that is silent once
/// the handshake is done.
fn connected() -> (OwnedNet, Port, fictionet_net::TcpStream) {
    let (mut ours, mut theirs) = (Port::new(), Port::new());
    let limits = || {
        Limits::new()
            .tcp_sockets(2)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048)
    };
    let mut net = host(&mut ours, MAC, limits());
    let mut peer = host(&mut theirs, PEER_MAC, limits());
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let _listener = peer.listen(80).unwrap();
    let first = net
        .connect(Endpoint::new(PEER.into(), 80), LocalPort::Any)
        .unwrap();
    for _ in 0..4 {
        net.poll(t(10), &mut ours);
        theirs.rx.extend(ours.sent.drain(..));
        peer.poll(t(10), &mut theirs);
        ours.rx.extend(theirs.sent.drain(..));
    }
    assert_eq!(
        net.tcp(&first).status().unwrap().state,
        State::Established,
        "control: the handshake is done"
    );
    (net, ours, first)
}

/// A connection is given up while the program has closed another whose FIN
/// the peer never acknowledges: the end of the poll that gives it up looks
/// for closed sockets that are over, and pulls the report there. A poll
/// from that one on says a socket changed.
#[test]
fn a_report_pulled_while_a_closed_socket_is_leaving_says_a_socket_changed() {
    a_report_pulled_while_leaving(OwnedNet::poll);
}

/// The same with `poll_egress`, whose end looks for the closed sockets too.
#[test]
fn a_report_pulled_by_poll_egress_while_a_closed_socket_is_leaving_says_a_socket_changed() {
    a_report_pulled_while_leaving(OwnedNet::poll_egress);
}

fn a_report_pulled_while_leaving(poll: fn(&mut OwnedNet, Instant, &mut Port) -> PollResult) {
    let (mut net, mut ours, first) = connected();
    // From here on the peer is silent.
    net.close(first).unwrap();
    let second = net
        .connect_with(
            Endpoint::new(PEER.into(), 81),
            LocalPort::Any,
            TcpOptions::new().timeout(Some(Duration::from_millis(1500))),
        )
        .unwrap();
    let mut now = t(20);
    let mut answers = Vec::new();
    loop {
        ours.sent.clear();
        let answer = poll(&mut net, now, &mut ours);
        if net.tcp(&second).status().unwrap().state == State::Closed {
            answers.push(answer);
            break;
        }
        now = net
            .poll_at(now)
            .unwrap()
            .max(now + Duration::from_millis(1));
    }
    assert!(
        ours.sent.is_empty(),
        "control: no segment left in the poll that gave the connection up"
    );
    for _ in 0..3 {
        answers.push(poll(&mut net, now, &mut ours));
    }
    assert!(
        answers.contains(&PollResult::SocketStateChanged),
        "every poll from the one that gave the connection up at {now:?} answered None"
    );
}

fn sum16(data: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in data.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], *pair.get(1).unwrap_or(&0)]));
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An echo request from 10.0.0.`from` to the host, in its frame.
fn echo_request(from: u8) -> Vec<u8> {
    let mut icmp = [8, 0, 0, 0, 0, 7, 0, 1, b'e', b'c', b'h', b'o'];
    let sum = sum16(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip = [
        0x45, 0, 0, 32, 0, 1, 0, 0, 64, 1, 0, 0, 10, 0, 0, from, 10, 0, 0, 1,
    ];
    let sum = sum16(&ip);
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    let mut frame = Vec::new();
    frame.extend_from_slice(&MAC);
    frame.extend_from_slice(&[2, 0, 0, 0, 0, from]);
    frame.extend_from_slice(&[0x08, 0x00]);
    frame.extend_from_slice(&ip);
    frame.extend_from_slice(&icmp);
    frame
}

/// A host with one UDP socket whose queue is full. The first datagram goes
/// to an on-link host that answers no ARP; an echo request from another
/// silent host leaves IP a reply that waits too, and both lookups get their
/// three requests. Then three datagrams to a known host queue behind the
/// first. At 5114 ms both lookups have failed and two more echo requests are
/// in the device.
fn a_lookup_about_to_fail() -> (OwnedNet, Port, fictionet_net::UdpSocket) {
    let mut port = Port::new();
    let mut net = host(
        &mut port,
        MAC,
        Limits::new()
            .udp_sockets(1)
            .udp_datagrams(ENTRIES)
            .udp_queue_bytes(4096),
    );
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let socket = net.bind_udp(1000).unwrap();
    let queue = |net: &mut OwnedNet, id: u8, to: u8| {
        let to = Endpoint::new(Address::V4([10, 0, 0, to]), 9);
        net.udp_mut(&socket)
            .send_to(&[b'a' + id; OCTETS], to)
            .unwrap();
    };
    queue(&mut net, 0, 51);
    port.rx.push_back(echo_request(70));
    for ms in [861, 2462, 3613] {
        net.poll(t(ms), &mut port);
        assert_eq!(
            port.sent.len(),
            2,
            "control: one ARP request for each silent host"
        );
        port.sent.clear();
    }
    assert_eq!(net.udp_mut(&socket).take_error().unwrap(), None);
    for id in 1..ENTRIES as u8 {
        queue(&mut net, id, 2);
    }
    let status = net.udp(&socket).status().unwrap();
    assert_eq!(
        (status.send_queue, status.can_send),
        (ENTRIES * OCTETS, false),
        "control: all four wait"
    );
    port.rx.push_back(echo_request(70));
    port.rx.push_back(echo_request(2));
    (net, port, socket)
}

/// The link refuses the datagram whose lookup failed, UDP drops it, and
/// then the device takes no frame. The status counts a datagram until it
/// left in a frame or its refusal is at the socket.
#[test]
fn udp_status_counts_a_datagram_until_it_left_or_its_refusal_is_handed_up() {
    let (mut net, mut port, socket) = a_lookup_about_to_fail();
    port.room = 0;
    net.poll(t(5114), &mut port);
    assert_eq!(
        (port.sent.len(), port.refused),
        (0, 1),
        "control: no frame left, one was refused"
    );
    let status = net.udp(&socket).status().unwrap();
    let error = net.udp_mut(&socket).take_error().unwrap();
    let not_ended = ENTRIES - usize::from(error.is_some());
    assert_eq!(
        (status.send_queue, status.can_send),
        (not_ended * OCTETS, not_ended < ENTRIES),
        "the status left out a datagram that neither went nor was reported"
    );
}

/// The same with a device that takes some frames of the poll and then no
/// more: whatever frame it refuses, the refusal is at the socket when the
/// poll returns, and the next poll finds nothing to hand up.
#[test]
fn a_refusal_is_at_its_socket_when_the_poll_returns_whatever_frame_the_device_refuses() {
    for room in 0..6 {
        let (mut net, mut port, socket) = a_lookup_about_to_fail();
        port.room = room;
        let answer = net.poll(t(5114), &mut port);
        assert_eq!(answer, PollResult::SocketStateChanged, "room {room}");
        assert!(
            net.udp_mut(&socket).take_error().unwrap().is_some(),
            "room {room}: the poll returned with the refusal held back"
        );
    }
}

/// A poll that hands a send error to its socket, and neither sends nor
/// takes a frame, does not answer `None`.
#[test]
fn a_poll_that_hands_a_send_error_to_its_socket_says_a_socket_changed() {
    let (mut net, mut port, socket) = a_lookup_about_to_fail();
    port.room = 0;
    for _ in 0..3 {
        let answer = net.poll(t(5114), &mut port);
        if net.udp_mut(&socket).take_error().unwrap().is_some() {
            assert_eq!(
                answer,
                PollResult::SocketStateChanged,
                "a send error reached its socket in a poll that answered None"
            );
            return;
        }
    }
    panic!("control: the refusal reached the socket");
}

/// UDP refuses in a poll the datagram that waits to go from 0.0.0.0 when the
/// socket's permission for it has ended. The datagram is in the queue until
/// that poll, no frame carries it, and the poll says a socket changed.
#[test]
fn a_poll_that_refuses_a_queued_datagram_says_a_socket_changed() {
    let mut port = Port::new();
    let hardware = HardwareAddress::Ethernet(EthernetAddress(MAC));
    let mut net = Net::builder(
        hardware,
        super::secrets_of(1, 1),
        Limits::new()
            .udp_sockets(1)
            .udp_datagrams(ENTRIES)
            .udp_queue_bytes(4096),
    )
    .acquiring()
    .build(&mut port, Instant::ZERO)
    .unwrap();
    net.poll(t(0), &mut port);
    port.sent.clear();
    let socket = net.bind_udp(68).unwrap();
    let socket = net.start_bootstrap(socket).unwrap();
    net.send_broadcast(&socket, 67, b"DISCOVER").unwrap();
    let socket = net.end_bootstrap(socket).unwrap();
    let before = net.udp(&socket).status().unwrap().send_queue;
    let answer = net.poll(t(10), &mut port);
    let after = net.udp(&socket).status().unwrap().send_queue;
    assert_eq!(
        (before, after, port.sent.len()),
        (OCTETS, 0, 0),
        "control: refused in the poll, and no frame went"
    );
    assert_eq!(
        answer,
        PollResult::SocketStateChanged,
        "UDP refused a datagram and the poll answered None"
    );
}

/// UDP refuses a queued datagram when the host gives up its source address,
/// in the call that gives it up. No frame carries the datagram, and the next
/// poll says a socket changed.
#[test]
fn a_poll_after_set_ip_addrs_refused_a_queued_datagram_says_a_socket_changed() {
    let mut port = Port::new();
    let mut net = host(
        &mut port,
        MAC,
        Limits::new()
            .udp_sockets(1)
            .udp_datagrams(ENTRIES)
            .udp_queue_bytes(4096),
    );
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let socket = net.bind_udp(1000).unwrap();
    let from_one = UdpMetadata::new(
        Endpoint::new(PEER.into(), 9),
        Some(Address::V4([10, 0, 0, 1])),
    );
    net.udp_mut(&socket).send_to(b"FROM-ONE", from_one).unwrap();
    let before = net.udp(&socket).status().unwrap().send_queue;
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 7]), 24).unwrap()])
        .unwrap();
    let after = net.udp(&socket).status().unwrap().send_queue;
    let answer = net.poll(t(10), &mut port);
    assert_eq!(
        (before, after, port.sent.len()),
        (OCTETS, 0, 0),
        "control: refused in set_ip_addrs, and no frame went"
    );
    assert_eq!(
        answer,
        PollResult::SocketStateChanged,
        "set_ip_addrs refused a datagram and the next poll answered None"
    );
}

/// The same refusal handed up by `poll_egress`, which takes no frame.
#[test]
fn a_poll_egress_that_hands_a_send_error_to_its_socket_says_a_socket_changed() {
    let (mut net, mut port, socket) = a_lookup_about_to_fail();
    port.room = 0;
    for _ in 0..3 {
        let answer = net.poll_egress(t(5114), &mut port);
        if net.udp_mut(&socket).take_error().unwrap().is_some() {
            assert_eq!(
                answer,
                PollResult::SocketStateChanged,
                "a send error reached its socket in a poll_egress that answered None"
            );
            return;
        }
    }
    panic!("control: the refusal reached the socket");
}

/// The times of the polls up to the one in which a connection to a silent
/// peer is given up, the last one being that poll's.
fn times_until_given_up(rows: usize) -> Vec<Instant> {
    let mut port = Port::new();
    let mut net = host(
        &mut port,
        MAC,
        Limits::new()
            .tcp_sockets(rows)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048),
    );
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let c = net
        .connect(Endpoint::new(PEER.into(), 80), LocalPort::Any)
        .unwrap();
    let mut times = vec![t(10)];
    loop {
        let now = *times.last().unwrap();
        net.poll(now, &mut port);
        if net.tcp(&c).status().unwrap().state == State::Closed {
            return times;
        }
        times.push(
            net.poll_at(now)
                .unwrap()
                .max(now + Duration::from_millis(1)),
        );
    }
}

/// A connection was given up in a poll that answered `None`, and TCP owes
/// its user the report. A `poll_ingress_single` that then reads a frame for
/// no socket (an echo request) either says a socket changed, or leaves the
/// report to the next poll, which says it.
#[test]
fn a_poll_ingress_single_does_not_take_tcps_report_and_say_packet_processed() {
    for rows in [1, 2] {
        let mut port = Port::new();
        let mut net = host(
            &mut port,
            MAC,
            Limits::new()
                .tcp_sockets(rows)
                .tcp_receive_bytes(2048)
                .tcp_send_bytes(2048),
        );
        net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
        let c = net
            .connect(Endpoint::new(PEER.into(), 80), LocalPort::Any)
            .unwrap();
        let times = times_until_given_up(rows);
        let last = *times.last().unwrap();
        for now in &times {
            net.poll(*now, &mut port);
        }
        assert_eq!(
            net.tcp(&c).status().unwrap().state,
            State::Closed,
            "control: the connection is given up"
        );
        port.rx.push_back(echo_request(70));
        let single = net.poll_ingress_single(last, &mut port);
        let next = net.poll(last, &mut port);
        println!(
            "rows={rows}: poll_ingress_single answered {single:?}, the poll after it {next:?}"
        );
        assert_ne!(
            single,
            PollIngressSingleResult::None,
            "control: the frame was read"
        );
        assert!(
            single == PollIngressSingleResult::SocketStateChanged
                || next == PollResult::SocketStateChanged,
            "rows={rows}: the report was taken by calls that answered {single:?} and {next:?}"
        );
    }
}

/// A TCP segment from the peer to the host's port `to`, with flags `flags`,
/// in its frame; `spoil` is added to its checksum.
fn segment(to: u16, flags: u8, spoil: u16) -> Vec<u8> {
    let mut tcp = [0u8; 20];
    tcp[0..2].copy_from_slice(&4000u16.to_be_bytes());
    tcp[2..4].copy_from_slice(&to.to_be_bytes());
    tcp[4..8].copy_from_slice(&1000u32.to_be_bytes());
    tcp[12] = 5 << 4;
    tcp[13] = flags;
    tcp[14..16].copy_from_slice(&1024u16.to_be_bytes());
    let mut pseudo = vec![10, 0, 0, 2, 10, 0, 0, 1, 0, 6, 0, 20];
    pseudo.extend_from_slice(&tcp);
    let sum = sum16(&pseudo).wrapping_add(spoil);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    let mut ip = [
        0x45, 0, 0, 40, 0, 1, 0, 0, 64, 6, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    let sum = sum16(&ip);
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    let mut frame = Vec::new();
    frame.extend_from_slice(&MAC);
    frame.extend_from_slice(&PEER_MAC);
    frame.extend_from_slice(&[0x08, 0x00]);
    frame.extend_from_slice(&ip);
    frame.extend_from_slice(&tcp);
    frame
}

/// A segment for no connection (a SYN to a port nothing listens on) that
/// TCP answers with a reset: the call that read it answers that a socket
/// changed, a `poll` and a `poll_ingress_single` alike. The answers for a
/// segment with a bad checksum are printed.
#[test]
fn a_segment_tcp_answers_with_a_reset_is_not_read_as_no_change() {
    const SYN: u8 = 0x02;
    for (name, spoil) in [("good checksum", 0), ("bad checksum", 1)] {
        let mut port = Port::new();
        let mut net = host(
            &mut port,
            MAC,
            Limits::new()
                .tcp_sockets(2)
                .tcp_receive_bytes(2048)
                .tcp_send_bytes(2048),
        );
        net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
        let _listener = net.listen(80).unwrap();
        net.poll(t(10), &mut port);
        port.sent.clear();

        port.rx.push_back(segment(81, SYN, spoil));
        let polled = net.poll(t(11), &mut port);
        let answered = port.sent.len();
        port.sent.clear();
        println!("{name}: poll answered {polled:?}, {answered} frame(s) left");
        assert!(
            answered == 0 || polled == PollResult::SocketStateChanged,
            "{name}: TCP answered a segment in a poll that answered {polled:?}"
        );

        port.rx.push_back(segment(81, SYN, spoil));
        let single = net.poll_ingress_single(t(12), &mut port);
        let then = net.poll_egress(t(12), &mut port);
        let answered = port.sent.len();
        println!(
            "{name}: poll_ingress_single answered {single:?}, the poll_egress after it {then:?}, {answered} frame(s) left"
        );
        assert!(
            answered == 0 || single == PollIngressSingleResult::SocketStateChanged,
            "{name}: TCP answered a segment read by a poll_ingress_single that answered {single:?}"
        );
    }
}

/// The room `reserve` gave ends at the next poll, and a poll of one frame
/// that finds none is a poll.
#[test]
fn a_poll_of_one_frame_that_finds_none_ends_the_room_to_write() {
    let (mut net, mut port, socket) = connected();
    net.tcp_mut(&socket).reserve().unwrap()[..4].copy_from_slice(b"room");
    assert_eq!(
        net.poll_ingress_single(t(11), &mut port),
        PollIngressSingleResult::None
    );
    assert_eq!(net.tcp_mut(&socket).commit(4), Err(SendError::InvalidCount));
}

/// A connection closed in SYN-SENT is over at once. Its row is free after
/// the next poll, and a poll of one frame that finds none is a poll.
#[test]
fn a_poll_of_one_frame_that_finds_none_frees_the_row_of_a_closed_connection_that_is_over() {
    let mut port = Port::new();
    let mut net = host(
        &mut port,
        MAC,
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(2048)
            .tcp_send_bytes(2048),
    );
    let remote = Endpoint::new(PEER.into(), 80);
    let socket = net.connect(remote, LocalPort::Any).unwrap();
    net.close(socket).unwrap();
    assert!(
        net.connect(remote, LocalPort::Any).is_err(),
        "control: no poll since the close"
    );
    assert_eq!(
        net.poll_ingress_single(t(10), &mut port),
        PollIngressSingleResult::None
    );
    assert!(
        net.connect(remote, LocalPort::Any).is_ok(),
        "the row is free"
    );
}

/// Polls of one frame that find none answer `None` also when a socket
/// changed in one of them. The change waits for the next poll that can tell
/// it: `poll`, `poll_egress`, or a poll of one frame that takes a frame.
#[test]
fn a_change_in_polls_of_one_frame_that_find_none_is_told_by_the_next_poll_that_can() {
    let tellers: [fn(&mut OwnedNet, &mut Port) -> bool; 3] = [
        |net, port| net.poll(t(20), port) == PollResult::SocketStateChanged,
        |net, port| net.poll_egress(t(20), port) == PollResult::SocketStateChanged,
        |net, port| {
            port.rx.push_back(vec![0; 60]);
            net.poll_ingress_single(t(20), port) == PollIngressSingleResult::SocketStateChanged
        },
    ];
    for tells in tellers {
        let mut port = Port::new();
        let mut net = host(
            &mut port,
            MAC,
            Limits::new()
                .udp_sockets(1)
                .udp_datagrams(ENTRIES)
                .udp_queue_bytes(4096),
        );
        net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
        let socket = net.bind_udp(1000).unwrap();
        net.poll(t(9), &mut port);
        let from_one = UdpMetadata::new(
            Endpoint::new(PEER.into(), 9),
            Some(Address::V4([10, 0, 0, 1])),
        );
        net.udp_mut(&socket).send_to(b"FROM-ONE", from_one).unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 7]), 24).unwrap()])
            .unwrap();
        for now in 10..20 {
            assert_eq!(
                net.poll_ingress_single(t(now), &mut port),
                PollIngressSingleResult::None
            );
            assert_eq!(
                net.udp(&socket).status().unwrap().send_queue,
                0,
                "control: refused in the first poll, which found no frame"
            );
        }
        assert!(tells(&mut net, &mut port));
        assert!(!tells(&mut net, &mut port), "control: told once");
    }
}

/// TCP's report of a connection given up is told by the poll that gave it
/// up. A poll of one frame that finds none has no report left to pull, and
/// the poll after it tells nothing a second time.
#[test]
fn tcps_report_told_by_the_poll_that_gave_up_is_not_told_again_after_a_poll_of_one_frame() {
    let (mut net, mut port, _socket, now, gave_up) = at_the_give_up(2);
    assert_eq!(gave_up, PollResult::SocketStateChanged);
    assert_eq!(
        net.poll_ingress_single(now, &mut port),
        PollIngressSingleResult::None
    );
    assert_eq!(net.poll(now, &mut port), PollResult::None);
}
