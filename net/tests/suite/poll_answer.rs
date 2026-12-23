//! What a poll answers: one that hands a socket a report does not answer
//! `None`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_net::iface::PollResult;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::State;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};
use fictionet_net::{Limits, Net, OwnedNet};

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

fn t(ms: i64) -> Instant {
    Instant::from_millis(ms)
}

/// 10.0.0.`mac[5]`/24 on `port`, polled a few times, with nothing sent kept.
fn host(port: &mut Port, mac: [u8; 6], limits: Limits) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac));
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(mac[5]), 1))
        .limits(limits)
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(IpAddress::v4(10, 0, 0, mac[5]), 24).unwrap()])
        .unwrap();
    for ms in 0..5 {
        net.poll(t(ms), port);
    }
    port.sent.clear();
    net
}

/// The answers of the polls from the one in which a connection to a
/// silent peer is given up, and the answer of a poll after an unrelated
/// `learn_neighbour4` once the stack is quiet.
fn given_up(rows: usize) -> (Vec<PollResult>, PollResult, PollResult) {
    let mut port = Port::new();
    let mut net = host(&mut port, MAC, Limits::new().tcp(rows, 2048, 2048));
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let c = net.connect(IpEndpoint::new(PEER.into(), 80), 0).unwrap();
    let mut now = t(10);
    let mut answers = Vec::new();
    loop {
        let answer = net.poll(now, &mut port);
        if net.tcp(&c).status().unwrap().state == State::Closed {
            answers.push(answer);
            break;
        }
        now = net
            .poll_at(now)
            .unwrap()
            .max(now + Duration::from_millis(1));
    }
    println!(
        "rows={rows}: given up at {now:?}, that poll answered {:?}",
        answers[0]
    );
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

/// TCP gives a connection up at its timeout (no segment arrives)
/// and owes its user the report; the stack pulls it in a later poll. That
/// poll does not answer `None`, with one TCP row as with two, and a later
/// poll after an unrelated `learn_neighbour4` does.
#[test]
fn the_poll_that_hands_up_tcps_report_of_a_connection_given_up_says_a_socket_changed() {
    let (two, after_learn, _) = given_up(2);
    assert_eq!(
        two[1],
        PollResult::SocketStateChanged,
        "control: two rows say it in the next poll"
    );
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
    assert!(
        one.contains(&PollResult::SocketStateChanged),
        "every poll from the one that gave the connection up answered None; a poll after an unrelated learn_neighbour4 answered {after_learn:?}"
    );
}

/// A connection is given up while the program has closed another whose FIN
/// the peer never acknowledges: the end of the poll that gives it up looks
/// for closed sockets that are over, and pulls the report there. A poll
/// from that one on says a socket changed.
#[test]
fn a_report_pulled_while_a_closed_socket_is_leaving_says_a_socket_changed() {
    let (mut ours, mut theirs) = (Port::new(), Port::new());
    let limits = || Limits::new().tcp(2, 2048, 2048);
    let mut net = host(&mut ours, MAC, limits());
    let mut peer = host(&mut theirs, PEER_MAC, limits());
    net.learn_neighbour4(PEER, EthernetAddress(PEER_MAC));
    let _listener = peer.listen(80).unwrap();
    let first = net.connect(IpEndpoint::new(PEER.into(), 80), 0).unwrap();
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
    // From here on the peer is silent.
    net.close(first).unwrap();
    let second = net
        .connect_with(IpEndpoint::new(PEER.into(), 81), 0, |o| {
            o.timeout = Some(Duration::from_millis(1500));
        })
        .unwrap();
    let mut now = t(20);
    let mut answers = Vec::new();
    loop {
        ours.sent.clear();
        let answer = net.poll(now, &mut ours);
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
        answers.push(net.poll(now, &mut ours));
    }
    assert!(
        answers.contains(&PollResult::SocketStateChanged),
        "every poll from the one that gave the connection up at {now:?} answered None"
    );
}
