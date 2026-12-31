//! A SYN is lost when no neighbor answers for its next hop. If the remote
//! address then becomes the host's own, a connection that a listener was
//! taking there can answer the SYN that it never saw: a peer named the same
//! ports before, and guessed the number. RFC 9293 section 3.10.7.3 goes by
//! the number alone: "If SND.UNA > ISS (our SYN has been ACKed), change the
//! connection state to ESTABLISHED".
//!
//! So the dial ends its handshake, and can be reset, though the host read no
//! frame since it and its SYN went nowhere.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Net;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::State;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

use super::own_address::{HOST_MAC, Link, fold, frame_v4, sum, v4_packet};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);

const HERE: [u8; 4] = [10, 0, 0, 1];
const THERE: [u8; 4] = [10, 0, 0, 2];
const PORT: u16 = 5000;

/// The dial, and what follows it.
const DIAL: i64 = 3200;
const BECOMES_OWN: i64 = 3700;
const ABORT: i64 = 3800;

/// A segment from `from` to `to`, each an address and a port.
fn segment(
    (from, here): ([u8; 4], u16),
    (to, there): ([u8; 4], u16),
    (seq, ack, flags): (u32, u32, u8),
    octets: &[u8],
) -> Vec<u8> {
    let mut tcp = Vec::new();
    tcp.extend(here.to_be_bytes());
    tcp.extend(there.to_be_bytes());
    tcp.extend(seq.to_be_bytes());
    tcp.extend(ack.to_be_bytes());
    tcp.extend([0x50, flags, 0x20, 0, 0, 0, 0, 0]);
    tcp.extend(octets);
    let pseudo = [&from[..], &to[..], &[0, 6, 0, tcp.len() as u8]].concat();
    let checksum = fold(sum(sum(0, &pseudo), &tcp));
    tcp[16..18].copy_from_slice(&checksum.to_be_bytes());
    v4_packet(from, to, 6, &tcp)
}

/// A SYN from `HERE`, port `PORT`, to port 80 of `THERE`.
fn syn(seq: u32) -> Vec<u8> {
    let packet = segment((HERE, PORT), (THERE, 80), (seq, 0, 2), &[]);
    frame_v4(Medium::Ethernet, packet)
}

/// The ARP reply of a neighbor that holds `THERE`.
fn arp_reply() -> Vec<u8> {
    let peer = [2, 0, 0, 0, 0, 2];
    let mut frame = [HOST_MAC, peer].concat();
    frame.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 2]);
    frame.extend(peer);
    frame.extend(THERE);
    frame.extend(HOST_MAC);
    frame.extend(HERE);
    frame.resize(60, 0);
    frame
}

/// What the dial showed.
struct Dial {
    /// Its state after the poll at each millisecond since `DIAL`.
    states: Vec<State>,
    /// The number of its SYN, when one went in a frame.
    number: Option<u32>,
    /// Whether the host asked for a link address since.
    asked: bool,
}

/// A peer's SYN with the number `guess` opens a connection at `THERE`. The
/// host changes its address to `HERE`, has no answer for `THERE`, and dials
/// it. A neighbor answers later when `answers`, and else `THERE` becomes the
/// host's own too. With `abort` the program resets the connection there.
fn dial(guess: u32, answers: bool, abort: bool) -> Dial {
    let mut link = Link {
        medium: Medium::Ethernet,
        rx: VecDeque::from([syn(guess)]),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        super::secrets_of(1, 1),
    )
    .tcp_capacity(4)
    .build(&mut link, Instant::ZERO)
    .unwrap();
    let cidr = |address| Cidr::new(Address::V4(address), 24).unwrap();
    let there = |port| Endpoint::new(Address::V4(THERE), port);
    net.set_ip_addrs(&[cidr(THERE)]).unwrap();
    let mut listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    for now in 0..DIAL {
        if now == 100 {
            net.set_ip_addrs(&[cidr(HERE)]).unwrap();
            let _asks = net
                .connect(there(81), LocalPort::Any, TCP, TcpOptions::new())
                .unwrap();
        }
        net.poll(Instant::from_millis(now), &mut link);
    }
    assert!(link.rx.is_empty(), "the host read the peer's SYN before");
    link.sent.clear();

    let client = net
        .connect(there(80), PORT, TCP, TcpOptions::new())
        .unwrap();
    let mut states = Vec::new();
    for now in DIAL..DIAL + 10_000 {
        if now == BECOMES_OWN && !answers {
            net.set_ip_addrs(&[cidr(HERE), cidr(THERE)]).unwrap();
        }
        if now == ABORT && abort {
            let far = net.accept(&mut listener).unwrap().unwrap();
            net.abort(far).unwrap();
        }
        net.poll(Instant::from_millis(now), &mut link);
        let asks = |f: &&Vec<u8>| f[12..14] == [8, 6] && f[38..42] == THERE;
        if answers && link.sent.iter().any(|f| asks(&f)) && link.rx.is_empty() {
            link.rx.push_back(arp_reply());
        }
        states.push(net.tcp(&client).status().unwrap().state);
    }
    let of_the_dial = |f: &&Vec<u8>| f[12..14] == [8, 0] && f[34..36] == PORT.to_be_bytes();
    let syn = link.sent.iter().find(|f| of_the_dial(f) && f[47] == 2);
    Dial {
        states,
        number: syn.map(|f| u32::from_be_bytes(f[38..42].try_into().unwrap())),
        asked: link
            .sent
            .iter()
            .any(|f| f[12..14] == [8, 6] && f[38..42] == THERE),
    }
}

/// The number that the dial takes, from a run in which its SYN goes out.
fn number() -> u32 {
    dial(7, true, false).number.unwrap()
}

fn at(dial: &Dial, now: i64) -> State {
    dial.states[usize::try_from(now - DIAL).unwrap()]
}

#[test]
fn a_dial_whose_syn_went_nowhere_can_be_answered_inside_the_host() {
    let dial = dial(number(), false, false);
    assert_eq!(at(&dial, BECOMES_OWN - 1), State::SynSent);
    assert_eq!(at(&dial, BECOMES_OWN), State::Established);
    assert_eq!(dial.states.last(), Some(&State::Established));
    assert_eq!(dial.number, None, "no SYN of the dial is in a frame");
    assert!(!dial.asked, "no lookup since the dial");
}

#[test]
fn a_dial_whose_syn_went_nowhere_can_be_reset_inside_the_host() {
    let dial = dial(number(), false, true);
    assert_eq!(at(&dial, ABORT - 1), State::Established);
    assert_eq!(at(&dial, ABORT), State::Closed);
    assert_eq!(dial.number, None, "no SYN of the dial is in a frame");
    assert!(!dial.asked, "no lookup since the dial");
}

/// A dial on bare IP whose SYN goes out and has no answer. The remote address
/// becomes the host's own, a listener there answers the SYN when it goes
/// again, and the address leaves the host. Then the segments that the peer
/// outside sends for the first SYN come: `peer` makes them of its number.
/// Returns the state of the dial, whether it takes octets to send, and what
/// it received.
fn late_answer(peer: impl Fn(u32) -> Vec<Vec<u8>>) -> (State, bool, Vec<u8>) {
    let mut link = Link {
        medium: Medium::Ip,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(4)
        .build(&mut link, Instant::ZERO)
        .unwrap();
    let cidr = |address| Cidr::new(Address::V4(address), 24).unwrap();
    net.set_ip_addrs(&[cidr(HERE)]).unwrap();
    let _listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let there = Endpoint::new(Address::V4(THERE), 80);
    let client = net.connect(there, PORT, TCP, TcpOptions::new()).unwrap();
    for now in 0..5000 {
        if now == 500 {
            let sent = &link.sent;
            assert_eq!(sent.len(), 1, "the SYN, and nothing more");
            net.set_ip_addrs(&[cidr(HERE), cidr(THERE)]).unwrap();
        }
        if now == 4000 {
            let state = net.tcp(&client).status().unwrap().state;
            assert_eq!(state, State::Established);
            net.set_ip_addrs(&[cidr(HERE)]).unwrap();
            let number = u32::from_be_bytes(link.sent[0][24..28].try_into().unwrap());
            link.rx.extend(peer(number));
        }
        net.poll(Instant::from_millis(now), &mut link);
    }
    assert!(link.rx.is_empty());
    let mut octets = [0; 16];
    let received = net.tcp_mut(&client).recv(&mut octets).unwrap_or(0);
    let state = net.tcp(&client).status().unwrap().state;
    let takes = net.tcp_mut(&client).send(b"x").is_ok_and(|n| n == 1);
    (state, takes, octets[..received].to_vec())
}

#[test]
fn a_reset_for_the_first_syn_is_too_late_after_an_answer_inside_the_host() {
    let (state, takes, _) = late_answer(|number| {
        let reset = (0, number.wrapping_add(1), 0x14);
        vec![segment((THERE, 80), (HERE, PORT), reset, &[])]
    });
    assert_eq!(state, State::Established);
    assert!(takes, "the program may send on it");
}

#[test]
fn octets_after_the_first_syn_are_too_late_after_an_answer_inside_the_host() {
    let (state, _, received) = late_answer(|number| {
        let acks = number.wrapping_add(1);
        vec![
            segment((THERE, 80), (HERE, PORT), (5000, acks, 0x12), &[]),
            segment((THERE, 80), (HERE, PORT), (5001, acks, 0x18), b"late"),
        ]
    });
    assert_eq!(state, State::Established);
    assert_eq!(received, b"");
}
