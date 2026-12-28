//! The initial sequence number of a dial is chosen in the first poll after it (RFC 9293 3.10.1: "An
//! initial send sequence number (ISS) is selected" in the OPEN), also when its SYN waits for room on
//! the device. Chosen later, it can be one that lets the new connection take octets of the one
//! before. Through public calls alone.

#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, Host, SYN, Wire, read};
use fictionet_core::{Address, Cidr};
use fictionet_net::phy::Medium;
use fictionet_net::socket::{Endpoint, ListenEndpoint};
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;
use fictionet_net::{Limits, Net, TcpStream};

const OWN: Address = Address::V4([10, 0, 0, 1]);
const NEAR: Address = Address::V4([10, 0, 0, 9]);
const FAR: Address = Address::V4([10, 0, 0, 77]);
const PORT: u16 = 80;
/// The clock of the numbers goes round in this time: 2^32 counts of 4 microseconds.
const ROUND: i64 = 4 << 32;

/// The peer of `Host`.
fn peer() -> Host {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(2, 2),
        Limits::new()
            .tcp_sockets(4)
            .tcp_receive_bytes(4096)
            .tcp_send_bytes(4096)
            .udp_sockets(2)
            .udp_datagrams(8)
            .udp_queue_bytes(8192),
    )
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(NEAR, 24).unwrap()]).unwrap();
    Host { net, wire }
}

/// The packets that the host sends in a poll at `micros` that brings it `packets`.
fn poll(host: &mut Host, micros: i64, packets: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    host.wire.rx.extend(packets);
    host.net.poll(Instant::from_micros(micros), &mut host.wire);
    std::mem::take(&mut host.wire.tx)
}

/// The two hosts poll in turn from `micros` on until neither sends. What goes to `FAR` is lost.
fn exchange(hosts: [&mut Host; 2], micros: i64) {
    let [near, other] = hosts;
    let mut to_near = Vec::new();
    for turn in 0..8 {
        let mut to_other = poll(near, micros + turn, to_near);
        to_other.retain(|p| p[19] == 9);
        to_near = poll(other, micros + turn, to_other);
    }
    assert!(to_near.is_empty());
}

fn dial(host: &mut Host, to: Address, port: u16) -> TcpStream {
    let own = ListenEndpoint {
        address: None,
        port,
    };
    host.net.connect(Endpoint::new(to, PORT), own).unwrap()
}

/// Dials the peer behind two dials to `FAR`, whose SYNs wait first.
fn dial_behind(host: &mut Host) -> TcpStream {
    for port in [5001, 5002] {
        let _far = dial(host, FAR, port);
    }
    dial(host, NEAR, 4000)
}

/// Dials the peer and polls at `micros` without room on the device.
fn dial_without_room(host: &mut Host, micros: i64) -> TcpStream {
    let near = dial_behind(host);
    host.wire.room = 0;
    assert!(poll(host, micros, Vec::new()).is_empty());
    host.wire.room = usize::MAX;
    near
}

/// The number of the segment to the peer among `packets`, which has `flags`.
fn number(packets: &[Vec<u8>], flags: u8) -> u32 {
    let mut near = packets.iter().filter(|p| p[19] == 9);
    let (_, segment) = read(near.next().unwrap()).unwrap();
    assert_eq!(segment.flags, flags);
    segment.seq
}

/// The number of a dial whose SYN goes at once, in the poll at `micros`.
fn number_at(micros: i64) -> u32 {
    let mut host = Host::new();
    let _near = dial(&mut host, NEAR, 4000);
    number(&poll(&mut host, micros, Vec::new()), SYN)
}

#[test]
fn the_number_is_chosen_in_the_first_poll_after_the_dial() {
    let mut host = Host::new();
    let _near = dial_without_room(&mut host, 1_000);
    let sent = poll(&mut host, 1_000_000, Vec::new());
    assert_eq!(number(&sent, SYN), number_at(1_000));
}

/// A poll that takes one frame sends none, but it is the first after the dial.
#[test]
fn a_poll_for_one_frame_chooses_the_number() {
    let mut host = Host::new();
    let _near = dial_behind(&mut host);
    host.net
        .poll_ingress_single(Instant::from_micros(1_000), &mut host.wire);
    let sent = poll(&mut host, 1_000_000, Vec::new());
    assert_eq!(number(&sent, SYN), number_at(1_000));
}

/// The peer dials too, and its SYN comes while ours waits: our SYN,ACK has the number of the dial.
#[test]
fn a_dial_that_waits_answers_a_simultaneous_open_with_its_number() {
    let mut host = Host::new();
    let _near = dial_without_room(&mut host, 1_000);
    let mut other = peer();
    let own = ListenEndpoint {
        address: None,
        port: PORT,
    };
    let to = Endpoint::new(OWN, 4000);
    let _back = other.net.connect(to, own).unwrap();
    let syn = poll(&mut other, 1_000_000, Vec::new());
    let sent = poll(&mut host, 1_000_000, syn);
    assert_eq!(number(&sent, SYN | ACK), number_at(1_000));
}

/// A dial that was given up, or that the peer reset, leaves its number to no other.
#[test]
fn a_dial_after_another_chooses_its_own_number() {
    let mut host = Host::new();
    let given_up = dial_without_room(&mut host, 1_000);
    host.net.abort(given_up).unwrap();
    let _again = dial(&mut host, NEAR, 4000);
    host.wire.room = 0;
    assert!(poll(&mut host, 1_000_000, Vec::new()).is_empty());
    host.wire.room = usize::MAX;
    let syn = poll(&mut host, 2_000_000, Vec::new());
    assert_eq!(number(&syn, SYN), number_at(1_000_000));

    let near = syn.into_iter().filter(|p| p[19] == 9).collect();
    let reset = poll(&mut peer(), 2_000_000, near);
    assert!(!reset.is_empty());
    poll(&mut host, 2_000_000, reset);
    let _anew = dial(&mut host, NEAR, 4000);
    host.wire.room = 0;
    assert!(poll(&mut host, 3_000_000, Vec::new()).is_empty());
    host.wire.room = usize::MAX;
    let sent = poll(&mut host, 4_000_000, Vec::new());
    assert_eq!(number(&sent, SYN), number_at(3_000_000));
}

/// The host has another address for a while, so the SYN cannot go. It goes with the number of the
/// dial once the address is back.
#[test]
fn a_dial_keeps_its_number_while_its_address_is_away() {
    let mut host = Host::new();
    let _near = dial_without_room(&mut host, 1_000);
    host.net
        .set_ip_addrs(&[Cidr::new(FAR, 24).unwrap()])
        .unwrap();
    let away = poll(&mut host, 1_000_000, Vec::new());
    assert!(away.iter().all(|p| p[19] != 9), "{away:?}");
    host.net
        .set_ip_addrs(&[Cidr::new(OWN, 24).unwrap()])
        .unwrap();
    let sent = poll(&mut host, 2_000_000, Vec::new());
    assert_eq!(number(&sent, SYN), number_at(1_000));
}

/// The first connection is idle for nearly a round of the clock. Then its dialling end writes four
/// octets, which come a minute late, and dials again. The SYN waits for that minute.
#[test]
fn a_dial_that_waits_takes_no_octets_of_the_connection_before() {
    let mut near = Host::new();
    let mut other = peer();
    let mut listener = other.net.listen(PORT).unwrap();
    let first = dial(&mut near, NEAR, 4000);
    exchange([&mut near, &mut other], 0);
    let taken = other.net.accept(&mut listener).unwrap().unwrap();

    let late = ROUND - 60_000_000;
    near.net.tcp_mut(&first).send(b"old!").unwrap();
    let old = poll(&mut near, late, Vec::new());
    near.net.abort(first).unwrap();
    other.net.abort(taken).unwrap();
    poll(&mut near, late + 1, Vec::new());
    poll(&mut other, late + 1, Vec::new());
    let second = dial_without_room(&mut near, late + 2);

    // The clock is 100 counts before the number that the first connection had.
    let now = ROUND - 400;
    exchange([&mut near, &mut other], now);
    let taken = other.net.accept(&mut listener).unwrap().unwrap();
    near.net.tcp_mut(&second).send(&[b'n'; 100]).unwrap();
    other.net.tcp_mut(&taken).send(&[b'm'; 200]).unwrap();
    exchange([&mut near, &mut other], now + 100);
    poll(&mut other, now + 200, old);
    near.net.tcp_mut(&second).send(b"new!").unwrap();
    exchange([&mut near, &mut other], now + 300);
    let mut out = [0; 256];
    let n = other.net.tcp_mut(&taken).recv(&mut out).unwrap();
    assert_eq!(&out[100..n], b"new!");
}
