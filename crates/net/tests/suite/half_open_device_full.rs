//! A listener's half-open connection whose user timeout has run out ends in
//! the poll in which its retransmission timer runs out, also when the device
//! refuses the SYN,ACK (RFC 9293 3.10.8). Through public calls alone.

#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ISS, SYN, Wire, sum};
use fictionet_core::Address;
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{HardwareAddress, IpCidr};
use fictionet_net::{Limits, Net};

const OWN: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 9];

/// The peer's SYN to port 80, on bare IP.
fn syn() -> Vec<u8> {
    let mut s = Vec::new();
    s.extend(4000u16.to_be_bytes());
    s.extend(80u16.to_be_bytes());
    s.extend(ISS.to_be_bytes());
    s.extend([0; 4]);
    s.extend([0x50, SYN, 0x10, 0, 0, 0, 0, 0]);
    let check = sum(&[&PEER, &OWN, &[0, 6], &20u16.to_be_bytes(), &s]);
    s[16..18].copy_from_slice(&check.to_be_bytes());
    let mut p = vec![0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0];
    p.extend(PEER);
    p.extend(OWN);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(s);
    p
}

/// When the half-open connection is over, with `room` for a resend or none.
fn over_at(room: usize) -> i64 {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(1, 1),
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
    net.set_ip_addrs(&[IpCidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let listener = net
        .listen_with(
            80,
            TcpOptions::new().timeout(Some(Duration::from_millis(500))),
        )
        .unwrap();
    wire.rx.push(syn());
    net.poll(Instant::from_millis(1), &mut wire);
    assert_eq!(wire.tx.len(), 1, "the SYN,ACK");
    wire.room = room;
    for ms in 2..20_000 {
        net.poll(Instant::from_millis(ms), &mut wire);
        let state = net.listener(&listener).status().unwrap().map(|s| s.state);
        if ms % 500 == 1 || ms == 1003 {
            println!("{room} {ms}: {state:?}, refused {}", wire.refused.len());
        }
        if state != Some(fictionet_net::socket::tcp::State::SynReceived) {
            return ms;
        }
    }
    20_000
}

#[test]
fn a_half_open_connection_ends_when_its_resend_is_due_and_the_device_is_full() {
    let with_room = over_at(usize::MAX);
    let full = over_at(0);
    println!("over at {with_room} with room, at {full} with none");
    assert_eq!(full, with_room);
}
