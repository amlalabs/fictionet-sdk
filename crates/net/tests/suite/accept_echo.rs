//! The native run beside `StackAccept.MessagesAnswered`: the ICMP messages that go out in a poll
//! are the replies to the Echo Requests it read, one for each, in order.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{Wire, sum};
use fictionet_core::Address;
use fictionet_net::phy::Medium;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr};
use fictionet_net::{Limits, Net, OwnedNet};

const OURS: [[u8; 4]; 2] = [[10, 0, 0, 1], [172, 16, 5, 9]];

fn network() -> (OwnedNet, Wire) {
    let mut device = Wire::new(Medium::Ip);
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
    .build(&mut device, Instant::ZERO)
    .unwrap();
    let held = OURS.map(|[a, b, c, d]| IpCidr::new(Address::V4([a, b, c, d]), 24).unwrap());
    net.set_ip_addrs(&held).unwrap();
    (net, device)
}

/// An Echo Request without options.
fn request(from: [u8; 4], to: [u8; 4], id: u16, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0x45, 0];
    p.extend((28 + data.len() as u16).to_be_bytes());
    p.extend([
        0,
        7,
        if id.is_multiple_of(2) { 0 } else { 0x40 },
        0,
        64,
        1,
        0,
        0,
    ]);
    p.extend(from);
    p.extend(to);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    let mut m = vec![8, 0, 0, 0];
    m.extend(id.to_be_bytes());
    m.extend(id.wrapping_mul(7).to_be_bytes());
    m.extend(data);
    let check = sum(&[&m]);
    m[2..4].copy_from_slice(&check.to_be_bytes());
    p.extend(m);
    p
}

/// `AnswersEcho`.
fn answers(p: &[u8], f: &[u8]) -> bool {
    f[0] == 0x45
        && f[1] == 0
        && f.len() == p.len()
        && usize::from(u16::from_be_bytes([f[2], f[3]])) == f.len()
        && u16::from_be_bytes([f[6], f[7]]).is_multiple_of(16384)
        && f[8] != 0
        && f[9] == 1
        && sum(&[&f[..20]]) == 0
        && f[12..16] == p[16..20]
        && f[16..20] == p[12..16]
        && f[20..22] == [0, 0]
        && f[24..] == p[24..]
        && sum(&[&f[20..]]) == 0
}

fn icmp(frames: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let icmp = |f: &&Vec<u8>| f[0] >> 4 == 4 && f[9] == 1;
    frames.iter().filter(icmp).cloned().collect()
}

/// A poll in which no frame comes or goes.
fn settle(net: &mut OwnedNet, device: &mut Wire, now: Instant) {
    device.room = usize::MAX;
    device.refuses = |_| false;
    net.poll(now, device);
    device.tx.clear();
    net.poll(now, device);
    assert!(device.tx.is_empty());
}

/// 20,000 polls with up to four requests, on a device with room for a few frames in one of four, and
/// that `refuses` some lengths in another one of four.
fn rounds(refuses: fn(usize) -> bool) {
    let (mut net, mut device) = network();
    let mut seed = 0x9e37_79b9u32;
    let mut draw = |below: usize| {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (seed >> 8) as usize % below
    };
    let mut full = 0;
    for round in 0..20_000i64 {
        let now = Instant::from_micros(round * 700);
        settle(&mut net, &mut device, now);
        let asked: Vec<_> = (0..draw(5))
            .map(|_| {
                let to = OURS[draw(2)];
                let from = [to[0], to[1], to[2], 20 + draw(200) as u8];
                let data: Vec<u8> = (0..draw(41)).map(|_| draw(256) as u8).collect();
                request(from, to, draw(65536) as u16, &data)
            })
            .collect();
        device.rx = asked.clone();
        device.refused.clear();
        match draw(4) {
            0 => device.room = draw(4),
            1 => device.refuses = refuses,
            _ => {}
        }
        net.poll(now, &mut device);
        let sent = icmp(&device.tx);
        // Each request has its reply next, up to the first one of a length that the device refused in
        // this poll. What stands behind it may stay.
        let mut next = sent.iter().peekable();
        let mut behind = false;
        for p in &asked {
            if next.next_if(|f| answers(p, f)).is_none() {
                behind |= device.refused.contains(&p.len());
                assert!(behind, "round {round}: {} kept", p.len());
                full += 1;
            }
        }
        assert!(next.next().is_none(), "round {round}: one too many");
        device.tx.clear();
    }
    assert!(full > 1000, "{full}");
}

#[test]
fn accept_echo_replies_in_order() {
    rounds(|_| false);
}

/// The replies before a refused one go, and the ones behind it may stay.
#[test]
fn accept_echo_replies_go_up_to_a_refused_one() {
    rounds(|len| len > 40);
}
