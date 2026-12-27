//! The native run beside `StackAccept.MessagesAnswered`: a datagram for a port on which no socket is, and
//! one of a protocol nobody takes, each get one Destination Unreachable, in order with the Echo Replies.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{Wire, sum};
use fictionet_core::Address;
use fictionet_net::phy::Medium;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr};
use fictionet_net::{Limits, Net, OwnedNet};

const OURS: [[u8; 4]; 2] = [[10, 0, 0, 1], [172, 16, 5, 9]];
const TAKEN: u16 = 53;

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
            .udp_datagrams(64)
            .udp_queue_bytes(65536),
    )
    .build(&mut device, Instant::ZERO)
    .unwrap();
    let held = OURS.map(|[a, b, c, d]| IpCidr::new(Address::V4([a, b, c, d]), 24).unwrap());
    net.set_ip_addrs(&held).unwrap();
    (net, device)
}

/// A packet without options.
fn packet(from: [u8; 4], to: [u8; 4], protocol: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x45, 0];
    p.extend((20 + payload.len() as u16).to_be_bytes());
    p.extend([0, 7, 0x40, 0, 64, protocol, 0, 0]);
    p.extend(from);
    p.extend(to);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(payload);
    p
}

fn datagram(
    from: [u8; 4],
    to: [u8; 4],
    source: u16,
    port: u16,
    summed: bool,
    data: &[u8],
) -> Vec<u8> {
    let len = (8 + data.len() as u16).to_be_bytes();
    let mut m = source.to_be_bytes().to_vec();
    m.extend(port.to_be_bytes());
    m.extend(len);
    m.extend([0, 0]);
    m.extend(data);
    if summed {
        let check = match sum(&[&from, &to, &[0, 17], &len, &m]) {
            0 => 0xffff,
            check => check,
        };
        m[6..8].copy_from_slice(&check.to_be_bytes());
    }
    packet(from, to, 17, &m)
}

fn echo(from: [u8; 4], to: [u8; 4], data: &[u8]) -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0, 0, 1, 0, 1];
    m.extend(data);
    let check = sum(&[&m]);
    m[2..4].copy_from_slice(&check.to_be_bytes());
    packet(from, to, 1, &m)
}

/// `Answers`.
fn answers(p: &[u8], f: &[u8]) -> bool {
    let whole = f[0] == 0x45
        && usize::from(u16::from_be_bytes([f[2], f[3]])) == f.len()
        && u16::from_be_bytes([f[6], f[7]]).is_multiple_of(16384)
        && f[8] != 0
        && f[9] == 1
        && sum(&[&f[..20]]) == 0
        && f[12..16] == p[16..20]
        && f[16..20] == p[12..16]
        && sum(&[&f[20..]]) == 0;
    whole
        && match p[9] {
            1 => f[1] == 0 && f[20..22] == [0, 0] && f[24..] == p[24..],
            protocol => {
                (f[1] / 2).is_multiple_of(16)
                    && f[20..22] == [3, if protocol == 17 { 3 } else { 2 }]
                    && f[24..28] == [0; 4]
                    && f.len() <= 576
                    && f.len() - 28 >= p.len().min(28)
                    && p.starts_with(&f[28..])
            }
        }
}

/// Runs of a new host whose ten first errors are never held back by the limit on their rate.
#[test]
fn accept_messages_unreachable_in_order() {
    let mut seed = 0x9e37_79b9_u32;
    let mut draw = |below: usize| {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (seed >> 8) as usize % below
    };
    let (mut kept, mut seen, mut lengths) = (0, [0; 3], (usize::MAX, 0));
    for run in 0..4_000i64 {
        let (mut net, mut device) = network();
        let _taken = net.bind_udp(TAKEN).unwrap();
        let mut now = run;
        let mut errors = 0;
        loop {
            now += draw(3) as i64;
            let at = Instant::from_millis(now);
            device.room = usize::MAX;
            device.refuses = |_| false;
            net.poll(at, &mut device);
            device.tx.clear();
            net.poll(at, &mut device);
            assert!(device.tx.is_empty());
            let asked: Vec<_> = (0..draw(5))
                .map(|_| {
                    let to = OURS[draw(2)];
                    let from = [to[0], to[1], to[2], 20 + draw(200) as u8];
                    let most = if draw(8) == 0 { 1_400 } else { 41 };
                    let data: Vec<u8> = (0..draw(most)).map(|_| draw(256) as u8).collect();
                    match draw(3) {
                        0 => echo(from, to, &data),
                        1 => {
                            let port = [0, 1, 54, 7000, 65535][draw(5)];
                            let source = [0, 7][draw(2)];
                            datagram(from, to, source, port, draw(4) != 0, &data)
                        }
                        _ => {
                            // Any but those of ICMP, IGMP, TCP and UDP.
                            let protocol = match draw(256) as u8 {
                                1 | 2 | 6 | 17 => 253,
                                other => other,
                            };
                            packet(from, to, protocol, &data)
                        }
                    }
                })
                .collect();
            errors += asked.iter().filter(|p| p[9] != 1).count();
            if errors > 10 {
                break;
            }
            device.rx = asked.clone();
            device.refused.clear();
            match draw(4) {
                0 => device.room = draw(4),
                1 => device.refuses = |len| len > 60,
                _ => {}
            }
            net.poll(at, &mut device);
            let sent = std::mem::take(&mut device.tx);
            let mut next = sent.iter().peekable();
            let mut behind = false;
            for p in &asked {
                if let Some(f) = next.next_if(|f| answers(p, f)) {
                    seen[match p[9] {
                        1 => 0,
                        17 => 1,
                        _ => 2,
                    }] += 1;
                    if p[9] != 1 {
                        lengths = (lengths.0.min(f.len()), lengths.1.max(f.len()));
                    }
                } else {
                    let own = |len: &usize| match p[9] {
                        1 => *len == p.len(),
                        _ => 28 + p.len().min(28) <= *len && *len <= (28 + p.len()).min(576),
                    };
                    behind |= device.refused.iter().any(own);
                    assert!(behind, "run {run}: no answer to {p:?}, sent {sent:?}");
                    kept += 1;
                }
            }
            assert!(next.next().is_none(), "run {run}: one too many, {sent:?}");
        }
    }
    println!("replies, ports, protocols {seen:?}; kept {kept}; errors of {lengths:?} octets");
    assert!(kept > 500 && seen.iter().all(|&n| n > 5_000));
}
