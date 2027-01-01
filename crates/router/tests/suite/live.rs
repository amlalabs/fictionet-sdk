//! More machines on an Ethernet link than the router has places for, all of
//! them alive.

use super::ethernet::{arp, frame, settled};
use super::*;

/// The machine `host` on port 1.
const fn machine(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 3, host]
}

/// What the machine that the router asks for with `question` answers, if the
/// frame is an ARP request or a Neighbor Solicitation.
fn answer(question: &[u8]) -> Option<Vec<u8>> {
    let data = &question[14..];
    match (&question[12..14], data[7]) {
        ([0x08, 0x06], 1) => {
            let asked = data[24..28].try_into().unwrap();
            let me = machine(data[27]);
            let router = (station(1), [10, 0, 1, 1]);
            Some(frame(station(1), me, 0x0806, &arp(2, (me, asked), router)))
        }
        ([0x86, 0xdd], 255) if data[40] == 135 => {
            let (router, asked) = (&data[8..24], &data[48..64]);
            let me = machine(data[63]);
            let mut m = [&[136, 0, 0, 0, 0x60, 0, 0, 0], asked, &[2, 1], &me].concat();
            let sum = checksum6(asked, router, &m);
            m[2..4].copy_from_slice(&sum.to_be_bytes());
            let p = [&[0x60, 0, 0, 0, 0, 32, 58, 255], asked, router, &m].concat();
            Some(frame(station(1), me, 0x86dd, &p))
        }
        _ => None,
    }
}

/// Sends a packet to each of `machines` machines every 1.5 seconds, one after
/// another, 40 times. Each has to get all of its packets.
fn reaches_all(machines: u8, kind: u16, packet: fn(u8) -> Vec<u8>) {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let mut now = settled(&mut r);
    for round in 0..40 {
        for host in 10..10 + machines {
            let p = packet(host);
            let mut sent = r.give(now, 0, &p);
            let answers: Vec<_> = sent.iter().filter_map(|(_, f)| answer(f)).collect();
            for a in answers {
                sent.extend(r.give(now, 1, &a));
            }
            let arrived = (1, frame(machine(host), station(1), kind, &one_hop_on(&p)));
            assert!(
                sent.contains(&arrived),
                "round {round}: machine {host} of {machines} got no packet"
            );
            now += 1_500 / u64::from(machines);
        }
    }
}

#[test]
fn nine_and_twelve_ipv4_neighbors_are_all_reached() {
    for machines in [9, 12] {
        reaches_all(machines, 0x0800, |host| {
            packet4(A, [10, 0, 1, host], 100, 0, 64)
        });
    }
}

#[test]
fn nine_and_twelve_ipv6_neighbors_are_all_reached() {
    for machines in [9, 12] {
        reaches_all(machines, 0x86dd, |host| {
            packet6(A6, ula(1, host.into()), 100, 64)
        });
    }
}
