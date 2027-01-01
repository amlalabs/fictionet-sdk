//! A program sends to sixteen neighbors without end, and its table has eight places. It polls once a
//! second. Each ARP request is answered after 2.5 s, so the poll in which a lookup ends also reads its
//! first answer, and in each poll three new hosts ask for the host's address. Each socket sends, or is
//! told that its neighbor does not answer.

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::Net;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};

use super::accept_wire::Wire;
use super::ninth_lookup::{asked_for, reply};

/// The last octet of the first neighbor, and how many there are.
const FIRST: u8 = 100;
const NEIGHBORS: u8 = 16;

const fn mac(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, host]
}

/// The request of 10.0.0.`host` for the host's address (RFC 826).
fn asks(host: u8) -> Vec<u8> {
    let mut frame = reply(host, mac(host));
    frame[21] = 1;
    frame
}

#[test]
fn a_neighbor_whose_answers_are_read_late_is_sent_to_or_reported() {
    let mut wire = Wire::new(Medium::Ethernet);
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .neighbors(8)
        .udp_capacity(usize::from(NEIGHBORS))
        .build(&mut wire, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let sockets: Vec<_> = (0..NEIGHBORS)
        .map(|n| {
            net.bind_udp(1000 + u16::from(n), UdpBuffers::new(), UdpOptions::new())
                .unwrap()
        })
        .collect();
    let mut answers = Vec::new();
    let mut answered = [0; NEIGHBORS as usize];
    let mut over = [false; NEIGHBORS as usize];
    let mut new = (150..250).cycle();
    for now in (0..60_000).step_by(1000) {
        for (neighbor, socket) in (FIRST..).zip(&sockets) {
            let to = (Address::V4([10, 0, 0, neighbor]), 2000);
            while net.udp_mut(socket).send_to(&[7], to).is_ok() {}
        }
        answers.retain(|&(due, neighbor)| {
            if due <= now {
                wire.rx.push(reply(neighbor, mac(neighbor)));
                answered[usize::from(neighbor - FIRST)] += 1;
            }
            due > now
        });
        wire.rx.extend(new.by_ref().take(3).map(asks));
        net.poll(Time::from_millis(now), &mut wire);
        for frame in wire.tx.drain(..) {
            if let Some(neighbor) = asked_for(&frame) {
                answers.push((now + 2500, neighbor));
            } else if frame[12..14] == [8, 0] {
                over[usize::from(frame[33] - FIRST)] = true;
            }
        }
        for (over, socket) in over.iter_mut().zip(&sockets) {
            *over |= net.udp_mut(socket).take_error() != Ok(None);
        }
    }
    let silent: Vec<_> = (FIRST..)
        .zip(over)
        .zip(answered)
        .filter(|n| !n.0.1)
        .collect();
    assert!(
        silent.is_empty(),
        "no datagram and no word, with the answers read: {silent:?}"
    );
}
