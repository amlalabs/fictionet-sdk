//! A host sends to many neighbors over a device that takes few frames at a time. Each
//! of them that answers is asked for and gets its datagrams, and where there are more
//! of them than places, the host uses an answer before it gives the place away.

use std::collections::VecDeque;

use super::accept_wire::Wire;
use super::lookup_among_known::{Family, asked_for};
use super::put_off::mac;
use Family::{V4, V6};
use fictionet_core::{Cidr, Time};
use fictionet_net::Net;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};

/// The first of the neighbors that the host sends to.
const FIRST: u8 = 100;

#[derive(Clone, Copy, Debug)]
struct Setup {
    family: Family,
    places: usize,
    neighbors: u8,
    /// How many of them never answer, the first ones.
    silent: u8,
    /// The frames that the device takes in one poll.
    room: usize,
    /// The milliseconds between two polls.
    step: u64,
    /// The milliseconds until an answer comes.
    latency: u64,
}

/// What the host did for one neighbor.
#[derive(Clone, Copy, Debug, Default)]
struct Served {
    asked: u32,
    datagrams: u32,
    /// Answers since the last datagram, and the most there ever were.
    unused: u32,
    most_unused: u32,
}

impl Setup {
    /// What the host does for each neighbor in so many minutes, with datagrams for all
    /// of them at any time.
    fn served_in(self, minutes: u64) -> Vec<Served> {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(self.places)
            .udp_capacity(usize::from(self.neighbors))
            .build(&mut wire, Time::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(self.family.host(1), 24).unwrap()])
            .unwrap();
        let sockets: Vec<_> = (0..self.neighbors)
            .map(|n| {
                let port = 1000 + u16::from(n);
                net.bind_udp(port, UdpBuffers::new(), UdpOptions::new())
                    .unwrap()
            })
            .collect();
        let mut served = vec![Served::default(); sockets.len()];
        let mut answers = VecDeque::new();
        for now in (1..minutes * 60_000).step_by(self.step as usize) {
            for (socket, to) in sockets.iter().zip(FIRST..) {
                let _ = net.udp_mut(socket).take_error();
                while net
                    .udp_mut(socket)
                    .send_to(&[7], (self.family.host(to), 2000))
                    .is_ok()
                {}
            }
            while let Some(&(at, from)) = answers.front()
                && at <= now
            {
                answers.pop_front();
                wire.rx.push(self.family.answers(from));
                let served = &mut served[usize::from(from - FIRST)];
                served.unused += 1;
                served.most_unused = served.most_unused.max(served.unused);
            }
            wire.room = self.room;
            net.poll(Time::from_millis(now), &mut wire);
            for frame in wire.tx.drain(..) {
                if let Some(to) = asked_for(&frame).filter(|to| *to >= FIRST) {
                    served[usize::from(to - FIRST)].asked += 1;
                    if to - FIRST >= self.silent {
                        answers.push_back((now + self.latency, to));
                    }
                } else if let Some(to) = self.family.datagram_to(&frame) {
                    let served = &mut served[usize::from(to - FIRST)];
                    served.datagrams += 1;
                    served.unused = 0;
                }
            }
        }
        served
    }
}

const FEW_FRAMES: Setup = Setup {
    family: V4,
    places: 6,
    neighbors: 9,
    silent: 0,
    room: 1,
    step: 300,
    latency: 990,
};

/// The device takes one frame a second. The silent neighbors are asked for again and
/// again, and do not keep the host from asking for the others.
#[test]
fn silent_neighbors_hold_no_other_back() {
    for family in [V4, V6] {
        let served = Setup {
            family,
            places: 8,
            neighbors: 7,
            silent: 3,
            room: 1,
            step: 1000,
            latency: 0,
        }
        .served_in(60);
        assert!(
            served[3..].iter().all(|s| s.datagrams > 0),
            "{family:?} {served:?}"
        );
    }
}

/// Three more neighbors than places, and one frame in a poll. A lookup that has a place
/// sends its request, whatever lookups start after it.
#[test]
fn each_neighbor_is_served() {
    for family in [V4, V6] {
        let served = Setup {
            family,
            ..FEW_FRAMES
        }
        .served_in(15);
        let most = served.iter().map(|s| s.datagrams).max().unwrap();
        assert!(
            served.iter().all(|s| 2 * s.datagrams >= most),
            "{family:?} {served:?}"
        );
    }
}

/// Five answers come in one poll, and not all the datagrams for them go in it. None of
/// the pairs goes before its datagram does.
#[test]
fn each_answer_is_used() {
    for family in [V4, V6] {
        let served = Setup {
            family,
            neighbors: 16,
            room: 5,
            ..FEW_FRAMES
        }
        .served_in(15);
        assert!(
            served.iter().all(|s| s.most_unused == 1),
            "{family:?} {served:?}"
        );
    }
}

/// A neighbor that lost its place may not be asked for again within a second. Till then its
/// lookup takes no place, so two answers that come at once are both used.
#[test]
fn a_lookup_that_has_to_wait_takes_no_known_place() {
    for family in [V4, V6] {
        let served = Setup {
            family,
            neighbors: 7,
            room: 2,
            step: 100,
            latency: 0,
            ..FEW_FRAMES
        }
        .served_in(15);
        assert!(
            served.iter().all(|s| s.most_unused == 1),
            "{family:?} {served:?}"
        );
    }
}
