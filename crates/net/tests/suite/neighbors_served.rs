//! A host sends to many neighbors over a device that takes few frames at a time. Each
//! of them that answers is asked for and gets its datagrams.

use core::ops::Range;
use std::collections::VecDeque;

use super::accept_wire::Wire;
use super::neighbor_frames::{Family, asked_for, mac};
use Family::{V4, V6};
use fictionet_core::{Cidr, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet};

/// The first of the neighbors that the host sends to.
const FIRST: u8 = 100;
/// The hosts that are not there.
const STRANGERS: Range<u8> = 150..250;

/// When the silent neighbors begin to answer, in milliseconds.
const BACK: u64 = 450_000;

#[derive(Clone, Copy, Debug)]
struct Setup {
    family: Family,
    places: usize,
    neighbors: u8,
    /// How many of them answer only from [`BACK`] on, the first ones.
    silent: u8,
    /// The frames that the device takes in one poll.
    room: usize,
    /// The milliseconds between two polls.
    step: u64,
    /// The milliseconds until an answer comes.
    latency: u64,
    /// The SYNs that come before each poll, from hosts that are not there.
    strangers: usize,
}

/// What the host did for one neighbor.
#[derive(Clone, Copy, Debug, Default)]
struct Served {
    asked: u32,
    datagrams: u32,
}

impl Setup {
    /// What the host does for each neighbor in 15 minutes, with datagrams for all of
    /// them at any time.
    fn served(self) -> Vec<Served> {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(self.places)
            .udp_capacity(usize::from(self.neighbors))
            .tcp_capacity(64)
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
        let _listener = net
            .listen(80, 64, TcpBuffers::new(), TcpOptions::new())
            .unwrap();
        let mut strangers = STRANGERS.cycle();
        let mut served = vec![Served::default(); sockets.len()];
        let mut answers = VecDeque::new();
        for now in (1..900_000).step_by(self.step as usize) {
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
            }
            for from in strangers.by_ref().take(self.strangers) {
                wire.rx.push(self.family.dials(from, 80));
            }
            wire.room = self.room;
            net.poll(Time::from_millis(now), &mut wire);
            for frame in wire.tx.drain(..) {
                if let Some(to) = asked_for(&frame) {
                    // The others are the host's own address and strangers.
                    let Some(neighbor) = to.checked_sub(FIRST).filter(|n| *n < self.neighbors)
                    else {
                        continue;
                    };
                    served[usize::from(neighbor)].asked += 1;
                    if neighbor >= self.silent || now >= BACK {
                        answers.push_back((now + self.latency, to));
                    }
                } else if let Some(to) = self.family.datagram_to(&frame) {
                    served[usize::from(to - FIRST)].datagrams += 1;
                }
            }
        }
        served
    }
}

/// Each neighbor gets datagrams, the silent ones once they answer.
fn each_is_served(setup: Setup) {
    for family in [V4, V6] {
        let served = Setup { family, ..setup }.served();
        assert!(
            served.iter().all(|s| s.datagrams > 0),
            "{family:?} {served:?}"
        );
    }
}

/// One neighbor more than places. All answer at once.
const ONE_MORE: Setup = Setup {
    family: V4,
    places: 6,
    neighbors: 7,
    silent: 0,
    room: 1,
    step: 300,
    latency: 0,
    strangers: 0,
};

#[test]
fn one_neighbor_more_than_places_is_served() {
    each_is_served(ONE_MORE);
}

/// As many that answer as places, and three that are silent at first.
#[test]
fn a_neighbor_that_comes_back_is_served() {
    each_is_served(Setup {
        neighbors: 9,
        silent: 3,
        ..ONE_MORE
    });
}

/// Hosts that are not there ask for connections, ten before each poll, and the host looks
/// each of them up for its answer.
#[test]
fn strangers_keep_no_neighbor_waiting() {
    each_is_served(Setup {
        strangers: 10,
        ..ONE_MORE
    });
}

/// The same with a place for each neighbor and four to spare, and one frame a second.
#[test]
fn strangers_take_no_place_for_good() {
    each_is_served(Setup {
        places: 8,
        neighbors: 4,
        step: 1000,
        latency: 990,
        strangers: 10,
        ..ONE_MORE
    });
}

/// Each place has a neighbor that the host knows. While datagrams for new ones wait
/// too, the device takes nothing. When it does again, it gets a datagram for each of
/// the known ones first: none lost its place.
#[test]
fn no_place_is_lost_while_the_device_takes_nothing() {
    let (new, known) = (FIRST..FIRST + 6, FIRST + 6..FIRST + 12);
    for family in [V4, V6] {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(known.len())
            .build(&mut wire, Time::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(family.host(1), 24).unwrap()])
            .unwrap();
        let sockets: Vec<_> = new
            .clone()
            .chain(known.clone())
            .map(|to| {
                let port = 1000 + u16::from(to);
                let socket = net.bind_udp(port, UdpBuffers::new(), UdpOptions::new());
                (to, socket.unwrap())
            })
            .collect();
        // Until the address is tested.
        for now in (0..20_000).step_by(100) {
            net.poll(Time::from_millis(now), &mut wire);
        }
        let send = |net: &mut OwnedNet, to: Range<u8>| {
            for (neighbor, socket) in sockets.iter().filter(|(n, _)| to.contains(n)) {
                let to = (family.host(*neighbor), 2000);
                net.udp_mut(socket).send_to(&[7], to).unwrap();
            }
        };
        send(&mut net, known.clone());
        net.poll(Time::from_millis(20_000), &mut wire);
        wire.rx
            .extend(known.clone().map(|from| family.answers(from)));
        net.poll(Time::from_millis(20_000), &mut wire);
        send(&mut net, new.clone());
        send(&mut net, known.clone());
        wire.tx.clear();
        for now in 20_001..20_100 {
            wire.room = 0;
            net.poll(Time::from_millis(now), &mut wire);
        }
        wire.room = known.len();
        net.poll(Time::from_millis(20_100), &mut wire);
        let went: Vec<_> = wire.tx.iter().map(|f| family.datagram_to(f)).collect();
        for to in known.clone() {
            assert!(went.contains(&Some(to)), "{family:?} {went:?}");
        }
    }
}
