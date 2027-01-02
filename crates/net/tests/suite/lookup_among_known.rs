//! Lookups of new neighbors beside known ones, while the device takes no more frames
//! before the host has sent all it has.

use super::accept_wire::{Wire, sum};
use super::put_off::{arp_request, mac};
use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, Route, UdpSocket};

/// The hosts the host knows: as many as there are places.
const KNOWN: core::ops::Range<u8> = 9..17;
const NEW: u8 = 77;

#[derive(Clone, Copy, Debug)]
pub enum Family {
    V4,
    V6,
}
use Family::{V4, V6};

const fn four(host: u8) -> [u8; 4] {
    [10, 0, 0, host]
}

const fn six(host: u8) -> [u8; 16] {
    [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, host]
}

impl Family {
    pub const fn host(self, host: u8) -> Address {
        match self {
            V4 => Address::V4(four(host)),
            V6 => Address::V6(six(host)),
        }
    }

    /// The answer of `from` to a request for its link address.
    pub fn answers(self, from: u8) -> Vec<u8> {
        match self {
            V4 => super::ninth_lookup::reply(from, mac(from)),
            V6 => {
                let head = [136, 0, 0, 0, 0x60, 0, 0, 0];
                icmpv6(from, [&head[..], &six(from), &[2, 1], &mac(from)].concat())
            }
        }
    }

    /// The neighbor that the frame has a datagram for.
    pub const fn datagram_to(self, f: &[u8]) -> Option<u8> {
        match self {
            V4 if f[13] == 0 && f[23] == 17 => Some(f[33]),
            V6 if f[13] == 0xdd && f[20] == 17 => Some(f[53]),
            _ => None,
        }
    }

    /// A frame that teaches the host the link address of `from`.
    fn teaches(self, from: u8) -> Vec<u8> {
        match self {
            V4 => {
                let mut asks = arp_request();
                // The sender's address (RFC 826).
                asks[31] = from;
                asks
            }
            V6 => {
                let head = [135, 0, 0, 0, 0, 0, 0, 0];
                icmpv6(from, [&head[..], &six(1), &[1, 1], &mac(from)].concat())
            }
        }
    }
}

fn icmpv6(from: u8, mut message: Vec<u8>) -> Vec<u8> {
    let len = message.len() as u8;
    let check = sum(&[&six(from), &six(1), &[0, len, 0, 58], &message]);
    message[2..4].copy_from_slice(&check.to_be_bytes());
    let head = [0x60, 0, 0, 0, 0, len, 58, 255];
    super::put_off::frame(0x86dd, &[&head[..], &six(from), &six(1), &message].concat())
}

/// The neighbor whose link address the frame asks for.
pub const fn asked_for(f: &[u8]) -> Option<u8> {
    match [f[12], f[13]] {
        [8, 6] if f[21] == 1 => Some(f[41]),
        [0x86, 0xdd] if f[20] == 58 && f[54] == 135 => Some(f[77]),
        _ => None,
    }
}

struct Host {
    family: Family,
    net: OwnedNet,
    wire: Wire,
    /// In milliseconds.
    now: u64,
}

impl Host {
    /// A host with eight places for neighbors, all of them taken.
    fn new(family: Family) -> Self {
        Self::with_places(family, KNOWN.len())
    }

    /// A host with `places` places for neighbors; [`KNOWN`] take theirs.
    fn with_places(family: Family, places: usize) -> Self {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .neighbors(places)
            .build(&mut wire, Time::ZERO)
            .unwrap();
        let prefix = match family {
            V4 => 24,
            V6 => 64,
        };
        net.set_ip_addrs(&[Cidr::new(family.host(1), prefix).unwrap()])
            .unwrap();
        let mut host = Self {
            family,
            net,
            wire,
            now: 0,
        };
        // Until the address is tested and the router solicitations end.
        for _ in 0..2_000 {
            host.polled(10, usize::MAX);
        }
        host.wire.rx.extend(KNOWN.map(|from| family.teaches(from)));
        host.polled(1, usize::MAX);
        host
    }

    /// What goes in a poll `ms` later, when the device takes `room` frames.
    fn polled(&mut self, ms: u64, room: usize) -> Vec<Vec<u8>> {
        self.now += ms;
        self.wire.room = room;
        self.net.poll(Time::from_millis(self.now), &mut self.wire);
        core::mem::take(&mut self.wire.tx)
    }

    fn socket(&mut self, port: u16) -> UdpSocket {
        self.net
            .bind_udp(port, UdpBuffers::new(), UdpOptions::new())
            .unwrap()
    }

    /// Sends datagrams to `to` until the socket takes no more.
    fn fill(&mut self, socket: &UdpSocket, to: u8) {
        let to = (self.family.host(to), 2000);
        while self.net.udp_mut(socket).send_to(&[7], to).is_ok() {}
    }

    /// The host asks for each of `new` within `polls` polls of `room` frames, though
    /// a socket always has datagrams for a host it knows.
    fn asks_in(mut self, new: impl IntoIterator<Item = u8>, polls: usize, room: usize) {
        let busy = self.socket(1000);
        let mut asked = Vec::new();
        for _ in 0..polls {
            self.fill(&busy, KNOWN.start);
            asked.extend(self.polled(1, room).iter().filter_map(|f| asked_for(f)));
        }
        for host in new {
            assert!(asked.contains(&host), "{host}: {:?} {asked:?}", self.family);
        }
    }
}

/// The sockets to five new neighbors, with a datagram each.
fn five_new(host: &mut Host) -> Vec<UdpSocket> {
    (NEW..NEW + 5)
        .zip(1001..)
        .map(|(to, port)| {
            let socket = host.socket(port);
            host.fill(&socket, to);
            socket
        })
        .collect()
}

/// With free places none of the lookups waits for another: all of them go in the poll
/// after the first one that the device ended.
#[test]
fn five_new_neighbors_take_free_places_together() {
    for family in [V4, V6] {
        let mut host = Host::with_places(family, 2 * KNOWN.len());
        let _sockets = five_new(&mut host);
        host.asks_in(NEW..NEW + 5, 2, 10);
    }
}

/// The limit of what goes inside the host ends each poll, not the device.
#[test]
fn a_new_neighbor_has_its_turn_while_the_host_sends_to_itself() {
    for family in [V4, V6] {
        let mut host = Host::new(family);
        let inside: Vec<_> = (1001..1007).map(|port| host.socket(port)).collect();
        let socket = host.socket(1007);
        host.fill(&socket, NEW);
        let mut asked = false;
        for _ in 0..8 {
            for socket in &inside {
                host.fill(socket, 1);
            }
            asked |= host
                .polled(1, usize::MAX)
                .iter()
                .any(|f| asked_for(f) == Some(NEW));
        }
        assert!(asked, "{family:?}");
    }
}

/// A device that takes no frame costs no neighbor its place: when it takes them
/// again, the host sends to all it knew without asking for one.
#[test]
fn no_place_is_lost_while_the_device_takes_nothing() {
    for family in [V4, V6] {
        let mut host = Host::new(family);
        let new: Vec<_> = (0..8)
            .map(|k| (host.socket(2000 + k), 100 + k as u8))
            .collect();
        for (socket, to) in &new {
            host.fill(socket, *to);
        }
        let known: Vec<_> = KNOWN
            .zip(1000..)
            .map(|(to, port)| (host.socket(port), to))
            .collect();
        for (socket, to) in &known {
            host.fill(socket, *to);
        }
        for _ in 0..50 {
            assert_eq!(host.polled(1, 0), Vec::<Vec<u8>>::new());
        }
        let sent = host.polled(1, 8);
        assert!(sent.iter().all(|f| asked_for(f).is_none()), "{family:?}");
    }
}

/// The device ends a poll before a datagram has gone whose route went away. The
/// refusal is for the socket that sent it, not for the next one in its place.
#[test]
fn a_refusal_at_a_full_device_is_for_its_own_socket() {
    let mut host = Host::new(V4);
    let gateway = Ipv4Address::from(four(KNOWN.start));
    host.net
        .set_routes(&[Route::new_ipv4_gateway(gateway)])
        .unwrap();
    let new = host.socket(1001);
    host.fill(&new, NEW);
    // One sends the frame that the device takes, the other the one it refuses.
    for port in [1002, 1003] {
        let busy = host.socket(port);
        host.fill(&busy, KNOWN.start);
    }
    let lost = host.socket(1004);
    let away = (Address::V4([192, 0, 2, 1]), 2000);
    host.net.udp_mut(&lost).send_to(&[7], away).unwrap();
    host.net.set_routes(&[]).unwrap();
    host.polled(1, 1);
    host.net.close(lost).unwrap();
    let next = host.socket(1005);
    host.polled(1, 1);
    assert_eq!(host.net.udp_mut(&next).take_error(), Ok(None));
}
