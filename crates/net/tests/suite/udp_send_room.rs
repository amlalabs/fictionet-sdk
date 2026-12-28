//! The send and receive queues of a UDP socket have room for a datagram
//! whenever twice its octets are free, wherever the free octets lie:
//! `WouldBlock` on send, or a drop on receive, is for a queue with as many
//! datagrams as it holds, or without that room.

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{UdpRecvError, UdpSendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::Endpoint;
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;
use fictionet_net::{Limits, Net, OwnedNet, UdpSocket};

/// A bare IP link that delivers one arriving packet and takes `room` more
/// outgoing packets.
#[derive(Default)]
struct Link {
    room: usize,
    arrives: Option<Vec<u8>>,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.arrives.take()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.room -= 1;
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// How a datagram is queued.
#[derive(Clone, Copy, Debug)]
enum Call {
    SendTo,
    SendToWith,
    Commit,
}

const ENTRIES: usize = 6;
/// The octets of the queue.
const OCTETS: usize = 100 * UNIT;
/// Lengths below are in this many octets.
const UNIT: usize = 15;

/// A host with one socket, and the datagrams it should still hold.
struct Host {
    link: Link,
    net: OwnedNet,
    socket: UdpSocket,
    now: i64,
    queued: VecDeque<Vec<u8>>,
    next: u8,
}

impl Host {
    fn new() -> Self {
        let mut link = Link::default();
        let mut net = Net::builder(
            HardwareAddress::Ip,
            super::secrets_of(1, 1),
            Limits::new()
                .udp_sockets(1)
                .udp_datagrams(ENTRIES)
                .udp_queue_bytes(OCTETS),
        )
        .build(&mut link, Instant::ZERO)
        .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        let socket = net.bind_udp(1000).unwrap();
        Self {
            link,
            net,
            socket,
            now: 0,
            queued: VecDeque::new(),
            next: 0,
        }
    }

    /// Whether the queue has room for `len` octets: an entry is free, and
    /// twice the octets are (all of them in an empty queue).
    fn has_room(&self, len: usize) -> bool {
        let held: usize = self.queued.iter().map(Vec::len).sum();
        self.queued.len() < ENTRIES
            && len <= OCTETS
            && (self.queued.is_empty() || held + 2 * len <= OCTETS)
    }

    /// Queues `len` octets that no other datagram of the run has.
    fn send(&mut self, len: usize, call: Call) -> Result<(), UdpSendError> {
        self.next = self.next.wrapping_add(1);
        let data = vec![self.next; len];
        let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 2000);
        let mut udp = self.net.udp_mut(&self.socket);
        let answer = match call {
            Call::SendTo => udp.send_to(&data, to),
            Call::SendToWith => udp
                .send_to_with(len, to, |room| {
                    room.copy_from_slice(&data);
                    Some(())
                })
                .map(|filled| assert_eq!(filled, Some(()))),
            Call::Commit => match udp.reserve(len, to) {
                Ok(room) => {
                    room.copy_from_slice(&data);
                    udp.commit()
                }
                Err(e) => Err(e),
            },
        };
        if answer.is_ok() {
            self.queued.push_back(data);
        }
        answer
    }

    /// Polls with a link that takes `room` packets; the oldest datagrams go,
    /// each with its own octets.
    fn poll(&mut self, room: usize) {
        self.link.room = room;
        self.net
            .poll(Instant::from_millis(self.now), &mut self.link);
        self.now += 1;
        for packet in self.link.sent.drain(..) {
            let oldest = self.queued.pop_front().expect("nothing else was queued");
            assert_eq!(&packet[28..], &oldest[..]);
        }
    }
}

#[test]
fn a_wrapped_send_queue_takes_a_datagram_it_has_room_for() {
    for call in [Call::SendTo, Call::SendToWith, Call::Commit] {
        let mut host = Host::new();
        assert_eq!(host.send(50 * UNIT, call), Ok(()), "{call:?}");
        assert_eq!(host.send(20 * UNIT, call), Ok(()), "{call:?}");
        host.poll(1);
        assert_eq!(host.send(40 * UNIT, call), Ok(()), "{call:?}");
        // 20 and 40 units wait, 40 are free: 30 at the end of the queue's
        // memory and 10 between the two.
        assert!(host.has_room(15 * UNIT));
        assert_eq!(host.send(15 * UNIT, call), Ok(()), "{call:?}");
        host.poll(ENTRIES);
        assert!(host.queued.is_empty(), "{call:?}");
    }
}

#[test]
fn a_send_queue_blocks_only_without_room() {
    let mut host = Host::new();
    let mut random = 1u64;
    let mut draw = |below: u64| {
        random = random.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        (random >> 33) % below
    };
    let (mut took, mut blocked, mut wrongly) = (0, 0, Vec::new());
    for step in 0..20_000 {
        if draw(3) == 0 {
            host.poll(1);
            continue;
        }
        let bound = [3, 300, 900, 1473][usize::try_from(draw(4)).unwrap()];
        let len = usize::try_from(draw(bound)).unwrap();
        let call =
            [Call::SendTo, Call::SendToWith, Call::Commit][usize::try_from(draw(3)).unwrap()];
        let room = host.has_room(len);
        match host.send(len, call) {
            Ok(()) => took += 1,
            Err(UdpSendError::WouldBlock) => {
                blocked += 1;
                if room {
                    wrongly.push((step, call, len));
                }
            }
            Err(e) => panic!("{e:?}"),
        }
    }
    assert!(took > 1000 && blocked > 1000, "{took} {blocked}");
    assert_eq!(
        wrongly.len(),
        0,
        "of {blocked}, the first: {:?}",
        wrongly[0]
    );
}

/// A place given stays, with what was written there, when the next one is
/// refused, and is given up for one that is not.
#[test]
fn a_place_refused_leaves_the_one_before() {
    let mut host = Host::new();
    assert_eq!(host.send(50 * UNIT, Call::SendTo), Ok(()));
    assert_eq!(host.send(20 * UNIT, Call::SendTo), Ok(()));
    host.poll(1);
    assert_eq!(host.send(40 * UNIT, Call::SendTo), Ok(()));
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 2000);
    let mut udp = host.net.udp_mut(&host.socket);
    udp.reserve(5 * UNIT, to).unwrap().fill(0xee);
    assert_eq!(
        udp.reserve(60 * UNIT, to).map(|_| ()),
        Err(UdpSendError::WouldBlock)
    );
    assert_eq!(udp.commit(), Ok(()));
    host.queued.push_back(vec![0xee; 5 * UNIT]);
    let mut udp = host.net.udp_mut(&host.socket);
    udp.reserve(4 * UNIT, to).unwrap().fill(0xdd);
    udp.reserve(15 * UNIT, to).unwrap().fill(0xcc);
    assert_eq!(udp.commit(), Ok(()));
    host.queued.push_back(vec![0xcc; 15 * UNIT]);
    host.poll(ENTRIES);
    assert!(host.queued.is_empty());
}

/// A UDP datagram from the peer with `data`, without a checksum, in an IPv4
/// packet.
fn arrival(data: &[u8]) -> Vec<u8> {
    let udp = u16::try_from(8 + data.len()).unwrap();
    let mut p = vec![0x45, 0];
    p.extend((20 + udp).to_be_bytes());
    p.extend([0, 0, 0, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1]);
    let mut sum: u32 = p
        .chunks(2)
        .map(|c| u32::from(u16::from_be_bytes([c[0], c[1]])))
        .sum();
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    p[10..12].copy_from_slice(&(!u16::try_from(sum).unwrap()).to_be_bytes());
    p.extend(2000u16.to_be_bytes());
    p.extend(1000u16.to_be_bytes());
    p.extend(udp.to_be_bytes());
    p.extend([0, 0]);
    p.extend(data);
    p
}

#[test]
fn a_receive_queue_drops_only_without_room() {
    let mut host = Host::new();
    let mut random = 7u64;
    let mut draw = |below: u64| {
        random = random.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        usize::try_from((random >> 33) % below).unwrap()
    };
    let (mut took, mut dropped, mut wrongly) = (0, 0, Vec::new());
    for step in 0..20_000 {
        if draw(3) == 0 {
            let mut udp = host.net.udp_mut(&host.socket);
            let mut data = vec![0; OCTETS];
            match (udp.recv_from(&mut data), host.queued.pop_front()) {
                (Ok((len, _)), Some(oldest)) => assert_eq!(data[..len], oldest[..]),
                (Err(UdpRecvError::WouldBlock), None) => {}
                (got, held) => panic!("{step}: {got:?} for {held:?}"),
            }
            continue;
        }
        let bound = [3, 300, 900, 1472][draw(4)];
        let len = 1 + draw(bound);
        host.next = host.next.wrapping_add(1);
        let data = vec![host.next; len];
        let room = host.has_room(len);
        let before = host.net.udp(&host.socket).status().unwrap().recv_queue;
        host.link.arrives = Some(arrival(&data));
        host.net
            .poll(Instant::from_millis(host.now), &mut host.link);
        host.now += 1;
        let after = host.net.udp(&host.socket).status().unwrap().recv_queue;
        if after > before {
            took += 1;
            host.queued.push_back(data);
        } else {
            dropped += 1;
            if room {
                wrongly.push((step, len));
            }
        }
    }
    assert!(took > 1000 && dropped > 1000, "{took} {dropped}");
    assert_eq!(
        wrongly.len(),
        0,
        "of {dropped}, the first: {:?}",
        wrongly[0]
    );
}
