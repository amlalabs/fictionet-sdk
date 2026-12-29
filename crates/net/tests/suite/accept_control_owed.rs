//! Which ICMP message is owed for which packet, checked through public calls alone.
//! The test keeps its own list of what the RFCs make the host owe and compares every
//! frame the device is given with it: none missing, none twice, none for no packet.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, OwnedNet};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
}

type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Link {
    rx: Queue,
    tx: Queue,
    frame: Vec<u8>,
    /// How many more frames the device takes.
    room: usize,
    medium: Medium,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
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
        self.tx
            .borrow_mut()
            .push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: if self.medium == Medium::Ethernet {
                1514
            } else {
                1500
            },
            ..DeviceCapabilities::default()
        }
    }
}

const ME4: [u8; 4] = [10, 0, 0, 2];
const PEER4: [u8; 4] = [10, 0, 0, 9];
const ME6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
const PEER6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];
/// How many messages the host keeps.
const RING: usize = 16;

fn network(medium: Medium) -> (Link, OwnedNet) {
    let mut link = Link {
        rx: Queue::default(),
        tx: Queue::default(),
        frame: Vec::new(),
        room: usize::MAX,
        medium,
    };
    let hardware = match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 2])),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(
        hardware,
        super::secrets_of(7, 7),
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(1024)
            .tcp_send_bytes(1024)
            .udp_sockets(1)
            .udp_datagrams(2)
            .udp_queue_bytes(2048),
    )
    .build(&mut link, Instant::from_millis(0))
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(Address::V4([10, 0, 0, 2]), 24).unwrap(),
        Cidr::new(
            Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
            64,
        )
        .unwrap(),
    ])
    .unwrap();
    (link, net)
}

fn sum(parts: &[&[u8]]) -> u16 {
    let mut sum: u64 = 0;
    for part in parts {
        for pair in part.chunks(2) {
            sum += u64::from(pair[0]) << 8 | u64::from(*pair.get(1).unwrap_or(&0));
        }
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn packet4(from: [u8; 4], to: [u8; 4], protocol: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&from);
    p[16..20].copy_from_slice(&to);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend_from_slice(payload);
    p
}

fn packet6(from: [u8; 16], to: [u8; 16], next: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&from);
    p[24..40].copy_from_slice(&to);
    p.extend_from_slice(payload);
    p
}

fn pseudo6(from: [u8; 16], to: [u8; 16], next: u8, len: usize) -> Vec<u8> {
    let mut v = from.to_vec();
    v.extend_from_slice(&to);
    v.extend_from_slice(&(len as u32).to_be_bytes());
    v.extend_from_slice(&[0, 0, 0, next]);
    v
}

fn echo(kind: u8, id: u16, pseudo: &[u8]) -> Vec<u8> {
    let mut m = vec![kind, 0, 0, 0, 0, 7];
    m.extend_from_slice(&id.to_be_bytes());
    m.extend_from_slice(b"echo data");
    let check = sum(&[pseudo, &m]);
    m[2..4].copy_from_slice(&check.to_be_bytes());
    m
}

fn datagram(id: u16, pseudo: &[u8]) -> Vec<u8> {
    let mut d = vec![0u8; 12];
    d[0..2].copy_from_slice(&id.to_be_bytes());
    d[2..4].copy_from_slice(&9u16.to_be_bytes());
    d[4..6].copy_from_slice(&12u16.to_be_bytes());
    let check = sum(&[pseudo, &d]);
    d[6..8].copy_from_slice(&check.to_be_bytes());
    d
}

/// A message the RFCs make the host owe: its version, type and code, and the number
/// of the packet it is about.
type Owed = (u8, u8, u8, u16);

/// Which message a packet the host sent is.
fn read(packet: &[u8]) -> Owed {
    let (version, header) = if packet[0] >> 4 == 6 {
        (6, 40)
    } else {
        (4, 20)
    };
    let m = &packet[header..];
    // An echo's sequence number, or the first two octets behind the quoted header.
    let at = if matches!((version, m[0]), (4, 0) | (6, 129)) {
        6
    } else {
        8 + header
    };
    (version, m[0], m[1], u16::from_be_bytes([m[at], m[at + 1]]))
}

/// `Icmp6RateLimited 9 1`, in ticks of 100 ms: whether one more error at `now` keeps it.
fn within(past: &[u64], now: u64) -> bool {
    let end = now / 100;
    past.iter().chain([&now]).map(|t| t / 100).all(|from| {
        let n = past.iter().filter(|&&t| from <= t / 100).count() as u64 + 1;
        n <= 9 + (end + 1 - from)
    })
}

type Arms = BTreeMap<&'static str, u64>;

fn hit(arms: &mut Arms, arm: &'static str) {
    *arms.entry(arm).or_default() += 1;
}

/// A packet of each kind, the message it makes the host owe, and whether that is an error.
fn arrival(kind: u64, id: u16) -> (Vec<u8>, Option<Owed>, bool) {
    match kind {
        0 => (
            packet4(PEER4, ME4, 1, &echo(8, id, &[])),
            Some((4, 0, 0, id)),
            false,
        ),
        1 => {
            let len = echo(128, id, &[]).len();
            let m = echo(128, id, &pseudo6(PEER6, ME6, 58, len));
            (packet6(PEER6, ME6, 58, &m), Some((6, 129, 0, id)), false)
        }
        2 => {
            let mut pseudo = PEER4.to_vec();
            pseudo.extend_from_slice(&ME4);
            pseudo.extend_from_slice(&[0, 17, 0, 12]);
            (
                packet4(PEER4, ME4, 17, &datagram(id, &pseudo)),
                Some((4, 3, 3, id)),
                true,
            )
        }
        3 => {
            let d = datagram(id, &pseudo6(PEER6, ME6, 17, 12));
            (packet6(PEER6, ME6, 17, &d), Some((6, 1, 4, id)), true)
        }
        4 => {
            let mut body = id.to_be_bytes().to_vec();
            body.extend_from_slice(&[0; 10]);
            (packet4(PEER4, ME4, 200, &body), Some((4, 3, 2, id)), true)
        }
        // An echo reply, and a datagram from a group: no message is owed.
        5 => (packet4(PEER4, ME4, 1, &echo(0, id, &[])), None, false),
        _ => (
            packet4([224, 0, 0, 1], ME4, 200, &id.to_be_bytes()),
            None,
            false,
        ),
    }
}

/// Every message owed leaves once, in order, for its packet; the reasons for none are the
/// ring and the limit on the rate of errors; `poll_at` answers at once while one is owed.
fn run(kinds: &[u64], crowd: bool, arms: &mut Arms) {
    for seed in 1..=400u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut link, mut net) = network(Medium::Ip);
        let mut owed: VecDeque<Owed> = VecDeque::new();
        let (mut sent4, mut sent6) = (Vec::new(), Vec::new());
        let mut now = 1000u64;
        let mut id = 0u16;
        net.poll(Instant::from_millis(now as i64), &mut link);
        link.tx.borrow_mut().clear();
        for _ in 0..60 {
            now += rng.below(3) * rng.below(if seed % 2 == 0 { 700 } else { 60 });
            let mut quiet = Vec::new();
            for _ in 0..rng.below(if crowd { 20 } else { 5 }) {
                id += 1;
                let (packet, message, error) =
                    arrival(kinds[rng.below(kinds.len() as u64) as usize], id);
                link.rx.borrow_mut().push_back(packet);
                let Some(message) = message else {
                    hit(arms, "nothing owed");
                    continue;
                };
                let past = if message.0 == 4 {
                    &mut sent4
                } else {
                    &mut sent6
                };
                if owed.len() >= RING {
                    hit(arms, "ring full");
                    quiet.push(message);
                } else if error && !within(past, now) {
                    hit(arms, "limit");
                    quiet.push(message);
                } else {
                    if error {
                        past.push(now);
                    }
                    let arm = match (message.0, error) {
                        (4, false) => "echo 4",
                        (_, false) => "echo 6",
                        (4, true) => "error 4",
                        _ => "error 6",
                    };
                    hit(arms, arm);
                    owed.push_back(message);
                }
            }
            link.room = if crowd && rng.below(3) == 0 {
                rng.below(3) as usize
            } else {
                usize::MAX
            };
            let room = link.room;
            net.poll(Instant::from_millis(now as i64), &mut link);
            let given: Vec<Owed> = link.tx.borrow_mut().drain(..).map(|p| read(&p)).collect();
            let expected: Vec<Owed> = owed.iter().copied().take(room).collect();
            assert_eq!(
                given, expected,
                "seed {seed} now {now}: messages sent (left), owed (right); quiet with a reason: {quiet:?}"
            );
            owed.drain(..given.len());
            let due = net.poll_at(Instant::from_millis(now as i64));
            if owed.is_empty() {
                hit(arms, "all sent");
            } else {
                hit(arms, "kept, device full");
                assert_eq!(due, Some(Instant::from_millis(now as i64)));
            }
        }
    }
    println!("{arms:?}");
}

#[test]
fn control_errors_over_ipv4_with_a_full_ring() {
    let mut arms = Arms::new();
    run(&[0, 2, 4, 5, 6], true, &mut arms);
    assert_eq!(arms.len(), 7);
}

/// The limit counts the errors the host sent. Ten refused datagrams while the ring is full
/// send no error; one that comes when the ring is empty again must be answered.
#[test]
fn control_errors_not_sent_do_not_count() {
    for (request, refused, error) in [(1, 3, (6, 1, 4, 99)), (0, 2, (4, 3, 3, 99))] {
        let (mut link, mut net) = network(Medium::Ip);
        let at = Instant::from_millis(1000);
        net.poll(at, &mut link);
        link.tx.borrow_mut().clear();
        link.room = 0;
        for id in 0..RING as u16 {
            link.rx.borrow_mut().push_back(arrival(request, id).0);
        }
        for id in 20..30 {
            link.rx.borrow_mut().push_back(arrival(refused, id).0);
        }
        net.poll(at, &mut link);
        link.room = usize::MAX;
        net.poll(at, &mut link);
        assert_eq!(link.tx.borrow_mut().drain(..).count(), RING);
        link.rx.borrow_mut().push_back(arrival(refused, 99).0);
        net.poll(at, &mut link);
        let sent: Vec<Owed> = link.tx.borrow().iter().map(|p| read(p)).collect();
        assert_eq!(sent, [error], "the first error owed at this time");
    }
}
