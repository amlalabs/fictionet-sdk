//! A unit waiting for its neighbour's link address holds back no unit to
//! another neighbour. RFC 4861 section 7.2.2: "While waiting for address
//! resolution to complete, the sender MUST, for each neighbor, retain a
//! small queue of packets waiting for address resolution to complete." RFC
//! 1122 section 2.3.2.2: "The link layer SHOULD save (rather than discard)
//! at least one (the latest) packet of each set of packets destined to the
//! same unresolved IP address". Linux, with 100 silent addresses first,
//! sends the live peer's reset in under 1 ms.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

use super::memory::net_sized;

/// One TCP connection and one UDP socket.
const LIMITS: fictionet_net::Limits =
    net_sized(1, 128, 1, 1, fictionet_layer_udp::MIN_RECEIVE_BUFFER);

const MAC_A: [u8; 6] = [0x02, 0, 0, 0, 0, 0x0a];
const MAC_B: [u8; 6] = [0x02, 0, 0, 0, 0, 0x0b];

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of a wire: frames sent go to the other end's `rx`.
struct Pipe {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

fn pipes() -> (Pipe, Pipe) {
    let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
    (
        Pipe {
            rx: x.clone(),
            tx: y.clone(),
            frame: Vec::new(),
        },
        Pipe {
            rx: y,
            tx: x,
            frame: Vec::new(),
        },
    )
}

/// A network at 10.0.0.`last`/24 with hardware address `mac`.
fn host(device: &mut Pipe, mac: [u8; 6], seed: u64, last: u8) -> OwnedNet {
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(mac)),
        super::secrets_of(seed, last),
        LIMITS,
    )
    .build(device, Instant::ZERO)
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

/// The Internet checksum of `octets`, starting from `sum`.
fn checksum(mut sum: u32, octets: &[u8]) -> u16 {
    for pair in octets.chunks(2) {
        let hi = pair[0];
        let lo = if pair.len() > 1 { pair[1] } else { 0 };
        sum += u32::from(u16::from_be_bytes([hi, lo]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An Ethernet frame to `MAC_A` from `mac`: an IPv4 datagram from
/// 10.0.0.`from` to 10.0.0.1 carrying the TCP segment `payload`, its
/// checksum filled in.
fn to_a(mac: [u8; 6], from: u8, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&mac);
    f.extend_from_slice(&[0x08, 0x00]);
    let len = (20 + payload.len()) as u16;
    let mut ip = [
        0x45, 0, 0, 0, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, from, 10, 0, 0, 1,
    ];
    ip[2..4].copy_from_slice(&len.to_be_bytes());
    let sum = checksum(0, &ip);
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    f.extend_from_slice(&ip);
    let mut payload = payload.to_vec();
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&ip[12..20]);
    pseudo.extend_from_slice(&[0, 6]);
    pseudo.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    pseudo.extend_from_slice(&payload);
    let sum = checksum(0, &pseudo);
    payload[16..18].copy_from_slice(&sum.to_be_bytes());
    f.extend_from_slice(&payload);
    f.resize(f.len().max(60), 0);
    f
}

/// A TCP SYN from port 40000 to `port`.
fn syn(port: u16) -> Vec<u8> {
    let mut t = vec![0; 20];
    t[0..2].copy_from_slice(&40000u16.to_be_bytes());
    t[2..4].copy_from_slice(&port.to_be_bytes());
    t[4..8].copy_from_slice(&1000u32.to_be_bytes());
    t[12] = 5 << 4;
    t[13] = 0x02;
    t[14..16].copy_from_slice(&1024u16.to_be_bytes());
    t
}

/// Whether `f` is a reset to 10.0.0.2.
fn reset_to_b(f: &[u8]) -> bool {
    f[12..14] == [0x08, 0x00] && f[23] == 6 && f[30..34] == [10, 0, 0, 2] && f[47] & 0x04 != 0
}

/// Polls A and B each millisecond from 5 ms on; the milliseconds until A
/// sends a frame `wanted` picks.
fn first(
    a: &mut OwnedNet,
    da: &mut Pipe,
    b: &mut OwnedNet,
    db: &mut Pipe,
    wanted: impl Fn(&[u8]) -> bool,
) -> u64 {
    for ms in 5..60_000 {
        let t = Instant::from_millis(ms);
        let _ = a.poll(t, da);
        if db.rx.borrow().iter().any(|f| wanted(f)) {
            return (ms - 5) as u64;
        }
        let _ = b.poll(t, db);
    }
    panic!("A never sent it");
}

/// The stranger at 10.0.0.`last`: a made-up address on the link that
/// answers no ARP request.
const fn stranger(last: u8) -> [u8; 6] {
    [0x02, 0, 0, 0, 1, last]
}

/// The reset owed to B for a SYN to a closed port, owed after resets
/// to `strangers` silent neighbours, waits for none of them.
#[test]
fn a_tcp_reset_waits_for_no_other_neighbour() {
    let run = |strangers: u8| {
        let (mut da, mut db) = pipes();
        let mut a = host(&mut da, MAC_A, 4, 1);
        let mut b = host(&mut db, MAC_B, 5, 2);
        for i in 0..strangers {
            let f = to_a(stranger(100 + i), 100 + i, &syn(81));
            da.rx.borrow_mut().push_back(f);
        }
        da.rx.borrow_mut().push_back(to_a(MAC_B, 2, &syn(81)));
        first(&mut a, &mut da, &mut b, &mut db, reset_to_b)
    };
    let alone = run(0);
    assert!(alone <= 2, "control: {alone} ms");
    assert_eq!([run(1), run(2), run(3)], [alone; 3], "ms waited");
}

/// The ARP reply by which the host at 10.0.0.`last` tells A its address.
fn arp_reply(last: u8) -> Vec<u8> {
    let mut f = Vec::new();
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&stranger(last));
    f.extend_from_slice(&[0x08, 0x06, 0, 1, 8, 0, 6, 4, 0, 2]);
    f.extend_from_slice(&stranger(last));
    f.extend_from_slice(&[10, 0, 0, last]);
    f.extend_from_slice(&MAC_A);
    f.extend_from_slice(&[10, 0, 0, 1]);
    f.resize(60, 0);
    f
}

/// Resets to one neighbour leave in the order they were owed, once it told
/// its address; one owed between them to a silent neighbour waits on.
#[test]
fn resets_to_one_neighbour_keep_their_order() {
    let (mut da, db) = pipes();
    let mut a = host(&mut da, MAC_A, 4, 1);
    for (last, port) in [(100, 81), (101, 82), (100, 83)] {
        let f = to_a(stranger(last), last, &syn(port));
        da.rx.borrow_mut().push_back(f);
    }
    let mut sent = Vec::new();
    for ms in 0..1000 {
        if ms == 500 {
            da.rx.borrow_mut().push_back(arp_reply(100));
        }
        let _ = a.poll(Instant::from_millis(ms), &mut da);
        for f in db.rx.borrow_mut().drain(..) {
            if f[12..14] == [0x08, 0x00] {
                assert_eq!(f[30..34], [10, 0, 0, 100]);
                sent.push((ms, f[35]));
            }
        }
    }
    assert_eq!(sent, [(500, 81), (500, 83)]);
}
