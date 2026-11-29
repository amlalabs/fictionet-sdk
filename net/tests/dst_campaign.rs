//! Cases found by the DST campaign (difftest `--part dst`), each a seed's
//! failure reduced to the facade.
//!
//! Jumbo frames (seed 2025427, `DST_PROFILE=stress`, device MTU 9000): a
//! UDP socket on an Ethernet device whose MTU is 9000 takes a 1504-octet
//! datagram (its size limit follows the device MTU), but the link layer
//! refuses every IP datagram over 1500 octets (`fictionet_layer_link::MTU`
//! for IPv4, `nd::MAX_ETHERNET_MTU` for IPv6), so the datagram never leaves
//! and the application is told nothing. Linux sends it whole on such a
//! device (RFC 894: the datagram fits the link's MTU).
//!
//! Reassembly bounded by the device MTU (seed 2100084, `DST_PROFILE=stress`,
//! device MTU 576): a 556-octet UDP datagram in 64-octet IPv4 fragments,
//! 584 octets whole, is reassembled and then discarded, because
//! `layers/ip/src/v4.rs` `reassembled` drops a whole datagram longer than
//! the device MTU (`ip.host.config.mtu`). The stack's reassembly room is
//! 1504 data octets (`stack::REASSEMBLY_DATA`), and reassembly exists for
//! datagrams longer than the link's MTU; Linux reassembles up to 65535
//! octets whatever the MTU. On a 1500-octet device the same check drops a
//! reassembled datagram of 1501 to 1524 octets.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::udp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// The device MTU of the seed: an IP datagram of up to 9000 octets.
const MTU: usize = 9000;

struct Pipe {
    rx: Shared,
    tx: Shared,
}

struct Rx(Vec<u8>);
struct Tx(Shared);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        // smoltcp's convention: the Ethernet frame without its FCS.
        caps.max_transmission_unit = MTU + 14;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8, seed: u64) -> Interface {
    let mut config = Config::new(HardwareAddress::Ethernet(EthernetAddress([
        2, 0, 0, 0, 0, last,
    ])));
    support::seed_sources(&mut config, seed);
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    ua: SocketHandle,
    ub: SocketHandle,
    /// Frames A put on the link, by length.
    a_sent: Vec<usize>,
}

impl World {
    fn new() -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe { rx: y, tx: x };
        let a = iface(&mut da, 1, 1);
        let b = iface(&mut db, 2, 2);
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let buffer = || udp::PacketBuffer::new(meta(), vec![0; 4 * MTU]);
        let mut u1 = udp::Socket::new(buffer(), buffer());
        u1.bind(5000).unwrap();
        let mut u2 = udp::Socket::new(buffer(), buffer());
        u2.bind(5001).unwrap();
        let mut sa = SocketSet::new(vec![]);
        let mut sb = SocketSet::new(vec![]);
        let ua = sa.add(u1);
        let ub = sb.add(u2);
        Self {
            a,
            b,
            da,
            db,
            sa,
            sb,
            ua,
            ub,
            a_sent: Vec::new(),
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(0);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.a_sent.extend(self.da.tx.borrow().iter().map(Vec::len));
            self.b.poll(now, &mut self.db, &mut self.sb);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }
}

/// Sends `len` octets from A to B; what B got and the lengths of the
/// frames A put on the link.
fn send(len: usize) -> (Option<Vec<u8>>, Vec<usize>) {
    let mut w = World::new();
    let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(&data, (IpAddress::v4(10, 0, 0, 2), 5001))
        .expect("the socket takes a datagram that fits the device MTU");
    for _ in 0..4 {
        w.settle();
    }
    let got =
        w.sb.get_mut::<udp::Socket<'_>>(w.ub)
            .recv()
            .ok()
            .map(|(d, _)| d.to_vec());
    assert!(
        got.as_ref().is_none_or(|g| *g == data),
        "the data arrives intact"
    );
    (got, w.a_sent)
}

/// The same path with a datagram under 1500 octets: it arrives.
#[test]
fn a_datagram_under_1500_octets_crosses_a_9000_octet_link() {
    let (got, sent) = send(1400);
    assert_eq!(got.map(|g| g.len()), Some(1400), "frames A sent: {sent:?}");
}

/// The seed's first datagram: 1504 octets from 10.0.0.1 to 10.0.0.2 on a
/// 9000-octet link, a 1532-octet IP datagram. It must arrive, in one frame.
#[test]
fn a_datagram_over_1500_octets_crosses_a_9000_octet_link() {
    let (got, sent) = send(1504);
    assert_eq!(
        got.map(|g| g.len()),
        Some(1504),
        "the 1504-octet datagram reaches the other host (frames A sent, by length: {sent:?})"
    );
    assert!(
        sent.contains(&(14 + 20 + 8 + 1504)),
        "it went as one 1546-octet frame (frames A sent, by length: {sent:?})"
    );
}

/// A bare-IP device (no link header) with MTU `mtu`.
struct Bare {
    rx: Shared,
    tx: Shared,
    mtu: usize,
}

impl Device for Bare {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = self.mtu;
        caps
    }
}

fn ones(octets: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    for pair in octets.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], *pair.get(1).unwrap_or(&0)]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An IPv4 fragment from 10.0.0.2 to 10.0.0.1: UDP octets `data` at octet
/// `offset` of the whole datagram's data.
fn fragment(offset: usize, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + data.len()];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + data.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&2932u16.to_be_bytes());
    let flags = (offset / 8) as u16 | if more { 0x2000 } else { 0 };
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&[10, 0, 0, 2]);
    p[16..20].copy_from_slice(&[10, 0, 0, 1]);
    let sum = ones(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(data);
    p
}

/// A `payload`-octet UDP datagram (checksum zero, RFC 768: none) to port
/// 5001 of a host on a bare-IP device of MTU `mtu`, in 64-octet fragments
/// sent last first as the seed sends them: whether the socket gets it.
fn reassembled_on(mtu: usize, payload: usize) -> bool {
    let rx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let tx: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut device = Bare {
        rx: rx.clone(),
        tx,
        mtu,
    };
    let mut config = Config::new(HardwareAddress::Ip);
    support::seed_sources(&mut config, 3);
    let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap());
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let buffer = || udp::PacketBuffer::new(meta(), vec![0; 8192]);
    let mut socket = udp::Socket::new(buffer(), buffer());
    socket.bind(5001).unwrap();
    let mut set = SocketSet::new(vec![]);
    let handle = set.add(socket);
    let mut udp = vec![0x13, 0x89, 0x13, 0x89];
    udp.extend_from_slice(&((8 + payload) as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend((0..payload).map(|i| i as u8));
    let total = udp.len();
    let mut offset = total.div_ceil(64) * 64;
    while offset > 0 {
        offset -= 64;
        let end = (offset + 64).min(total);
        rx.borrow_mut()
            .push_back(fragment(offset, end < total, &udp[offset..end]));
    }
    let _ = iface.poll(Instant::from_millis(10), &mut device, &mut set);
    let _ = iface.poll(Instant::from_millis(11), &mut device, &mut set);
    set.get_mut::<udp::Socket<'_>>(handle)
        .recv()
        .is_ok_and(|(d, _)| d.len() == payload)
}

/// The control: a datagram that fits the device MTU whole is delivered.
#[test]
fn a_reassembled_datagram_within_the_device_mtu_is_delivered() {
    assert!(reassembled_on(1500, 1400));
    assert!(reassembled_on(576, 548));
}

/// The seed: 556 octets of UDP data, 584 octets whole, on a 576-octet
/// device.
#[test]
fn a_reassembled_datagram_longer_than_a_576_octet_device_mtu_is_delivered() {
    assert!(
        reassembled_on(576, 556),
        "the 584-octet datagram is delivered"
    );
}

/// The stack's reassembly room, 1504 data octets (`REASSEMBLY_DATA`), on a
/// 1500-octet device: 1496 octets of UDP data, 1524 octets whole.
#[test]
fn a_reassembled_datagram_of_1524_octets_is_delivered_on_a_1500_octet_device() {
    assert!(
        reassembled_on(1500, 1496),
        "the 1524-octet datagram is delivered"
    );
}
