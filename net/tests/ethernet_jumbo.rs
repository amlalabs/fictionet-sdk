//! Send UDP datagrams across an Ethernet device with a jumbo MTU.

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_codec::{checksum::Internet, parse::Bytewise};
use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::udp;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// The device MTU: an IP datagram of up to 9000 octets.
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

fn iface(device: &mut Pipe, last: u8, seed: u64, icmp_capacity: usize) -> Interface {
    let mut config = Config::new(HardwareAddress::Ethernet(EthernetAddress([
        2, 0, 0, 0, 0, last,
    ])));
    config.icmp_queue_capacity = icmp_capacity;
    support::seed_sources(&mut config, seed);
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap();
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
        Self::with_icmp_capacity(fictionet_layer_ip::QUEUE)
    }

    fn with_icmp_capacity(capacity: usize) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut db = Pipe { rx: y, tx: x };
        let a = iface(&mut da, 1, 1, fictionet_layer_ip::QUEUE);
        let b = iface(&mut db, 2, 2, capacity);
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

    fn learn_neighbours(&mut self) {
        self.sa
            .get_mut::<udp::Socket<'_>>(self.ua)
            .send_slice(&[1], (IpAddress::v4(10, 0, 0, 2), 5001))
            .unwrap();
        self.settle();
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

/// The jumbo datagram: 1504 octets from 10.0.0.1 to 10.0.0.2 on a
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

/// A 3000-octet datagram on the 9000-octet link: one 3042-octet frame,
/// past the 1996-octet Ethernet envelope the receiver decodes
/// (protocols/link/src/ethernet.rs `decode`, stack `deliver_frame_eth`).
/// Linux takes any frame up to the device MTU. DST round 4: stress seeds
/// 2100045, 2119527, 2102101, 2104578 (every subject's jumbo datagram to
/// ours is lost).
#[test]
fn a_datagram_in_a_frame_over_1996_octets_crosses_a_9000_octet_link() {
    let (got, sent) = send(3000);
    assert!(
        sent.contains(&(14 + 20 + 8 + 3000)),
        "it went as one 3042-octet frame (frames A sent, by length: {sent:?})"
    );
    assert_eq!(
        got.map(|g| g.len()),
        Some(3000),
        "the 3000-octet datagram reaches the other host"
    );
}

fn ip_datagram(protocol: u8, data: &[u8]) -> Vec<u8> {
    let mut frame = vec![0; 34 + data.len()];
    frame[..14].copy_from_slice(&[2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 8, 0]);
    let ip = &mut frame[14..];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&(20 + data.len() as u16).to_be_bytes());
    ip[8..10].copy_from_slice(&[64, protocol]);
    ip[12..20].copy_from_slice(&[10, 0, 0, 1, 10, 0, 0, 2]);
    let mut sum = Internet::new();
    sum.run(&ip[..20]);
    ip[10..12].copy_from_slice(&sum.value().to_be_bytes());
    ip[20..].copy_from_slice(data);
    frame
}

fn echo_request(data: &[u8], sequence: u16) -> Vec<u8> {
    let mut icmp = vec![0; 8 + data.len()];
    icmp[0] = 8;
    icmp[4..6].copy_from_slice(&7u16.to_be_bytes());
    icmp[6..8].copy_from_slice(&sequence.to_be_bytes());
    icmp[8..].copy_from_slice(data);
    let mut sum = Internet::new();
    sum.run(&icmp);
    icmp[2..4].copy_from_slice(&sum.value().to_be_bytes());
    ip_datagram(1, &icmp)
}

#[test]
fn an_echo_reply_that_fits_the_jumbo_mtu_keeps_all_its_data() {
    let mut w = World::new();
    w.learn_neighbours();

    let data: Vec<u8> = (0..3000).map(|i| (i % 251) as u8).collect();
    let request = echo_request(&data, 1);
    w.db.rx.borrow_mut().push_back(request);
    w.b.poll(Instant::from_millis(1), &mut w.db, &mut w.sb);
    let reply = w.da.rx.borrow_mut().pop_front().expect("an echo reply");
    assert_eq!(reply.len(), 14 + 20 + 8 + data.len());
    assert_eq!(reply[14 + 20], 0);
    assert_eq!(reply[14 + 20 + 8..], data);
}

#[test]
fn outbound_icmp_messages_use_the_configured_queue_capacity() {
    for capacity in [5, 1, 0] {
        let mut w = World::with_icmp_capacity(capacity);
        w.learn_neighbours();
        for sequence in 0..5 {
            w.db.rx
                .borrow_mut()
                .push_back(ip_datagram(253, &[sequence; 32]));
        }
        w.b.poll(Instant::from_millis(1), &mut w.db, &mut w.sb);
        let replies = w.da.rx.borrow();
        // Errors never take the last place of a queue of two or more: it
        // stays for the host's own IGMP and MLD reports.
        let places = if capacity < 2 { capacity } else { capacity - 1 };
        assert_eq!(replies.len(), places);
        for (sequence, reply) in replies.iter().enumerate() {
            assert_eq!(&reply[34..36], &[3, 2]);
            assert_eq!(reply[62], sequence as u8);
        }
    }
}
