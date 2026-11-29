//! The receive limit is the host's own setting (its receive buffer), not
//! the device MTU it sends with: a frame longer than the device MTU that
//! fits the receive buffer is taken, as Linux's stack takes it (Linux does
//! not check a received packet against the MTU; the driver's buffer
//! decides). Ruling 2026-11-29 on DST round 6 (R6-L1): since d779e8bd8c
//! (`Link::ethernet_frame_limit` = device MTU + 14) a frame over the device
//! MTU is dropped. Stress seeds 6100892 (an unfragmented IPv4 datagram of
//! 1,421 payload octets to a host on a 1,280-octet device) and 6103380 (982
//! on 1,000), and nine more: smoltcp and gVisor deliver them, ours drops
//! them.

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

struct Pipe {
    rx: Shared,
    tx: Shared,
    /// The device MTU (IP octets).
    mtu: usize,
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
        caps.max_transmission_unit = self.mtu + 14;
        caps
    }
}

fn iface(device: &mut Pipe, last: u8, seed: u64) -> Interface {
    let mut config = Config::new(HardwareAddress::Ethernet(EthernetAddress([
        2, 0, 0, 0, 0, last,
    ])));
    config.receive_limit = 1500 + 14;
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
    /// A on a device of MTU `a_mtu`, B on one of `b_mtu`, on one link.
    fn new(a_mtu: usize, b_mtu: usize) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            mtu: a_mtu,
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            mtu: b_mtu,
        };
        let a = iface(&mut da, 1, 1);
        let b = iface(&mut db, 2, 2);
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let buffer = || udp::PacketBuffer::new(meta(), vec![0; 4 * 9000]);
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

/// Sends `len` octets from A (device MTU `a_mtu`) to B (device MTU
/// `b_mtu`); what B got and the lengths of the frames A put on the link.
fn send(a_mtu: usize, b_mtu: usize, len: usize) -> (Option<usize>, Vec<usize>) {
    let mut w = World::new(a_mtu, b_mtu);
    let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(&data, (IpAddress::v4(10, 0, 0, 2), 5001))
        .expect("the socket takes a datagram that fits A's device MTU");
    for _ in 0..4 {
        w.settle();
    }
    let got =
        w.sb.get_mut::<udp::Socket<'_>>(w.ub)
            .recv()
            .ok()
            .map(|(d, _)| {
                assert_eq!(d, &data[..], "the data arrives intact");
                d.len()
            });
    (got, w.a_sent)
}

/// Seed 6100892: a 1,421-octet datagram in one 1,463-octet frame (a
/// 1,449-octet IPv4 packet) reaches a host whose device MTU is 1,280.
#[test]
fn a_frame_over_the_device_mtu_within_the_receive_limit_is_taken() {
    let (got, sent) = send(1500, 1280, 1421);
    assert!(
        sent.contains(&(14 + 20 + 8 + 1421)),
        "A sent it as one 1463-octet frame (frames A sent, by length: {sent:?})"
    );
    assert_eq!(
        got,
        Some(1421),
        "the 1463-octet frame to the 1280-octet device was dropped"
    );
}

/// Seed 6103380: 982 octets (a 1,010-octet IPv4 packet) to a host whose
/// device MTU is 1,000.
#[test]
fn a_frame_just_over_the_device_mtu_is_taken() {
    let (got, sent) = send(1500, 1000, 982);
    assert!(sent.contains(&(14 + 20 + 8 + 982)), "frames: {sent:?}");
    assert_eq!(
        got,
        Some(982),
        "the 1024-octet frame to the 1000-octet device was dropped"
    );
}

/// Control: a datagram within B's device MTU arrives.
#[test]
fn a_frame_within_the_device_mtu_is_taken() {
    let (got, _) = send(1500, 1280, 1200);
    assert_eq!(got, Some(1200));
}
