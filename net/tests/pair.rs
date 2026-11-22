//! Two interfaces on one in-memory link, Ethernet or bare IP: the TCP
//! handshake, data both ways, and a UDP datagram, through the whole stack.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    sent: Rc<RefCell<usize>>,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<usize>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        *self.1.borrow_mut() += 1;
        assert!(*self.1.borrow() < 100_000, "runaway sending");
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone(), self.sent.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.sent.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            _ => 1500,
        };
        caps
    }
}

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut iface = Interface::new(Config::new(hardware), device, Instant::from_millis(0));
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
    client: SocketHandle,
    server: SocketHandle,
    ua: SocketHandle,
    ub: SocketHandle,
    now: i64,
}

impl World {
    fn new(medium: Medium) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            rx: x.clone(),
            tx: y.clone(),
            medium,
            sent: n.clone(),
        };
        let mut db = Pipe {
            rx: y,
            tx: x,
            medium,
            sent: n,
        };
        let mut a = iface(&mut da, 1);
        let b = iface(&mut db, 2);
        let mut sa = SocketSet::new(vec![]);
        let mut sb = SocketSet::new(vec![]);
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        s.set_ack_delay(None);
        s.listen(80).unwrap();
        let server = sb.add(s);
        let mut c = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        c.set_ack_delay(None);
        c.connect(a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10000)
            .unwrap();
        let client = sa.add(c);
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let mut u1 = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
        );
        u1.bind(5000).unwrap();
        let mut u2 = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
        );
        u2.bind(5001).unwrap();
        let ua = sa.add(u1);
        let ub = sb.add(u2);
        let mut w = World {
            a,
            b,
            da,
            db,
            sa,
            sb,
            client,
            server,
            ua,
            ub,
            now: 0,
        };
        for _ in 0..4 {
            w.settle();
        }
        w
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da, &mut self.sa);
            self.b.poll(now, &mut self.db, &mut self.sb);
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }
}

fn exchange(medium: Medium) {
    let mut w = World::new(medium);
    assert!(
        w.sa.get::<tcp::Socket<'_>>(w.client).may_send(),
        "connected"
    );
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(w.server).state(),
        tcp::State::Established
    );
    let mut sink = vec![0; 65535];
    for round in 0..50 {
        w.now += 1;
        let data: Vec<u8> = (0..1000).map(|i| (i + round) as u8).collect();
        assert_eq!(
            w.sa.get_mut::<tcp::Socket<'_>>(w.client)
                .send_slice(&data)
                .unwrap(),
            1000
        );
        w.settle();
        let n =
            w.sb.get_mut::<tcp::Socket<'_>>(w.server)
                .recv_slice(&mut sink)
                .unwrap();
        assert_eq!(&sink[..n], &data[..]);
        w.settle();
    }
    w.now += 1;
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(&[9; 64], (IpAddress::v4(10, 0, 0, 2), 5001))
        .unwrap();
    w.settle();
    let (n, meta) =
        w.sb.get_mut::<udp::Socket<'_>>(w.ub)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(n, 64);
    assert_eq!(meta.endpoint.port, 5000);
}

#[test]
fn over_ip() {
    exchange(Medium::Ip);
}

#[test]
fn over_ethernet() {
    exchange(Medium::Ethernet);
}

#[test]
fn a_short_frame_is_padded_with_zeros() {
    let mut w = World::new(Medium::Ethernet);
    w.now += 1;
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(&[9; 4], (IpAddress::v4(10, 0, 0, 2), 5001))
        .unwrap();
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let f =
        w.db.rx
            .borrow_mut()
            .pop_front()
            .expect("the datagram's frame");
    assert_eq!(
        f.len(),
        60,
        "RFC 894: 14 + 20 + 8 + 4 octets padded to the minimum frame"
    );
    assert_eq!(u16::from_be_bytes([f[16], f[17]]), 32, "IP's total length");
    assert!(
        f[46..].iter().all(|&b| b == 0),
        "padded with octets of zero"
    );
    w.db.rx.borrow_mut().push_front(f);
    w.settle();
    let mut sink = [0; 16];
    let (n, _) =
        w.sb.get_mut::<udp::Socket<'_>>(w.ub)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(
        &sink[..n],
        &[9; 4],
        "the receiver reads IP's length, not the frame's"
    );
}
