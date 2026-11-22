//! Two interfaces with IPv6 addresses on one in-memory link, Ethernet or
//! bare IP: duplicate address detection, neighbour discovery, the TCP
//! handshake, data, and a UDP datagram, through the whole stack; and every
//! frame on the link checked against the rules of RFC 894, RFC 2464 and
//! RFC 4861 it must keep.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    log: Shared,
    rx: Shared,
    tx: Shared,
    medium: Medium,
    sent: Rc<RefCell<usize>>,
}

struct Rx(Vec<u8>);
struct Tx(Shared, Rc<RefCell<usize>>, Shared);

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
        self.2.borrow_mut().push_back(packet.clone());
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((
            Rx(p),
            Tx(self.tx.clone(), self.sent.clone(), self.log.clone()),
        ))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone(), self.sent.clone(), self.log.clone()))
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

const A: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const B: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

fn v6(a: u128) -> IpAddress {
    IpAddress::Ipv6(fictionet_net::wire::Ipv6Address::from_bits(a))
}

fn iface(device: &mut Pipe, last: u8, address: u128) -> Interface {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut config = Config::new(hardware);
    config.random_seed = u64::from(last);
    let mut iface = Interface::new(config, device, Instant::from_millis(0));
    iface.update_ip_addrs(|a| a.push(IpCidr::new(v6(address), 64)).unwrap());
    iface
}

struct World {
    a: Interface,
    b: Interface,
    da: Pipe,
    db: Pipe,
    sa: SocketSet<'static>,
    sb: SocketSet<'static>,
    log: Shared,
    now: i64,
}

impl World {
    fn new(medium: Medium) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let log: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            log: log.clone(),
            rx: x.clone(),
            tx: y.clone(),
            medium,
            sent: n.clone(),
        };
        let mut db = Pipe {
            log: log.clone(),
            rx: y,
            tx: x,
            medium,
            sent: n,
        };
        let a = iface(&mut da, 1, A);
        let b = iface(&mut db, 2, B);
        World {
            a,
            b,
            da,
            db,
            sa: SocketSet::new(vec![]),
            sb: SocketSet::new(vec![]),
            log,
            now: 0,
        }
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

    /// Runs the world to `until` milliseconds, a poll every `step`.
    fn run(&mut self, until: i64, step: i64) {
        while self.now < until {
            self.now += step;
            self.settle();
        }
    }
}

fn tcp_socket() -> tcp::Socket<'static> {
    let mut s = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 65535]),
    );
    s.set_ack_delay(None);
    s
}

/// The checks every Ethernet frame on the link must pass: at least 60
/// octets, the padding zeros (RFC 894, RFC 2464), and for IPv6 the
/// version, the payload length within the frame, a multicast destination
/// mapped as RFC 2464 section 7 says, and for Neighbor Discovery a Hop
/// Limit of 255 (RFC 4861).
fn check_frames(log: &Shared) -> (usize, usize) {
    let mut nd = 0;
    let mut v6 = 0;
    for f in log.borrow().iter() {
        assert!(
            f.len() >= 60,
            "RFC 894: the minimum frame, {} octets",
            f.len()
        );
        let kind = u16::from_be_bytes([f[12], f[13]]);
        if kind != 0x86dd {
            continue;
        }
        v6 += 1;
        let p = &f[14..];
        assert_eq!(p[0] >> 4, 6);
        let end = 40 + usize::from(u16::from_be_bytes([p[4], p[5]]));
        assert!(end <= p.len());
        assert!(p[end..].iter().all(|&b| b == 0), "padding of zeros");
        let destination = u128::from_be_bytes(p[24..40].try_into().unwrap());
        if destination >> 120 == 0xff {
            let g = destination.to_be_bytes();
            assert_eq!(&f[..6], &[0x33, 0x33, g[12], g[13], g[14], g[15]]);
        }
        if p[6] == 58 && (133..=137).contains(&p[40]) {
            nd += 1;
            assert_eq!(p[7], 255, "RFC 4861: Hop Limit 255");
        }
    }
    (nd, v6)
}

fn exchange(medium: Medium) {
    let mut w = World::new(medium);
    let mut server = tcp_socket();
    server.listen(80).unwrap();
    let server = w.sb.add(server);
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10000).unwrap();
    let client = w.sa.add(client);
    w.run(3000, 50);
    assert!(
        w.sa.get::<tcp::Socket<'_>>(client).may_send(),
        "the handshake over IPv6"
    );
    assert_eq!(
        w.sb.get::<tcp::Socket<'_>>(server).state(),
        tcp::State::Established
    );
    let mut sink = vec![0; 65535];
    for round in 0..20 {
        w.now += 1;
        let data: Vec<u8> = (0..1000).map(|i| (i + round) as u8).collect();
        assert_eq!(
            w.sa.get_mut::<tcp::Socket<'_>>(client)
                .send_slice(&data)
                .unwrap(),
            1000
        );
        w.settle();
        let n =
            w.sb.get_mut::<tcp::Socket<'_>>(server)
                .recv_slice(&mut sink)
                .unwrap();
        assert_eq!(&sink[..n], &data[..]);
        w.settle();
    }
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
    let ua = w.sa.add(u1);
    let ub = w.sb.add(u2);
    w.now += 1;
    w.sa.get_mut::<udp::Socket<'_>>(ua)
        .send_slice(&[9; 4], (v6(B), 5001))
        .unwrap();
    w.settle();
    let (n, meta) =
        w.sb.get_mut::<udp::Socket<'_>>(ub)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(n, 4);
    assert_eq!(meta.endpoint.port, 5000);
    if matches!(medium, Medium::Ethernet) {
        let (nd, v6) = check_frames(&w.log);
        assert!(
            nd >= 4,
            "tests of both addresses, a solicitation and its answer"
        );
        assert!(v6 > nd);
    }
}

#[test]
fn over_ethernet() {
    exchange(Medium::Ethernet);
}

#[test]
fn over_ip() {
    exchange(Medium::Ip);
}

#[test]
fn nothing_leaves_from_a_tentative_address() {
    let mut w = World::new(Medium::Ethernet);
    let mut client = tcp_socket();
    client.connect(w.a.context(), (v6(B), 80), 10000).unwrap();
    w.sa.add(client);
    w.run(500, 50);
    for f in w.log.borrow().iter() {
        if u16::from_be_bytes([f[12], f[13]]) == 0x86dd {
            let source = u128::from_be_bytes(f[22..38].try_into().unwrap());
            let p = &f[14..];
            let nd = p[6] == 58 && (133..=137).contains(&p[40]);
            assert!(
                nd || source != A,
                "RFC 4862 5.4: no packet from a tentative address"
            );
        }
    }
}
