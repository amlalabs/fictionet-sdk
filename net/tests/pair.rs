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

/// The ones' complement sum of `parts`, folded (RFC 1071).
fn ones(parts: &[&[u8]]) -> u16 {
    let mut sum: u32 = 0;
    for part in parts {
        for pair in part.chunks(2) {
            let word = (u32::from(pair[0]) << 8) | u32::from(*pair.get(1).unwrap_or(&0));
            sum += word;
        }
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An IPv4 header from `source` to `destination` for a datagram or
/// fragment of `length` octets.
fn ipv4(
    protocol: u8,
    id: u16,
    flags: u16,
    source: [u8; 4],
    destination: [u8; 4],
    length: usize,
) -> Vec<u8> {
    let mut h = vec![0u8; 20];
    h[0] = 0x45;
    h[2..4].copy_from_slice(&(length as u16).to_be_bytes());
    h[4..6].copy_from_slice(&id.to_be_bytes());
    h[6..8].copy_from_slice(&flags.to_be_bytes());
    h[8] = 64;
    h[9] = protocol;
    h[12..16].copy_from_slice(&source);
    h[16..20].copy_from_slice(&destination);
    let sum = ones(&[&h]);
    h[10..12].copy_from_slice(&sum.to_be_bytes());
    h
}

#[test]
fn a_fragmented_udp_datagram_is_reassembled_end_to_end() {
    let mut w = World::new(Medium::Ip);
    let you = [10, 0, 0, 2];
    let me = [10, 0, 0, 1];
    let data: Vec<u8> = (0..1200).map(|i| (i % 251) as u8).collect();
    let mut udp = vec![0x13, 0x89, 0x13, 0x88];
    udp.extend_from_slice(&((8 + data.len()) as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend_from_slice(&data);
    let length = (udp.len() as u16).to_be_bytes();
    let pseudo = [&you[..], &me[..], &[0, 17], &length[..]].concat();
    let sum = ones(&[&pseudo, &udp]);
    udp[6..8].copy_from_slice(&sum.to_be_bytes());
    let mut second = ipv4(17, 0x4242, 100, you, me, 20 + udp.len() - 800);
    second.extend_from_slice(&udp[800..]);
    let mut first = ipv4(17, 0x4242, 0x2000, you, me, 20 + 800);
    first.extend_from_slice(&udp[..800]);
    w.da.rx.borrow_mut().push_back(second);
    w.da.rx.borrow_mut().push_back(first);
    w.settle();
    let mut sink = vec![0; 4096];
    let (n, meta) =
        w.sa.get_mut::<udp::Socket<'_>>(w.ua)
            .recv_slice(&mut sink)
            .unwrap();
    assert_eq!(&sink[..n], &data[..]);
    assert_eq!(meta.endpoint.port, 5001);
}

/// The frames the client's interface sends now, taken off the link before
/// the server sees them.
fn intercept(w: &mut World) -> Vec<Vec<u8>> {
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    w.db.rx.borrow_mut().drain(..).collect()
}

/// An ICMP Destination Unreachable with `code` and `mtu` from the server's
/// address, quoting `frame`'s header and eight octets.
fn unreachable(code: u8, mtu: u16, frame: &[u8]) -> Vec<u8> {
    let mut icmp = vec![3, code, 0, 0, 0, 0];
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(&frame[..28]);
    let sum = ones(&[&icmp]);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = ipv4(1, 7, 0, [10, 0, 0, 2], [10, 0, 0, 1], 20 + icmp.len());
    p.extend_from_slice(&icmp);
    p
}

#[test]
fn icmp_errors_reach_the_tcp_connection_they_quote() {
    let mut w = World::new(Medium::Ip);
    w.now += 1;
    w.sa.get_mut::<tcp::Socket<'_>>(w.client)
        .send_slice(&[1; 100])
        .unwrap();
    let sent = intercept(&mut w);
    assert_eq!(sent.len(), 1);
    // A soft error (RFC 1122 4.2.3.9): kept for the application, the
    // connection goes on.
    w.da.rx.borrow_mut().push_back(unreachable(1, 0, &sent[0]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    let error = client.take_icmp_error().expect("a soft error kept");
    assert_eq!((error.kind, error.code), (3, 1));
    assert_eq!(client.state(), tcp::State::Established);
    // Fragmentation needed with an MTU of 576 (RFC 1191): later segments
    // fit it.
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(4, 576, &sent[0]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let more: Vec<u8> = (0..2000).map(|i| i as u8).collect();
    w.sa.get_mut::<tcp::Socket<'_>>(w.client)
        .send_slice(&more)
        .unwrap();
    w.now += 2000;
    let frames = intercept(&mut w);
    assert!(!frames.is_empty());
    for f in &frames {
        assert!(
            f.len() <= 576,
            "a {}-octet datagram past the path MTU",
            f.len()
        );
    }
    w.db.rx.borrow_mut().extend(frames);
    let mut got = Vec::new();
    let mut sink = vec![0; 65535];
    for _ in 0..20 {
        w.settle();
        let n =
            w.sb.get_mut::<tcp::Socket<'_>>(w.server)
                .recv_slice(&mut sink)
                .unwrap();
        got.extend_from_slice(&sink[..n]);
        w.now += 1000;
    }
    let mut want = vec![1; 100];
    want.extend_from_slice(&more);
    assert_eq!(got, want, "every octet arrives, the lost segment resent");
    // An error quoting a sequence number not in flight is ignored (RFC
    // 5927 section 4.1).
    w.da.rx.borrow_mut().push_back(unreachable(1, 0, &sent[0]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(w.client).take_icmp_error(),
        None
    );
}
