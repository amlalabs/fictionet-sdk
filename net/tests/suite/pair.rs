//! Two interfaces on one in-memory link, Ethernet or bare IP: the TCP
//! handshake, data both ways, and a UDP datagram, through the whole stack.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Interface, SocketHandle, SocketSet};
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
    let mut iface = Interface::new(
        super::config_of(hardware, u64::from(last)),
        device,
        Instant::from_millis(0),
    );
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

#[test]
fn idle_ethernet_tcp_slot_wakes_after_connect() {
    let mut world = World::new(Medium::Ethernet);
    let mut sockets = SocketSet::new(vec![]);
    let handle = sockets.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 256]),
        tcp::SocketBuffer::new(vec![0; 256]),
    ));
    let now = Instant::from_millis(world.now);
    world.a.poll(now, &mut world.da, &mut sockets);
    assert_eq!(
        world.a.poll_at(now, &sockets),
        Some(Instant::from_millis(world.now + 1000))
    );

    sockets
        .get_mut::<tcp::Socket<'_>>(handle)
        .connect(world.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10001)
        .unwrap();
    assert_eq!(world.a.poll_at(now, &sockets), Some(now));
    world.a.poll_egress(now, &mut world.da, &mut sockets);

    let frames = world.db.rx.borrow();
    assert_eq!(frames.len(), 1);
    assert_eq!(&frames[0][12..14], &[0x08, 0x00]);
    assert_eq!(frames[0][23], 6);
    assert_eq!(frames[0][47] & 0x02, 0x02);
}

/// An ICMP Destination Unreachable with `code` and `mtu` from the server's
/// address, carrying the supplied quote.
fn unreachable(code: u8, mtu: u16, quote: &[u8]) -> Vec<u8> {
    let mut icmp = vec![3, code, 0, 0, 0, 0];
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(quote);
    let sum = ones(&[&icmp]);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = ipv4(1, 7, 0, [10, 0, 0, 2], [10, 0, 0, 1], 20 + icmp.len());
    p.extend_from_slice(&icmp);
    p
}

#[test]
fn soft_icmp_error_does_not_survive_reconnect() {
    let mut w = World::new(Medium::Ip);
    w.now += 1;
    w.sa.get_mut::<tcp::Socket<'_>>(w.client)
        .send_slice(&[1; 100])
        .unwrap();
    let sent = intercept(&mut w);
    assert_eq!(sent.len(), 1);
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(1, 0, &sent[0][..28]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    assert_eq!(client.state(), tcp::State::Established);
    client.abort();
    assert_eq!(client.state(), tcp::State::Closed);
    assert_eq!(intercept(&mut w).len(), 1);

    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    client
        .connect(w.a.context(), (IpAddress::v4(10, 0, 0, 2), 80), 10001)
        .unwrap();
    assert_eq!(client.state(), tcp::State::SynSent);
    assert_eq!(client.take_icmp_error(), None);

    let sent = intercept(&mut w);
    assert_eq!(sent.len(), 1);
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(0, 0, &sent[0][..28]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    let error = client
        .take_icmp_error()
        .expect("a soft error on the new SYN");
    assert_eq!((error.kind, error.code), (3, 0));
    assert_eq!(client.state(), tcp::State::SynSent);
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
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(1, 0, &sent[0][..28]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    let error = client.take_icmp_error().expect("a soft error kept");
    assert_eq!((error.kind, error.code), (3, 1));
    assert_eq!(client.state(), tcp::State::Established);
    // Fragmentation needed with an MTU of 576 (RFC 1191): later segments
    // fit it.
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(4, 576, &sent[0][..28]));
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
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(1, 0, &sent[0][..28]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(w.client).take_icmp_error(),
        None
    );
}

/// A Fragmentation Needed reporting the smallest IPv4 MTU, 68 (RFC 791
/// section 3.2), about a TCP segment in flight: as Linux, IP keeps the path
/// at 552 (`net.ipv4.route.min_pmtu`) and sends on it without DF, TCP sizes
/// its segments to 552, and every one of 4000 octets reaches b.
#[test]
fn a_fragmentation_needed_at_mtu_68_keeps_a_tcp_connection_going() {
    let mut w = World::new(Medium::Ip);
    w.now += 1;
    let data: Vec<u8> = (0..4000u32).map(|i| (i * 7) as u8).collect();
    assert_eq!(
        w.sa.get_mut::<tcp::Socket<'_>>(w.client)
            .send_slice(&data)
            .unwrap(),
        4000
    );
    // The first segments are lost; one of them is quoted back.
    let sent = intercept(&mut w);
    assert!(!sent.is_empty(), "a sent segments");
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(4, 68, &sent[0][..28]));
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    let mut got = Vec::new();
    let mut sink = vec![0; 65535];
    for _ in 0..600 {
        w.now += 100;
        w.settle();
        let n =
            w.sb.get_mut::<tcp::Socket<'_>>(w.server)
                .recv_slice(&mut sink)
                .unwrap();
        got.extend_from_slice(&sink[..n]);
        if got.len() == data.len() {
            break;
        }
    }
    assert_eq!(got.len(), data.len(), "every octet reached b within 60 s");
    assert_eq!(got, data);
}

#[test]
fn tcp_ignores_icmp_quotes_without_the_full_sequence_number() {
    let mut w = World::new(Medium::Ip);
    w.now += 1;
    w.sa.get_mut::<tcp::Socket<'_>>(w.client)
        .send_slice(&[1; 100])
        .unwrap();
    let sent = intercept(&mut w);
    assert_eq!(sent.len(), 1);
    let now = Instant::from_millis(w.now);
    for quoted_len in 4..8 {
        w.da.rx
            .borrow_mut()
            .push_back(unreachable(1, 0, &sent[0][..20 + quoted_len]));
        w.a.poll(now, &mut w.da, &mut w.sa);
        let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
        assert_eq!(client.take_icmp_error(), None, "{quoted_len} quoted octets");
        assert_eq!(client.state(), tcp::State::Established);
    }
    w.da.rx
        .borrow_mut()
        .push_back(unreachable(1, 0, &sent[0][..28]));
    w.a.poll(now, &mut w.da, &mut w.sa);
    let client = w.sa.get_mut::<tcp::Socket<'_>>(w.client);
    let error = client
        .take_icmp_error()
        .expect("a complete quote is delivered");
    assert_eq!((error.kind, error.code), (3, 1));
}

#[test]
fn virtual_device_unpadded_short_frames_accepted_and_runts_rejected() {
    let mut w = World::new(Medium::Ethernet);
    w.now += 1;
    let ts = Instant::from_millis(w.now);

    // 1. Complete 42-byte unpadded ARP request (as emitted by Linux virtio-net
    //    and smoltcp): must be accepted and answered with a 60-byte ARP reply.
    let peer_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x99];
    let peer_ip = [10, 0, 0, 99];
    let my_ip = [10, 0, 0, 1];
    let mut arp42 = Vec::with_capacity(42);
    arp42.extend_from_slice(&[0xff; 6]);
    arp42.extend_from_slice(&peer_mac);
    arp42.extend_from_slice(&0x0806u16.to_be_bytes());
    arp42.extend_from_slice(&1u16.to_be_bytes()); // Ethernet
    arp42.extend_from_slice(&0x0800u16.to_be_bytes()); // IPv4
    arp42.push(6);
    arp42.push(4);
    arp42.extend_from_slice(&1u16.to_be_bytes()); // Request
    arp42.extend_from_slice(&peer_mac);
    arp42.extend_from_slice(&peer_ip);
    arp42.extend_from_slice(&[0; 6]);
    arp42.extend_from_slice(&my_ip);
    assert_eq!(arp42.len(), 42);

    // 2. Truncated 41-byte ARP request: must be rejected (no reply).
    w.da.rx.borrow_mut().push_back(arp42[..41].to_vec());
    w.a.poll(ts, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "truncated 41-byte ARP must be rejected"
    );

    // Now deliver the complete 42-byte ARP request.
    w.da.rx.borrow_mut().push_back(arp42);
    w.a.poll(ts, &mut w.da, &mut w.sa);
    let reply =
        w.db.rx
            .borrow_mut()
            .pop_front()
            .expect("complete 42-byte ARP request must be answered");
    assert_eq!(reply.len(), 60, "our own ARP reply is padded to 60 octets");
    assert_eq!(&reply[0..6], &peer_mac);
    assert_eq!(u16::from_be_bytes([reply[12], reply[13]]), 0x0806);
    assert_eq!(u16::from_be_bytes([reply[20], reply[21]]), 2);

    // 3. Complete 46-byte unpadded IPv4 UDP frame delivered through
    //    poll_ingress_single (the deliver_frame path): accepted; a truncated
    //    45-byte version claiming total_len=32: rejected.
    let payload = b"hi!!";
    let mut udp = vec![0x13, 0x89, 0x13, 0x88]; // 5001 -> 5000
    udp.extend_from_slice(&((8 + payload.len()) as u16).to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend_from_slice(payload);
    let ulen = (udp.len() as u16).to_be_bytes();
    let pseudo = [&[10, 0, 0, 2][..], &my_ip[..], &[0, 17], &ulen[..]].concat();
    let sum = ones(&[&pseudo, &udp]);
    udp[6..8].copy_from_slice(&sum.to_be_bytes());
    let mut eth46 = Vec::with_capacity(46);
    eth46.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    eth46.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    eth46.extend_from_slice(&0x0800u16.to_be_bytes());
    eth46.extend_from_slice(&ipv4(17, 1, 0, [10, 0, 0, 2], my_ip, 20 + udp.len()));
    eth46.extend_from_slice(&udp);
    assert_eq!(eth46.len(), 46);

    w.da.rx.borrow_mut().push_back(eth46[..45].to_vec());
    w.a.poll_ingress_single(ts, &mut w.da, &mut w.sa);
    assert!(
        w.sa.get_mut::<udp::Socket<'_>>(w.ua).recv().is_err(),
        "truncated 45-byte IPv4 frame must not be padded or delivered"
    );

    w.a.set_receive_limit(eth46.len() - 1);
    w.da.rx.borrow_mut().push_back(eth46.clone());
    w.a.poll_ingress_single(ts, &mut w.da, &mut w.sa);
    assert!(w.sa.get_mut::<udp::Socket<'_>>(w.ua).recv().is_err());

    // The link takes the frame padded to the 60-octet minimum.
    w.a.set_receive_limit(fictionet_layer_link::MIN_FRAME);
    w.da.rx.borrow_mut().push_back(eth46);
    w.a.poll_ingress_single(ts, &mut w.da, &mut w.sa);
    let (got, _) =
        w.sa.get_mut::<udp::Socket<'_>>(w.ua)
            .recv()
            .expect("complete 46-byte unpadded IPv4 UDP frame must be delivered");
    assert_eq!(got, payload);
    w.a.set_receive_limit(usize::MAX);

    // 4. Blind-pad forgery check: configure 10.0.0.0/23 (valid host address in
    //    a /23), receive a 41-byte ARP request truncated from target 10.0.0.1
    //    (missing final octet). Blind zero-padding would synthesize 10.0.0.0
    //    and emit a forged ARP reply; strict length validation must drop it.
    w.a.update_ip_addrs(|addrs| {
        addrs.clear();
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 0), 23))
            .unwrap();
    });
    let mut arp41_for_10_0_0_1 = Vec::with_capacity(42);
    arp41_for_10_0_0_1.extend_from_slice(&[0xff; 6]);
    arp41_for_10_0_0_1.extend_from_slice(&peer_mac);
    arp41_for_10_0_0_1.extend_from_slice(&0x0806u16.to_be_bytes());
    arp41_for_10_0_0_1.extend_from_slice(&1u16.to_be_bytes());
    arp41_for_10_0_0_1.extend_from_slice(&0x0800u16.to_be_bytes());
    arp41_for_10_0_0_1.push(6);
    arp41_for_10_0_0_1.push(4);
    arp41_for_10_0_0_1.extend_from_slice(&1u16.to_be_bytes());
    arp41_for_10_0_0_1.extend_from_slice(&peer_mac);
    arp41_for_10_0_0_1.extend_from_slice(&peer_ip);
    arp41_for_10_0_0_1.extend_from_slice(&[0; 6]);
    arp41_for_10_0_0_1.extend_from_slice(&[10, 0, 0]); // truncated 41st byte!
    assert_eq!(arp41_for_10_0_0_1.len(), 41);
    w.da.rx.borrow_mut().push_back(arp41_for_10_0_0_1);
    w.a.poll(ts, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "41-byte truncated ARP must NOT be zero-padded into a forged match for 10.0.0.0/23"
    );

    // Restore 10.0.0.1/24 for remaining checks.
    w.a.update_ip_addrs(|addrs| {
        addrs.clear();
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });

    // 5. 802.1Q VLAN-tagged ARP, truncated or complete, is not this untagged
    //    station's: RFC 826's frames are type 0806, a tagged frame's is 8100.
    let mut vlan_arp46 = Vec::with_capacity(46);
    vlan_arp46.extend_from_slice(&[0xff; 6]);
    vlan_arp46.extend_from_slice(&peer_mac);
    vlan_arp46.extend_from_slice(&0x8100u16.to_be_bytes());
    vlan_arp46.extend_from_slice(&0x0001u16.to_be_bytes()); // VID = 1
    vlan_arp46.extend_from_slice(&0x0806u16.to_be_bytes());
    vlan_arp46.extend_from_slice(&1u16.to_be_bytes());
    vlan_arp46.extend_from_slice(&0x0800u16.to_be_bytes());
    vlan_arp46.push(6);
    vlan_arp46.push(4);
    vlan_arp46.extend_from_slice(&1u16.to_be_bytes());
    vlan_arp46.extend_from_slice(&peer_mac);
    vlan_arp46.extend_from_slice(&peer_ip);
    vlan_arp46.extend_from_slice(&[0; 6]);
    vlan_arp46.extend_from_slice(&my_ip);
    assert_eq!(vlan_arp46.len(), 46);
    w.da.rx.borrow_mut().push_back(vlan_arp46[..45].to_vec());
    w.a.poll(ts, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "truncated 45-byte 802.1Q ARP must be rejected"
    );
    w.da.rx.borrow_mut().push_back(vlan_arp46);
    w.a.poll(ts, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "a complete 46-byte 802.1Q ARP is not answered: a tagged frame is not the station's"
    );

    // 6. IPv6 short-frame guard (RFC 8200 §4.7 / RFC 2675):
    //    - 54B IPv6 with NextHeader=59 (NoNextHeader), payload=0: valid complete frame
    //    - 56B IPv6 with NextHeader=0 (Hop-by-Hop), payload=0: truncated Jumbogram -> rejected
    //    - 59B IPv6 with NextHeader=58 (ICMPv6), payload=8: truncated -> rejected
    w.a.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 1), 64))
            .unwrap();
    });
    w.a.poll(Instant::from_millis(w.now), &mut w.da, &mut w.sa);
    w.a.poll(Instant::from_millis(w.now + 1000), &mut w.da, &mut w.sa);
    w.db.rx.borrow_mut().clear();
    let t6 = Instant::from_millis(w.now + 1100);
    let make_v6 = |next_hdr: u8, payload_len: u16, extra: &[u8]| {
        let mut f = Vec::new();
        f.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
        f.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
        f.extend_from_slice(&0x86ddu16.to_be_bytes());
        f.extend_from_slice(&[0x60, 0, 0, 0]);
        f.extend_from_slice(&payload_len.to_be_bytes());
        f.push(next_hdr);
        f.push(64);
        f.extend_from_slice(&0xfe80_0000_0000_0000_0000_0000_0000_0002u128.to_be_bytes());
        f.extend_from_slice(&0xfe80_0000_0000_0000_0000_0000_0000_0001u128.to_be_bytes());
        f.extend_from_slice(extra);
        f
    };
    // 56B Hop-by-Hop with payload=0 and truncated 2-byte ext header (if padded
    // with 4 zeros, Hop-by-Hop option type=0 pad1 + next=0 would be parsed!).
    // Use invalid unrecognized option (0xc0 = discard + send ICMPv6 Param Problem)
    // in bytes [0..2]: if blindly padded to 60B, IPv6 would process the ext header
    // and emit an ICMPv6 Parameter Problem; rejected frame emits nothing.
    let v6_trunc_hbh = make_v6(0, 0, &[59, 0]);
    assert_eq!(v6_trunc_hbh.len(), 56);
    w.da.rx.borrow_mut().push_back(v6_trunc_hbh);
    w.a.poll(t6, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "56B truncated IPv6 Hop-by-Hop payload=0 must not be padded"
    );
    // 59B truncated ICMPv6 Echo Request (payload=8, only 5 bytes present).
    let v6_trunc_icmp = make_v6(58, 8, &[128, 0, 0, 0, 0]);
    assert_eq!(v6_trunc_icmp.len(), 59);
    w.da.rx.borrow_mut().push_back(v6_trunc_icmp);
    w.a.poll(t6, &mut w.da, &mut w.sa);
    assert!(
        w.db.rx.borrow_mut().drain(..).next().is_none(),
        "59B truncated ICMPv6 (payload=8) must not be padded"
    );
    // 54B valid IPv6 NoNextHeader (59), payload=0: accepted cleanly without error.
    let v6_no_next = make_v6(59, 0, &[]);
    assert_eq!(v6_no_next.len(), 54);
    w.da.rx.borrow_mut().push_back(v6_no_next);
    let res = w.a.poll_ingress_single(t6, &mut w.da, &mut w.sa);
    assert_eq!(
        res,
        fictionet_net::iface::PollIngressSingleResult::PacketProcessed
    );

    // 7. Oversized 1997-byte unicast IPv4 frame must be rejected on
    //    deliver_frame_eth (matching ethernet::decode's 1996-byte envelope max).
    let mut eth1997 = Vec::with_capacity(1997);
    eth1997.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    eth1997.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    eth1997.extend_from_slice(&0x0800u16.to_be_bytes());
    eth1997.extend_from_slice(&ipv4(17, 2, 0, [10, 0, 0, 2], my_ip, 20 + udp.len()));
    eth1997.extend_from_slice(&udp);
    eth1997.resize(1997, 0);
    assert_eq!(eth1997.len(), 1997);
    w.da.rx.borrow_mut().push_back(eth1997);
    w.a.poll(t6, &mut w.da, &mut w.sa);
    assert!(
        w.sa.get_mut::<udp::Socket<'_>>(w.ua).recv().is_err(),
        "1997-byte unicast IPv4 frame past ethernet::decode's 1996-byte envelope must be rejected"
    );

    // 8. A frame may exceed the transmit MTU up to the receive limit, and no
    //    further.
    let frame_limit = w.da.capabilities().max_transmission_unit + 64;
    w.a.set_receive_limit(frame_limit);
    let mut frame = Vec::with_capacity(frame_limit);
    frame.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x01]);
    frame.extend_from_slice(&[0x02, 0x00, 0x00, 0x00, 0x00, 0x02]);
    frame.extend_from_slice(&0x0800u16.to_be_bytes());
    frame.extend_from_slice(&ipv4(17, 3, 0, [10, 0, 0, 2], my_ip, 20 + udp.len()));
    frame.extend_from_slice(&udp);
    frame.resize(frame_limit + 1, 0);
    w.da.rx.borrow_mut().push_back(frame.clone());
    w.a.poll(t6, &mut w.da, &mut w.sa);
    assert!(
        w.sa.get_mut::<udp::Socket<'_>>(w.ua).recv().is_err(),
        "a frame longer than the receive limit of {frame_limit} must be dropped"
    );
    frame.resize(frame_limit, 0);
    w.da.rx.borrow_mut().push_back(frame);
    w.a.poll(t6, &mut w.da, &mut w.sa);
    assert!(w.sa.get_mut::<udp::Socket<'_>>(w.ua).recv().is_ok());
}

#[test]
fn arp_retry_due_drains_without_busy_poll() {
    let mut w = World::new(Medium::Ethernet);
    w.now += 1;
    let t0 = Instant::from_millis(w.now);
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(b"probe", (IpAddress::v4(10, 0, 0, 99), 5001))
        .unwrap();
    w.a.poll(t0, &mut w.da, &mut w.sa);
    let first =
        w.db.rx
            .borrow_mut()
            .pop_front()
            .expect("initial ARP request");
    assert_eq!(u16::from_be_bytes([first[12], first[13]]), 0x0806);

    // Queue another send within the 1 s ARP rate limit so arp_due is armed.
    let t1 = Instant::from_millis(w.now + 500);
    w.sa.get_mut::<udp::Socket<'_>>(w.ua)
        .send_slice(b"again", (IpAddress::v4(10, 0, 0, 99), 5001))
        .unwrap();
    w.a.poll(t1, &mut w.da, &mut w.sa);
    let wake =
        w.a.poll_at(t1, &w.sa)
            .expect("arp_due must schedule retry at t0 + 1000 ms");
    assert_eq!(wake, Instant::from_millis(w.now + 1000));

    // At arp_due, polling must emit the spaced ARP retry and advance poll_at.
    w.a.poll(wake, &mut w.da, &mut w.sa);
    let second =
        w.db.rx
            .borrow_mut()
            .pop_front()
            .expect("ARP retry at arp_due");
    assert_eq!(u16::from_be_bytes([second[12], second[13]]), 0x0806);
    let after = w.a.poll_at(wake, &w.sa);
    assert!(
        after.is_none_or(|t| t > wake),
        "poll_at must not busy-poll after arp_due drains (got {after:?})"
    );
}
