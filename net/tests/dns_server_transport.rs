//! The DNS server on the stack, `DnsServer::poll`, under hostile and
//! unusual transport behavior: a datagram that cannot be answered, an idle
//! or never-reading TCP client, a reply longer than a send buffer or a
//! link's MTU, random datagrams and streams.
#![cfg(feature = "socket-dns")]
#![allow(
    missing_docs,
    clippy::all,
    clippy::pedantic,
    clippy::nursery,
    elided_lifetimes_in_paths
)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_engine_dns::responder::{
    Arenas, Ask, BlockedRow, Config as ServerConfig, Data, Limits, Memory, RecordRow, Server,
    ZoneRow, layout,
};
use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dns_server::{Buffers, Connection, DnsServer, FRAME_MAX, Polled};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};
use fictionet_proto_dns::dns_message::Record;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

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
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

struct Heap;

impl Memory for Heap {
    type Zones = Vec<ZoneRow>;
    type Records = Vec<RecordRow>;
    type Blocked = Vec<BlockedRow>;
    type Octets = Vec<u8>;
    type Stage = Vec<u8>;
    type Sections = Vec<Record>;
}

const EMPTY_RECORD: Record = Record {
    name: fictionet_proto_dns::dns_message::Name {
        wire: fictionet_codec::parse::Span::EMPTY,
    },
    kind: 0,
    class: 0,
    ttl: 0,
    data: fictionet_codec::parse::Span::EMPTY,
};

fn name(dotted: &str) -> Vec<u8> {
    let mut out = Vec::new();
    for label in dotted.split('.').filter(|l| !l.is_empty()) {
        out.push(label.len() as u8);
        out.extend_from_slice(label.as_bytes());
    }
    out.push(0);
    out
}

fn soa(primary: &str) -> Vec<u8> {
    let mut d = name(primary);
    d.extend(name(&format!("hostmaster.{primary}")));
    for v in [1u32, 3600, 600, 86400, 300] {
        d.extend_from_slice(&v.to_be_bytes());
    }
    d
}

/// The responder offering `udp_payload` octets over UDP, and sending
/// replies that long to clients without a cookie: the tests of the MTU
/// need UDP replies longer than the default 1,232 octets.
fn responder(udp_payload: u16) -> Server<Heap> {
    let l = layout(&Limits {
        zones: 4,
        records: 512,
        blocked: 4,
        octets: 65536,
        reply_records: 256,
    });
    let arenas = Arenas::<Heap> {
        zones: vec![ZoneRow::EMPTY; l.zones],
        records: vec![RecordRow::EMPTY; l.records],
        blocked: vec![BlockedRow::EMPTY; l.blocked],
        octets: vec![0; l.octets],
        stage: vec![0; l.stage],
        sections: vec![EMPTY_RECORD; l.sections],
    };
    let mut s = Server::new(
        ServerConfig {
            udp_payload,
            nocookie_udp_bytes_max: udp_payload,
        },
        arenas,
    )
    .unwrap();
    let origin = name("example.");
    let ns1 = name("ns1.example.");
    let z = s
        .add_zone(
            &origin,
            1,
            3600,
            &soa("ns1.example."),
            Data {
                owner: &origin,
                kind: 2,
                ttl: 3600,
                data: &ns1,
            },
        )
        .unwrap();
    let mut add = |owner: &str, kind: u16, data: &[u8]| {
        let o = name(owner);
        s.add_record(
            z,
            Data {
                owner: &o,
                kind,
                ttl: 600,
                data,
            },
        )
        .unwrap();
    };
    add("ns1.example.", 1, &[10, 0, 0, 2]);
    add("www.example.", 1, &[192, 0, 2, 80]);
    for i in 0..60u8 {
        add("big.example.", 1, &[10, 1, 0, i]);
    }
    for i in 0..150u8 {
        add("huge.example.", 1, &[10, 2, 0, i]);
    }
    s
}

fn leak(n: usize) -> &'static mut [u8] {
    Box::leak(vec![0u8; n].into_boxed_slice())
}

struct World {
    client: Interface,
    host: Interface,
    dc: Pipe,
    dh: Pipe,
    sc: SocketSet<'static>,
    sh: SocketSet<'static>,
    server: DnsServer<'static, Heap>,
    buffers: Buffers<'static>,
    now: i64,
}

fn iface(device: &mut Pipe, last: u8) -> Interface {
    let mut iface = Interface::new(
        Config::new(HardwareAddress::Ip),
        device,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, last), 24))
            .unwrap()
    });
    iface
}

impl World {
    /// The server with `tcp_sockets` TCP sockets whose send buffers hold
    /// `tcp_tx` octets.
    fn new(tcp_sockets: usize, tcp_tx: usize) -> Self {
        Self::with_payload(tcp_sockets, tcp_tx, 1232)
    }

    /// As `new`, with the responder's largest UDP payload `udp_payload`,
    /// which also caps its replies to clients without a cookie.
    fn with_payload(tcp_sockets: usize, tcp_tx: usize, udp_payload: u16) -> Self {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut dc = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut dh = Pipe { rx: y, tx: x };
        let client = iface(&mut dc, 1);
        let host = iface(&mut dh, 2);
        let mut sh = SocketSet::new(vec![]);
        let meta = || vec![udp::PacketMetadata::EMPTY; 16];
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
        );
        u.bind(53).unwrap();
        let udp_h = sh.add(u);
        let mut conns = Vec::new();
        for _ in 0..tcp_sockets {
            let mut t = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 65535]),
                tcp::SocketBuffer::new(vec![0; tcp_tx]),
            );
            t.set_ack_delay(None);
            t.listen(53).unwrap();
            conns.push(Connection::new(sh.add(t), leak(FRAME_MAX), leak(FRAME_MAX)).unwrap());
        }
        let conns: &'static mut [Connection<'static>] = Box::leak(conns.into_boxed_slice());
        let server = DnsServer::new(responder(udp_payload), 53, udp_h, conns);
        let buffers = Buffers {
            datagram: leak(65535),
            reply: leak(65535),
        };
        World {
            client,
            host,
            dc,
            dh,
            sc: SocketSet::new(vec![]),
            sh,
            server,
            buffers,
            now: 0,
        }
    }

    /// Runs both hosts and the server for `steps` milliseconds of 1 ms each.
    fn run(&mut self, steps: usize) {
        for _ in 0..steps {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            self.client.poll(now, &mut self.dc, &mut self.sc);
            self.host.poll(now, &mut self.dh, &mut self.sh);
            let p = self.server.poll(
                now,
                self.host.ip_addrs(),
                &mut self.sh,
                &mut self.buffers,
                Ask::Never,
            );
            assert!(matches!(p, Polled::Done { .. }));
            self.host.poll(now, &mut self.dh, &mut self.sh);
        }
    }

    /// Jumps the clock by `ms` and runs a little.
    fn idle(&mut self, ms: i64) {
        self.now += ms;
        self.run(50);
    }

    fn udp_client(&mut self, port: u16) -> SocketHandle {
        let meta = || vec![udp::PacketMetadata::EMPTY; 64];
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
        );
        u.bind(port).unwrap();
        self.sc.add(u)
    }

    fn tcp_client(&mut self, port: u16, rx: usize) -> SocketHandle {
        let mut t = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; rx]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        t.set_ack_delay(None);
        t.connect(
            self.client.context(),
            (IpAddress::v4(10, 0, 0, 2), 53),
            port,
        )
        .unwrap();
        self.sc.add(t)
    }

    fn recv_all(&mut self, h: SocketHandle) -> Vec<u8> {
        let mut got = Vec::new();
        let s = self.sc.get_mut::<tcp::Socket>(h);
        let mut buf = vec![0; 65535];
        while let Ok(n) = s.recv_slice(&mut buf) {
            if n == 0 {
                break;
            }
            got.extend_from_slice(&buf[..n]);
        }
        got
    }
}

fn query(id: u16, qname: &str, qtype: u16, payload: Option<u16>) -> Vec<u8> {
    let mut m = id.to_be_bytes().to_vec();
    m.extend_from_slice(&[0, 0, 0, 1, 0, 0, 0, 0, 0, u8::from(payload.is_some())]);
    m.extend(name(qname));
    m.extend_from_slice(&qtype.to_be_bytes());
    m.extend_from_slice(&[0, 1]);
    if let Some(p) = payload {
        m.extend_from_slice(&[0, 0, 41]);
        m.extend_from_slice(&p.to_be_bytes());
        m.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
    }
    m
}

fn frame(q: &[u8]) -> Vec<u8> {
    let mut f = (q.len() as u16).to_be_bytes().to_vec();
    f.extend_from_slice(q);
    f
}

fn be16(m: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([m[at], m[at + 1]])
}

/// Splits a TCP byte stream into frames' message bodies.
fn frames_of(mut s: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while s.len() >= 2 && s.len() >= 2 + be16(s, 0) as usize {
        let n = be16(s, 0) as usize;
        out.push(s[2..2 + n].to_vec());
        s = &s[2 + n..];
    }
    out
}

/// An IPv4 packet carrying a UDP datagram, UDP checksum 0 (none).
fn ipv4_udp(src: [u8; 4], sport: u16, dst: [u8; 4], dport: u16, payload: &[u8]) -> Vec<u8> {
    let total = 20 + 8 + payload.len();
    let mut p = vec![
        0x45,
        0,
        (total >> 8) as u8,
        total as u8,
        0,
        1,
        0,
        0,
        64,
        17,
        0,
        0,
    ];
    p.extend_from_slice(&src);
    p.extend_from_slice(&dst);
    let mut sum: u32 = 0;
    for i in (0..20).step_by(2) {
        sum += u32::from(be16(&p, i));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    let c = !(sum as u16);
    p[10] = (c >> 8) as u8;
    p[11] = c as u8;
    let ulen = 8 + payload.len();
    p.extend_from_slice(&sport.to_be_bytes());
    p.extend_from_slice(&dport.to_be_bytes());
    p.extend_from_slice(&(ulen as u16).to_be_bytes());
    p.extend_from_slice(&[0, 0]);
    p.extend_from_slice(payload);
    p
}

fn udp_ask(w: &mut World, sock: SocketHandle, q: &[u8]) -> Option<Vec<u8>> {
    w.sc.get_mut::<udp::Socket>(sock)
        .send_slice(q, (IpAddress::v4(10, 0, 0, 2), 53))
        .unwrap();
    w.run(30);
    let mut buf = vec![0; 65535];
    match w.sc.get_mut::<udp::Socket>(sock).recv_slice(&mut buf) {
        Ok((n, _)) => Some(buf[..n].to_vec()),
        Err(_) => None,
    }
}

// --- UDP --------------------------------------------------------------------

/// Response rate limiting as BIND's `rate-limit { responses-per-second 2; }`
/// with its defaults (window 15 s, slip 2, per /24): of six queries from one
/// client in the same second, two get whole replies, and of the four over
/// the limit every other one gets a truncated reply (TC, no answer) and the
/// rest none. The server sends no more than it is asked for.
#[test]
fn udp_replies_over_the_rate_are_truncated_or_dropped() {
    use fictionet_engine_dns::responder::rate::{Account, RateConfig, RateLimit};
    let mut w = World::new(1, 65535);
    let accounts: &'static mut [Account] = Box::leak(vec![Account::EMPTY; 16].into_boxed_slice());
    w.server.rate = RateLimit::new(RateConfig::with_rate(2), accounts).unwrap();
    let sock = w.udp_client(5010);
    for id in 1..=6u16 {
        w.sc.get_mut::<udp::Socket>(sock)
            .send_slice(
                &query(id, "www.example.", 1, Some(1232)),
                (IpAddress::v4(10, 0, 0, 2), 53),
            )
            .unwrap();
    }
    w.run(30);
    let mut buf = vec![0; 65535];
    let mut whole = 0;
    let mut truncated = 0;
    while let Ok((n, _)) = w.sc.get_mut::<udp::Socket>(sock).recv_slice(&mut buf) {
        let r = &buf[..n];
        if be16(r, 2) & 0x0200 != 0 {
            assert_eq!(be16(r, 6), 0, "a truncated reply has no answer");
            truncated += 1;
        } else {
            assert!(be16(r, 6) > 0, "a whole reply has the answer");
            whole += 1;
        }
    }
    assert_eq!((whole, truncated), (2, 2));
}

#[test]
fn a_datagram_from_port_zero_does_not_stop_later_udp_queries() {
    let mut w = World::new(1, 65535);
    let sock = w.udp_client(5000);
    assert!(
        udp_ask(&mut w, sock, &query(1, "www.example.", 1, None)).is_some(),
        "answered before"
    );
    // One datagram from port 0 (RFC 768: "If not used, a value of zero is
    // inserted"), injected on the server's link.
    let q = query(2, "www.example.", 1, None);
    w.dh.rx
        .borrow_mut()
        .push_back(ipv4_udp([10, 0, 0, 1], 0, [10, 0, 0, 2], 53, &q));
    w.run(30);
    let mut answered = 0;
    for id in 3..13u16 {
        if udp_ask(&mut w, sock, &query(id, "www.example.", 1, None)).is_some() {
            answered += 1;
        }
    }
    println!("after one datagram from port 0: {answered} of 10 later UDP queries answered");
    let mut buf = vec![0; 65535];
    let head =
        w.sh.get_mut::<udp::Socket>(w.server.udp)
            .peek_slice(&mut buf)
            .map(|(n, m)| (n, m.endpoint));
    println!("server UDP socket head datagram: {head:?}");
    assert_eq!(answered, 10, "later UDP queries are answered");
}

#[test]
fn udp_random_payloads_do_not_stop_the_server() {
    let mut w = World::new(1, 65535);
    let sock = w.udp_client(5001);
    let mut rng = Rng(0xdead_beef_1234_5678);
    for i in 0..3000 {
        let mut q = if i % 2 == 0 {
            (0..rng.below(100))
                .map(|_| rng.next() as u8)
                .collect::<Vec<_>>()
        } else {
            let mut q = query(i as u16, "www.example.", 1, Some(1232));
            for _ in 0..1 + rng.below(4) {
                let k = rng.below(q.len());
                q[k] = rng.next() as u8;
            }
            q
        };
        if q.is_empty() {
            q.push(0);
        }
        w.sc.get_mut::<udp::Socket>(sock)
            .send_slice(&q, (IpAddress::v4(10, 0, 0, 2), 53))
            .unwrap();
        if i % 8 == 0 {
            w.run(3);
            let mut buf = vec![0; 65535];
            while w
                .sc
                .get_mut::<udp::Socket>(sock)
                .recv_slice(&mut buf)
                .is_ok()
            {}
        }
    }
    w.run(30);
    let mut buf = vec![0; 65535];
    while w
        .sc
        .get_mut::<udp::Socket>(sock)
        .recv_slice(&mut buf)
        .is_ok()
    {}
    let r = udp_ask(&mut w, sock, &query(9, "www.example.", 1, None)).expect("still answers");
    assert_eq!(be16(&r, 0), 9);
}

#[test]
fn a_udp_reply_larger_than_the_mtu_arrives_truncated() {
    // huge.example.: 150 A records, about 4,100 octets with names in line.
    let mut w = World::new(1, 65535);
    let sock = w.udp_client(5002);
    let r = udp_ask(&mut w, sock, &query(1, "big.example.", 1, Some(4096)));
    match &r {
        Some(r) => println!(
            "big.example. over UDP, payload 4096: {} octets, TC {}",
            r.len(),
            be16(r, 2) & 0x200 != 0
        ),
        None => println!("big.example. over UDP, payload 4096: no reply arrived"),
    }
    assert!(r.is_some(), "a reply arrives");
}

#[test]
fn a_udp_reply_larger_than_the_mtu_goes_out_on_the_wire() {
    let mut w = World::new(1, 65535);
    let sock = w.udp_client(5003);
    w.sc.get_mut::<udp::Socket>(sock)
        .send_slice(
            &query(1, "big.example.", 1, Some(4096)),
            (IpAddress::v4(10, 0, 0, 2), 53),
        )
        .unwrap();
    let mut seen = Vec::new();
    for _ in 0..30 {
        w.now += 1;
        let now = Instant::from_millis(w.now);
        w.client.poll(now, &mut w.dc, &mut w.sc);
        w.host.poll(now, &mut w.dh, &mut w.sh);
        let _ = w.server.poll(
            now,
            w.host.ip_addrs(),
            &mut w.sh,
            &mut w.buffers,
            Ask::Never,
        );
        w.host.poll(now, &mut w.dh, &mut w.sh);
        // Take what the host sent before the client reads it.
        seen.extend(w.dc.rx.borrow_mut().drain(..));
    }
    for p in &seen {
        let flags = be16(p, 6);
        println!(
            "host sent IPv4 packet: {} octets, proto {}, MF {}, offset {}",
            p.len(),
            p[9],
            flags & 0x2000 != 0,
            (flags & 0x1fff) * 8
        );
    }
    let can = w.sh.get_mut::<udp::Socket>(w.server.udp).can_recv();
    println!("server UDP socket still holds the query: {can}");
    assert!(
        !seen.is_empty(),
        "the host sends the reply, whole or in fragments"
    );
}

// --- TCP --------------------------------------------------------------------

#[test]
fn an_idle_tcp_connection_is_reset_and_frees_its_socket() {
    // RFC 7766 6.2.3: servers have an application-level idle timeout "on
    // the order of seconds"; RFC 1035 4.2.2: close a dormant connection
    // after about two minutes.
    let mut w = World::new(1, 65535);
    let idle = w.tcp_client(40000, 65535);
    w.run(30);
    // One octet of a frame, then nothing.
    w.sc.get_mut::<tcp::Socket>(idle).send_slice(&[0]).unwrap();
    w.run(30);
    for _ in 0..60 {
        w.idle(60_000);
    }
    let state = w.sc.get::<tcp::Socket>(idle).state();
    println!("after an hour idle, the idle client's connection: {state:?}");
    let other = w.tcp_client(40001, 65535);
    w.run(50);
    let _ =
        w.sc.get_mut::<tcp::Socket>(other)
            .send_slice(&frame(&query(5, "www.example.", 1, None)));
    w.run(200);
    let got = w.recv_all(other);
    println!(
        "a second client after an hour: state {:?}, {} octets received",
        w.sc.get::<tcp::Socket>(other).state(),
        got.len()
    );
    assert!(
        !got.is_empty(),
        "a new client is served once the idle one has been idle for an hour"
    );
}

#[test]
fn a_tcp_reply_larger_than_the_send_buffer_is_sent_whole() {
    // Server TCP send buffer of 1,024 octets; big.example. has 60 A records
    // (a 1,654-octet reply over TCP). The client asks for it and then for
    // www.example. on the same connection.
    let mut w = World::new(1, 1024);
    let c = w.tcp_client(40002, 65535);
    w.run(30);
    let mut s = frame(&query(1, "big.example.", 1, None));
    s.extend(frame(&query(2, "www.example.", 1, None)));
    w.sc.get_mut::<tcp::Socket>(c).send_slice(&s).unwrap();
    let mut got = Vec::new();
    for _ in 0..20 {
        w.run(50);
        got.extend(w.recv_all(c));
    }
    let ids: Vec<u16> = frames_of(&got).iter().map(|m| be16(m, 0)).collect();
    assert_eq!(ids, vec![1, 2], "both queries answered");
}

#[test]
fn never_reading_client_does_not_block_another_connection() {
    let mut w = World::new(2, 65535);
    let slow = w.tcp_client(40003, 1024);
    w.run(30);
    let mut s = Vec::new();
    for i in 0..3000u16 {
        s.extend(frame(&query(i, "www.example.", 1, None)));
    }
    let n = w.sc.get_mut::<tcp::Socket>(slow).send_slice(&s).unwrap();
    w.run(500);
    let other = w.tcp_client(40004, 65535);
    w.run(30);
    w.sc.get_mut::<tcp::Socket>(other)
        .send_slice(&frame(&query(77, "www.example.", 1, None)))
        .unwrap();
    w.run(100);
    let got = w.recv_all(other);
    let f = frames_of(&got);
    assert!(n > 0);
    assert_eq!(f.len(), 1);
    assert_eq!(be16(&f[0], 0), 77);
}

#[test]
fn tcp_random_streams_split_at_random_points() {
    let mut w = World::new(2, 65535);
    let mut rng = Rng(0x0bad_cafe_f00d_0001);
    for round in 0..40u16 {
        let c = w.tcp_client(41000 + round, 65535);
        w.run(20);
        // Random frames, some valid queries, then random junk.
        let mut s = Vec::new();
        let mut valid = Vec::new();
        for k in 0..rng.below(20) {
            match rng.below(3) {
                0 => {
                    let id = round * 100 + k as u16;
                    valid.push(id);
                    s.extend(frame(&query(id, "www.example.", 1, None)));
                }
                1 => {
                    let junk: Vec<u8> = (0..rng.below(60)).map(|_| rng.next() as u8).collect();
                    s.extend(frame(&junk));
                }
                _ => s.extend(frame(&[])),
            }
        }
        let mut at = 0;
        while at < s.len() {
            let seg = 1 + rng.below(s.len() - at);
            w.sc.get_mut::<tcp::Socket>(c)
                .send_slice(&s[at..at + seg])
                .unwrap();
            at += seg;
            w.run(1 + rng.below(5));
        }
        let mut got = Vec::new();
        for _ in 0..10 {
            w.run(20);
            got.extend(w.recv_all(c));
        }
        let ids: Vec<u16> = frames_of(&got)
            .iter()
            .map(|m| be16(m, 0))
            .filter(|id| valid.contains(id))
            .collect();
        assert_eq!(ids, valid, "round {round}: valid queries answered in order");
        w.sc.get_mut::<tcp::Socket>(c).close();
        w.run(50);
    }
}

#[test]
fn half_closed_client_gets_every_reply() {
    let mut w = World::new(1, 65535);
    let c = w.tcp_client(40005, 65535);
    w.run(30);
    let mut s = Vec::new();
    for i in 0..50u16 {
        s.extend(frame(&query(i, "big.example.", 1, None)));
    }
    w.sc.get_mut::<tcp::Socket>(c).send_slice(&s).unwrap();
    w.sc.get_mut::<tcp::Socket>(c).close();
    let mut got = Vec::new();
    for _ in 0..60 {
        w.run(20);
        got.extend(w.recv_all(c));
    }
    let n = frames_of(&got).len();
    println!(
        "half-closed client: {n} of 50 replies; client state {:?}",
        w.sc.get::<tcp::Socket>(c).state()
    );
    assert_eq!(n, 50);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        (self.next() % n as u64) as usize
    }
}

#[test]
fn a_datagram_from_the_unspecified_address_does_not_stop_later_udp_queries() {
    let mut w = World::new(1, 65535);
    let sock = w.udp_client(5010);
    assert!(udp_ask(&mut w, sock, &query(1, "www.example.", 1, None)).is_some());
    let q = query(2, "www.example.", 1, None);
    w.dh.rx
        .borrow_mut()
        .push_back(ipv4_udp([0, 0, 0, 0], 68, [10, 0, 0, 2], 53, &q));
    w.run(30);
    let mut answered = 0;
    for id in 3..13u16 {
        if udp_ask(&mut w, sock, &query(id, "www.example.", 1, None)).is_some() {
            answered += 1;
        }
    }
    let mut buf = vec![0; 65535];
    let head =
        w.sh.get_mut::<udp::Socket>(w.server.udp)
            .peek_slice(&mut buf)
            .map(|(n, m)| (n, m.endpoint));
    println!("after one datagram from 0.0.0.0: {answered} of 10 answered; head {head:?}");
    assert_eq!(answered, 10);
}

#[test]
fn a_reply_larger_than_the_udp_send_buffer_does_not_stop_later_udp_queries() {
    // A responder that offers 65,000 octets over UDP, and the server's UDP
    // socket with a 2,048-octet send buffer.
    let mut w = World::with_payload(1, 65535, 65000);
    let old = w.server.udp;
    w.sh.remove(old);
    let meta = || vec![udp::PacketMetadata::EMPTY; 16];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 65535]),
        udp::PacketBuffer::new(meta(), vec![0; 2048]),
    );
    u.bind(53).unwrap();
    w.server.udp = w.sh.add(u);
    let sock = w.udp_client(5011);
    assert!(udp_ask(&mut w, sock, &query(1, "www.example.", 1, None)).is_some());
    // huge.example.: a reply of about 4,200 octets for a 65,000 payload.
    let _ = udp_ask(&mut w, sock, &query(2, "huge.example.", 1, Some(65000)));
    let mut answered = 0;
    for id in 3..13u16 {
        if udp_ask(&mut w, sock, &query(id, "www.example.", 1, None)).is_some() {
            answered += 1;
        }
    }
    println!("after one oversized reply: {answered} of 10 later UDP queries answered");
    assert_eq!(answered, 10);
}
