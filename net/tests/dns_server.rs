//! A client resolving names through the DNS server over the whole stack:
//! two interfaces on one link, the server's responder on a UDP socket and
//! a TCP socket on port 53. The stack's DNS client resolves answers and
//! CNAME chains and gets NXDOMAIN; a client on a UDP socket sees the
//! Blocked extended error, a referral with glue and a truncated reply, and
//! asks again over TCP for the whole answer; a name the server does not
//! hold is handed to the caller, which adds it.
#![cfg(feature = "socket-dns")]
#![allow(
    missing_docs,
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
use fictionet_net::socket::dns::{
    DnsQuery, GetQueryResultError, QueryFailureReason, Socket as DnsSocket, TCP_SENDS_MIN,
};
use fictionet_net::socket::dns_server::{Buffers, Connection, DnsServer, FRAME_MAX, Polled};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{DnsQueryType, HardwareAddress, IpAddress, IpCidr};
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

fn responder() -> (Server<Heap>, usize) {
    let l = layout(&Limits {
        zones: 4,
        records: 128,
        blocked: 4,
        octets: 8192,
        reply_records: 64,
    });
    let arenas = Arenas::<Heap> {
        zones: vec![ZoneRow::EMPTY; l.zones],
        records: vec![RecordRow::EMPTY; l.records],
        blocked: vec![BlockedRow::EMPTY; l.blocked],
        octets: vec![0; l.octets],
        stage: vec![0; l.stage],
        sections: vec![EMPTY_RECORD; l.sections],
    };
    let mut s = Server::new(ServerConfig::new(1232), arenas).unwrap();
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
    let mut add = |owner: &str, kind: u16, ttl: u32, data: &[u8]| {
        let o = name(owner);
        s.add_record(
            z,
            Data {
                owner: &o,
                kind,
                ttl,
                data,
            },
        )
        .unwrap();
    };
    add("ns1.example.", 1, 3600, &[10, 0, 0, 2]);
    add("www.example.", 1, 600, &[192, 0, 2, 80]);
    add("www.example.", 1, 600, &[192, 0, 2, 81]);
    add("alias.example.", 5, 600, &name("www.example."));
    add("sub.example.", 2, 3600, &name("ns.sub.example."));
    add("ns.sub.example.", 1, 3600, &[192, 0, 2, 54]);
    for i in 0..60u8 {
        add("big.example.", 1, 60, &[10, 1, 0, i]);
    }
    s.block(&name("dns.google.")).unwrap();
    (s, z)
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
    ask: Ask,
    missing: Vec<Vec<u8>>,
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
    fn new() -> (Self, usize) {
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut dc = Pipe {
            rx: x.clone(),
            tx: y.clone(),
        };
        let mut dh = Pipe { rx: y, tx: x };
        let client = iface(&mut dc, 1);
        let host = iface(&mut dh, 2);
        let mut sh = timed(SocketSet::new(vec![]));
        let meta = || vec![udp::PacketMetadata::EMPTY; 16];
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
            udp::PacketBuffer::new(meta(), vec![0; 65535]),
        );
        u.bind(53).unwrap();
        let udp_h = sh.add(u);
        let mut t = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        t.set_ack_delay(None);
        t.listen(53).unwrap();
        let tcp_h = sh.add(t);
        let conns: &'static mut [Connection<'static>] = Box::leak(Box::new([Connection::new(
            tcp_h,
            leak(FRAME_MAX),
            leak(FRAME_MAX),
        )
        .unwrap()]));
        let (responder, z) = responder();
        let server = DnsServer::new(responder, 53, udp_h, conns);
        let buffers = Buffers {
            datagram: leak(65535),
            reply: leak(65535),
        };
        let w = World {
            client,
            host,
            dc,
            dh,
            sc: timed(SocketSet::new(vec![])),
            sh,
            server,
            buffers,
            ask: Ask::Never,
            missing: Vec::new(),
            now: 0,
        };
        (w, z)
    }

    /// Runs both hosts and the server until the link is quiet.
    fn settle(&mut self) {
        for _ in 0..200 {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            self.client.poll(now, &mut self.dc, &mut self.sc);
            self.host.poll(now, &mut self.dh, &mut self.sh);
            if let Polled::Missing { length } = self.server.poll(
                now,
                self.host.ip_addrs(),
                &mut self.sh,
                &mut self.buffers,
                self.ask,
            ) {
                let missing = self.buffers.reply[..length].to_vec();
                self.missing.push(missing.clone());
                self.server
                    .responder
                    .add_record(
                        0,
                        Data {
                            owner: &missing,
                            kind: 1,
                            ttl: 60,
                            data: &[192, 0, 2, 9],
                        },
                    )
                    .unwrap();
            }
            self.host.poll(now, &mut self.dh, &mut self.sh);
            if self.dc.rx.borrow().is_empty() && self.dh.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }
}

fn resolve(
    w: &mut World,
    dns: SocketHandle,
    host: &str,
) -> Result<Vec<IpAddress>, QueryFailureReason> {
    let q =
        w.sc.get_mut::<DnsSocket>(dns)
            .start_query(w.client.context(), host, DnsQueryType::A)
            .unwrap();
    for _ in 0..20 {
        w.settle();
        let socket = w.sc.get_mut::<DnsSocket>(dns);
        let reason = socket.query_failure_reason(q);
        match socket.get_query_result(q) {
            Err(GetQueryResultError::Pending) => {}
            Ok(addrs) => return Ok(addrs.iter().copied().collect()),
            Err(GetQueryResultError::Failed) => {
                return Err(reason.expect("failed query has a reason"));
            }
        }
    }
    panic!("{host}: no result");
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

fn be16(m: &[u8], at: usize) -> u16 {
    u16::from_be_bytes([m[at], m[at + 1]])
}

fn ask_udp(w: &mut World, sock: SocketHandle, q: &[u8]) -> Vec<u8> {
    w.sc.get_mut::<udp::Socket>(sock)
        .send_slice(q, (IpAddress::v4(10, 0, 0, 2), 53))
        .unwrap();
    w.settle();
    let mut buf = vec![0; 65535];
    let (n, meta) =
        w.sc.get_mut::<udp::Socket>(sock)
            .recv_slice(&mut buf)
            .unwrap();
    assert_eq!(meta.endpoint.port, 53);
    buf.truncate(n);
    hickory_proto::op::Message::from_vec(&buf).expect("a reply hickory-proto decodes");
    buf
}

#[test]
fn a_client_resolves_through_the_server() {
    let (mut w, _) = World::new();
    let dns = w.sc.add(DnsSocket::new(
        &[IpAddress::v4(10, 0, 0, 2)],
        (0..4).map(|_| None::<DnsQuery>).collect::<Vec<_>>(),
    ));
    let mut www = resolve(&mut w, dns, "www.example").unwrap();
    www.sort();
    assert_eq!(
        www,
        vec![IpAddress::v4(192, 0, 2, 80), IpAddress::v4(192, 0, 2, 81)]
    );
    let mut alias = resolve(&mut w, dns, "alias.example").unwrap();
    alias.sort();
    assert_eq!(alias, www, "the CNAME chain is followed");
    assert_eq!(
        resolve(&mut w, dns, "nothing.example"),
        Err(QueryFailureReason::NoSuchName)
    );
    assert_eq!(
        resolve(&mut w, dns, "dns.google"),
        Err(QueryFailureReason::NoSuchName)
    );

    // Place on ask: the server hands the name over, the caller adds it.
    w.ask = Ask::Missing;
    assert_eq!(
        resolve(&mut w, dns, "new.example").unwrap(),
        vec![IpAddress::v4(192, 0, 2, 9)]
    );
    // The name as the query asked it, in the case the client drew for it.
    assert_eq!(w.missing.len(), 1);
    assert!(w.missing[0].eq_ignore_ascii_case(&name("new.example.")));
}

#[test]
fn blocked_referral_and_truncation_then_tcp() {
    let (mut w, _) = World::new();
    let meta = || vec![udp::PacketMetadata::EMPTY; 8];
    let mut u = udp::Socket::new(
        udp::PacketBuffer::new(meta(), vec![0; 65535]),
        udp::PacketBuffer::new(meta(), vec![0; 65535]),
    );
    u.bind(5000).unwrap();
    let sock = w.sc.add(u);

    // NXDOMAIN with the Blocked extended error (RFC 8914 section 4.16).
    let r = ask_udp(&mut w, sock, &query(1, "dns.google.", 1, Some(1232)));
    assert_eq!(be16(&r, 2) & 0xf, 3);
    assert!(r.ends_with(&[0, 6, 0, 15, 0, 2, 0, 15]), "OPT with EDE 15");

    // A referral: NS in the authority section, glue in the additional.
    let r = ask_udp(&mut w, sock, &query(2, "www.sub.example.", 1, None));
    assert_eq!(be16(&r, 2) & 0x040f, 0, "NOERROR without AA");
    assert_eq!((be16(&r, 6), be16(&r, 8), be16(&r, 10)), (0, 1, 1));

    // 60 addresses do not fit 512 octets: TC with no records.
    let r = ask_udp(&mut w, sock, &query(3, "big.example.", 1, None));
    assert_ne!(be16(&r, 2) & 0x0200, 0, "TC");
    assert_eq!(be16(&r, 6), 0);

    // The same question over TCP gets every address.
    let mut t = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 65535]),
    );
    t.set_ack_delay(None);
    t.connect(w.client.context(), (IpAddress::v4(10, 0, 0, 2), 53), 40000)
        .unwrap();
    let conn = w.sc.add(t);
    w.settle();
    let q = query(4, "big.example.", 1, None);
    let mut frame = (q.len() as u16).to_be_bytes().to_vec();
    frame.extend(q);
    w.sc.get_mut::<tcp::Socket>(conn)
        .send_slice(&frame)
        .unwrap();
    let mut got = Vec::new();
    for _ in 0..20 {
        w.settle();
        let mut buf = vec![0; 65535];
        if let Ok(n) = w.sc.get_mut::<tcp::Socket>(conn).recv_slice(&mut buf) {
            got.extend_from_slice(&buf[..n]);
        }
        if got.len() >= 2 && got.len() >= 2 + be16(&got, 0) as usize {
            break;
        }
    }
    assert!(
        got.len() >= 2,
        "a reply frame over TCP: {:?}",
        w.sc.get::<tcp::Socket>(conn).state()
    );
    let len = be16(&got, 0) as usize;
    let r = &got[2..2 + len];
    hickory_proto::op::Message::from_vec(r).expect("decodes");
    assert_eq!(be16(r, 0), 4);
    assert_eq!(be16(r, 2) & 0x0200, 0, "no TC over TCP");
    assert_eq!(be16(r, 6), 60);
}

/// RFC 2181 section 9 and RFC 7766 section 5: 60 addresses do not fit the
/// 1232 octets the client offers; the truncated UDP reply sends the lookup
/// over TCP to the same server, which answers it whole.
#[test]
fn a_truncated_answer_is_fetched_over_tcp() {
    let (mut w, _) = World::new();
    let mut t = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 65535]),
        tcp::SocketBuffer::new(vec![0; 4096]),
    );
    t.set_ack_delay(None);
    let link = w.sc.add(t);
    let mut dns = DnsSocket::new(
        &[IpAddress::v4(10, 0, 0, 2)],
        (0..4).map(|_| None::<DnsQuery>).collect::<Vec<_>>(),
    );
    dns.set_tcp(link, vec![0; FRAME_MAX], vec![0; TCP_SENDS_MIN])
        .unwrap();
    let dns = w.sc.add(dns);
    let got = resolve(&mut w, dns, "big.example").expect("the answer over TCP");
    assert_eq!(got.len(), 4, "as many addresses as a result holds");
    assert!(
        got.iter()
            .all(|a| matches!(a, IpAddress::Ipv4(v) if v.octets()[..3] == [10, 1, 0]))
    );
}

/// `set` with the DNS timers its DNS sockets need; the server idle timeout
/// is the test's own choice.
fn timed(mut set: SocketSet<'_>) -> SocketSet<'_> {
    assert!(set.set_dns_timers(dns_timers(1_000)));
    set
}

/// The DNS timers with the server idle timeout `ms`.
const fn dns_timers(ms: u64) -> fictionet_net::socket::dns::DnsTimers {
    fictionet_net::socket::dns::DnsTimers::new(ms)
}
