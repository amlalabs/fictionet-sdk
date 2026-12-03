//! DNS over TCP against a scripted server (RFC 7766): two lookups go to
//! TCP after truncated UDP replies and share one connection; the server
//! sends both whole reply frames and then closes its end. Every octet the
//! client's TCP socket received before the server's FIN is read and every
//! whole frame in it settles its lookup, however the octets lie in the
//! receive ring and however many reads the framing buffer needs. Each
//! query frame goes out whole and once, however little room the client's
//! send buffer has.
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

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dns::{
    DnsQuery, GetQueryResultError, QueryHandle, Socket as DnsSocket, TCP_SENDS_MIN,
};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{DnsQueryType, HardwareAddress, IpAddress, IpCidr};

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

const SERVER: IpAddress = IpAddress::v4(10, 0, 0, 2);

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

/// A client with one DNS socket whose TCP connection has a receive ring
/// of `ring` octets and a framing buffer of `frames` octets, and a server
/// host whose UDP and TCP sockets on port 53 the test drives by hand.
struct Net {
    client: Interface,
    host: Interface,
    dc: Pipe,
    dh: Pipe,
    sc: SocketSet<'static>,
    sh: SocketSet<'static>,
    dns: SocketHandle,
    link: SocketHandle,
    udp53: SocketHandle,
    tcp53: SocketHandle,
    now: i64,
}

impl Net {
    fn new(ring: usize, frames: usize) -> Self {
        Self::with_send(ring, frames, 1024)
    }

    /// As `new`, with a send buffer of `send` octets on the client's TCP
    /// socket.
    fn with_send(ring: usize, frames: usize, send: usize) -> Self {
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
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let mut u = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 4096]),
            udp::PacketBuffer::new(meta(), vec![0; 4096]),
        );
        u.bind(53).unwrap();
        let udp53 = sh.add(u);
        let mut t = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 4096]),
            tcp::SocketBuffer::new(vec![0; 4096]),
        );
        t.set_ack_delay(None);
        t.listen(53).unwrap();
        let tcp53 = sh.add(t);
        let mut sc = timed(SocketSet::new(vec![]));
        let mut link = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; ring]),
            tcp::SocketBuffer::new(vec![0; send]),
        );
        link.set_ack_delay(None);
        let link = sc.add(link);
        let mut dns = DnsSocket::new(
            &[SERVER],
            (0..4).map(|_| None::<DnsQuery>).collect::<Vec<_>>(),
        );
        dns.set_tcp(link, vec![0; frames], vec![0; TCP_SENDS_MIN])
            .unwrap();
        let dns = sc.add(dns);
        Net {
            client,
            host,
            dc,
            dh,
            sc,
            sh,
            dns,
            link,
            udp53,
            tcp53,
            now: 0,
        }
    }

    /// Runs both hosts until the link is quiet.
    fn settle(&mut self) {
        for _ in 0..200 {
            self.now += 1;
            let now = Instant::from_millis(self.now);
            self.client.poll(now, &mut self.dc, &mut self.sc);
            self.host.poll(now, &mut self.dh, &mut self.sh);
            if self.dc.rx.borrow().is_empty() && self.dh.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// Starts a lookup of `name`, answers its UDP query truncated and
    /// answers the framed query that follows on the server's TCP socket.
    fn start_over_tcp(&mut self, name: &str) -> (QueryHandle, Vec<u8>) {
        let q = self
            .sc
            .get_mut::<DnsSocket>(self.dns)
            .start_query(self.client.context(), name, DnsQueryType::A)
            .unwrap();
        self.settle();
        let mut buf = vec![0; 4096];
        let (n, meta) = self
            .sh
            .get_mut::<udp::Socket>(self.udp53)
            .recv_slice(&mut buf)
            .expect("the UDP query");
        let truncated = reply(&buf[..n], 0, true);
        self.sh
            .get_mut::<udp::Socket>(self.udp53)
            .send_slice(&truncated, meta.endpoint)
            .unwrap();
        let mut stream = Vec::new();
        for _ in 0..20 {
            self.settle();
            let socket = self.sh.get_mut::<tcp::Socket>(self.tcp53);
            if !socket.can_recv() {
                continue;
            }
            let n = socket.recv_slice(&mut buf).unwrap();
            stream.extend_from_slice(&buf[..n]);
            if stream.len() >= 2 && stream.len() == 2 + be16(&stream, 0) {
                return (q, stream[2..].to_vec());
            }
        }
        panic!("{name}: no framed query over TCP");
    }

    /// The server sends `octets` on its TCP socket and closes its end.
    fn send_and_close(&mut self, octets: &[u8]) {
        let server = self.sh.get_mut::<tcp::Socket>(self.tcp53);
        assert_eq!(server.send_slice(octets).unwrap(), octets.len());
        server.close();
    }

    fn result(&mut self, q: QueryHandle) -> Result<Vec<IpAddress>, GetQueryResultError> {
        self.sc
            .get_mut::<DnsSocket>(self.dns)
            .get_query_result(q)
            .map(|addrs| addrs.iter().copied().collect())
    }
}

fn be16(m: &[u8], at: usize) -> usize {
    usize::from(u16::from_be_bytes([m[at], m[at + 1]]))
}

/// The reply to `query` with `answers` A records 10.(answers).0.i, the
/// question copied as asked; truncated (TC) when `tc`.
fn reply(query: &[u8], answers: u8, tc: bool) -> Vec<u8> {
    let mut at = 12;
    while query[at] != 0 {
        at += 1 + usize::from(query[at]);
    }
    let question = &query[12..at + 5];
    let flags: u16 = 0x8180 | if tc { 0x0200 } else { 0 };
    let mut m = query[..2].to_vec();
    m.extend_from_slice(&flags.to_be_bytes());
    m.extend_from_slice(&[0, 1, 0, answers, 0, 0, 0, 0]);
    m.extend_from_slice(question);
    for i in 0..answers {
        m.extend_from_slice(&[0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 10, answers, 0, i]);
    }
    m
}

fn framed(message: &[u8]) -> Vec<u8> {
    let mut f = (message.len() as u16).to_be_bytes().to_vec();
    f.extend_from_slice(message);
    f
}

fn addresses(answers: u8, count: u8) -> Vec<IpAddress> {
    (0..count)
        .map(|i| IpAddress::v4(10, answers, 0, i))
        .collect()
}

/// Lookups of a.example, b.example, ... on one connection, answered with
/// `answers[i]` A records each (a frame of 29 + 16 \* `answers[i]` octets),
/// sent in order and followed by the server's FIN.
fn replies_then_fin(
    ring: usize,
    frames: usize,
    answers: &[u8],
) -> Vec<Result<Vec<IpAddress>, GetQueryResultError>> {
    let mut net = Net::new(ring, frames);
    let mut lookups = Vec::new();
    for (i, &n) in answers.iter().enumerate() {
        let name = format!("{}.example", char::from(b'a' + i as u8));
        let (q, query) = net.start_over_tcp(&name);
        lookups.push((q, framed(&reply(&query, n, false))));
    }
    let octets: Vec<u8> = lookups.iter().flat_map(|(_, f)| f.clone()).collect();
    net.send_and_close(&octets);
    for _ in 0..10 {
        net.settle();
    }
    lookups.iter().map(|&(q, _)| net.result(q)).collect()
}

/// RFC 7766 section 6.2.1.1 (replies on one connection) with RFC 1035
/// section 4.2.2 framing: frames of 93 and 157 octets both fit the
/// 160-octet framing buffer but not together. The client's receive ring
/// is large, so both frames and the FIN arrive at once; the framing
/// buffer takes them in two reads.
#[test]
fn two_replies_that_need_successive_reads_both_settle_before_the_fin() {
    assert_eq!(
        replies_then_fin(4096, 160, &[4, 8]),
        vec![Ok(addresses(4, 4)), Ok(addresses(8, 4))]
    );
}

/// Frames of 61, 93 and 125 octets (279 in all) into a 240-octet receive
/// ring and a 140-octet framing buffer. The ring fills; two reads of the
/// framing buffer take the first two frames and leave 39 octets of the
/// third at the ring's end; the last 39 octets arrive with the FIN at the
/// ring's start, so the third frame lies in two runs of the ring.
#[test]
fn a_reply_in_two_ring_runs_followed_by_the_fin_settles() {
    assert_eq!(
        replies_then_fin(240, 140, &[2, 4, 6]),
        vec![
            Ok(addresses(2, 2)),
            Ok(addresses(4, 4)),
            Ok(addresses(6, 4))
        ]
    );
}

/// A frame longer than the framing buffer can never be taken: the client
/// closes the connection instead of waiting for the rest of it.
#[test]
fn a_reply_longer_than_the_framing_buffer_closes_the_connection() {
    let mut net = Net::new(4096, 160);
    let (q, query) = net.start_over_tcp("a.example");
    let frame = framed(&reply(&query, 12, false));
    assert_eq!(frame.len(), 221);
    let server = net.sh.get_mut::<tcp::Socket>(net.tcp53);
    assert_eq!(server.send_slice(&frame).unwrap(), frame.len());
    net.settle();
    assert_ne!(
        net.sc.get::<tcp::Socket>(net.link).state(),
        tcp::State::Established
    );
    assert!(net.result(q).is_err());
}

impl Net {
    /// Starts lookups of `names` together and answers each UDP query
    /// truncated, all in one poll of the server, so the client turns to
    /// TCP for all of them in one poll.
    fn start_together_over_tcp(&mut self, names: &[&str]) -> Vec<QueryHandle> {
        let handles: Vec<QueryHandle> = names
            .iter()
            .map(|name| {
                self.sc
                    .get_mut::<DnsSocket>(self.dns)
                    .start_query(self.client.context(), name, DnsQueryType::A)
                    .unwrap()
            })
            .collect();
        self.settle();
        let mut buf = vec![0; 4096];
        for _ in names {
            let (n, meta) = self
                .sh
                .get_mut::<udp::Socket>(self.udp53)
                .recv_slice(&mut buf)
                .expect("a UDP query");
            let truncated = reply(&buf[..n], 0, true);
            self.sh
                .get_mut::<udp::Socket>(self.udp53)
                .send_slice(&truncated, meta.endpoint)
                .unwrap();
        }
        handles
    }

    /// Settles `rounds` times and answers the whole frames the server's
    /// TCP socket received, in order, the octets of an unfinished frame
    /// kept in `stream`.
    fn frames_received(&mut self, stream: &mut Vec<u8>, rounds: usize) -> Vec<Vec<u8>> {
        let mut frames = Vec::new();
        let mut buf = vec![0; 4096];
        for _ in 0..rounds {
            self.settle();
            let socket = self.sh.get_mut::<tcp::Socket>(self.tcp53);
            if !socket.can_recv() {
                continue;
            }
            let n = socket.recv_slice(&mut buf).unwrap();
            stream.extend_from_slice(&buf[..n]);
            while stream.len() >= 2 && stream.len() >= 2 + be16(stream, 0) {
                let size = be16(stream, 0);
                frames.push(stream[2..2 + size].to_vec());
                stream.drain(..2 + size);
            }
        }
        frames
    }
}

/// The name asked in the DNS message `m`, in presentation form.
fn name_of(m: &[u8]) -> String {
    let mut at = 12;
    let mut labels = Vec::new();
    while m[at] != 0 {
        let len = usize::from(m[at]);
        labels.push(String::from_utf8(m[at + 1..at + 1 + len].to_vec()).unwrap());
        at += 1 + len;
    }
    labels.join(".")
}

/// A question longer than the whole send buffer of the client's TCP socket
/// still goes out: an ordinary byte stream carries it in successive writes
/// as the server acknowledges each part (RFC 9293 section 3.10.2: SEND
/// takes what the buffer has room for). Its frame is 230 octets; the send
/// buffer holds 64.
#[test]
fn a_question_longer_than_the_send_buffer_goes_out_in_parts() {
    let mut net = Net::with_send(4096, 4096, 64);
    let long = format!(
        "{}.{}.{}.example",
        "a".repeat(63),
        "b".repeat(63),
        "c".repeat(63)
    );
    let (q, query) = net.start_over_tcp(&long);
    assert_eq!(query.len() + 2, 230);
    assert_eq!(name_of(&query).to_ascii_lowercase(), long);
    net.send_and_close(&framed(&reply(&query, 1, false)));
    for _ in 0..10 {
        net.settle();
    }
    assert_eq!(net.result(q), Ok(addresses(1, 1)));
}

/// Two lookups turn to TCP in the same poll on a connection whose send
/// buffer holds one 40-octet query frame and part of a second. The second
/// frame waits for room, goes out whole after the first is acknowledged,
/// and is sent once: the server sees each question exactly once, long
/// before any retransmission is due, and both lookups settle.
#[test]
fn queries_that_meet_a_full_send_buffer_wait_for_room_and_go_once() {
    let mut net = Net::with_send(4096, 4096, 64);
    let (qa, query_a) = net.start_over_tcp("a.example");
    assert_eq!(query_a.len() + 2, 40);
    let handles = net.start_together_over_tcp(&["b.example", "c.example"]);
    let mut stream = Vec::new();
    let frames = net.frames_received(&mut stream, 20);
    let names: Vec<String> = frames
        .iter()
        .map(|f| name_of(f).to_ascii_lowercase())
        .collect();
    assert_eq!(names, vec!["b.example", "c.example"]);
    assert!(stream.is_empty());
    let mut octets = framed(&reply(&query_a, 1, false));
    for (i, f) in frames.iter().enumerate() {
        octets.extend_from_slice(&framed(&reply(f, 2 + i as u8, false)));
    }
    net.send_and_close(&octets);
    for _ in 0..10 {
        net.settle();
    }
    assert_eq!(net.result(qa), Ok(addresses(1, 1)));
    assert_eq!(net.result(handles[0]), Ok(addresses(2, 2)));
    assert_eq!(net.result(handles[1]), Ok(addresses(3, 3)));
}

/// A query cancelled while its frame waits, not yet written, for room in
/// the send buffer is taken back: the server never sees it. The send
/// buffer holds exactly one 40-octet frame.
#[test]
fn a_cancelled_query_waiting_for_room_is_never_sent() {
    let mut net = Net::with_send(4096, 4096, 40);
    let (qa, query_a) = net.start_over_tcp("a.example");
    let handles = net.start_together_over_tcp(&["b.example", "c.example"]);
    // The server sends both truncated replies; the client takes them and
    // writes the first frame, which fills its send buffer, and keeps the
    // second. Nothing is acknowledged yet: the server does not poll again.
    net.now += 1;
    let now = Instant::from_millis(net.now);
    net.host.poll(now, &mut net.dh, &mut net.sh);
    for _ in 0..2 {
        net.now += 1;
        let now = Instant::from_millis(net.now);
        net.client.poll(now, &mut net.dc, &mut net.sc);
    }
    net.sc
        .get_mut::<DnsSocket>(net.dns)
        .cancel_query(handles[1]);
    let mut stream = Vec::new();
    let frames = net.frames_received(&mut stream, 20);
    let names: Vec<String> = frames
        .iter()
        .map(|f| name_of(f).to_ascii_lowercase())
        .collect();
    assert_eq!(names, vec!["b.example"]);
    assert!(stream.is_empty());
    let mut octets = framed(&reply(&query_a, 1, false));
    octets.extend_from_slice(&framed(&reply(&frames[0], 2, false)));
    net.send_and_close(&octets);
    for _ in 0..10 {
        net.settle();
    }
    assert_eq!(net.result(qa), Ok(addresses(1, 1)));
    assert_eq!(net.result(handles[0]), Ok(addresses(2, 2)));
}

/// The queue for query frames waiting for room must hold every frame the
/// resolver can have waiting on one connection: a shorter one is refused,
/// and the socket has no TCP connection.
#[test]
fn a_queue_shorter_than_the_minimum_is_refused() {
    let mut sc = timed(SocketSet::new(vec![]));
    let link = sc.add(tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 64]),
        tcp::SocketBuffer::new(vec![0; 64]),
    ));
    let mut dns = DnsSocket::new(&[SERVER], vec![None::<DnsQuery>]);
    assert!(
        dns.set_tcp(link, vec![0; 64], vec![0; TCP_SENDS_MIN - 1])
            .is_err()
    );
    assert!(
        dns.set_tcp(link, vec![0; 64], vec![0; TCP_SENDS_MIN])
            .is_ok()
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
