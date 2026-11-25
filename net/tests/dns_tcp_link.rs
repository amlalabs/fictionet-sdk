//! DNS over TCP against a scripted server (RFC 7766): two lookups go to
//! TCP after truncated UDP replies and share one connection; the server
//! sends both whole reply frames and then closes its end. Every octet the
//! client's TCP socket received before the server's FIN is read and every
//! whole frame in it settles its lookup, however the octets lie in the
//! receive ring and however many reads the framing buffer needs.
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
use fictionet_net::socket::dns::{DnsQuery, GetQueryResultError, QueryHandle, Socket as DnsSocket};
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
        let mut sc = SocketSet::new(vec![]);
        let mut link = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; ring]),
            tcp::SocketBuffer::new(vec![0; 1024]),
        );
        link.set_ack_delay(None);
        let link = sc.add(link);
        let mut dns = DnsSocket::new(
            &[SERVER],
            (0..4).map(|_| None::<DnsQuery>).collect::<Vec<_>>(),
        );
        dns.set_tcp(link, vec![0; frames]);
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
            let n = self
                .sh
                .get_mut::<tcp::Socket>(self.tcp53)
                .recv_slice(&mut buf)
                .unwrap();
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
