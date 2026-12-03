//! Integration and unit tests for `fictionet_net::socket::dns`, driving the
//! formally verified `fictionet_engine_dns` and `fictionet_proto_dns` stack
//! through `Interface::poll` over IPv4 and IPv6.
#![cfg(feature = "socket-dns")]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod support;

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Wake, Waker};

use fictionet_net::iface::{Config, Interface, PollResult, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dns::{
    DnsQuery, GetQueryResultError, QueryFailureReason, Socket as DnsSocket, StartQueryError,
};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    DnsQueryType, HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address,
};

const CLIENT_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);
const SERVER1_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 53);
const SERVER2_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 54);
const SPOOF_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 99);

const CLIENT_V6: Ipv6Address = Ipv6Address::new(0x2001, 0x0db8, 0, 0, 0, 0, 0, 0x10);
const SERVER_V6: Ipv6Address = Ipv6Address::new(0x2001, 0x0db8, 0, 0, 0, 0, 0, 0x53);

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct LoopWire {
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

impl Device for LoopWire {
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

struct GatedWire {
    wire: LoopWire,
    transmit_enabled: bool,
}

impl Device for GatedWire {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;

    fn receive(&mut self, timestamp: Instant) -> Option<(Rx, Tx)> {
        self.wire.receive(timestamp)
    }

    fn transmit(&mut self, timestamp: Instant) -> Option<Tx> {
        if self.transmit_enabled {
            self.wire.transmit(timestamp)
        } else {
            None
        }
    }

    fn capabilities(&self) -> DeviceCapabilities {
        self.wire.capabilities()
    }
}

struct CountWaker(AtomicUsize);

impl CountWaker {
    fn new() -> (Arc<Self>, Waker) {
        let counter = Arc::new(Self(AtomicUsize::new(0)));
        let waker = Waker::from(counter.clone());
        (counter, waker)
    }

    fn count(&self) -> usize {
        self.0.load(Ordering::SeqCst)
    }
}

impl Wake for CountWaker {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

struct Host {
    iface: Interface,
    wire: LoopWire,
    set: SocketSet<'static>,
    inbound: Shared,
    outbound: Shared,
    /// The ID and question name of every DNS query sent, as sent.
    asked: RefCell<Vec<(u16, Vec<u8>)>>,
}

impl Host {
    fn new_v4(addr: Ipv4Address, seed: u64) -> Self {
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = LoopWire {
            rx: inbound.clone(),
            tx: outbound.clone(),
        };
        let mut cfg = Config::new(HardwareAddress::Ip);
        support::seed_sources(&mut cfg, seed);
        let mut iface = Interface::new(cfg, &mut wire, Instant::from_millis(0));
        iface.update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::Ipv4(addr), 24)).unwrap();
        });
        Self {
            iface,
            wire,
            set: timed(SocketSet::new(vec![])),
            inbound,
            outbound,
            asked: RefCell::new(Vec::new()),
        }
    }

    fn new_v6(addr: Ipv6Address, seed: u64) -> Self {
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = LoopWire {
            rx: inbound.clone(),
            tx: outbound.clone(),
        };
        let mut cfg = Config::new(HardwareAddress::Ip);
        support::seed_sources(&mut cfg, seed);
        let mut iface = Interface::new(cfg, &mut wire, Instant::from_millis(0));
        iface.update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::Ipv6(addr), 64)).unwrap();
        });
        Self {
            iface,
            wire,
            set: timed(SocketSet::new(vec![])),
            inbound,
            outbound,
            asked: RefCell::new(Vec::new()),
        }
    }

    fn poll_at_ms(&mut self, ms: i64) -> PollResult {
        self.iface
            .poll(Instant::from_millis(ms), &mut self.wire, &mut self.set)
    }

    /// Delivers `payload` as a server sends it: a reply's question echoes
    /// the name of the query with its ID in the case the query sent it
    /// (draft-vixie-dnsext-dns0x20), whatever case the test wrote it in.
    fn deliver_v4(
        &mut self,
        ms: i64,
        src: Ipv4Address,
        dst: Ipv4Address,
        src_port: u16,
        dst_port: u16,
        payload: &[u8],
    ) {
        let payload = self.echo_case(payload);
        self.deliver_v4_as_is(ms, src, dst, src_port, dst_port, &payload);
    }

    /// Delivers `payload` with its question in the case the test wrote.
    fn deliver_v4_as_is(
        &mut self,
        ms: i64,
        src: Ipv4Address,
        dst: Ipv4Address,
        src_port: u16,
        dst_port: u16,
        payload: &[u8],
    ) {
        let pkt = ipv4_udp(src, dst, src_port, dst_port, payload);
        self.inbound.borrow_mut().push_back(pkt);
        let _ = self.poll_at_ms(ms);
    }

    fn deliver_v6(
        &mut self,
        ms: i64,
        src: Ipv6Address,
        dst: Ipv6Address,
        src_port: u16,
        dst_port: u16,
        payload: &[u8],
    ) {
        let payload = self.echo_case(payload);
        let pkt = ipv6_udp(src, dst, src_port, dst_port, &payload);
        self.inbound.borrow_mut().push_back(pkt);
        let _ = self.poll_at_ms(ms);
    }

    fn take_sent(&self) -> Vec<Vec<u8>> {
        let sent: Vec<Vec<u8>> = self.outbound.borrow_mut().drain(..).collect();
        self.note_queries(&sent);
        sent
    }

    /// Notes the ID and question name of each DNS query among `packets`.
    fn note_queries(&self, packets: &[Vec<u8>]) {
        for pkt in packets {
            let (dst_port, dns) = match pkt.first().map(|b| b >> 4) {
                Some(4) if pkt.len() >= 28 && pkt[9] == 17 => {
                    let (_, _, _, dport, payload) = parse_v4_udp(pkt);
                    (dport, payload)
                }
                Some(6) if pkt.len() >= 48 && pkt[6] == 17 => {
                    let (_, _, _, dport, payload) = parse_v6_udp(pkt);
                    (dport, payload)
                }
                _ => continue,
            };
            if dst_port != 53 || dns.len() < 13 {
                continue;
            }
            let id = u16::from_be_bytes([dns[0], dns[1]]);
            self.asked.borrow_mut().push((id, sent_qname(dns)));
        }
    }

    /// `payload` with its question's name replaced by the name, equal but
    /// for case, of a query sent with the same ID.
    fn echo_case(&self, payload: &[u8]) -> Vec<u8> {
        let pending: Vec<Vec<u8>> = self.outbound.borrow().iter().cloned().collect();
        self.note_queries(&pending);
        let mut out = payload.to_vec();
        if out.len() < 13 || u16::from_be_bytes([out[4], out[5]]) == 0 {
            return out;
        }
        let mut end = 12;
        while end < out.len() && out[end] != 0 && out[end] < 0xc0 {
            end += out[end] as usize + 1;
        }
        if end >= out.len() || out[end] != 0 {
            return out;
        }
        let id = u16::from_be_bytes([out[0], out[1]]);
        let name = &out[12..=end];
        let sent = self
            .asked
            .borrow()
            .iter()
            .rev()
            .find(|(i, n)| *i == id && n.eq_ignore_ascii_case(name))
            .map(|(_, n)| n.clone());
        if let Some(sent) = sent {
            out[12..=end].copy_from_slice(&sent);
        }
        out
    }

    fn dns_mut(&mut self, handle: SocketHandle) -> &mut DnsSocket<'static> {
        self.set.get_mut(handle)
    }
}

fn internet_sum(octets: &[u8], mut acc: u32) -> u32 {
    let mut i = 0;
    while i + 1 < octets.len() {
        acc += u32::from(u16::from_be_bytes([octets[i], octets[i + 1]]));
        i += 2;
    }
    if i < octets.len() {
        acc += u32::from(octets[i]) << 8;
    }
    acc
}

fn fold(mut acc: u32) -> u16 {
    while acc >> 16 != 0 {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

fn ipv4_udp(
    src: Ipv4Address,
    dst: Ipv4Address,
    src_port: u16,
    dst_port: u16,
    payload: &[u8],
) -> Vec<u8> {
    let udp_len = (8 + payload.len()) as u16;
    let total = (20 + udp_len as usize) as u16;
    let mut p = Vec::with_capacity(total as usize);
    p.extend_from_slice(&[0x45, 0]);
    p.extend_from_slice(&total.to_be_bytes());
    p.extend_from_slice(&[0, 1, 0x40, 0, 64, 17, 0, 0]);
    p.extend_from_slice(&src.octets());
    p.extend_from_slice(&dst.octets());
    let ip_sum = fold(internet_sum(&p[..20], 0));
    p[10..12].copy_from_slice(&ip_sum.to_be_bytes());
    p.extend_from_slice(&src_port.to_be_bytes());
    p.extend_from_slice(&dst_port.to_be_bytes());
    p.extend_from_slice(&udp_len.to_be_bytes());
    p.extend_from_slice(&[0, 0]);
    p.extend_from_slice(payload);
    let mut acc = internet_sum(&src.octets(), 0);
    acc = internet_sum(&dst.octets(), acc);
    acc += 17 + u32::from(udp_len);
    acc = internet_sum(&p[20..], acc);
    let udp_sum = match fold(acc) {
        0 => 0xffff,
        s => s,
    };
    p[26..28].copy_from_slice(&udp_sum.to_be_bytes());
    p
}

fn ipv6_udp(
    src: Ipv6Address,
    dst: Ipv6Address,
    src_port: u16,
    dst_port: u16,
    payload: &[u8],
) -> Vec<u8> {
    let udp_len = (8 + payload.len()) as u16;
    let mut p = Vec::with_capacity(40 + udp_len as usize);
    p.extend_from_slice(&[0x60, 0, 0, 0]);
    p.extend_from_slice(&udp_len.to_be_bytes());
    p.extend_from_slice(&[17, 64]);
    p.extend_from_slice(&src.octets());
    p.extend_from_slice(&dst.octets());
    p.extend_from_slice(&src_port.to_be_bytes());
    p.extend_from_slice(&dst_port.to_be_bytes());
    p.extend_from_slice(&udp_len.to_be_bytes());
    p.extend_from_slice(&[0, 0]);
    p.extend_from_slice(payload);
    let mut acc = internet_sum(&src.octets(), 0);
    acc = internet_sum(&dst.octets(), acc);
    acc += u32::from(udp_len) + 17;
    acc = internet_sum(&p[40..], acc);
    let udp_sum = match fold(acc) {
        0 => 0xffff,
        s => s,
    };
    p[46..48].copy_from_slice(&udp_sum.to_be_bytes());
    p
}

/// Extracts `(src_ip, dst_ip, src_port, dst_port, dns_payload)` from an IPv4/UDP packet.
fn parse_v4_udp(pkt: &[u8]) -> (Ipv4Address, Ipv4Address, u16, u16, &[u8]) {
    assert!(pkt.len() >= 28);
    assert_eq!(pkt[0] >> 4, 4);
    let ihl = usize::from(pkt[0] & 0x0f) * 4;
    assert_eq!(pkt[9], 17);
    let src = Ipv4Address::new(pkt[12], pkt[13], pkt[14], pkt[15]);
    let dst = Ipv4Address::new(pkt[16], pkt[17], pkt[18], pkt[19]);
    let src_port = u16::from_be_bytes([pkt[ihl], pkt[ihl + 1]]);
    let dst_port = u16::from_be_bytes([pkt[ihl + 2], pkt[ihl + 3]]);
    let udp_len = usize::from(u16::from_be_bytes([pkt[ihl + 4], pkt[ihl + 5]]));
    (src, dst, src_port, dst_port, &pkt[ihl + 8..ihl + udp_len])
}

/// Extracts `(src_ip, dst_ip, src_port, dst_port, dns_payload)` from an IPv6/UDP packet.
fn parse_v6_udp(pkt: &[u8]) -> (Ipv6Address, Ipv6Address, u16, u16, &[u8]) {
    assert!(pkt.len() >= 48);
    assert_eq!(pkt[0] >> 4, 6);
    assert_eq!(pkt[6], 17);
    let mut s = [0u8; 16];
    let mut d = [0u8; 16];
    s.copy_from_slice(&pkt[8..24]);
    d.copy_from_slice(&pkt[24..40]);
    let src_port = u16::from_be_bytes([pkt[40], pkt[41]]);
    let dst_port = u16::from_be_bytes([pkt[42], pkt[43]]);
    let udp_len = usize::from(u16::from_be_bytes([pkt[44], pkt[45]]));
    (
        Ipv6Address::from(s),
        Ipv6Address::from(d),
        src_port,
        dst_port,
        &pkt[48..40 + udp_len],
    )
}

fn wire_name(name: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let trimmed = name.trim_end_matches('.');
    for label in trimmed.split('.') {
        out.push(label.len() as u8);
        out.extend_from_slice(label.as_bytes());
    }
    out.push(0);
    out
}

fn build_dns_reply(
    txid: u16,
    flags: u16,
    qname: &[u8],
    qtype: u16,
    answers: &[(&[u8], u16, u32, &[u8])],
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&txid.to_be_bytes());
    out.extend_from_slice(&flags.to_be_bytes());
    out.extend_from_slice(&1u16.to_be_bytes());
    out.extend_from_slice(&(answers.len() as u16).to_be_bytes());
    out.extend_from_slice(&0u16.to_be_bytes());
    out.extend_from_slice(&0u16.to_be_bytes());
    out.extend_from_slice(qname);
    out.extend_from_slice(&qtype.to_be_bytes());
    out.extend_from_slice(&1u16.to_be_bytes()); // IN
    for &(owner, kind, ttl, rdata) in answers {
        out.extend_from_slice(owner);
        out.extend_from_slice(&kind.to_be_bytes());
        out.extend_from_slice(&1u16.to_be_bytes()); // IN
        out.extend_from_slice(&ttl.to_be_bytes());
        out.extend_from_slice(&(rdata.len() as u16).to_be_bytes());
        out.extend_from_slice(rdata);
    }
    out
}

fn make_slots(n: usize) -> Vec<Option<DnsQuery>> {
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
        v.push(None);
    }
    v
}

#[test]
fn resolve_a_record_and_wake_waker() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(4));
    let sock_h = host.set.add(dns);

    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "example.com", DnsQueryType::A)
        .unwrap();

    let (wakes, waker) = CountWaker::new();
    host.dns_mut(sock_h).register_query_waker(qh, &waker);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );
    assert_eq!(wakes.count(), 0);

    // First poll emits the UDP DNS query to SERVER1_V4:53 from an RFC 5452 port >= 1024.
    assert_eq!(host.poll_at_ms(100), PollResult::SocketStateChanged);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (src, dst, src_port, dst_port, payload) = parse_v4_udp(&sent[0]);
    assert_eq!(src, CLIENT_V4);
    assert_eq!(dst, SERVER1_V4);
    assert!(src_port >= 1024, "RFC 5452 ephemeral port expected");
    assert_eq!(dst_port, 53);

    // Header: QR=0, RD=1, QDCOUNT=1, ARCOUNT=1 (EDNS0 OPT offered).
    let txid = u16::from_be_bytes([payload[0], payload[1]]);
    let flags = u16::from_be_bytes([payload[2], payload[3]]);
    assert_eq!(flags & 0x8000, 0);
    assert_eq!(flags & 0x0100, 0x0100);
    assert_eq!(u16::from_be_bytes([payload[4], payload[5]]), 1);
    assert_eq!(u16::from_be_bytes([payload[10], payload[11]]), 1);

    // Deliver a response with two A records using a compression pointer (0xc0, 0x0c).
    let qname = wire_name("example.com");
    let reply = build_dns_reply(
        txid,
        0x8180, // QR=1, RD=1, RA=1, NOERROR
        &qname,
        1,
        &[
            (&[0xc0, 0x0c], 1, 300, &[93, 184, 216, 34]),
            (&[0xc0, 0x0c], 1, 300, &[93, 184, 216, 35]),
        ],
    );
    host.deliver_v4(120, SERVER1_V4, CLIENT_V4, 53, src_port, &reply);

    assert_eq!(wakes.count(), 1);
    let addrs = host.dns_mut(sock_h).get_query_result(qh).unwrap();
    assert_eq!(
        addrs.as_slice(),
        &[
            IpAddress::v4(93, 184, 216, 34),
            IpAddress::v4(93, 184, 216, 35),
        ]
    );
    // No pending queries left -> poll_at is None.
    assert_eq!(
        host.iface.poll_at(Instant::from_millis(120), &host.set),
        None
    );
}

#[test]
fn resolve_aaaa_with_trailing_dot_and_cname_chain() {
    let mut host = Host::new_v4(CLIENT_V4, 0xdead_beef);
    let dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(2));
    let sock_h = host.set.add(dns);

    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "www.Example.COM.", DnsQueryType::Aaaa)
        .unwrap();

    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, src_port, _, payload) = parse_v4_udp(&sent[0]);
    let txid = u16::from_be_bytes([payload[0], payload[1]]);

    let qname = wire_name("www.example.com");
    let target = wire_name("dual.example.net");
    let v6_bytes =
        Ipv6Address::new(0x2606, 0x2800, 0x0220, 1, 0x0248, 0x1893, 0x25c8, 0x1946).octets();

    // CNAME owner matches case-insensitively; AAAA record follows the CNAME target.
    let upper_owner = wire_name("WWW.EXAMPLE.COM");
    let upper_target = wire_name("DUAL.EXAMPLE.NET");
    let reply = build_dns_reply(
        txid,
        0x8180,
        &qname,
        28,
        &[
            (&upper_owner, 5, 60, &target),
            (&upper_target, 28, 60, &v6_bytes),
        ],
    );
    host.deliver_v4(25, SERVER1_V4, CLIENT_V4, 53, src_port, &reply);

    let res = host.dns_mut(sock_h).get_query_result(qh).unwrap();
    assert_eq!(
        res.as_slice(),
        &[IpAddress::Ipv6(Ipv6Address::from(v6_bytes))]
    );
}

#[test]
fn rejects_spoofed_qr0_wrong_txid_and_malformed_replies() {
    let mut host = Host::new_v4(CLIENT_V4, 0xfeed_face);
    let dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(2));
    let sock_h = host.set.add(dns);

    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "safe.test", DnsQueryType::A)
        .unwrap();
    let (wakes, waker) = CountWaker::new();
    host.dns_mut(sock_h).register_query_waker(qh, &waker);

    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, src_port, _, payload) = parse_v4_udp(&sent[0]);
    let txid = u16::from_be_bytes([payload[0], payload[1]]);
    let qname = wire_name("safe.test");

    // 1. Wrong source IP (spoofed).
    let good_reply = build_dns_reply(
        txid,
        0x8180,
        &qname,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[1, 2, 3, 4])],
    );
    host.deliver_v4(10, SPOOF_V4, CLIENT_V4, 53, src_port, &good_reply);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );

    // 2. Wrong TXID.
    let bad_txid = build_dns_reply(
        txid.wrapping_add(1),
        0x8180,
        &qname,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[1, 2, 3, 4])],
    );
    host.deliver_v4(20, SERVER1_V4, CLIENT_V4, 53, src_port, &bad_txid);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );

    // 3. Reflected query (QR=0) — RFC 5452 / CRIT-04!
    let reflected = build_dns_reply(
        txid,
        0x0100, // QR=0!
        &qname,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[1, 2, 3, 4])],
    );
    host.deliver_v4(30, SERVER1_V4, CLIENT_V4, 53, src_port, &reflected);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );

    // 4. Wrong question name.
    let wrong_name = build_dns_reply(
        txid,
        0x8180,
        &wire_name("evil.test"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[6, 6, 6, 6])],
    );
    host.deliver_v4(40, SERVER1_V4, CLIENT_V4, 53, src_port, &wrong_name);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );

    // 5. Malformed truncated header (< 12 bytes).
    host.deliver_v4(50, SERVER1_V4, CLIENT_V4, 53, src_port, &[0, 1, 2, 3]);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );
    assert_eq!(wakes.count(), 0);

    // 6. Genuine reply finally arrives and completes the lookup.
    host.deliver_v4(60, SERVER1_V4, CLIENT_V4, 53, src_port, &good_reply);
    assert_eq!(wakes.count(), 1);
    let addrs = host.dns_mut(sock_h).get_query_result(qh).unwrap();
    assert_eq!(addrs.as_slice(), &[IpAddress::v4(1, 2, 3, 4)]);
}

#[test]
fn nxdomain_nodata_and_tc_fail_cleanly() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1111_2222);
    let dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(2));
    let sock_h = host.set.add(dns);

    // Case 1: NXDOMAIN (RCODE 3).
    let q1 = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "nope.example", DnsQueryType::A)
        .unwrap();
    let (w1, waker1) = CountWaker::new();
    host.dns_mut(sock_h).register_query_waker(q1, &waker1);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, p1, _, pay1) = parse_v4_udp(&sent[0]);
    let nx = build_dns_reply(
        u16::from_be_bytes([pay1[0], pay1[1]]),
        0x8183,
        &wire_name("nope.example"),
        1,
        &[],
    );
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, p1, &nx);
    assert_eq!(w1.count(), 1);
    assert_eq!(
        host.dns_mut(sock_h).query_failure_reason(q1),
        Some(QueryFailureReason::NoSuchName)
    );
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(q1),
        Err(GetQueryResultError::Failed)
    );

    // Case 2: NODATA (NOERROR with empty answer section).
    let q2 = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "empty.example", DnsQueryType::A)
        .unwrap();
    let _ = host.poll_at_ms(20);
    let sent = host.take_sent();
    let (_, _, p2, _, pay2) = parse_v4_udp(&sent[0]);
    let nodata = build_dns_reply(
        u16::from_be_bytes([pay2[0], pay2[1]]),
        0x8180,
        &wire_name("empty.example"),
        1,
        &[],
    );
    host.deliver_v4(30, SERVER1_V4, CLIENT_V4, 53, p2, &nodata);
    assert_eq!(
        host.dns_mut(sock_h).query_failure_reason(q2),
        Some(QueryFailureReason::NoData)
    );
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(q2),
        Err(GetQueryResultError::Failed)
    );

    // Case 3: Truncated reply (TC=1) is never treated as a valid complete answer.
    let q3 = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "big.example", DnsQueryType::A)
        .unwrap();
    let _ = host.poll_at_ms(40);
    let sent = host.take_sent();
    let (_, _, p3, _, pay3) = parse_v4_udp(&sent[0]);
    let tc = build_dns_reply(
        u16::from_be_bytes([pay3[0], pay3[1]]),
        0x8380, // TC=1
        &wire_name("big.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[10, 0, 0, 1])],
    );
    host.deliver_v4(50, SERVER1_V4, CLIENT_V4, 53, p3, &tc);
    // The lookup would ask again over TCP (RFC 2181 section 9); this socket
    // has no TCP connection, so it ends without an answer.
    let mut t = 50;
    let mut result = host.dns_mut(sock_h).get_query_result(q3);
    while t < 10_000 && result == Err(GetQueryResultError::Pending) {
        t += 250;
        let _ = host.poll_at_ms(t);
        result = host.dns_mut(sock_h).get_query_result(q3);
    }
    assert_eq!(result, Err(GetQueryResultError::Failed));
}

#[test]
fn retry_failover_to_second_server_and_timeout() {
    let mut host = Host::new_v4(CLIENT_V4, 0x9999_0001);
    let dns = DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4), IpAddress::Ipv4(SERVER2_V4)],
        make_slots(2),
    );
    let sock_h = host.set.add(dns);

    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "failover.example", DnsQueryType::A)
        .unwrap();
    let (wakes, waker) = CountWaker::new();
    host.dns_mut(sock_h).register_query_waker(qh, &waker);

    // t = 0: first transmission goes to SERVER1_V4.
    let _ = host.poll_at_ms(0);
    let sent1 = host.take_sent();
    assert_eq!(sent1.len(), 1);
    let (_, dst1, p1, _, pay1) = parse_v4_udp(&sent1[0]);
    assert_eq!(dst1, SERVER1_V4);

    // SERVER1 answers with SERVFAIL (RCODE 2): it leaves the server list
    // and the lookup asks SERVER2_V4 at once (RFC 1035 section 7.2: "it
    // should remove it from SLIST, and may wish to schedule an immediate
    // transmission to the next candidate server address").
    let servfail = build_dns_reply(
        u16::from_be_bytes([pay1[0], pay1[1]]),
        0x8182,
        &wire_name("failover.example"),
        1,
        &[],
    );
    host.deliver_v4(50, SERVER1_V4, CLIENT_V4, 53, p1, &servfail);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );
    assert_eq!(wakes.count(), 0);
    let sent2 = host.take_sent();
    assert_eq!(sent2.len(), 1);
    let (_, dst2, p2, _, pay2) = parse_v4_udp(&sent2[0]);
    assert_eq!(dst2, SERVER2_V4);

    let reply = build_dns_reply(
        u16::from_be_bytes([pay2[0], pay2[1]]),
        0x8180,
        &wire_name("failover.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[198, 51, 100, 7])],
    );
    host.deliver_v4(7520, SERVER2_V4, CLIENT_V4, 53, p2, &reply);
    assert_eq!(wakes.count(), 1);
    assert_eq!(
        host.dns_mut(sock_h)
            .get_query_result(qh)
            .unwrap()
            .as_slice(),
        &[IpAddress::v4(198, 51, 100, 7)]
    );

    // Now test full timeout with a silent server.
    host.dns_mut(sock_h)
        .update_servers(&[IpAddress::Ipv4(SERVER1_V4)]);
    let q_to = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "silent.example", DnsQueryType::A)
        .unwrap();
    let (to_wakes, to_waker) = CountWaker::new();
    host.dns_mut(sock_h).register_query_waker(q_to, &to_waker);

    let _ = host.poll_at_ms(8000);
    let _ = host.take_sent();
    // Advance past 10 s deadline -> engine expires the lookup and wakes the waker.
    let _ = host.poll_at_ms(18_000);
    assert_eq!(to_wakes.count(), 1);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(q_to),
        Err(GetQueryResultError::Failed)
    );
}

#[test]
fn canceled_dns_query_is_not_emitted_after_device_backpressure() {
    let Host {
        mut iface,
        wire,
        mut set,
        outbound,
        ..
    } = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let mut device = GatedWire {
        wire,
        transmit_enabled: false,
    };
    let active = set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let query = set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(iface.context(), "canceled.example", DnsQueryType::A)
        .unwrap();
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    assert!(outbound.borrow().is_empty());
    set.get_mut::<DnsSocket<'_>>(active).cancel_query(query);
    device.transmit_enabled = true;
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    assert!(
        outbound.borrow().is_empty(),
        "a canceled query was transmitted"
    );
}

#[test]
fn queued_dns_query_is_emitted_when_device_backpressure_ends() {
    let Host {
        mut iface,
        wire,
        mut set,
        outbound,
        ..
    } = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let mut device = GatedWire {
        wire,
        transmit_enabled: false,
    };
    let active = set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    set.get_mut::<DnsSocket<'_>>(active)
        .start_query(iface.context(), "queued.example", DnsQueryType::A)
        .unwrap();
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    assert!(outbound.borrow().is_empty());
    device.transmit_enabled = true;
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    assert_eq!(outbound.borrow().len(), 1);
}

#[test]
fn single_dns_socket_preserves_retry_deadline() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "pending.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
    host.poll_at_ms(0);
    assert!(host.take_sent().is_empty());
    host.poll_at_ms(7500);
    assert_eq!(host.take_sent().len(), 1);
}

#[test]
fn idle_dns_socket_before_active_preserves_retry_deadline() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "pending.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
    host.poll_at_ms(0);
    assert!(
        host.take_sent().is_empty(),
        "idle socket reset caused an immediate duplicate query"
    );
}

#[test]
fn active_dns_sockets_preserve_distinct_queries_and_retries() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    for name in ["first.example", "second.example"] {
        let active = host.set.add(DnsSocket::new(
            &[IpAddress::Ipv4(SERVER1_V4)],
            make_slots(1),
        ));
        host.set
            .get_mut::<DnsSocket<'_>>(active)
            .start_query(host.iface.context(), name, DnsQueryType::A)
            .unwrap();
    }
    host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(host.poll_at_ms(0), PollResult::None);
    assert!(
        host.take_sent().is_empty(),
        "same-time drain must be quiescent"
    );
    assert_eq!(
        sent.len(),
        2,
        "both sockets must send their pending question"
    );
    let (_, _, first_port, _, first) = parse_v4_udp(&sent[0]);
    let (_, _, second_port, _, second) = parse_v4_udp(&sent[1]);
    assert_ne!((first_port, &first[..2]), (second_port, &second[..2]));
    host.poll_at_ms(0);
    assert!(host.take_sent().is_empty());
    host.poll_at_ms(7500);
    assert_eq!(host.take_sent().len(), 2);
}

#[test]
fn idle_dns_socket_preserves_other_sockets_valid_reply() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let query = host
        .set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "reply.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, port, _, payload) = parse_v4_udp(&sent[0]);
    let reply = build_dns_reply(
        u16::from_be_bytes([payload[0], payload[1]]),
        0x8180,
        &wire_name("reply.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[198, 51, 100, 7])],
    );
    host.deliver_v4(100, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    assert_eq!(
        host.dns_mut(active)
            .get_query_result(query)
            .unwrap()
            .as_slice(),
        &[IpAddress::v4(198, 51, 100, 7)]
    );
}

#[test]
fn idle_dns_socket_preserves_other_sockets_retry_deadline() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "pending.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
    host.poll_at_ms(0);
    assert!(
        host.take_sent().is_empty(),
        "idle socket reset caused an immediate duplicate query"
    );
}

#[test]
fn idle_dns_socket_preserves_other_sockets_lookup_timeout() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let query = host
        .set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "silent.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    host.take_sent();
    host.poll_at_ms(10_001);
    assert_eq!(
        host.dns_mut(active).get_query_result(query),
        Err(GetQueryResultError::Failed)
    );
}

#[test]
fn removed_dns_socket_query_is_not_emitted_after_device_backpressure() {
    let Host {
        mut iface,
        wire,
        mut set,
        outbound,
        ..
    } = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let mut device = GatedWire {
        wire,
        transmit_enabled: false,
    };
    // An idle socket stays in the set, so the set keeps polling DNS.
    set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let active = set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    set.get_mut::<DnsSocket<'_>>(active)
        .start_query(iface.context(), "removed.example", DnsQueryType::A)
        .unwrap();
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    assert!(outbound.borrow().is_empty());
    let _removed = set.remove(active);
    device.transmit_enabled = true;
    iface.poll(Instant::from_millis(0), &mut device, &mut set);
    iface.poll(Instant::from_millis(7500), &mut device, &mut set);
    assert!(
        outbound.borrow().is_empty(),
        "a removed socket's query was transmitted"
    );
}

#[test]
fn a_dns_query_waiting_for_engine_room_is_sent_when_a_lookup_settles() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let handle = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(5),
    ));
    let names = [
        "a.example",
        "b.example",
        "c.example",
        "d.example",
        "e.example",
    ];
    for name in names {
        host.set
            .get_mut::<DnsSocket<'_>>(handle)
            .start_query(host.iface.context(), name, DnsQueryType::A)
            .unwrap();
    }
    // The engine holds four lookups: the fifth query waits.
    host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 4);
    let (_, _, port, _, payload) = parse_v4_udp(&sent[0]);
    let reply = build_dns_reply(
        u16::from_be_bytes([payload[0], payload[1]]),
        0x8180,
        &payload[12..payload.len() - 4 - 11],
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[198, 51, 100, 1])],
    );
    // Settling the first lookup makes room: the fifth query goes out.
    host.deliver_v4(100, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    host.poll_at_ms(100);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, _, _, fifth) = parse_v4_udp(&sent[0]);
    assert!(fifth[12..12 + 11].eq_ignore_ascii_case(&wire_name("e.example")));
}

#[test]
fn identical_questions_in_two_dns_sockets_settle_separately() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let mut sockets = Vec::new();
    for _ in 0..2 {
        let handle = host.set.add(DnsSocket::new(
            &[IpAddress::Ipv4(SERVER1_V4)],
            make_slots(1),
        ));
        let query = host
            .set
            .get_mut::<DnsSocket<'_>>(handle)
            .start_query(host.iface.context(), "same.example", DnsQueryType::A)
            .unwrap();
        sockets.push((handle, query));
    }
    host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 2, "each socket sends its own query");
    // Answer the second query sent only: exactly one socket completes.
    let (_, _, port, _, payload) = parse_v4_udp(&sent[1]);
    let reply = build_dns_reply(
        u16::from_be_bytes([payload[0], payload[1]]),
        0x8180,
        &wire_name("same.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[198, 51, 100, 9])],
    );
    host.deliver_v4(100, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    let mut done = 0;
    let mut pending = 0;
    for (handle, query) in sockets {
        match host.dns_mut(handle).get_query_result(query) {
            Ok(result) => {
                assert_eq!(result.as_slice(), &[IpAddress::v4(198, 51, 100, 9)]);
                done += 1;
            }
            Err(GetQueryResultError::Pending) => pending += 1,
            Err(why) => panic!("no query failed: {why:?}"),
        }
    }
    assert_eq!((done, pending), (1, 1));
    // Only the unanswered query is sent again.
    host.poll_at_ms(7500);
    assert_eq!(host.take_sent().len(), 1);
}

#[test]
fn concurrent_queries_use_distinct_ports_on_borrowed_slots() {
    let mut slots: [Option<DnsQuery>; 3] = [const { None }; 3];
    let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut wire = LoopWire {
        rx: inbound.clone(),
        tx: outbound.clone(),
    };
    let mut cfg = Config::new(HardwareAddress::Ip);
    support::seed_sources(&mut cfg, 0x5555_aaaa);
    let mut iface = Interface::new(cfg, &mut wire, Instant::from_millis(0));
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(CLIENT_V4), 24)).unwrap();
    });
    let mut set = timed(SocketSet::new(vec![]));
    let sock_h = set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        &mut slots[..],
    ));

    let q1 = set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(iface.context(), "one.example", DnsQueryType::A)
        .unwrap();
    let q2 = set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(iface.context(), "two.example", DnsQueryType::A)
        .unwrap();
    let q3 = set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(iface.context(), "three.example", DnsQueryType::A)
        .unwrap();
    // 4th slot refuses with NoFreeSlot (alloc-free borrowed array).
    assert_eq!(
        set.get_mut::<DnsSocket<'_>>(sock_h).start_query(
            iface.context(),
            "four.example",
            DnsQueryType::A
        ),
        Err(StartQueryError::NoFreeSlot)
    );

    let _ = iface.poll(Instant::from_millis(0), &mut wire, &mut set);
    let sent: Vec<Vec<u8>> = outbound.borrow_mut().drain(..).collect();
    assert_eq!(sent.len(), 3);

    let (_, _, port1, _, pay1) = parse_v4_udp(&sent[0]);
    let (_, _, port2, _, pay2) = parse_v4_udp(&sent[1]);
    let (_, _, port3, _, pay3) = parse_v4_udp(&sent[2]);
    // RFC 5452 §9.2: concurrent lookups must use distinct ephemeral ports >= 1024.
    assert!(port1 >= 1024 && port2 >= 1024 && port3 >= 1024);
    assert_ne!(port1, port2);
    assert_ne!(port1, port3);
    assert_ne!(port2, port3);

    // Reply out of order: 3, 1, 2.
    let r3 = build_dns_reply(
        u16::from_be_bytes([pay3[0], pay3[1]]),
        0x8180,
        &sent_qname(pay3),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[10, 0, 0, 3])],
    );
    let r1 = build_dns_reply(
        u16::from_be_bytes([pay1[0], pay1[1]]),
        0x8180,
        &sent_qname(pay1),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[10, 0, 0, 1])],
    );
    let r2 = build_dns_reply(
        u16::from_be_bytes([pay2[0], pay2[1]]),
        0x8180,
        &sent_qname(pay2),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[10, 0, 0, 2])],
    );
    inbound
        .borrow_mut()
        .push_back(ipv4_udp(SERVER1_V4, CLIENT_V4, 53, port3, &r3));
    inbound
        .borrow_mut()
        .push_back(ipv4_udp(SERVER1_V4, CLIENT_V4, 53, port1, &r1));
    inbound
        .borrow_mut()
        .push_back(ipv4_udp(SERVER1_V4, CLIENT_V4, 53, port2, &r2));
    let _ = iface.poll(Instant::from_millis(15), &mut wire, &mut set);

    let sock = set.get_mut::<DnsSocket<'_>>(sock_h);
    assert_eq!(
        sock.get_query_result(q1).unwrap().as_slice(),
        &[IpAddress::v4(10, 0, 0, 1)]
    );
    assert_eq!(
        sock.get_query_result(q2).unwrap().as_slice(),
        &[IpAddress::v4(10, 0, 0, 2)]
    );
    assert_eq!(
        sock.get_query_result(q3).unwrap().as_slice(),
        &[IpAddress::v4(10, 0, 0, 3)]
    );
}

#[test]
fn name_validation_cancel_and_hop_limit() {
    let mut host = Host::new_v4(CLIENT_V4, 42);
    let mut dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(1));
    assert_eq!(dns.hop_limit(), None);
    dns.set_hop_limit(Some(32));
    assert_eq!(dns.hop_limit(), Some(32));

    let sock_h = host.set.add(dns);
    let cx = host.iface.context();
    let sock = host.set.get_mut::<DnsSocket<'_>>(sock_h);

    assert_eq!(
        sock.start_query(cx, "", DnsQueryType::A),
        Err(StartQueryError::InvalidName)
    );
    assert_eq!(
        sock.start_query(cx, ".", DnsQueryType::A),
        Err(StartQueryError::InvalidName)
    );
    assert_eq!(
        sock.start_query(cx, "a..b", DnsQueryType::A),
        Err(StartQueryError::InvalidName)
    );
    assert_eq!(
        sock.start_query(cx, ".leading.com", DnsQueryType::A),
        Err(StartQueryError::InvalidName)
    );
    let long_label = "a".repeat(64) + ".com";
    assert_eq!(
        sock.start_query(cx, &long_label, DnsQueryType::A),
        Err(StartQueryError::InvalidName)
    );
    let too_long = format!(
        "{}.{}.{}.{}.com",
        "a".repeat(63),
        "b".repeat(63),
        "c".repeat(63),
        "d".repeat(63)
    );
    assert_eq!(
        sock.start_query(cx, &too_long, DnsQueryType::A),
        Err(StartQueryError::NameTooLong)
    );

    // Start, cancel, then reuse the freed slot.
    let q1 = sock
        .start_query(cx, "first.example", DnsQueryType::A)
        .unwrap();
    assert_eq!(
        sock.start_query(cx, "second.example", DnsQueryType::A),
        Err(StartQueryError::NoFreeSlot)
    );
    sock.cancel_query(q1);
    let _q2 = sock
        .start_query(cx, "second.example", DnsQueryType::A)
        .unwrap();
}

#[test]
#[should_panic(expected = "must not be zero")]
fn zero_hop_limit_panics() {
    let mut dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(1));
    dns.set_hop_limit(Some(0));
}

#[test]
fn resolve_over_ipv6_transport() {
    let mut host = Host::new_v6(CLIENT_V6, 0xabcd_ef01);
    let dns = DnsSocket::new(&[IpAddress::Ipv6(SERVER_V6)], make_slots(2));
    let sock_h = host.set.add(dns);

    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), "v6.example", DnsQueryType::Aaaa)
        .unwrap();

    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (src, dst, src_port, dst_port, payload) = parse_v6_udp(&sent[0]);
    assert_eq!(src, CLIENT_V6);
    assert_eq!(dst, SERVER_V6);
    assert!(src_port >= 1024);
    assert_eq!(dst_port, 53);

    let txid = u16::from_be_bytes([payload[0], payload[1]]);
    let answer_v6 = Ipv6Address::new(0x2001, 0x0db8, 0, 0, 0, 0, 0, 0x42);
    let reply = build_dns_reply(
        txid,
        0x8180,
        &wire_name("v6.example"),
        28,
        &[(&[0xc0, 0x0c], 28, 120, &answer_v6.octets())],
    );
    host.deliver_v6(30, SERVER_V6, CLIENT_V6, 53, src_port, &reply);

    let res = host.dns_mut(sock_h).get_query_result(qh).unwrap();
    assert_eq!(res.as_slice(), &[IpAddress::Ipv6(answer_v6)]);
}

const SERVER3_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 55);
const SERVER4_V4: Ipv4Address = Ipv4Address::new(192, 0, 2, 56);

fn start(
    host: &mut Host,
    h: SocketHandle,
    name: &str,
    t: DnsQueryType,
) -> fictionet_net::socket::dns::QueryHandle {
    host.set
        .get_mut::<DnsSocket<'_>>(h)
        .start_query(host.iface.context(), name, t)
        .unwrap()
}

/// Polls every 250 ms from `from` to `to` (inclusive) and returns every
/// IPv4 packet sent, with the time it was sent.
fn run_v4(host: &mut Host, from: i64, to: i64) -> Vec<(i64, Vec<u8>)> {
    let mut out = Vec::new();
    let mut t = from;
    while t <= to {
        let _ = host.poll_at_ms(t);
        for p in host.take_sent() {
            out.push((t, p));
        }
        t += 250;
    }
    out
}

/// The first query's ID and source port of a host built with
/// `Config::new`.
fn first_query_of_a_default_host() -> (u16, u16) {
    let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
    let mut wire = LoopWire {
        rx: inbound,
        tx: outbound.clone(),
    };
    let mut iface = Interface::new(
        Config::new(HardwareAddress::Ip),
        &mut wire,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(CLIENT_V4), 24)).unwrap();
    });
    let mut set = timed(SocketSet::new(vec![]));
    let h = set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    set.get_mut::<DnsSocket<'_>>(h)
        .start_query(iface.context(), "bank.example", DnsQueryType::A)
        .unwrap();
    let _ = iface.poll(Instant::from_millis(0), &mut wire, &mut set);
    let sent: Vec<Vec<u8>> = outbound.borrow_mut().drain(..).collect();
    assert_eq!(sent.len(), 1);
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    (u16::from_be_bytes([p[0], p[1]]), port)
}

/// RFC 5452 section 9.2: hosts built with the default settings do not
/// share a query ID and source port: each takes its seed from the
/// operating system.
#[test]
fn hosts_with_default_settings_send_different_query_ids_and_ports() {
    let first = first_query_of_a_default_host();
    let second = first_query_of_a_default_host();
    assert_ne!(first, second);
}

/// A query started a minute after the stack's last poll has its whole
/// budget from the poll that first sees it: it is sent.
#[test]
fn a_query_started_after_an_idle_period_is_sent() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_000e);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let _ = host.poll_at_ms(0);
    assert_eq!(host.iface.poll_at(Instant::from_millis(0), &host.set), None);
    let q = start(&mut host, h, "example.com", DnsQueryType::A);
    let _ = host.poll_at_ms(60_000);
    assert_eq!(host.take_sent().len(), 1);
    assert_eq!(
        host.dns_mut(h).get_query_result(q),
        Err(GetQueryResultError::Pending)
    );
}

/// A server listed twice is asked once, and the query goes out.
#[test]
fn a_server_listed_twice_is_asked_once() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0003);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4), IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "example.com", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
    assert_eq!(
        host.dns_mut(h).get_query_result(q),
        Err(GetQueryResultError::Pending)
    );
}

/// RFC 1035 section 7.2: with four silent servers, each is asked before
/// the query's budget runs out.
#[test]
fn every_configured_server_is_queried() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0004);
    let servers = [SERVER1_V4, SERVER2_V4, SERVER3_V4, SERVER4_V4];
    let addrs: Vec<IpAddress> = servers.iter().map(|s| IpAddress::Ipv4(*s)).collect();
    let h = host.set.add(DnsSocket::new(&addrs, make_slots(1)));
    let _ = start(&mut host, h, "example.com", DnsQueryType::A);
    let sent = run_v4(&mut host, 0, 31_000);
    for s in servers {
        assert!(
            sent.iter().any(|(_, pkt)| parse_v4_udp(pkt).1 == s),
            "server {s} was never queried"
        );
    }
}

/// A query never leaves from a port a UDP socket holds, so its reply
/// reaches the query, not that socket.
#[test]
fn the_dns_source_port_avoids_ports_udp_sockets_hold() {
    use fictionet_net::socket::udp::{
        PacketBuffer as UdpBuffer, PacketMetadata as UdpMeta, Socket as UdpSocket,
    };
    let udp_buffer = || UdpBuffer::new(vec![UdpMeta::EMPTY; 4], vec![0; 4 * 1500]);
    let seed = 0x4444_0008;
    let drawn = {
        let mut host = Host::new_v4(CLIENT_V4, seed);
        let h = host.set.add(DnsSocket::new(
            &[IpAddress::Ipv4(SERVER1_V4)],
            make_slots(1),
        ));
        let _ = start(&mut host, h, "example.com", DnsQueryType::A);
        let _ = host.poll_at_ms(0);
        parse_v4_udp(&host.take_sent()[0]).2
    };
    let mut host = Host::new_v4(CLIENT_V4, seed);
    let mut udp = UdpSocket::new(udp_buffer(), udp_buffer());
    udp.bind(drawn).unwrap();
    let uh = host.set.add(udp);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "example.com", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    assert_ne!(port, drawn, "the bound port is drawn again");
    let reply = build_dns_reply(
        u16::from_be_bytes([p[0], p[1]]),
        0x8180,
        &wire_name("example.com"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[93, 184, 216, 34])],
    );
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    assert!(!host.set.get_mut::<UdpSocket<'_>>(uh).can_recv());
    assert_eq!(
        host.dns_mut(h).get_query_result(q).unwrap().as_slice(),
        &[IpAddress::v4(93, 184, 216, 34)]
    );
}

fn txid_of(p: &[u8]) -> u16 {
    u16::from_be_bytes([p[0], p[1]])
}

fn arcount_of(p: &[u8]) -> u16 {
    u16::from_be_bytes([p[10], p[11]])
}

/// RFC 6891 sections 6.2.2 and 7: a server without EDNS answers FORMERR
/// with no OPT; the lookup asks again without OPT, and the answer to that
/// settles it.
#[test]
fn formerr_without_opt_falls_back_to_a_query_without_opt() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0001);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "legacy.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    assert_eq!(arcount_of(p), 1, "the first query offers EDNS");
    let formerr = build_dns_reply(txid_of(p), 0x8181, &wire_name("legacy.example"), 1, &[]);
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &formerr);
    assert_eq!(
        host.dns_mut(h).get_query_result(q),
        Err(GetQueryResultError::Pending)
    );
    let later = run_v4(&mut host, 250, 250);
    assert_eq!(later.len(), 1, "the lookup asks again at once");
    let (_, _, port2, _, p2) = parse_v4_udp(&later[0].1);
    assert_eq!(arcount_of(p2), 0, "without OPT");
    let reply = build_dns_reply(
        txid_of(p2),
        0x8180,
        &wire_name("legacy.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[192, 0, 2, 33])],
    );
    host.deliver_v4(later[0].0 + 10, SERVER1_V4, CLIENT_V4, 53, port2, &reply);
    assert_eq!(
        host.dns_mut(h).get_query_result(q).unwrap().as_slice(),
        &[IpAddress::v4(192, 0, 2, 33)]
    );
}

/// RFC 1035 section 7.2: the server that answered SERVFAIL leaves the
/// server list; the other server is asked at once and the first is not
/// asked again.
#[test]
fn a_server_that_answered_servfail_is_not_asked_again() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0005);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4), IpAddress::Ipv4(SERVER2_V4)],
        make_slots(1),
    ));
    let _ = start(&mut host, h, "flaky.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, dst, port, _, p) = parse_v4_udp(&sent[0]);
    assert_eq!(dst, SERVER1_V4);
    let servfail = build_dns_reply(txid_of(p), 0x8182, &wire_name("flaky.example"), 1, &[]);
    host.deliver_v4(50, SERVER1_V4, CLIENT_V4, 53, port, &servfail);
    let mut later: Vec<(i64, Vec<u8>)> = host.take_sent().into_iter().map(|p| (50, p)).collect();
    later.extend(run_v4(&mut host, 250, 20_000));
    assert_eq!(
        parse_v4_udp(&later[0].1).1,
        SERVER2_V4,
        "the next server, at once"
    );
    assert_eq!(later[0].0, 50);
    assert!(
        later
            .iter()
            .all(|(_, pkt)| parse_v4_udp(pkt).1 != SERVER1_V4)
    );
}

/// RFC 2181 section 9 and RFC 7766 section 5: without a TCP connection to
/// ask over, a truncated reply ends the lookup; it is never used as an
/// answer.
#[test]
fn a_truncated_reply_without_tcp_ends_the_lookup() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0002);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "big.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    let tc = build_dns_reply(
        txid_of(p),
        0x8380,
        &wire_name("big.example"),
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[192, 0, 2, 1])],
    );
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &tc);
    let _ = run_v4(&mut host, 20, 10_000);
    assert_eq!(
        host.dns_mut(h).get_query_result(q),
        Err(GetQueryResultError::Failed)
    );
}

/// RFC 6724 section 5, rule 2: a host with a link-local and a global IPv6
/// address (link-local listed first) sends a query to an off-link server
/// from the address the interface picks, the global one.
#[test]
fn a_query_to_an_off_link_v6_server_leaves_from_the_global_address() {
    let ll = Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 1);
    let mut host = Host::new_v6(ll, 0x4444_0006);
    host.iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv6(CLIENT_V6), 64)).unwrap();
    });
    let _ = host
        .iface
        .routes_mut()
        .add_default_ipv6_route(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 0xffff));
    let server = Ipv6Address::new(0x2001, 0x4860, 0x4860, 0, 0, 0, 0, 0x8888);
    let expected = host.iface.context().get_source_address_ipv6(&server);
    let h = host
        .set
        .add(DnsSocket::new(&[IpAddress::Ipv6(server)], make_slots(1)));
    let _ = start(&mut host, h, "example.com", DnsQueryType::Aaaa);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (src, dst, _, _, _) = parse_v6_udp(&sent[0]);
    assert_eq!(src, expected, "query to {dst}");
}

/// RFC 1122 section 3.3.4.3: with two IPv4 subnets and no gateway, a query
/// to a server on the second leaves from the address on that subnet, as
/// the interface (and UDP sockets) pick.
#[test]
fn a_query_leaves_from_the_address_on_the_servers_subnet() {
    let other = Ipv4Address::new(10, 0, 0, 5);
    let mut host = Host::new_v4(other, 0x4444_0007);
    host.iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::Ipv4(CLIENT_V4), 24)).unwrap();
    });
    let expected = host
        .iface
        .context()
        .get_source_address_ipv4(&SERVER1_V4)
        .unwrap();
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "example.com", DnsQueryType::A);
    let sent = run_v4(&mut host, 0, 11_000);
    let _ = host.dns_mut(h).get_query_result(q);
    let srcs: Vec<(i64, Ipv4Address, Ipv4Address)> = sent
        .iter()
        .map(|(t, pkt)| {
            let (s, d, _, _, _) = parse_v4_udp(pkt);
            (*t, s, d)
        })
        .collect();
    assert!(
        !srcs.is_empty() && srcs.iter().all(|(_, s, _)| *s == expected),
        "the query to an on-link server never leaves from the address on its subnet"
    );
}

/// RFC 1034 5.2.3: a temporary failure is not reported as a name error.
#[test]
fn a_timeout_and_a_name_error_are_told_apart() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0009);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(2),
    ));
    let silent = start(&mut host, h, "silent.example", DnsQueryType::A);
    let gone = start(&mut host, h, "gone.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 2);
    for pkt in &sent {
        let (_, _, port, _, p) = parse_v4_udp(pkt);
        // Question name starts at 12; "gone" has a 4-octet first label.
        if p[13..17].eq_ignore_ascii_case(b"gone") {
            let nx = build_dns_reply(txid_of(p), 0x8183, &wire_name("gone.example"), 1, &[]);
            host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &nx);
        }
    }
    let _ = run_v4(&mut host, 250, 11_000);
    assert_eq!(
        host.dns_mut(h).query_failure_reason(silent),
        Some(QueryFailureReason::NoAnswer)
    );
    assert_eq!(
        host.dns_mut(h).query_failure_reason(gone),
        Some(QueryFailureReason::NoSuchName)
    );
    let a = host.dns_mut(h).get_query_result(silent);
    let b = host.dns_mut(h).get_query_result(gone);
    assert_eq!(a, Err(GetQueryResultError::Failed));
    assert_eq!(b, Err(GetQueryResultError::Failed));
}

/// RFC 1034 3.6.2: "CNAME loops signalled as an error". A three-name
/// loop with an A record at one of its names gives no address.
#[test]
fn a_cname_loop_is_an_error() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_000a);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "q.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    let qn = wire_name("q.example");
    let b = wire_name("b.example");
    let c = wire_name("c.example");
    let reply = build_dns_reply(
        txid_of(p),
        0x8180,
        &qn,
        1,
        &[
            (&qn, 5, 60, &b),
            (&b, 5, 60, &c),
            (&c, 5, 60, &qn),
            (&b, 1, 60, &[5, 6, 7, 8]),
        ],
    );
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    let result = host.dns_mut(h).get_query_result(q);
    assert_eq!(result, Err(GetQueryResultError::Failed));
}

/// The result of an A lookup of "q.x" answered, in one packet, by a chain
/// of `hops` CNAME records from "q.x" through "c1.x", "c2.x", ... and an A
/// record at the chain's last name.
fn lookup_through_cname_chain(
    hops: usize,
    seed: u64,
) -> Result<Vec<IpAddress>, GetQueryResultError> {
    let mut host = Host::new_v4(CLIENT_V4, seed);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "q.x", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
    let names: Vec<Vec<u8>> = (0..=hops)
        .map(|i| {
            if i == 0 {
                wire_name("q.x")
            } else {
                wire_name(&format!("c{i}.x"))
            }
        })
        .collect();
    let address = [5u8, 6, 7, 8];
    let mut answers: Vec<(&[u8], u16, u32, &[u8])> = (0..hops)
        .map(|i| (&names[i][..], 5u16, 60u32, &names[i + 1][..]))
        .collect();
    answers.push((&names[hops][..], 1, 60, &address[..]));
    let reply = build_dns_reply(txid_of(p), 0x8180, &names[0], 1, &answers);
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, port, &reply);
    host.dns_mut(h)
        .get_query_result(q)
        .map(|r| r.iter().copied().collect())
}

/// RFC 1034 3.6.2: "CNAME loops signalled as an error"; the resolver
/// follows at most 16 aliases in a packet. A chain of 15 or of exactly 16
/// CNAMEs whose last name has an address resolves to it; one that needs a
/// 17th alias does not, and neither does a loop (`a_cname_loop_is_an_error`).
#[test]
fn a_cname_chain_of_sixteen_resolves_and_one_of_seventeen_does_not() {
    let address = IpAddress::Ipv4(Ipv4Address::new(5, 6, 7, 8));
    assert_eq!(
        lookup_through_cname_chain(15, 0x4444_0b15),
        Ok(vec![address])
    );
    assert_eq!(
        lookup_through_cname_chain(16, 0x4444_0b16),
        Ok(vec![address])
    );
    assert_eq!(
        lookup_through_cname_chain(17, 0x4444_0b17),
        Err(GetQueryResultError::Failed)
    );
}

/// RFC 5452 sections 9.1 and 9.2: each outstanding query has a UDP binding
/// of its own, released when the query ends. A late reply to a cancelled
/// query, to its old port or to the port of the query that replaced it,
/// completes neither: only the reply that matches the replacement's ID,
/// question, server and port does.
#[test]
fn a_late_reply_does_not_complete_a_replacement_query() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0011);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(2),
    ));
    let first = start(&mut host, h, "example.com", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    let (_, _, old_port, _, p) = parse_v4_udp(&sent[0]);
    let old_id = txid_of(p);
    host.dns_mut(h).cancel_query(first);
    let second = start(&mut host, h, "example.com", DnsQueryType::A);
    let _ = host.poll_at_ms(10);
    let sent = host.take_sent();
    let (_, _, new_port, _, p) = parse_v4_udp(&sent[0]);
    let new_id = txid_of(p);
    assert_ne!(new_port, old_port, "each query has a binding of its own");
    let reply = |id: u16| {
        build_dns_reply(
            id,
            0x8180,
            &wire_name("example.com"),
            1,
            &[(&[0xc0, 0x0c], 1, 60, &[93, 184, 216, 34])],
        )
    };
    // The late reply to the released port: no socket holds it any more.
    host.deliver_v4(20, SERVER1_V4, CLIENT_V4, 53, old_port, &reply(old_id));
    assert_eq!(
        host.dns_mut(h).get_query_result(second),
        Err(GetQueryResultError::Pending)
    );
    // The late reply's ID on the replacement's port.
    if old_id != new_id {
        host.deliver_v4(30, SERVER1_V4, CLIENT_V4, 53, new_port, &reply(old_id));
        assert_eq!(
            host.dns_mut(h).get_query_result(second),
            Err(GetQueryResultError::Pending)
        );
    }
    host.deliver_v4(40, SERVER1_V4, CLIENT_V4, 53, new_port, &reply(new_id));
    assert_eq!(
        host.dns_mut(h).get_query_result(second).unwrap().as_slice(),
        &[IpAddress::v4(93, 184, 216, 34)]
    );
}

/// A finished query frees its binding: a later query is sent and
/// answered on a binding of its own, any number of times over.
#[test]
fn bindings_are_reused_after_completion_and_cancellation() {
    let mut host = Host::new_v4(CLIENT_V4, 0x4444_0012);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let mut t = 0;
    for round in 0..40 {
        let q = start(&mut host, h, "example.com", DnsQueryType::A);
        let _ = host.poll_at_ms(t);
        let sent = host.take_sent();
        assert_eq!(sent.len(), 1, "round {round}");
        let (_, _, port, _, p) = parse_v4_udp(&sent[0]);
        if round % 2 == 0 {
            host.dns_mut(h).cancel_query(q);
            let _ = host.poll_at_ms(t + 1);
        } else {
            let reply = build_dns_reply(
                txid_of(p),
                0x8180,
                &wire_name("example.com"),
                1,
                &[(&[0xc0, 0x0c], 1, 60, &[93, 184, 216, 34])],
            );
            host.deliver_v4(t + 1, SERVER1_V4, CLIENT_V4, 53, port, &reply);
            assert!(host.dns_mut(h).get_query_result(q).is_ok(), "round {round}");
        }
        t += 10;
    }
}

/// Datagrams that arrive in the same poll as a lookup's reply never cost
/// it the reply: junk from the server's address with the wrong ID, and
/// datagrams from anywhere else, all queued ahead of the reply on the
/// lookup's port.
#[test]
fn junk_in_the_same_poll_does_not_lose_the_reply() {
    let mut host = Host::new_v4(CLIENT_V4, 0x5151_0001);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let qh = start(&mut host, h, "flood.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, src_port, _, payload) = parse_v4_udp(&sent[0]);
    let txid = txid_of(payload);
    let qname = payload[12..payload.len() - 4 - 11].to_vec();
    for k in 0..8u16 {
        let junk = build_dns_reply(
            txid.wrapping_add(1 + k),
            0x8180,
            &qname,
            1,
            &[(&[0xc0, 0x0c], 1, 60, &[6, 6, 6, 6])],
        );
        host.inbound
            .borrow_mut()
            .push_back(ipv4_udp(SERVER1_V4, CLIENT_V4, 53, src_port, &junk));
        host.inbound
            .borrow_mut()
            .push_back(ipv4_udp(SPOOF_V4, CLIENT_V4, 53, src_port, &junk));
    }
    let good = build_dns_reply(
        txid,
        0x8180,
        &qname,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[1, 2, 3, 4])],
    );
    host.deliver_v4(10, SERVER1_V4, CLIENT_V4, 53, src_port, &good);
    let addrs = host.dns_mut(h).get_query_result(qh).unwrap();
    assert_eq!(addrs.as_slice(), &[IpAddress::v4(1, 2, 3, 4)]);
}

/// A device that always has another frame: a flood.
struct FloodWire {
    wire: LoopWire,
    frame: Vec<u8>,
    taken: usize,
}

impl Device for FloodWire {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;

    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        self.taken += 1;
        if self.taken > 100_000 {
            return None;
        }
        Some((Rx(self.frame.clone()), Tx(self.wire.tx.clone())))
    }

    fn transmit(&mut self, timestamp: Instant) -> Option<Tx> {
        self.wire.transmit(timestamp)
    }

    fn capabilities(&self) -> DeviceCapabilities {
        self.wire.capabilities()
    }
}

/// One poll takes at most the receive budget of frames from a device that
/// never runs dry, then sends what is owed, and asks to be polled again at
/// once.
#[test]
fn a_flood_does_not_stop_the_poll_sending() {
    let mut host = Host::new_v4(CLIENT_V4, 0x5151_0002);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let _ = start(&mut host, h, "flood.example", DnsQueryType::A);
    let mut flood = FloodWire {
        wire: LoopWire {
            rx: host.inbound.clone(),
            tx: host.outbound.clone(),
        },
        frame: ipv4_udp(SPOOF_V4, CLIENT_V4, 9, 9, &[0; 64]),
        taken: 0,
    };
    let _ = host
        .iface
        .poll(Instant::from_millis(0), &mut flood, &mut host.set);
    assert_eq!(flood.taken, fictionet_net::iface::RECEIVE_BUDGET);
    let sent = host.take_sent();
    // The query goes out among the ICMP errors the frames to port 9 draw.
    assert!(sent.iter().any(|p| p[9] == 17 && parse_v4_udp(p).3 == 53));
    assert_eq!(
        host.iface.poll_at(Instant::from_millis(0), &host.set),
        Some(Instant::from_millis(0))
    );
}

#[test]
fn configured_dns_timer_controls_the_first_retry() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    assert!(
        host.set
            .set_dns_timers(fictionet_net::socket::dns::DnsTimers {
                no_history_ms: 6000,
                ..dns_timers(1_000)
            })
    );
    assert!(
        !host
            .set
            .set_dns_timers(fictionet_net::socket::dns::DnsTimers {
                retry_limit: 0,
                ..dns_timers(1_000)
            })
    );
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "timed.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
    host.poll_at_ms(7500);
    assert!(host.take_sent().is_empty());
    host.poll_at_ms(8999);
    assert!(host.take_sent().is_empty());
    host.poll_at_ms(9000);
    assert_eq!(host.take_sent().len(), 1);
}

#[test]
fn changing_dns_timers_restarts_pending_queries() {
    let mut host = Host::new_v4(CLIENT_V4, 0x1234_5678);
    let active = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    host.set
        .get_mut::<DnsSocket<'_>>(active)
        .start_query(host.iface.context(), "retimed.example", DnsQueryType::A)
        .unwrap();
    host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);

    let timers = fictionet_net::socket::dns::DnsTimers {
        no_history_ms: 6000,
        ..dns_timers(1_000)
    };
    assert!(host.set.set_dns_timers(timers));
    host.poll_at_ms(100);
    assert_eq!(host.take_sent().len(), 1);

    assert!(host.set.set_dns_timers(timers));
    host.poll_at_ms(9099);
    assert!(host.take_sent().is_empty());
    host.poll_at_ms(9100);
    assert_eq!(host.take_sent().len(), 1);
}

/// `set` with the DNS timers its DNS sockets need; the server idle timeout
/// is the test's own choice.
fn timed(mut set: SocketSet<'_>) -> SocketSet<'_> {
    assert!(set.set_dns_timers(dns_timers(1_000)));
    set
}

/// No RFC fixes the server idle timeout (RFC 7766 section 6.2.3 leaves it
/// to the server), so the DNS engine has no timers until the socket set's
/// are set: a query before then fails at the next poll and sends nothing.
#[test]
fn a_query_fails_until_the_dns_timers_are_set() {
    let mut host = Host::new_v4(CLIENT_V4, 0x7171_0001);
    host.set = SocketSet::new(vec![]);
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let q = start(&mut host, h, "untimed.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    assert!(
        host.take_sent().is_empty(),
        "no query leaves without timers"
    );
    let result = host.dns_mut(h).get_query_result(q);
    assert!(
        result.is_err() && !matches!(result, Err(GetQueryResultError::Pending)),
        "the query failed"
    );
}

#[test]
fn a_query_runs_once_the_dns_timers_are_set() {
    let mut host = Host::new_v4(CLIENT_V4, 0x7171_0002);
    host.set = SocketSet::new(vec![]);
    assert!(host.set.set_dns_timers(dns_timers(30_000)));
    let h = host.set.add(DnsSocket::new(
        &[IpAddress::Ipv4(SERVER1_V4)],
        make_slots(1),
    ));
    let _ = start(&mut host, h, "timed.example", DnsQueryType::A);
    let _ = host.poll_at_ms(0);
    assert_eq!(host.take_sent().len(), 1);
}

/// The DNS timers with the server idle timeout `ms`.
const fn dns_timers(ms: u64) -> fictionet_net::socket::dns::DnsTimers {
    fictionet_net::socket::dns::DnsTimers::new(ms)
}

/// The question name of a query, as sent (the octets after the header).
fn sent_qname(payload: &[u8]) -> Vec<u8> {
    let mut at = 12;
    while payload[at] != 0 {
        at += payload[at] as usize + 1;
    }
    payload[12..=at].to_vec()
}

/// 0x20 encoding (draft-vixie-dnsext-dns0x20, Unbound's `use-caps-for-id`):
/// the letters of a query's name go out in a case drawn from the client's
/// DNS keystream, and a reply is taken only when its question has exactly
/// that case. A reply with the name in any other case, as an off-path
/// spoofer who guessed the ID and the port would send it, is ignored.
#[test]
fn query_names_go_out_in_random_case_and_replies_must_echo_it() {
    let mut host = Host::new_v4(CLIENT_V4, 0x0020_0020);
    let dns = DnsSocket::new(&[IpAddress::Ipv4(SERVER1_V4)], make_slots(2));
    let sock_h = host.set.add(dns);
    let asked = "www.example.com";
    let qh = host
        .set
        .get_mut::<DnsSocket<'_>>(sock_h)
        .start_query(host.iface.context(), asked, DnsQueryType::A)
        .unwrap();
    let _ = host.poll_at_ms(0);
    let sent = host.take_sent();
    assert_eq!(sent.len(), 1);
    let (_, _, src_port, _, payload) = parse_v4_udp(&sent[0]);
    let txid = u16::from_be_bytes([payload[0], payload[1]]);
    let cased = sent_qname(payload);
    let lower = wire_name(asked);
    assert!(
        cased.eq_ignore_ascii_case(&lower),
        "the question is the name asked"
    );
    assert!(
        cased.iter().any(u8::is_ascii_uppercase),
        "the letters' case is drawn: {:?}",
        String::from_utf8_lossy(&cased)
    );
    // The name in the case asked: not the query's, ignored.
    let spoofed = build_dns_reply(
        txid,
        0x8180,
        &lower,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[6, 6, 6, 6])],
    );
    host.deliver_v4_as_is(10, SERVER1_V4, CLIENT_V4, 53, src_port, &spoofed);
    assert_eq!(
        host.dns_mut(sock_h).get_query_result(qh),
        Err(GetQueryResultError::Pending)
    );
    // The question echoed as sent: taken.
    let echoed = build_dns_reply(
        txid,
        0x8180,
        &cased,
        1,
        &[(&[0xc0, 0x0c], 1, 60, &[1, 2, 3, 4])],
    );
    host.deliver_v4_as_is(20, SERVER1_V4, CLIENT_V4, 53, src_port, &echoed);
    let addrs = host.dns_mut(sock_h).get_query_result(qh).unwrap();
    assert_eq!(addrs.as_slice(), &[IpAddress::v4(1, 2, 3, 4)]);
}
