//! The engine against the RFCs, through its own calls and its sides as a
//! machine. Packets are built and read with `etherparse`, an independent
//! codec. Every packet the tests' pool gives out is counted, so a test can
//! check that each one comes back.

use std::cell::Cell;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use etherparse::{IpNumber, Ipv4Slice, Ipv6Slice, PacketBuilder};
use fictionet_codec::parse::Span;
use fictionet_core::net::Address;
use fictionet_core::pool::{Packet, Packets};
use fictionet_core::{Down, FromIter, Outgoing, SM, Source, Time, Up};
use fictionet_interface_datagrams::{
    Errored, IpSend, LinkCast, Options4, Passed, PortUnreachable, Query, Reply, Request as Asked,
    SendRefusal, SendResult, Up as Item, Upward as Up_,
};
use fictionet_interface_packets::{
    AddressReport, AddressRequest, AddressUnreachable, FromIp, IpInput, LinkFailure, ToIp,
};

use crate::config::{Config, List, Local4, Prefix6, Set256};
use crate::engine::{Downward, Ids, Ip, Memory, Owed, Tables};
use crate::table::Row;

const HOST4: u32 = u32::from_be_bytes([192, 0, 2, 1]);
const PEER4: u32 = u32::from_be_bytes([192, 0, 2, 2]);
const GATEWAY4: u32 = u32::from_be_bytes([192, 0, 2, 254]);
const OTHER_GATEWAY4: u32 = u32::from_be_bytes([192, 0, 2, 253]);
const FAR4: u32 = u32::from_be_bytes([198, 51, 100, 7]);
const BROADCAST4: u32 = u32::from_be_bytes([192, 0, 2, 255]);
const HOST6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const PEER6: u128 = HOST6 + 1;
const GATEWAY6: u128 = HOST6 + 254;
const FAR6: u128 = 0x2001_0db8_0001_0000_0000_0000_0000_0007;
const ALL6: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

/// A packet of the tests' pool: its octets, the range it shows, and the
/// count of packets out of the pool, which it lowers when dropped.
#[derive(Debug)]
struct Buf {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
    out: Rc<Cell<i64>>,
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[self.start..self.end]
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..self.end]
    }
}

impl Packet for Buf {
    fn part(mut self, start: usize, end: usize) -> Option<Self> {
        if start > end || end > self.end - self.start {
            return None;
        }
        self.end = self.start + end;
        self.start += start;
        Some(self)
    }
}

impl Drop for Buf {
    fn drop(&mut self) {
        self.out.set(self.out.get() - 1);
    }
}

/// The tests' pool: packets of up to `size` octets, as many as `left`.
#[derive(Clone, Debug)]
struct Pool {
    out: Rc<Cell<i64>>,
    left: Rc<Cell<i64>>,
}

impl Pool {
    fn new() -> Self {
        Self {
            out: Rc::new(Cell::new(0)),
            left: Rc::new(Cell::new(i64::MAX)),
        }
    }

    fn packet(&self, bytes: Vec<u8>) -> Buf {
        self.out.set(self.out.get() + 1);
        let end = bytes.len();
        Buf {
            bytes,
            start: 0,
            end,
            out: self.out.clone(),
        }
    }
}

impl Packets for Pool {
    type Packet = Buf;

    fn take(&mut self, len: usize) -> Option<Buf> {
        if self.left.get() <= 0 || len > 70_000 {
            return None;
        }
        self.left.set(self.left.get() - 1);
        Some(self.packet(vec![0; len]))
    }
}

/// The tests' memory: vectors made before the engine.
struct Mem;

impl Memory for Mem {
    type Packet = Buf;
    type Packets = Pool;
    type Up = Vec<Option<Owed<Buf>>>;
    type Down = Vec<Option<Downward<Buf>>>;
    type Reassemblies = Vec<Row<crate::engine::Reassembly>>;
    type Fragments = Vec<Row<crate::engine::Fragment<Buf>>>;
    type Routes = Vec<Row<crate::engine::Route>>;
    type Paths = Vec<Row<crate::engine::PathMtu>>;
    type Failed = Vec<Row<Address>>;
    type Ids = Vec<Ids>;
    type Sent = Vec<u64>;
    type Buckets = Vec<usize>;
}

fn rows<T>(n: usize) -> Vec<Row<T>> {
    (0..n).map(|_| Row::EMPTY).collect()
}

fn nones<T>(n: usize) -> Vec<Option<T>> {
    (0..n).map(|_| None).collect()
}

/// Memory with `queue` rows in each queue, `routes` routes and paths.
fn tables(pool: &Pool, queue: usize, routes: usize) -> Tables<Mem> {
    Tables {
        packets: pool.clone(),
        up: nones(queue),
        down: nones(queue),
        reassemblies: rows(8),
        reassembly_buckets: vec![0; 16],
        fragments: rows(256),
        routes: rows(routes),
        route_buckets: vec![0; routes.next_power_of_two()],
        paths: rows(routes),
        path_buckets: vec![0; routes.next_power_of_two()],
        failed: rows(8),
        ids: vec![Ids::FRESH; 64],
        sent: vec![0; 1 << 16],
    }
}

fn config() -> Config {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: HOST4,
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut broadcast4 = List::<u32>::EMPTY;
    broadcast4.items[0] = BROADCAST4;
    broadcast4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = HOST6;
    own6.len = 1;
    let mut gateways4 = List::<u32>::EMPTY;
    gateways4.items[0] = GATEWAY4;
    gateways4.items[1] = OTHER_GATEWAY4;
    gateways4.len = 2;
    let mut gateways6 = List::<u128>::EMPTY;
    gateways6.items[0] = GATEWAY6;
    gateways6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: HOST6,
        bits: 64,
    };
    on_link6.len = 1;
    Config {
        local4,
        broadcast4,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4,
        gateways6,
        upper4: Set256::EMPTY.with(6).with(17),
        upper6: Set256::EMPTY.with(6).with(17),
        known_option6: Set256::EMPTY,
        mtu4: 1500,
        mtu6: 1500,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 60000,
        mdl_beyond_minute: 60000,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 100,
        error_burst: 16,
        probe_interval: 600_000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: Some(600_000),
        table_key: 0x5eed,
        id_seed: [7; 32],
    }
}

type Engine = Ip<Mem>;

/// An engine for `c` at time 1000, with IPv6 address installation answered:
/// the install requests taken and `HOST6` reported assigned.
fn engine_with(c: Config, pool: &Pool, queue: usize) -> Engine {
    let mut e = match Engine::new(c, 1000, tables(pool, queue, 32)) {
        Some(e) => e,
        None => panic!("a valid configuration is refused"),
    };
    while let Some(item) = e.take_down() {
        match item {
            FromIp::Address(AddressRequest::Install { address, .. }) => {
                e.from_link(ToIp::Address(AddressReport::Assigned(address)));
            }
            FromIp::Membership(_) => {}
            _ => panic!("only joins and installs come first"),
        }
    }
    e
}

fn engine(pool: &Pool) -> Engine {
    engine_with(config(), pool, 64)
}

fn udp4(source: u32, destination: u32, data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    PacketBuilder::ipv4(source.to_be_bytes(), destination.to_be_bytes(), 64)
        .udp(4000, 5000)
        .write(&mut out, data)
        .unwrap();
    out
}

fn udp6(source: u128, destination: u128, data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    PacketBuilder::ipv6(source.to_be_bytes(), destination.to_be_bytes(), 64)
        .udp(4000, 5000)
        .write(&mut out, data)
        .unwrap();
    out
}

fn data(n: usize) -> Vec<u8> {
    (0..n).map(|k| (k * 7 + 3) as u8).collect()
}

fn in4(pool: &Pool, bytes: Vec<u8>) -> ToIp<Buf> {
    ToIp::Packet(IpInput::Ipv4 {
        bytes: pool.packet(bytes),
        link: LinkCast::Unicast,
    })
}

fn in6(pool: &Pool, bytes: Vec<u8>) -> ToIp<Buf> {
    ToIp::Packet(IpInput::Ipv6 {
        bytes: pool.packet(bytes),
        multicast: false,
    })
}

/// The frames the engine gave the link, as octets, with next hop and TOS.
fn frames(e: &mut Engine) -> Vec<(Address, Vec<u8>, u8)> {
    let mut out = Vec::new();
    while let Some(item) = e.take_down() {
        if let FromIp::Send(f) = item {
            out.push((f.next_hop, f.bytes.as_ref().to_vec(), f.tos));
        }
    }
    out
}

fn ups(e: &mut Engine) -> Vec<crate::Up<Mem>> {
    let mut out = Vec::new();
    while let Some(item) = e.take_up() {
        out.push(item);
    }
    out
}

fn send4(pool: &Pool, destination: u32, payload: &[u8], df: bool) -> crate::Request<Mem> {
    Asked::Send(IpSend {
        source: Address::V4(HOST4),
        destination: Address::V4(destination),
        protocol: 17,
        tos: 0x28,
        hop_limit: None,
        dont_fragment: df,
        options: Options4::NONE,
        payload: pool.packet(payload.to_vec()),
        receiver_limit: Some(65535),
        initializing: false,
    })
}

fn send6(pool: &Pool, destination: u128, payload: &[u8]) -> crate::Request<Mem> {
    Asked::Send(IpSend {
        source: Address::V6(HOST6),
        destination: Address::V6(destination),
        protocol: 17,
        tos: 0xb8,
        hop_limit: None,
        dont_fragment: true,
        options: Options4::NONE,
        payload: pool.packet(payload.to_vec()),
        receiver_limit: Some(65535),
        initializing: false,
    })
}

/// IPv4 fragments of `whole` (a datagram with a 20-octet header) of `size`
/// data octets each.
fn fragments4(whole: &[u8], size: usize, id: u16) -> Vec<Vec<u8>> {
    let body = &whole[20..];
    let mut out = Vec::new();
    let mut at = 0;
    while at < body.len() {
        let end = (at + size).min(body.len());
        let more = end < body.len();
        let mut p = whole[..20].to_vec();
        p.extend_from_slice(&body[at..end]);
        let total = p.len() as u16;
        p[2..4].copy_from_slice(&total.to_be_bytes());
        p[4..6].copy_from_slice(&id.to_be_bytes());
        let flags = (if more { 0x2000 } else { 0 }) | (at / 8) as u16;
        p[6..8].copy_from_slice(&flags.to_be_bytes());
        p[10] = 0;
        p[11] = 0;
        let sum = fictionet_codec::checksum::internet(&p[..20]);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
        out.push(p);
        at = end;
    }
    out
}

/// IPv6 fragments of `whole` (a packet with no extension headers) of `size`
/// fragmentable octets each.
fn fragments6(whole: &[u8], size: usize, id: u32) -> Vec<Vec<u8>> {
    let next = whole[6];
    let body = &whole[40..];
    let mut out = Vec::new();
    let mut at = 0;
    while at < body.len() {
        let end = (at + size).min(body.len());
        let more = end < body.len();
        let mut p = whole[..40].to_vec();
        p[6] = 44;
        let word = (at as u16) | u16::from(more);
        p.extend_from_slice(&[next, 0]);
        p.extend_from_slice(&word.to_be_bytes());
        p.extend_from_slice(&id.to_be_bytes());
        p.extend_from_slice(&body[at..end]);
        let length = (p.len() - 40) as u16;
        p[4..6].copy_from_slice(&length.to_be_bytes());
        out.push(p);
        at = end;
    }
    out
}

#[test]
fn a_datagram_goes_up_with_its_record_and_stays_in_its_packet() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let payload = data(100);
    let packet = udp4(PEER4, HOST4, &payload);
    e.from_link(in4(&pool, packet.clone()));
    let up = ups(&mut e);
    assert_eq!(up.len(), 1);
    let Item::Upward(Up_::Transport { protocol, d }) = &up[0] else {
        panic!("a delivery")
    };
    assert_eq!(*protocol, 17);
    let r = &d.received.datagram;
    assert_eq!(r.source, Address::V4(PEER4));
    assert_eq!(r.destination, Address::V4(HOST4));
    assert_eq!(r.specific_destination, Some(Address::V4(HOST4)));
    assert_eq!(
        &d.packet.as_ref()[r.bytes.start..r.bytes.end],
        &packet[20..]
    );
    assert_eq!(
        &d.packet.as_ref()[d.invoking.start..d.invoking.end],
        &packet[..]
    );
    assert!(r.reply_allowed);
    assert!(!r.directed_broadcast);
    assert!(matches!(r.options, Passed::Ipv4(o) if o.len == 0));
    drop(up);
    assert_eq!(pool.out.get(), 0, "every packet came back");
}

#[test]
fn received_options_are_passed_without_no_operation_or_end() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    // NOP, then Record Route of length 7 (pointer 4, one empty slot), then
    // End of Option List: an area of twelve octets.
    let mut p = udp4(PEER4, HOST4, &data(8));
    let options = [1u8, 7, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0];
    p.splice(20..20, options.iter().copied());
    p[0] = 0x48;
    let total = p.len() as u16;
    p[2..4].copy_from_slice(&total.to_be_bytes());
    p[10] = 0;
    p[11] = 0;
    let sum = fictionet_codec::checksum::internet(&p[..32]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    e.from_link(in4(&pool, p));
    let up = ups(&mut e);
    let Item::Upward(Up_::Transport { d, .. }) = &up[0] else {
        panic!("a delivery")
    };
    let Passed::Ipv4(o) = d.received.datagram.options else {
        panic!("IPv4 options")
    };
    assert_eq!(o.bytes(), &[7, 7, 4, 0, 0, 0, 0]);
}

#[test]
fn an_unknown_protocol_is_answered_with_protocol_unreachable() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let mut p = udp4(PEER4, HOST4, &data(30));
    p[9] = 99;
    p[10] = 0;
    p[11] = 0;
    let sum = fictionet_codec::checksum::internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    e.from_link(in4(&pool, p.clone()));
    assert!(ups(&mut e).is_empty());
    let out = frames(&mut e);
    assert_eq!(out.len(), 1);
    let (hop, bytes, _) = &out[0];
    assert_eq!(*hop, Address::V4(PEER4));
    let ip = Ipv4Slice::from_slice(bytes).unwrap();
    assert_eq!(ip.header().source(), HOST4.to_be_bytes());
    assert_eq!(ip.header().destination(), PEER4.to_be_bytes());
    let icmp = ip.payload().payload;
    assert_eq!((icmp[0], icmp[1]), (3, 2));
    assert_eq!(fictionet_codec::checksum::internet(icmp), 0);
    assert_eq!(&icmp[8..], &p[..]);
}

#[test]
fn a_port_unreachable_verdict_sends_the_error_quoting_the_datagram() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let p = udp4(PEER4, HOST4, &data(600));
    e.from_link(in4(&pool, p.clone()));
    let Some(Item::Upward(Up_::Transport { d, .. })) = e.take_up() else {
        panic!("a delivery")
    };
    e.request(17, Asked::PortUnreachable(PortUnreachable { datagram: d }));
    let out = frames(&mut e);
    assert_eq!(out.len(), 1);
    let ip = Ipv4Slice::from_slice(&out[0].1).unwrap();
    let icmp = ip.payload().payload;
    assert_eq!((icmp[0], icmp[1]), (3, 3));
    // RFC 1122 3.2.2: the quote is at most 576 octets in all.
    assert_eq!(out[0].1.len(), 576);
    assert_eq!(&icmp[8..], &p[..548]);
    drop(out);
    assert_eq!(pool.out.get(), 0);
}

#[test]
fn no_error_is_sent_about_a_broadcast() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let p = udp4(PEER4, BROADCAST4, &data(30));
    e.from_link(in4(&pool, p));
    let Some(Item::Upward(Up_::Transport { d, .. })) = e.take_up() else {
        panic!("a delivery")
    };
    assert!(d.received.datagram.directed_broadcast);
    assert!(!d.received.datagram.reply_allowed);
    assert_eq!(
        d.received.datagram.specific_destination,
        Some(Address::V4(HOST4))
    );
    e.request(17, Asked::PortUnreachable(PortUnreachable { datagram: d }));
    assert!(frames(&mut e).is_empty());
}

#[test]
fn fragments_in_any_order_make_the_datagram_once() {
    for order in 0..3 {
        let pool = Pool::new();
        let mut e = engine(&pool);
        let whole = udp4(PEER4, HOST4, &data(2800));
        let mut parts = fragments4(&whole, 1000, 77);
        match order {
            1 => parts.reverse(),
            2 => parts.swap(0, 2),
            _ => {}
        }
        for (k, part) in parts.iter().enumerate() {
            e.from_link(in4(&pool, part.clone()));
            if k + 1 < parts.len() {
                assert!(ups(&mut e).is_empty());
            }
        }
        let up = ups(&mut e);
        assert_eq!(up.len(), 1);
        let Item::Upward(Up_::Transport { d, .. }) = &up[0] else {
            panic!("a delivery")
        };
        let r = &d.received.datagram;
        assert_eq!(&d.packet.as_ref()[r.bytes.start..r.bytes.end], &whole[20..]);
        let invoking = &d.packet.as_ref()[d.invoking.start..d.invoking.end];
        // The reassembled datagram: Total Length set, MF and offset clear.
        assert_eq!(
            u16::from_be_bytes([invoking[2], invoking[3]]) as usize,
            whole.len()
        );
        assert_eq!(invoking[6] & 0x3f, 0);
        assert_eq!(e.reassemblies(), 0);
        drop(up);
        assert_eq!(pool.out.get(), 0, "the fragments went back");
    }
}

#[test]
fn a_reassembly_timed_out_sends_time_exceeded_and_frees_its_fragments() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let whole = udp4(PEER4, HOST4, &data(2000));
    let parts = fragments4(&whole, 1000, 9);
    e.from_link(in4(&pool, parts[0].clone()));
    assert_eq!(e.reassemblies(), 1);
    assert_eq!(e.deadline(), Some(Time(1000 + 60000)));
    assert!(!e.advance(1000));
    e.advance(1000 + 59_999);
    assert_eq!(e.reassemblies(), 1);
    e.advance(1000 + 60_000);
    assert_eq!(e.reassemblies(), 0);
    assert_eq!(e.deadline(), None);
    let out = frames(&mut e);
    assert_eq!(out.len(), 1);
    let ip = Ipv4Slice::from_slice(&out[0].1).unwrap();
    let icmp = ip.payload().payload;
    assert_eq!((icmp[0], icmp[1]), (11, 1));
    assert_eq!(&icmp[8..28], &parts[0][..20]);
    drop(out);
    assert_eq!(pool.out.get(), 0);
}

#[test]
fn ipv6_fragments_reassemble_and_an_overlap_gives_the_packet_up() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let whole = udp6(PEER6, HOST6, &data(3000));
    let parts = fragments6(&whole, 1232, 5);
    for part in parts.iter().rev() {
        e.from_link(in6(&pool, part.clone()));
    }
    let up = ups(&mut e);
    assert_eq!(up.len(), 1);
    let Item::Upward(Up_::Transport { d, .. }) = &up[0] else {
        panic!("a delivery")
    };
    let r = &d.received.datagram;
    assert_eq!(&d.packet.as_ref()[r.bytes.start..r.bytes.end], &whole[40..]);
    drop(up);
    // RFC 5722 4: an overlap discards the packet; a later fragment of it is
    // dropped too.
    let parts = fragments6(&whole, 1232, 6);
    e.from_link(in6(&pool, parts[0].clone()));
    let mut overlapping = parts[1].clone();
    let word = u16::from_be_bytes([overlapping[42], overlapping[43]]) - 8;
    overlapping[42..44].copy_from_slice(&word.to_be_bytes());
    e.from_link(in6(&pool, overlapping));
    for part in &parts[1..] {
        e.from_link(in6(&pool, part.clone()));
    }
    assert!(ups(&mut e).is_empty());
    assert_eq!(e.reassemblies(), 1, "the reassembly stays, given up");
    e.advance(1000 + 60_000);
    assert_eq!(e.reassemblies(), 0);
    assert!(
        frames(&mut e).is_empty(),
        "no Time Exceeded for a packet given up"
    );
    assert_eq!(pool.out.get(), 0);
}

#[test]
fn a_send_goes_out_whole_with_its_tos_on_the_frame_and_its_result_up() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let payload = data(1000);
    e.request(17, send4(&pool, PEER4, &payload, true));
    let out = frames(&mut e);
    assert_eq!(out.len(), 1);
    let (hop, bytes, tos) = &out[0];
    assert_eq!(*hop, Address::V4(PEER4));
    assert_eq!(*tos, 0x28, "RFC 1122 2.4: the TOS crosses to the link");
    let ip = Ipv4Slice::from_slice(bytes).unwrap();
    assert_eq!(bytes[1], 0x28);
    assert!(ip.header().dont_fragment());
    assert_eq!(ip.payload().payload, &payload[..]);
    let up = ups(&mut e);
    assert!(matches!(
        up[..],
        [Item::Done {
            protocol: 17,
            result: SendResult::Sent
        }]
    ));
    // Off-link: through the first default gateway, which the route cache
    // records. Without discovery, at most 576 octets go off the network
    // (RFC 1122 3.3.3).
    e.request(17, send4(&pool, FAR4, &data(556), true));
    let out = frames(&mut e);
    assert_eq!(out[0].0, Address::V4(GATEWAY4));
    assert_eq!(
        e.route(&Address::V4(FAR4), 0x28),
        Some(Address::V4(GATEWAY4))
    );
}

#[test]
fn a_large_send_goes_in_fragments_that_reassemble() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let payload = data(4000);
    e.request(17, send4(&pool, PEER4, &payload, false));
    let out = frames(&mut e);
    assert_eq!(out.len(), 3);
    let mut rebuilt = vec![0u8; payload.len()];
    let mut id = None;
    for (_, bytes, _) in &out {
        assert!(bytes.len() <= 1500);
        let ip = Ipv4Slice::from_slice(bytes).unwrap();
        let h = ip.header();
        assert!(id.is_none() || id == Some(h.identification()));
        id = Some(h.identification());
        let at = h.fragments_offset().value() as usize * 8;
        let body = &bytes[20..];
        rebuilt[at..at + body.len()].copy_from_slice(body);
    }
    assert_eq!(rebuilt, payload);
    drop(out);
    ups(&mut e);
    assert_eq!(pool.out.get(), 0);
}

#[test]
fn non_atomic_sends_never_run_out_of_identifications() {
    // The bug: datagrams sent without Don't Fragment ran out of a 256-row
    // identification history after 256 datagrams.
    let pool = Pool::new();
    let mut e = engine(&pool);
    let mut seen = std::collections::HashSet::new();
    let mut now = 1000;
    for k in 0..100_000u32 {
        // A rate RFC 6864 4.3 allows: well under 61440 per MDL (120 s).
        if k % 32 == 0 {
            now += 100;
            e.advance(now);
        }
        e.request(17, send4(&pool, PEER4, &data(8), false));
        let out = frames(&mut e);
        assert_eq!(out.len(), 1, "send {k} went");
        let ip = Ipv4Slice::from_slice(&out[0].1).unwrap();
        if k < 61440 {
            assert!(seen.insert(ip.header().identification()), "no repeat");
        }
        ups(&mut e);
    }
}

#[test]
fn a_tuple_sending_past_the_rfc_6864_rate_waits_until_an_mdl_passes() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let mut waited_at = None;
    for k in 0..70_000u32 {
        let r = send4(&pool, PEER4, &data(8), false);
        if !e.room_for_request(&r) {
            waited_at = Some(k);
            break;
        }
        e.request(17, r);
        assert_eq!(frames(&mut e).len(), 1);
        assert!(matches!(
            ups(&mut e)[..],
            [Item::Done {
                result: SendResult::Sent,
                ..
            }]
        ));
    }
    let first = waited_at.expect("no room within one MDL past the rate");
    assert!(
        first >= 61440,
        "at least 15 chunks of 4096 go first: {first}"
    );
    // An atomic datagram needs no Identification and goes meanwhile.
    assert!(e.room_for_request(&send4(&pool, PEER4, &data(8), true)));
    e.advance(1000 + 120_000);
    let r = send4(&pool, PEER4, &data(8), false);
    assert!(e.room_for_request(&r));
    e.request(17, r);
    assert_eq!(frames(&mut e).len(), 1);
}

#[test]
fn ipv6_sends_whole_and_in_fragments() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.request(17, send6(&pool, PEER6, &data(1000)));
    let out = frames(&mut e);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].2, 0xb8, "the Traffic Class crosses to the link");
    let ip = Ipv6Slice::from_slice(&out[0].1).unwrap();
    assert_eq!(ip.header().traffic_class(), 0xb8);
    // Without discovery the limit is 1280 (RFC 8201 1). With Don't
    // Fragment the packet is refused as too large (RFC 3542 11.2), without
    // it goes in fragments.
    let payload = data(3000);
    e.request(17, send6(&pool, PEER6, &payload));
    assert!(frames(&mut e).is_empty());
    assert!(matches!(
        ups(&mut e)[..],
        [
            Item::Done {
                result: SendResult::Sent,
                ..
            },
            Item::Done {
                result: SendResult::Refused(SendRefusal::TooLarge),
                ..
            }
        ]
    ));
    let mut r = send6(&pool, PEER6, &payload);
    if let Asked::Send(s) = &mut r {
        s.dont_fragment = false;
    }
    e.request(17, r);
    let out = frames(&mut e);
    assert!(out.len() > 1);
    let mut rebuilt = vec![0u8; payload.len()];
    for (_, bytes, _) in &out {
        assert!(bytes.len() <= 1280);
        assert_eq!(bytes[6], 44);
        let word = u16::from_be_bytes([bytes[42], bytes[43]]);
        let at = (word & 0xfff8) as usize;
        rebuilt[at..at + bytes.len() - 48].copy_from_slice(&bytes[48..]);
    }
    assert_eq!(rebuilt, payload);
}

#[test]
fn an_ipv6_address_is_the_hosts_only_once_the_link_assigns_it() {
    let pool = Pool::new();
    let mut e = Engine::new(config(), 1000, tables(&pool, 64, 32)).unwrap();
    // IP installs its address on the link first.
    match e.take_down() {
        Some(FromIp::Address(AddressRequest::Install {
            address,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        })) => assert_eq!(address, HOST6),
        _ => panic!("the install"),
    }
    // Tentative: not the host's (RFC 4862 5.4).
    e.from_link(in6(&pool, udp6(PEER6, HOST6, &data(10))));
    assert!(ups(&mut e).is_empty());
    e.request(17, send6(&pool, PEER6, &data(10)));
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Done {
            result: SendResult::Refused(SendRefusal::Arguments),
            ..
        }]
    ));
    e.from_link(ToIp::Address(AddressReport::Assigned(HOST6)));
    e.from_link(in6(&pool, udp6(PEER6, HOST6, &data(10))));
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Upward(Up_::Transport { .. })]
    ));
    // A new address through IP: installed, then a duplicate.
    e.request(
        0,
        Asked::Install {
            address: HOST6 + 5,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: Some(3600),
        },
    );
    assert!(matches!(
        e.take_down(),
        Some(FromIp::Address(AddressRequest::Install { address, .. })) if address == HOST6 + 5
    ));
    e.from_link(ToIp::Address(AddressReport::Duplicate {
        address: HOST6 + 5,
        ipv6_disabled: false,
    }));
    assert!(e.addresses().get(HOST6 + 5).is_none());
    e.request(0, Asked::Withdraw(HOST6));
    assert!(matches!(
        e.take_down(),
        Some(FromIp::Address(AddressRequest::Withdraw(a))) if a == HOST6
    ));
    e.from_link(in6(&pool, udp6(PEER6, HOST6, &data(10))));
    assert!(ups(&mut e).is_empty());
}

#[test]
fn the_specific_destination_of_ipv6_multicast_is_the_group() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.from_link(in6(&pool, udp6(PEER6, ALL6, &data(10))));
    let Some(Item::Upward(Up_::Transport { d, .. })) = e.take_up() else {
        panic!("a delivery")
    };
    assert_eq!(
        d.received.datagram.specific_destination,
        Some(Address::V6(ALL6))
    );
    assert!(!d.received.datagram.reply_allowed);
}

/// An ICMP error of `kind` and `code` from `from`, quoting `quote`.
fn icmp4_error(from: u32, kind: u8, code: u8, rest: u32, quote: &[u8]) -> Vec<u8> {
    let mut m = vec![kind, code, 0, 0];
    m.extend_from_slice(&rest.to_be_bytes());
    m.extend_from_slice(quote);
    let sum = fictionet_codec::checksum::internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut out = Vec::new();
    PacketBuilder::ipv4(from.to_be_bytes(), HOST4.to_be_bytes(), 64)
        .write(&mut out, IpNumber::ICMP, &m)
        .unwrap();
    out
}

#[test]
fn an_icmp_error_goes_to_the_transport_its_quote_names() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let sent = udp4(HOST4, FAR4, &data(20));
    e.from_link(in4(&pool, icmp4_error(GATEWAY4, 3, 1, 0, &sent[..28])));
    let up = ups(&mut e);
    let Item::Upward(Up_::Error {
        protocol: 17,
        e: Errored { packet, error },
    }) = &up[0]
    else {
        panic!("an error")
    };
    assert_eq!(error.protocol, 17);
    assert_eq!((error.message.kind, error.message.code), (3, 1));
    let header = &packet.as_ref()[error.original_header.start..error.original_header.end];
    assert_eq!(header, &sent[..20]);
    let quoted = &packet.as_ref()[error.quoted.start..error.quoted.end];
    assert_eq!(quoted, &sent[20..28]);
    // An error about an ICMP message goes to the ICMP part.
    let mut echo = Vec::new();
    PacketBuilder::ipv4(HOST4.to_be_bytes(), FAR4.to_be_bytes(), 64)
        .icmpv4_echo_request(1, 1)
        .write(&mut echo, &[0; 8])
        .unwrap();
    e.from_link(in4(&pool, icmp4_error(GATEWAY4, 11, 0, 0, &echo[..28])));
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Upward(Up_::Error { protocol: 1, .. })]
    ));
}

#[test]
fn fragmentation_needed_lowers_the_paths_estimate_with_discovery_on() {
    let pool = Pool::new();
    let mut c = config();
    c.discover4 = true;
    let mut e = engine_with(c, &pool, 64);
    e.request(17, send4(&pool, FAR4, &data(1400), true));
    let out = frames(&mut e);
    ups(&mut e);
    let sent = out[0].1.clone();
    e.from_link(in4(&pool, icmp4_error(GATEWAY4, 3, 4, 1000, &sent[..28])));
    let up = ups(&mut e);
    assert!(matches!(
        up[0],
        Item::PathMtu { protocol: 17, notice } if notice.mtu == 1000
    ));
    assert!(matches!(
        up[1],
        Item::Upward(Up_::Error { protocol: 17, .. })
    ));
    assert_eq!(
        e.max_sizes(&Address::V4(HOST4), &Address::V4(FAR4), 0x28).1,
        980
    );
    e.request(17, send4(&pool, FAR4, &data(1400), true));
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Done {
            result: SendResult::Refused(SendRefusal::TooLarge),
            ..
        }]
    ));
}

#[test]
fn queries_are_answered_to_the_protocol_that_asked() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.request(
        6,
        Asked::Query(Query::SrcAddr {
            remote: Address::V6(FAR6),
            tos: 0,
        }),
    );
    e.request(
        17,
        Asked::Query(Query::MaxSizes {
            local_address: Address::V4(HOST4),
            remote: Address::V4(PEER4),
            tos: 0,
        }),
    );
    let up = ups(&mut e);
    assert!(matches!(
        up[0],
        Item::Answer {
            protocol: 6,
            reply: Reply::SrcAddr {
                local_address: Some(Address::V6(HOST6))
            }
        }
    ));
    assert!(matches!(
        up[1],
        Item::Answer {
            protocol: 17,
            reply: Reply::MaxSizes {
                receive: 65515,
                send: 1480
            }
        }
    ));
}

#[test]
fn negative_advice_moves_routes_to_another_gateway_and_tells_the_link() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.request(17, send4(&pool, FAR4, &data(10), true));
    frames(&mut e);
    ups(&mut e);
    e.request(
        17,
        Asked::Query(Query::Advise {
            positive: false,
            local_address: Address::V4(HOST4),
            remote: Address::V4(FAR4),
            tos: 0x28,
        }),
    );
    assert!(matches!(
        e.take_down(),
        Some(FromIp::Problem(p)) if p.neighbor == Address::V4(GATEWAY4)
    ));
    assert_eq!(
        e.route(&Address::V4(FAR4), 0x28),
        Some(Address::V4(OTHER_GATEWAY4))
    );
    // Positive IPv6 advice confirms the neighbor (RFC 4861 7.3.1).
    e.request(
        6,
        Asked::Query(Query::Advise {
            positive: true,
            local_address: Address::V6(HOST6),
            remote: Address::V6(PEER6),
            tos: 0,
        }),
    );
    assert!(matches!(e.take_down(), Some(FromIp::Confirm(c)) if c.neighbor == PEER6));
}

#[test]
fn a_link_failure_through_the_current_gateway_reroutes() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.request(17, send4(&pool, FAR4, &data(10), true));
    frames(&mut e);
    e.from_link(ToIp::Packet(IpInput::Failure(LinkFailure {
        source: Address::V4(HOST4),
        destination: Address::V4(FAR4),
        tos: 0x28,
        next_hop: Address::V4(GATEWAY4),
    })));
    assert_eq!(
        e.route(&Address::V4(FAR4), 0x28),
        Some(Address::V4(OTHER_GATEWAY4))
    );
}

#[test]
fn an_unresolved_next_hop_tells_the_sending_transport() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.request(17, send6(&pool, PEER6, &data(10)));
    ups(&mut e);
    let Some(FromIp::Send(f)) = e.take_down() else {
        panic!("the frame")
    };
    e.from_link(ToIp::Unreachable(AddressUnreachable {
        next_hop: f.next_hop,
        packet: f.bytes,
    }));
    let up = ups(&mut e);
    let Item::Upward(Up_::Error { e, .. }) = &up[0] else {
        panic!("an error")
    };
    assert_eq!(e.error.protocol, 17);
    assert_eq!((e.error.message.kind, e.error.message.code), (1, 3));
}

#[test]
fn ipv6_errors_are_rate_limited() {
    let pool = Pool::new();
    let mut c = config();
    c.error_burst = 2;
    c.error_rate = 1;
    let mut e = engine_with(c, &pool, 64);
    for _ in 0..5 {
        let mut p = udp6(PEER6, HOST6, &data(10));
        p[6] = 99;
        e.from_link(in6(&pool, p));
    }
    // Two tokens, so two Parameter Problems.
    assert_eq!(frames(&mut e).len(), 2);
    e.advance(1000 + 1000);
    let mut p = udp6(PEER6, HOST6, &data(10));
    p[6] = 99;
    e.from_link(in6(&pool, p));
    assert_eq!(frames(&mut e).len(), 1);
}

#[test]
fn the_machine_takes_only_what_its_queues_hold() {
    let pool = Pool::new();
    let mut e = engine_with(config(), &pool, 4);
    let inputs: Vec<_> = (0..10)
        .map(|_| Up(in4(&pool, udp4(PEER4, HOST4, &data(10)))))
        .collect();
    let mut source = FromIter(inputs.into_iter());
    let woke = SM::<Up<ToIp<Buf>>>::step(&mut e, Time(1000), &mut source);
    assert_eq!(woke, Some(Time(1000)));
    // Each packet from the link needs two free rows up (a Path MTU notice
    // and its error at most): of four rows, three packets fit.
    let mut left = 0;
    while source.next().is_some() {
        left += 1;
    }
    assert_eq!(left, 7);
    // Requests stamped by a demux.
    let requests = vec![Down(Outgoing::Stamped(
        17,
        send4(&pool, PEER4, &data(10), true),
    ))];
    let mut source = FromIter(requests.into_iter());
    let _ = SM::<Down<Outgoing<crate::Request<Mem>>>>::step(&mut e, Time(1000), &mut source);
    let up: Vec<_> = core::iter::from_fn(|| Source::<Up<crate::Up<Mem>>>::next(&mut e)).collect();
    // The three datagrams and the send's result: a request needs one row.
    assert_eq!(up.len(), 4);
}

#[test]
fn a_full_route_cache_gives_up_its_oldest_route() {
    let pool = Pool::new();
    let mut e = Engine::new(config(), 1000, tables(&pool, 64, 4)).unwrap();
    for k in 0..6u32 {
        e.request(17, send4(&pool, FAR4 + k, &data(10), true));
        frames(&mut e);
        ups(&mut e);
    }
    assert_eq!(e.route(&Address::V4(FAR4), 0x28), None);
    assert_eq!(e.route(&Address::V4(FAR4 + 1), 0x28), None);
    assert_eq!(
        e.route(&Address::V4(FAR4 + 5), 0x28),
        Some(Address::V4(GATEWAY4))
    );
}

#[test]
fn spans_never_leave_their_packet() {
    // Random octets after a valid header never make a range past the
    // packet, and every packet comes back.
    let pool = Pool::new();
    let mut e = engine(&pool);
    let mut x: u64 = 0x9e37_79b9;
    for _ in 0..2000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let n = (x % 300) as usize;
        let mut p = udp4(PEER4, HOST4, &data(n));
        let at = (x >> 16) as usize % p.len();
        p[at] ^= (x >> 40) as u8;
        e.from_link(in4(&pool, p));
        for item in ups(&mut e) {
            if let Item::Upward(Up_::Transport { d, .. }) = item {
                let len = d.packet.as_ref().len();
                assert!(d.received.datagram.bytes.end <= len);
                assert!(d.invoking.end <= len);
            }
        }
        frames(&mut e);
    }
    e.advance(1000 + 120_000);
    frames(&mut e);
    assert_eq!(pool.out.get(), 0);
    let _ = Span { start: 0, end: 0 };
}

#[test]
fn ip_joins_its_groups_and_takes_the_links_parameters() {
    let pool = Pool::new();
    let mut c = config();
    c.groups4.items[0] = u32::from_be_bytes([224, 0, 0, 9]);
    c.groups4.len = 1;
    c.discover6 = true;
    let mut e = Engine::new(c, 1000, tables(&pool, 64, 32)).unwrap();
    assert!(matches!(
        e.take_down(),
        Some(FromIp::Membership(fictionet_interface_packets::Membership::Join(Address::V4(g))))
            if g == u32::from_be_bytes([224, 0, 0, 9])
    ));
    assert!(matches!(e.take_down(), Some(FromIp::Address(_))));
    e.from_link(ToIp::Address(AddressReport::Assigned(HOST6)));
    // RFC 4861 6.3.4: the link MTU and CurHopLimit an advertisement brought.
    e.from_link(ToIp::Parameters(
        fictionet_interface_packets::LinkParameters {
            link_mtu: 1400,
            cur_hop_limit: 17,
        },
    ));
    let mut r = send6(&pool, PEER6, &data(1352));
    if let Asked::Send(s) = &mut r {
        s.dont_fragment = false;
    }
    e.request(17, r);
    let out = frames(&mut e);
    assert_eq!(out.len(), 1, "1392 octets fit the new link MTU");
    assert_eq!(out[0].1[7], 17, "the new default Hop Limit");
    let mut r = send6(&pool, PEER6, &data(1400));
    if let Asked::Send(s) = &mut r {
        s.dont_fragment = false;
    }
    e.request(17, r);
    assert!(frames(&mut e).iter().all(|f| f.1.len() <= 1400));
}

#[test]
fn a_duplicate_that_disables_ipv6_stops_it() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    e.from_link(ToIp::Address(AddressReport::Duplicate {
        address: HOST6,
        ipv6_disabled: true,
    }));
    e.from_link(in6(&pool, udp6(PEER6, HOST6, &data(10))));
    assert!(ups(&mut e).is_empty());
    e.request(17, send6(&pool, PEER6, &data(10)));
    assert!(frames(&mut e).is_empty());
    // IPv4 goes on.
    e.request(17, send4(&pool, PEER4, &data(10), true));
    assert_eq!(frames(&mut e).len(), 1);
}

#[test]
fn a_datagram_the_pool_has_no_slot_for_is_a_local_network_error() {
    let pool = Pool::new();
    let mut e = engine(&pool);
    let out_before = pool.out.get();
    // Whole: no slot for the datagram.
    pool.left.set(0);
    e.request(17, send4(&pool, PEER4, &data(100), true));
    assert!(frames(&mut e).is_empty());
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Done {
            protocol: 17,
            result: SendResult::Refused(SendRefusal::LocalNetwork),
        }]
    ));
    // In fragments: a slot for the first fragment only. The first goes back
    // and nothing is sent.
    pool.left.set(1);
    e.request(17, send4(&pool, PEER4, &data(3000), false));
    assert!(frames(&mut e).is_empty());
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Done {
            protocol: 17,
            result: SendResult::Refused(SendRefusal::LocalNetwork),
        }]
    ));
    pool.left.set(1);
    e.request(17, send6_fragmentable(&pool, PEER6, &data(3000)));
    assert!(frames(&mut e).is_empty());
    assert!(matches!(
        ups(&mut e)[..],
        [Item::Done {
            protocol: 17,
            result: SendResult::Refused(SendRefusal::LocalNetwork),
        }]
    ));
    assert_eq!(pool.out.get(), out_before);
    // With slots again, the same datagram goes.
    pool.left.set(i64::MAX);
    e.request(17, send4(&pool, PEER4, &data(3000), false));
    assert_eq!(frames(&mut e).len(), 3);
}

fn send6_fragmentable(pool: &Pool, destination: u128, payload: &[u8]) -> crate::Request<Mem> {
    match send6(pool, destination, payload) {
        Asked::Send(s) => Asked::Send(IpSend {
            dont_fragment: false,
            ..s
        }),
        other => other,
    }
}

fn packet_too_big6(mtu: u32, quote: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    PacketBuilder::ipv6(GATEWAY6.to_be_bytes(), HOST6.to_be_bytes(), 64)
        .icmpv6(etherparse::Icmpv6Type::PacketTooBig { mtu })
        .write(&mut out, quote)
        .unwrap();
    out
}

fn payload_from(k: u32, n: usize) -> Vec<u8> {
    let mut d = data(n);
    d[..4].copy_from_slice(&k.to_be_bytes());
    d
}

#[test]
fn a_packet_too_big_lowers_the_estimate_only_about_a_packet_sent() {
    let pool = Pool::new();
    let mut c = config();
    c.discover6 = true;
    let mut e = engine_with(c, &pool, 64);
    e.request(17, send6(&pool, FAR6, &payload_from(0, 1400)));
    let first = frames(&mut e)[0].1.clone();
    ups(&mut e);
    // Many packets later the first is still known: the history has no rows
    // to run out of. (Its 65536 slots stay mostly unstamped by 2000 packets,
    // so the packet never sent below finds its slot empty.)
    for k in 1..2000 {
        e.request(17, send6(&pool, FAR6, &payload_from(k, 200)));
        frames(&mut e);
        ups(&mut e);
    }
    // About a packet never sent: no change, the error still goes up.
    let mut forged = first.clone();
    forged[40] ^= 0xff;
    e.from_link(in6(&pool, packet_too_big6(1300, &forged[..1232])));
    let up = ups(&mut e);
    assert!(matches!(
        up[..],
        [Item::Upward(Up_::Error { protocol: 17, .. })]
    ));
    assert_eq!(
        e.max_sizes(&Address::V6(HOST6), &Address::V6(FAR6), 0).1,
        1500 - 40
    );
    // About the first packet sent: the estimate goes down.
    e.from_link(in6(&pool, packet_too_big6(1300, &first[..1232])));
    let up = ups(&mut e);
    assert!(matches!(
        up[0],
        Item::PathMtu { protocol: 17, notice } if notice.mtu == 1300
    ));
    assert!(matches!(
        up[1],
        Item::Upward(Up_::Error { protocol: 17, .. })
    ));
    // Two MDLs after it was sent, nothing is known of it.
    e.request(17, send6(&pool, PEER6, &payload_from(7, 1400)));
    let late = frames(&mut e)[0].1.clone();
    ups(&mut e);
    let life = e.config().sent_life();
    e.advance(1000 + life + 1);
    ups(&mut e);
    e.from_link(in6(&pool, packet_too_big6(1290, &late[..1232])));
    let up = ups(&mut e);
    assert!(
        !up.iter()
            .any(|u| matches!(u, Item::PathMtu { notice, .. } if notice.mtu == 1290))
    );
}

#[test]
fn the_ready_made_memories_hold_a_working_engine() {
    let pool = Pool::new();
    let mut fixed: Ip<crate::Fixed<Pool, 16, 128, 64>> =
        Ip::new(config(), 1000, crate::Fixed::tables(pool.clone())).unwrap();
    while fixed.take_down().is_some() {}
    fixed.request(17, send4(&pool, PEER4, &data(100), true));
    assert!(matches!(fixed.take_down(), Some(FromIp::Send(_))));
    assert!(matches!(
        fixed.take_up(),
        Some(Item::Done {
            result: SendResult::Sent,
            ..
        })
    ));
    let mut heap: Ip<crate::Heap<Pool>> = Ip::new(
        config(),
        1000,
        crate::Heap::tables(pool.clone(), 16, 128, 64),
    )
    .unwrap();
    while heap.take_down().is_some() {}
    heap.request(17, send4(&pool, PEER4, &data(100), true));
    assert!(matches!(heap.take_down(), Some(FromIp::Send(_))));
}
