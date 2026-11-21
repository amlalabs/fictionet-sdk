//! The ICMP part above the IP engine, as a host's stack puts them: what IP
//! hands up for protocol 1 or 58 goes to the part, and what the part asks
//! goes down to IP stamped with that number. Packets are built and read with
//! `etherparse`.

use etherparse::{IpNumber, Ipv4Slice, Ipv6Slice, PacketBuilder};
use fictionet_codec::parse::Span;
use fictionet_core::net::Address;
use fictionet_core::pool::{Packet, Packets};
use fictionet_core::{Down, FromIter, Outgoing, SM, Source, Time, Up};
use fictionet_engine_icmp::{Ask, Config as IcmpConfig, Heard, Icmp};
use fictionet_engine_ip::{
    Config, Downward, Ids, Ip, List, Local4, Memory, Prefix6, Request, Row, Set256, Tables, Upward,
    Wire,
};
use fictionet_interface_datagrams::LinkCast;
use fictionet_interface_packets::{AddressReport, AddressRequest, FromLink, IpInput, ToLink};

const HOST4: u32 = u32::from_be_bytes([192, 0, 2, 1]);
const PEER4: u32 = u32::from_be_bytes([192, 0, 2, 2]);
const HOST6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const PEER6: u128 = HOST6 + 1;
const ALL6: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

#[derive(Debug)]
struct Buf {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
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

const fn buf(bytes: Vec<u8>) -> Buf {
    let end = bytes.len();
    Buf {
        bytes,
        start: 0,
        end,
    }
}

#[derive(Clone, Copy)]
struct Heap;

impl Packets for Heap {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(buf(vec![0; len]))
    }
}

struct Mem;

impl Memory for Mem {
    type Packet = Buf;
    type Up = Vec<Option<Upward<Buf>>>;
    type Down = Vec<Option<Downward<Buf>>>;
    type Reassemblies = Vec<Row<fictionet_engine_ip::Reassembly>>;
    type Fragments = Vec<Row<fictionet_engine_ip::Fragment<Buf>>>;
    type Routes = Vec<Row<fictionet_engine_ip::Route>>;
    type Paths = Vec<Row<fictionet_engine_ip::PathMtu>>;
    type Failed = Vec<Row<Address>>;
    type Ids = Vec<Ids>;
    type Sent = Vec<Option<fictionet_engine_ip::Sent<Buf>>>;
    type Buckets = Vec<usize>;
}

fn rows<T>(n: usize) -> Vec<Row<T>> {
    (0..n).map(|_| Row::EMPTY).collect()
}

fn nones<T>(n: usize) -> Vec<Option<T>> {
    (0..n).map(|_| None).collect()
}

fn ip() -> Ip<Heap, Mem> {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: HOST4,
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = HOST6;
    own6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: HOST6,
        bits: 64,
    };
    on_link6.len = 1;
    let config = Config {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4: List::<u32>::EMPTY,
        gateways6: List::<u128>::EMPTY,
        upper4: Set256::EMPTY.with(17),
        upper6: Set256::EMPTY.with(17),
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
        pmtu_age: None,
        table_key: 1,
        id_seed: [3; 32],
    };
    let tables = Tables {
        up: nones(32),
        down: nones(32),
        reassemblies: rows(4),
        reassembly_buckets: vec![0; 8],
        fragments: rows(128),
        routes: rows(8),
        route_buckets: vec![0; 8],
        paths: rows(8),
        path_buckets: vec![0; 8],
        failed: rows(4),
        ids: vec![Ids::FRESH; 8],
        sent: nones(8),
    };
    let mut ip = Ip::new(config, 0, Heap, tables).expect("valid");
    while let Some(item) = ip.take_down() {
        if let ToLink::Address(AddressRequest::Install { address, .. }) = item {
            ip.from_link(FromLink::Address(AddressReport::Assigned(address)));
        }
    }
    ip
}

/// Moves IP's items for `number` up to `part`, and the part's requests
/// back down to IP, until neither holds one; gives the frames IP made and
/// what the part heard.
fn run(
    ip: &mut Ip<Heap, Mem>,
    part: &mut Icmp<Buf>,
    number: u8,
) -> (Vec<Vec<u8>>, Vec<Heard<Buf>>) {
    let mut frames = Vec::new();
    let mut heard = Vec::new();
    for _ in 0..8 {
        let ups: Vec<_> = core::iter::from_fn(|| Source::<Up<Upward<Buf>>>::next(ip)).collect();
        let mut source = FromIter(ups.into_iter());
        let _ = SM::<Up<_>>::step(part, Time(0), &mut source);
        let down: Vec<_> = core::iter::from_fn(|| Source::<Down<Request<Buf>>>::next(part))
            .map(|Down(r)| Down(Outgoing::Stamped(number, r)))
            .collect();
        let mut source = FromIter(down.into_iter());
        let _ = SM::<Down<Outgoing<Request<Buf>>>>::step(ip, Time(0), &mut source);
        while let Some(Up(h)) = Source::<Up<Heard<Buf>>>::next(part) {
            heard.push(h);
        }
        while let Some(item) = ip.take_down() {
            if let ToLink::Frame(f) = item {
                let mut bytes = f.bytes.head().to_vec();
                bytes.extend_from_slice(f.bytes.body.as_ref());
                frames.push(bytes);
            }
        }
    }
    (frames, heard)
}

const fn in4(bytes: Vec<u8>) -> FromLink<Buf, Wire<Buf>> {
    FromLink::Input(IpInput::Ipv4 {
        bytes: buf(bytes),
        link: LinkCast::Unicast,
    })
}

const fn in6(bytes: Vec<u8>, multicast: bool) -> FromLink<Buf, Wire<Buf>> {
    FromLink::Input(IpInput::Ipv6 {
        bytes: buf(bytes),
        multicast,
    })
}

#[test]
fn an_echo_request_is_answered_with_its_data_whole() {
    let mut ip = ip();
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    let data: Vec<u8> = (0..56u8).collect();
    let mut echo = Vec::new();
    PacketBuilder::ipv4(PEER4.to_be_bytes(), HOST4.to_be_bytes(), 64)
        .icmpv4_echo_request(0x1234, 7)
        .write(&mut echo, &data)
        .unwrap();
    ip.from_link(in4(echo));
    let (frames, heard) = run(&mut ip, &mut part, 1);
    assert!(heard.is_empty());
    assert_eq!(frames.len(), 1);
    let reply = Ipv4Slice::from_slice(&frames[0]).unwrap();
    assert_eq!(reply.header().source(), HOST4.to_be_bytes());
    assert_eq!(reply.header().destination(), PEER4.to_be_bytes());
    assert_eq!(reply.header().protocol(), IpNumber::ICMP);
    let m = reply.payload().payload;
    assert_eq!(m[0], 0);
    assert_eq!(fictionet_codec::checksum::internet(m), 0);
    assert_eq!(&m[4..8], &[0x12, 0x34, 0, 7]);
    assert_eq!(&m[8..], &data[..]);
}

#[test]
fn an_echo_requests_record_route_comes_back_with_this_host_recorded() {
    let mut ip = ip();
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    let mut echo = Vec::new();
    PacketBuilder::ipv4(PEER4.to_be_bytes(), HOST4.to_be_bytes(), 64)
        .icmpv4_echo_request(1, 1)
        .write(&mut echo, &[9; 8])
        .unwrap();
    // A Record Route of two slots, the first filled, and a NOP to pad.
    let options = [7u8, 11, 8, 10, 0, 0, 1, 0, 0, 0, 0, 1];
    echo.splice(20..20, options.iter().copied());
    echo[0] = 0x48;
    let total = echo.len() as u16;
    echo[2..4].copy_from_slice(&total.to_be_bytes());
    echo[10] = 0;
    echo[11] = 0;
    let sum = fictionet_codec::checksum::internet(&echo[..32]);
    echo[10..12].copy_from_slice(&sum.to_be_bytes());
    ip.from_link(in4(echo));
    let (frames, _) = run(&mut ip, &mut part, 1);
    let reply = Ipv4Slice::from_slice(&frames[0]).unwrap();
    let area = reply.header().options();
    assert_eq!(&area[..11], &[7, 11, 12, 10, 0, 0, 1, 192, 0, 2, 1]);
}

#[test]
fn a_timestamp_request_is_answered() {
    let mut ip = ip();
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    let mut m = vec![13u8, 0, 0, 0, 0, 5, 0, 6];
    m.extend_from_slice(&[0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0]);
    let sum = fictionet_codec::checksum::internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = Vec::new();
    PacketBuilder::ipv4(PEER4.to_be_bytes(), HOST4.to_be_bytes(), 64)
        .write(&mut p, IpNumber::ICMP, &m)
        .unwrap();
    ip.from_link(in4(p));
    let (frames, _) = run(&mut ip, &mut part, 1);
    let reply = Ipv4Slice::from_slice(&frames[0]).unwrap();
    let r = reply.payload().payload;
    assert_eq!(r[0], 14);
    assert_eq!(&r[4..12], &[0, 5, 0, 6, 0, 0, 0, 42]);
    // RFC 792: a time not in milliseconds since midnight UT has the high
    // bit set.
    assert_eq!(r[12] & 0x80, 0x80);
    assert_eq!(fictionet_codec::checksum::internet(r), 0);
}

fn echo6(destination: u128) -> Vec<u8> {
    let mut p = Vec::new();
    PacketBuilder::ipv6(PEER6.to_be_bytes(), destination.to_be_bytes(), 64)
        .icmpv6_echo_request(3, 4)
        .write(&mut p, &[5; 16])
        .unwrap();
    p
}

#[test]
fn an_icmpv6_echo_is_answered_from_a_unicast_address() {
    let mut ip = ip();
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    ip.from_link(in6(echo6(HOST6), false));
    let (frames, _) = run(&mut ip, &mut part, 58);
    let reply = Ipv6Slice::from_slice(&frames[0]).unwrap();
    assert_eq!(reply.header().source(), HOST6.to_be_bytes());
    assert_eq!(reply.header().destination(), PEER6.to_be_bytes());
    let m = reply.payload().payload;
    assert_eq!(m[0], 129);
    // To all-nodes: from the unicast source IP gives (RFC 4443 4.2).
    ip.from_link(in6(echo6(ALL6), true));
    let (frames, _) = run(&mut ip, &mut part, 58);
    assert_eq!(frames.len(), 1);
    let reply = Ipv6Slice::from_slice(&frames[0]).unwrap();
    assert_eq!(reply.header().source(), HOST6.to_be_bytes());
    let m = reply.payload().payload;
    assert_eq!(&m[4..8], &[0, 3, 0, 4]);
}

#[test]
fn the_users_echo_goes_out_and_its_reply_is_heard() {
    let mut ip = ip();
    let mut part = Icmp::new(IcmpConfig::NONE, 0);
    let mut packet = vec![0u8; 8];
    packet.extend_from_slice(b"ping");
    let ask = vec![Down(Ask::Echo {
        source: Address::V4(HOST4),
        destination: Address::V4(PEER4),
        identifier: 9,
        sequence: 1,
        packet: buf(packet),
    })];
    let mut source = FromIter(ask.into_iter());
    let _ = SM::<Down<Ask<Buf>>>::step(&mut part, Time(0), &mut source);
    let (frames, _) = run(&mut ip, &mut part, 1);
    let request = Ipv4Slice::from_slice(&frames[0]).unwrap();
    let m = request.payload().payload;
    assert_eq!((m[0], &m[8..]), (8, &b"ping"[..]));
    assert_eq!(fictionet_codec::checksum::internet(m), 0);
    let mut reply = Vec::new();
    PacketBuilder::ipv4(PEER4.to_be_bytes(), HOST4.to_be_bytes(), 64)
        .icmpv4_echo_reply(9, 1)
        .write(&mut reply, b"ping")
        .unwrap();
    ip.from_link(in4(reply));
    let (_, heard) = run(&mut ip, &mut part, 1);
    assert_eq!(heard.len(), 1);
    let h = &heard[0];
    let m = &h.packet.as_ref()[h.control.bytes.start..h.control.bytes.end];
    assert_eq!(Icmp::<Buf>::echo_numbers(m), (9, 1));
    let _ = Span { start: 0, end: 0 };
}
