//! Paired benchmarks against smoltcp 0.14's wire code, on the same inputs
//! and the same useful work. Each pair reads or writes one message:
//!
//! - ARP: read an Ethernet/IPv4 request to its four addresses, or write
//!   one from them;
//! - Ethernet: read a frame's addresses, EtherType and client data, or
//!   write a frame around 28 or 1500 octets of data;
//! - ND: read a Neighbor Solicitation with its source link address, or a
//!   Router Advertisement with SLLA, MTU and prefix options, checksum
//!   checked; or write a Neighbor Advertisement with its target link
//!   address, checksum computed.
//!
//! Before timing, both sides' results are compared field by field and
//! with the other side's bytes. Inside timing, each call folds the fields
//! it found into a value checked after the run, so neither side's work
//! can be dropped. Our ND reader also runs the RFC 4861 validity checks of
//! sections 6.1, 7.1 and 7.2.3 that smoltcp leaves to its interface code.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Borrowed;
use fictionet_codec::parse::Feed;
use fictionet_codec::{
    emit::Emit,
    parse::{Fed, Parse},
};
use fictionet_core::Piece;
use fictionet_proto_link::ndp::{
    Envelope, Event, HOP_LIMIT, Header, Message, NdOption, PrefixInformation, PutMessage,
    PutOption, ReceiverView, Role,
};
use fictionet_proto_link::{arp, ethernet};
use smoltcp::phy::ChecksumCapabilities;
use smoltcp::time::Duration;
use smoltcp::wire::{
    ArpOperation, ArpPacket, ArpRepr, EthernetAddress, EthernetFrame, EthernetProtocol,
    EthernetRepr, Icmpv6Packet, Icmpv6Repr, Ipv4Address, Ipv6Address, NdiscNeighborFlags,
    NdiscPrefixInfoFlags, NdiscPrefixInformation, NdiscRepr, NdiscRouterFlags,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

// ---------------------------------------------------------------- ARP

const SENDER_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 1];
const TARGET_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 2];
const SENDER_IP: [u8; 4] = [192, 0, 2, 1];
const TARGET_IP: [u8; 4] = [192, 0, 2, 2];

fn arp_request() -> arp::Request<'static> {
    arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 1,
        sender_hardware: &SENDER_MAC,
        sender_protocol: &SENDER_IP,
        target_hardware: &TARGET_MAC,
        target_protocol: &TARGET_IP,
    }
}

fn arp_repr() -> ArpRepr {
    ArpRepr::EthernetIpv4 {
        operation: ArpOperation::Request,
        source_hardware_addr: EthernetAddress(SENDER_MAC),
        source_protocol_addr: Ipv4Address::from(SENDER_IP),
        target_hardware_addr: EthernetAddress(TARGET_MAC),
        target_protocol_addr: Ipv4Address::from(TARGET_IP),
    }
}

fn arp_bytes() -> Vec<u8> {
    let mut out = [0; 28];
    let (n, done) = arp::encode(&arp_request()).expect("valid").emit(&mut out);
    assert_eq!((n, done), (28, true));
    let mut theirs = [0; 28];
    arp_repr().emit(&mut ArpPacket::new_unchecked(&mut theirs[..]));
    assert_eq!(out, theirs, "the same packet");
    out.to_vec()
}

/// The last octets of the four addresses, so that every address is read.
fn ours_arp_read(bytes: &[u8]) -> u32 {
    let Ok(found) = arp::decode(bytes) else {
        return 0;
    };
    if found.header.hardware.get() != 1
        || found.header.protocol.get() != 0x0800
        || found.header.hardware_len != 6
        || found.header.protocol_len != 4
    {
        return 0;
    }
    let last = |span: fictionet_codec::parse::Span| {
        span.of(bytes).and_then(|s| s.last()).copied().unwrap_or(0)
    };
    u32::from(found.header.operation.get())
        + u32::from(last(found.sender_hardware))
        + u32::from(last(found.sender_protocol))
        + u32::from(last(found.target_hardware))
        + u32::from(last(found.target_protocol))
}

fn smoltcp_arp_read(bytes: &[u8]) -> u32 {
    let Ok(packet) = ArpPacket::new_checked(bytes) else {
        return 0;
    };
    match ArpRepr::parse(&packet) {
        Ok(ArpRepr::EthernetIpv4 {
            operation,
            source_hardware_addr,
            source_protocol_addr,
            target_hardware_addr,
            target_protocol_addr,
        }) => {
            u32::from(u16::from(operation))
                + u32::from(source_hardware_addr.0[5])
                + u32::from(source_protocol_addr.octets()[3])
                + u32::from(target_hardware_addr.0[5])
                + u32::from(target_protocol_addr.octets()[3])
        }
        _ => 0,
    }
}

#[divan::bench(args = ["fictionet", "smoltcp"])]
fn arp_read(bencher: Bencher, side: &str) {
    let bytes = arp_bytes();
    let expected = ours_arp_read(&bytes);
    assert_eq!(expected, smoltcp_arp_read(&bytes));
    assert_ne!(expected, 0);
    let read: fn(&[u8]) -> u32 = if side == "fictionet" {
        ours_arp_read
    } else {
        smoltcp_arp_read
    };
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(side)
        .bytes(bytes.len())
        .run(|| {
            if read(black_box(&bytes)) == expected {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls);
}

#[divan::bench(args = ["fictionet", "smoltcp"])]
fn arp_write(bencher: Bencher, side: &str) {
    let expected = arp_bytes();
    let request = arp_request();
    let repr = arp_repr();
    let mut out = [0u8; 28];
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(side)
        .bytes(28)
        .run(|| {
            if side == "fictionet" {
                if let Some(mut emitter) = arp::encode(black_box(&request)) {
                    written += emitter.emit(black_box(&mut out)).0;
                }
            } else {
                let mut packet = ArpPacket::new_unchecked(black_box(&mut out[..]));
                black_box(&repr).emit(&mut packet);
                written += repr.buffer_len();
            }
        });
    assert_eq!(written, calls as usize * 28);
    assert_eq!(&out[..], &expected[..]);
}

// ----------------------------------------------------------- Ethernet

const DST: [u8; 6] = [0x33, 0x33, 0, 0, 0, 1];
const SRC: [u8; 6] = [0x02, 0, 0, 0, 0, 9];

fn frame(size: usize) -> Vec<u8> {
    let data: Vec<u8> = (0..size).map(|i| i as u8).collect();
    let request = ethernet::Request {
        destination: DST,
        source: SRC,
        tag: None,
        body: ethernet::Client::Typed(0x86dd),
        data: &data,
    };
    let mut out = vec![0; 14 + size.max(46)];
    let (n, done) = ethernet::encode(&request).expect("valid").emit(&mut out);
    assert!(done);
    assert_eq!(n, out.len());
    out
}

fn ours_eth_read(bytes: &[u8]) -> usize {
    match ethernet::decode(bytes) {
        Ok(ethernet::Frame {
            destination,
            source,
            payload: ethernet::Payload::Typed(kind, span),
            ..
        }) => {
            usize::from(destination[5])
                + usize::from(source[5])
                + usize::from(kind)
                + span.of(bytes).map_or(0, <[u8]>::len)
        }
        _ => 0,
    }
}

fn smoltcp_eth_read(bytes: &[u8]) -> usize {
    match EthernetFrame::new_checked(bytes) {
        Ok(frame) => {
            usize::from(frame.dst_addr().0[5])
                + usize::from(frame.src_addr().0[5])
                + usize::from(u16::from(frame.ethertype()))
                + frame.payload().len()
        }
        Err(_) => 0,
    }
}

#[divan::bench(args = ["fictionet 28", "smoltcp 28", "fictionet 1500", "smoltcp 1500"])]
fn eth_read(bencher: Bencher, case: &str) {
    let (side, size) = case.split_once(' ').expect("side and size");
    let bytes = frame(size.parse().expect("a size"));
    let expected = ours_eth_read(&bytes);
    assert_eq!(expected, smoltcp_eth_read(&bytes));
    let read: fn(&[u8]) -> usize = if side == "fictionet" {
        ours_eth_read
    } else {
        smoltcp_eth_read
    };
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            if read(black_box(&bytes)) == expected {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls);
}

#[divan::bench(args = ["fictionet 28", "smoltcp 28", "fictionet 1500", "smoltcp 1500"])]
fn eth_write(bencher: Bencher, case: &str) {
    let (side, size) = case.split_once(' ').expect("side and size");
    let size: usize = size.parse().expect("a size");
    let expected = frame(size);
    let data = expected[14..14 + size].to_vec();
    let request = ethernet::Request {
        destination: DST,
        source: SRC,
        tag: None,
        body: ethernet::Client::Typed(0x86dd),
        data: &data,
    };
    let repr = EthernetRepr {
        src_addr: EthernetAddress(SRC),
        dst_addr: EthernetAddress(DST),
        ethertype: EthernetProtocol::Ipv6,
    };
    let mut out = vec![0u8; expected.len()];
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(expected.len())
        .run(|| {
            if side == "fictionet" {
                if let Some(mut emitter) = ethernet::encode(black_box(&request)) {
                    written += emitter.emit(black_box(&mut out)).0;
                }
            } else {
                // smoltcp writes the header; the caller copies the data
                // and the padding into the payload, as its interface does.
                let mut frame = EthernetFrame::new_unchecked(black_box(&mut out[..]));
                repr.emit(&mut frame);
                let payload = frame.payload_mut();
                payload[..size].copy_from_slice(black_box(&data));
                payload[size..].fill(0);
                written += 14 + payload.len();
            }
        });
    assert_eq!(written, calls as usize * expected.len());
    assert_eq!(out, expected);
}

// ---------------------------------------------------------------- ND

const ROUTER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const HOST: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0010;
const GROUP: u128 = 0xff02_0000_0000_0000_0000_0001_ff00_0010;
const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

fn envelope(source: u128, destination: u128) -> Envelope {
    Envelope {
        source,
        destination,
        hop_limit: HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    }
}

struct Host;

impl ReceiverView for Host {
    fn role(&self) -> Role {
        Role::Host
    }
    fn valid(&self, target: u128) -> bool {
        target == HOST
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, _: u128) -> bool {
        false
    }
    fn first_hop(&self, _: u128) -> Option<u128> {
        None
    }
    fn configured_mtu(&self) -> Option<u32> {
        None
    }
}

const PREFIX: PrefixInformation = PrefixInformation {
    prefix_len: 64,
    on_link: true,
    autonomous: true,
    valid_lifetime: 2_592_000,
    preferred_lifetime: 604_800,
    prefix: 0x2001_0db8_0001_0000_0000_0000_0000_0000,
};

const ADVERT: Header = Header::RouterAdvertisement {
    cur_hop_limit: 64,
    managed: false,
    other: true,
    router_lifetime: 1800,
    reachable_time: 30_000,
    retrans_timer: 1000,
};

fn encode_options(list: &[NdOption]) -> Vec<u8> {
    let mut out = Vec::new();
    for option in list {
        let mut put = PutOption::new(*option, &[]).expect("valid option");
        let mut room = [0u8; 64];
        let (n, done) = put.emit(&mut room);
        assert!(done);
        out.extend_from_slice(&room[..n]);
    }
    out
}

fn encode(at: Envelope, header: Header, options: &[u8]) -> Vec<u8> {
    let mut out = vec![0; 64 + options.len()];
    let (n, done) = PutMessage::new(at, header, options)
        .expect("valid message")
        .emit(&mut out);
    assert!(done);
    out.truncate(n);
    out
}

/// A sum over the header fields and options read, or zero on refusal.
fn ours_nd_read(at: Envelope, bytes: &[u8]) -> u64 {
    let Ok(mut parser) = Message::receiving(at, Host) else {
        return 0;
    };
    let mut piece = Piece::new(Borrowed(bytes));
    let mut sum = 0u64;
    let mut fold = |event: Event| match event {
        Event::Header(Header::NeighborSolicitation { target }) => sum += target as u64,
        Event::Header(Header::RouterAdvertisement {
            cur_hop_limit,
            router_lifetime,
            reachable_time,
            ..
        }) => {
            sum += u64::from(cur_hop_limit) + u64::from(router_lifetime) + u64::from(reachable_time)
        }
        Event::Option(NdOption::SourceLinkLayer(mac)) => sum += u64::from(mac[5]),
        Event::Option(NdOption::Mtu(mtu)) => sum += u64::from(mtu),
        Event::Option(NdOption::PrefixInformation(p)) => {
            sum += u64::from(p.prefix_len) + u64::from(p.valid_lifetime) + (p.prefix >> 64) as u64
        }
        _ => {}
    };
    loop {
        parser.feed(&mut piece);
        match parser.next() {
            Some(Ok(Fed::More(event) | Fed::Last(event))) => fold(event),
            Some(Err(_)) => return 0,
            None if piece.is_empty() => break,
            None => {}
        }
    }
    if parser.end().is_err() {
        return 0;
    }
    while let Some(out) = parser.next() {
        match out {
            Ok(Fed::More(event) | Fed::Last(event)) => fold(event),
            Err(_) => return 0,
        }
    }
    sum
}

fn smoltcp_nd_read(source: &Ipv6Address, destination: &Ipv6Address, bytes: &[u8]) -> u64 {
    let Ok(packet) = Icmpv6Packet::new_checked(bytes) else {
        return 0;
    };
    match Icmpv6Repr::parse(
        source,
        destination,
        &packet,
        &ChecksumCapabilities::default(),
    ) {
        Ok(Icmpv6Repr::Ndisc(NdiscRepr::NeighborSolicit {
            target_addr,
            lladdr,
        })) => u128::from(target_addr) as u64 + lladdr.map_or(0, |l| u64::from(l.as_bytes()[5])),
        Ok(Icmpv6Repr::Ndisc(NdiscRepr::RouterAdvert {
            hop_limit,
            router_lifetime,
            reachable_time,
            lladdr,
            mtu,
            prefix_info,
            ..
        })) => {
            u64::from(hop_limit)
                + router_lifetime.secs()
                + reachable_time.total_millis()
                + lladdr.map_or(0, |l| u64::from(l.as_bytes()[5]))
                + mtu.map_or(0, u64::from)
                + prefix_info.map_or(0, |p| {
                    u64::from(p.prefix_len)
                        + p.valid_lifetime.secs()
                        + (u128::from(p.prefix) >> 64) as u64
                })
        }
        _ => 0,
    }
}

#[divan::bench(args = ["fictionet ns", "smoltcp ns", "fictionet ra", "smoltcp ra"])]
fn nd_read(bencher: Bencher, case: &str) {
    let (side, kind) = case.split_once(' ').expect("side and kind");
    let (at, bytes) = if kind == "ns" {
        let at = envelope(ROUTER, GROUP);
        let options = encode_options(&[NdOption::SourceLinkLayer([2, 0, 0, 0, 0, 1])]);
        (
            at,
            encode(at, Header::NeighborSolicitation { target: HOST }, &options),
        )
    } else {
        let at = envelope(ROUTER, ALL_NODES);
        let options = encode_options(&[
            NdOption::SourceLinkLayer([2, 0, 0, 0, 0, 1]),
            NdOption::Mtu(1500),
            NdOption::PrefixInformation(PREFIX),
        ]);
        (at, encode(at, ADVERT, &options))
    };
    let source = Ipv6Address::from(at.source);
    let destination = Ipv6Address::from(at.destination);
    let expected = ours_nd_read(at, &bytes);
    assert_ne!(expected, 0);
    assert_eq!(expected, smoltcp_nd_read(&source, &destination, &bytes));
    let mut agreed = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(bytes.len())
        .run(|| {
            let found = if side == "fictionet" {
                ours_nd_read(black_box(at), black_box(&bytes))
            } else {
                smoltcp_nd_read(&source, &destination, black_box(&bytes))
            };
            if found == expected {
                agreed += 1;
            }
        });
    assert_eq!(agreed, calls);
}

#[divan::bench(args = ["fictionet na", "smoltcp na", "fictionet ra", "smoltcp ra"])]
fn nd_write(bencher: Bencher, case: &str) {
    let (side, kind) = case.split_once(' ').expect("side and kind");
    let mac = [2, 0, 0, 0, 0, 0x10];
    let (at, header, list, repr) = if kind == "na" {
        (
            envelope(HOST, ROUTER),
            Header::NeighborAdvertisement {
                router: false,
                solicited: true,
                overrides: true,
                target: HOST,
            },
            vec![NdOption::TargetLinkLayer(mac)],
            Icmpv6Repr::Ndisc(NdiscRepr::NeighborAdvert {
                flags: NdiscNeighborFlags::SOLICITED | NdiscNeighborFlags::OVERRIDE,
                target_addr: Ipv6Address::from(HOST),
                lladdr: Some(EthernetAddress(mac).into()),
            }),
        )
    } else {
        (
            envelope(ROUTER, ALL_NODES),
            ADVERT,
            vec![
                NdOption::SourceLinkLayer(mac),
                NdOption::Mtu(1500),
                NdOption::PrefixInformation(PREFIX),
            ],
            Icmpv6Repr::Ndisc(NdiscRepr::RouterAdvert {
                hop_limit: 64,
                flags: NdiscRouterFlags::OTHER,
                router_lifetime: Duration::from_secs(1800),
                reachable_time: Duration::from_millis(30_000),
                retrans_time: Duration::from_millis(1000),
                lladdr: Some(EthernetAddress(mac).into()),
                mtu: Some(1500),
                prefix_info: Some(NdiscPrefixInformation {
                    prefix_len: 64,
                    flags: NdiscPrefixInfoFlags::ON_LINK | NdiscPrefixInfoFlags::ADDRCONF,
                    valid_lifetime: Duration::from_secs(2_592_000),
                    preferred_lifetime: Duration::from_secs(604_800),
                    prefix: Ipv6Address::from(PREFIX.prefix),
                }),
            }),
        )
    };
    let options = encode_options(&list);
    let expected = encode(at, header, &options);
    let mut scratch = [0u8; 64];
    let source = Ipv6Address::from(at.source);
    let destination = Ipv6Address::from(at.destination);
    let mut theirs = vec![0; repr.buffer_len()];
    repr.emit(
        &source,
        &destination,
        &mut Icmpv6Packet::new_unchecked(&mut theirs[..]),
        &ChecksumCapabilities::default(),
    );
    // smoltcp orders the options of an RA its own way; the same octets,
    // checksum included, come out for the NA.
    if kind == "na" {
        assert_eq!(theirs, expected);
    } else {
        assert_eq!(theirs.len(), expected.len());
        assert_eq!(ours_nd_read(at, &theirs), ours_nd_read(at, &expected));
    }
    let mut out = vec![0u8; expected.len()];
    let mut written = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(case)
        .bytes(expected.len())
        .run(|| {
            if side == "fictionet" {
                // The options are written from their fields each call, as
                // smoltcp writes them from its representation.
                let mut used = 0;
                for option in black_box(&list) {
                    if let Ok(mut put) = PutOption::new(*option, &[]) {
                        used += put.emit(&mut scratch[used..]).0;
                    }
                }
                if let Ok(mut emitter) =
                    PutMessage::new(black_box(at), black_box(header), &scratch[..used])
                {
                    written += emitter.emit(black_box(&mut out)).0;
                }
            } else {
                black_box(&repr).emit(
                    &source,
                    &destination,
                    &mut Icmpv6Packet::new_unchecked(black_box(&mut out[..])),
                    &ChecksumCapabilities::default(),
                );
                written += out.len();
            }
        });
    assert_eq!(written, calls as usize * expected.len());
    if side == "fictionet" {
        assert_eq!(out, expected);
    } else {
        assert_eq!(out, theirs);
    }
}
