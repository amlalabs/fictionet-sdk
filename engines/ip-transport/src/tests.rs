//! The seam between the real IP engine and the real TCP host and UDP, and its
//! octets read by an independent implementation (etherparse). Each test
//! checks a relation the seam's spec states, never exact bytes.

use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec::Vec;

use etherparse::icmpv4::DestUnreachableHeader;
use etherparse::{
    Icmpv4Slice, Icmpv4Type, IpNumber, Ipv4Header, Ipv4Slice, PacketBuilder, TcpHeader,
    TcpOptionElement,
};
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::Binding;
use fictionet_core::net::Address;
use fictionet_core::{Down, Holds, Piece, SM, Source, Stream, Time, Up};
use fictionet_engine_ip::{Config as IpConfig, LinkCast, List, Local4, Set256};
use fictionet_engine_tcp::host::{
    Answer, Command, Config, Ip as IpView, IpInput, IpOutput, Settings, Socket, SocketPair,
    TcpHost, World,
};
use fictionet_engine_tcp::{
    Command as Call, IpOutput as Request, MAX_SACK, Notice, Options, Outgoing, Payload, Route,
    SackBlock, Segment, State, Timestamps,
};
use fictionet_engine_udp as udp_engine;

use super::*;

/// Octets the engines and the tests share.
#[derive(Clone, Debug)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

impl Buffer for Buf {
    type Draft = Vec<u8>;

    fn draft(len: usize) -> Vec<u8> {
        std::vec![0; len]
    }

    fn write(draft: &mut Vec<u8>, at: usize, bytes: &[u8]) {
        let end = (at + bytes.len()).min(draft.len());
        if at < end {
            draft[at..end].copy_from_slice(&bytes[..end - at]);
        }
    }

    fn seal(draft: Vec<u8>) -> Self {
        Self(Rc::from(draft))
    }
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// xorshift64*: the tests' random source, seeded per test.
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    const fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    const fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

type Seam = IpTransport<Buf, Net, 8, 4>;

const A4: u32 = 0xc000_0201;
const B4: u32 = 0xc000_0202;

fn pair(local: u32, local_port: u16, remote: u32, remote_port: u16) -> SocketPair {
    SocketPair {
        local: Socket {
            address: Address::V4(local),
            port: local_port,
        },
        remote: Socket {
            address: Address::V4(remote),
            port: remote_port,
        },
    }
}

fn octets(bytes: &[u8]) -> Octets<Buf> {
    Octets::new(Buf(Rc::from(bytes)))
}

/// A segment with random fields, options and text, the text split in two.
fn segment(rng: &mut Rng) -> Segment<Buf> {
    let mut options = Options::absent();
    if rng.coin() {
        options.mss = Some(rng.next() as u16);
    }
    if rng.coin() {
        options.window_scale = Some(rng.next() as u8);
    }
    if rng.coin() {
        options.timestamps = Some(Timestamps {
            value: rng.next() as u32,
            echo: rng.next() as u32,
        });
    }
    options.sack_permitted = rng.coin();
    let blocks = rng.below(MAX_SACK as u64 + 1) as usize;
    for i in 0..blocks {
        options.sack[i] = SackBlock {
            left: rng.next() as u32,
            right: rng.next() as u32,
        };
    }
    options.sack_len = blocks as u8;
    let n = rng.below(200) as usize;
    let text = rng.bytes(n);
    let cut = rng.below(text.len() as u64 + 1) as usize;
    Segment {
        seq: rng.next() as u32,
        ack: rng.next() as u32,
        flags: rng.next() as u8,
        window: rng.next() as u16,
        urgent: rng.next() as u16,
        options,
        payload: Payload {
            first: octets(&text[..cut]),
            second: octets(&text[cut..]),
        },
    }
}

fn text(s: &Segment<Buf>) -> Vec<u8> {
    let mut out = s.payload.first.bytes().to_vec();
    out.extend_from_slice(s.payload.second.bytes());
    out
}

/// The option octets `options` take on the wire, before padding.
fn option_octets(options: &Options) -> usize {
    let mut n = 0;
    if options.mss.is_some() {
        n += 4;
    }
    if options.window_scale.is_some() {
        n += 3;
    }
    if options.timestamps.is_some() {
        n += 10;
    }
    if options.sack_permitted {
        n += 2;
    }
    if options.sack_len > 0 {
        n += 2 + 8 * options.sack_len as usize;
    }
    n
}

/// What the seam gives IP for the host's segment on `pair`.
fn through(seam: &mut Seam, pair: SocketPair, s: Segment<Buf>) -> Option<ip::Message<Buf>> {
    let request = IpOutput::Send {
        pair,
        request: Request::Send(Outgoing {
            segment: s,
            diffserv: 10,
            ttl: 33,
            source_route: None,
            ecn: 2,
            path_mtu_limit: 1500,
        }),
    };
    let mut feed = Feed(VecDeque::from([Down(request)]));
    let _ = SM::<Down<IpOutput<Buf>>>::step(seam, Time(0), &mut feed);
    assert!(feed.0.is_empty(), "the seam took the request");
    Source::<Down<ip::Message<Buf>>>::next(seam).map(|Down(m)| m)
}

/// The fields of a segment the host gave.
struct Fields {
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    urgent: u16,
    options: Options,
}

fn same_options(seen: &Options, options: &Options) {
    assert_eq!(seen.mss, options.mss);
    assert_eq!(seen.window_scale, options.window_scale);
    assert_eq!(seen.timestamps, options.timestamps);
    assert_eq!(seen.sack_permitted, options.sack_permitted);
    assert_eq!(seen.sack_len, options.sack_len);
    assert_eq!(
        seen.sack[..seen.sack_len as usize],
        options.sack[..options.sack_len as usize]
    );
}

/// etherparse reads every field of `bytes` back, with the text and the
/// options, and accepts the checksum over A to B.
fn etherparse_reads(bytes: &[u8], f: &Fields, text: &[u8]) {
    let (h, data) = TcpHeader::from_slice(bytes).expect("a TCP header");
    assert_eq!(h.source_port, 40000);
    assert_eq!(h.destination_port, 80);
    assert_eq!(h.sequence_number, f.seq);
    assert_eq!(h.acknowledgment_number, f.ack);
    assert_eq!(h.window_size, f.window);
    assert_eq!(h.urgent_pointer, f.urgent);
    let bits = u8::from(h.fin)
        | u8::from(h.syn) << 1
        | u8::from(h.rst) << 2
        | u8::from(h.psh) << 3
        | u8::from(h.ack) << 4
        | u8::from(h.urg) << 5
        | u8::from(h.ece) << 6
        | u8::from(h.cwr) << 7;
    assert_eq!(bits, f.flags);
    assert!(!h.ns, "reserved bits are zero");
    assert_eq!(data, text);
    let sum = h
        .calc_checksum_ipv4_raw(A4.to_be_bytes(), B4.to_be_bytes(), data)
        .expect("fits");
    assert_eq!(sum, h.checksum);
    let mut seen = Options::absent();
    for element in h.options_iterator() {
        match element.expect("a well-formed option") {
            TcpOptionElement::MaximumSegmentSize(v) => seen.mss = Some(v),
            TcpOptionElement::WindowScale(v) => seen.window_scale = Some(v),
            TcpOptionElement::Timestamp(value, echo) => {
                seen.timestamps = Some(Timestamps { value, echo });
            }
            TcpOptionElement::SelectiveAcknowledgementPermitted => seen.sack_permitted = true,
            TcpOptionElement::SelectiveAcknowledgement(first, rest) => {
                let mut all = std::vec![first];
                all.extend(rest.iter().flatten().copied());
                for (left, right) in all {
                    seen.sack[seen.sack_len as usize] = SackBlock { left, right };
                    seen.sack_len += 1;
                }
            }
            TcpOptionElement::Noop => {}
        }
    }
    same_options(&seen, &f.options);
}

#[test]
fn sends_are_the_segments_an_independent_parser_reads() {
    let mut rng = Rng(0x5eed_0001);
    let mut seam = Seam::new(Net(A4)).expect("a seam");
    let p = pair(A4, 40000, B4, 80);
    let mut dropped = 0;
    for _ in 0..2000 {
        let s = segment(&mut rng);
        let fits = option_octets(&s.options) <= wire::MAX_OPTIONS;
        let expected = text(&s);
        let (seq, ack, flags, window, urgent, options) =
            (s.seq, s.ack, s.flags, s.window, s.urgent, s.options);
        let Some(message) = through(&mut seam, p, s) else {
            assert!(!fits, "a segment whose options fit is sent");
            dropped += 1;
            assert_eq!(seam.drops(DropReason::Unencodable), dropped);
            continue;
        };
        assert!(fits, "a segment whose options do not fit is not sent");
        let ip::Message::Send(send) = message else {
            panic!("a segment goes down as a send");
        };
        // The IP settings: TCP's, every request prohibits fragmentation.
        assert_eq!(send.protocol, 6);
        assert_eq!(send.tos, (10 << 2) | 2);
        assert_eq!(send.hop_limit, Some(33));
        assert!(send.dont_fragment);
        assert!(send.options.is_empty());
        assert!(send.source.same(&ip::Address::V4(A4)));
        assert!(send.destination.same(&ip::Address::V4(B4)));
        let bytes = send.payload.bytes();
        let fields = Fields {
            seq,
            ack,
            flags,
            window,
            urgent,
            options,
        };
        etherparse_reads(bytes, &fields, &expected);
        // The seam's own decode reads the same segment back.
        let d = wire::decode(&Address::V4(A4), &Address::V4(B4), bytes).expect("decodes");
        assert_eq!((d.source_port, d.destination_port), (40000, 80));
        assert_eq!((d.seq, d.ack, d.flags), (seq, ack, flags));
        assert_eq!((d.window, d.urgent), (window, urgent));
        same_options(&d.options, &options);
        assert_eq!(&bytes[d.data..], &expected[..]);
        // A segment over the other addresses fails the checksum (MUST-3).
        assert_eq!(
            wire::decode(&Address::V4(B4), &Address::V4(A4 ^ 0x100), bytes).err(),
            Some(wire::DecodeError::BadChecksum)
        );
        // Any one bit changed is a segment that does not decode.
        let mut bad = bytes.to_vec();
        let bit = rng.below(bad.len() as u64 * 8) as usize;
        bad[bit / 8] ^= 1 << (bit % 8);
        assert!(wire::decode(&Address::V4(A4), &Address::V4(B4), &bad).is_err());
    }
    assert!(dropped > 0, "some option sets pass forty octets");
}

#[test]
fn segments_etherparse_builds_decode_to_its_fields() {
    let mut rng = Rng(0x5eed_0002);
    for _ in 0..2000 {
        let (sport, dport) = (rng.next() as u16, rng.next() as u16);
        let (seq, ack, window) = (rng.next() as u32, rng.next() as u32, rng.next() as u16);
        let mss = rng.next() as u16;
        let (value, echo) = (rng.next() as u32, rng.next() as u32);
        let n = rng.below(300) as usize;
        let data = rng.bytes(n);
        let mut options = std::vec![];
        if rng.coin() {
            options.push(TcpOptionElement::MaximumSegmentSize(mss));
        }
        if rng.coin() {
            options.push(TcpOptionElement::Noop);
        }
        if rng.coin() {
            options.push(TcpOptionElement::Timestamp(value, echo));
        }
        let builder = PacketBuilder::ipv4(A4.to_be_bytes(), B4.to_be_bytes(), 64)
            .tcp(sport, dport, seq, window)
            .ack(ack)
            .options(&options)
            .expect("options fit");
        let mut packet = Vec::new();
        builder.write(&mut packet, &data).expect("written");
        let segment = &packet[20..];
        let d = wire::decode(&Address::V4(A4), &Address::V4(B4), segment).expect("decodes");
        assert_eq!((d.source_port, d.destination_port), (sport, dport));
        assert_eq!((d.seq, d.ack, d.window), (seq, ack, window));
        assert_eq!(d.flags & flags_ack(), flags_ack());
        let has_mss = options
            .iter()
            .any(|o| matches!(o, TcpOptionElement::MaximumSegmentSize(_)));
        assert_eq!(d.options.mss, has_mss.then_some(mss));
        let has_ts = options
            .iter()
            .any(|o| matches!(o, TcpOptionElement::Timestamp(..)));
        assert_eq!(
            d.options.timestamps,
            has_ts.then_some(Timestamps { value, echo })
        );
        assert_eq!(&segment[d.data..], &data[..]);
    }
}

const fn flags_ack() -> u8 {
    fictionet_engine_tcp::flags::ACK
}

#[test]
fn illegal_option_lengths_and_padding_do_not_decode() {
    let header = |options: &[u8]| {
        let mut s = std::vec![0u8; 20];
        s[12] = (((20 + options.len()) / 4) as u8) << 4;
        s.extend_from_slice(options);
        let sum = wire::checksum(
            &Address::V4(A4),
            &Address::V4(B4),
            s.len(),
            &s,
            &[],
            &[],
            &[],
        );
        s[16..18].copy_from_slice(&sum.to_be_bytes());
        s
    };
    let decode = |s: &[u8]| wire::decode(&Address::V4(A4), &Address::V4(B4), s);
    // RFC 2018 3: a SACK option is 8n+2 octets, n at least one (MUST-7).
    assert_eq!(
        decode(&header(&[5, 7, 0, 0, 0, 0, 0, 1])).err(),
        Some(wire::DecodeError::IllegalOptionLength(5))
    );
    // An unknown kind with a length past the area.
    assert_eq!(
        decode(&header(&[30, 9, 0, 0])).err(),
        Some(wire::DecodeError::IllegalOptionLength(30))
    );
    // MUST-69: after End of Option List only zeros.
    assert_eq!(
        decode(&header(&[0, 0, 1, 0])).err(),
        Some(wire::DecodeError::NonZeroPadding)
    );
    // An unknown kind with a sound length is ignored (MUST-6).
    let ok = decode(&header(&[30, 4, 9, 9])).expect("decodes");
    assert!(ok.options.mss.is_none());
    // A data offset past the end.
    let mut short = header(&[]);
    short[12] = 6 << 4;
    assert_eq!(
        decode(&short).err(),
        Some(wire::DecodeError::DataOffsetBeyondSegment)
    );
}

#[test]
fn a_path_mtu_goes_to_every_connection_that_sent_on_the_path() {
    let mut rng = Rng(0x5eed_0003);
    let mut seam = Seam::new(Net(A4)).expect("a seam");
    let on_path = [
        pair(A4, 40000, B4, 80),
        pair(A4, 40001, B4, 443),
        pair(A4, 40002, B4, 80),
    ];
    let elsewhere = pair(A4, 40003, B4 + 1, 80);
    for p in on_path.iter().chain([&elsewhere]) {
        let mut s = segment(&mut rng);
        s.options = Options::absent();
        let _ = through(&mut seam, *p, s);
        // Sending twice adds no second entry.
        let mut s = segment(&mut rng);
        s.options = Options::absent();
        let _ = through(&mut seam, *p, s);
    }
    let notice = ip::PathNotice {
        source: ip::Address::V4(A4),
        destination: ip::Address::V4(B4),
        tos: 0,
        mtu: 1280,
    };
    let mut feed = Feed(VecDeque::from([Up(ip::Output::PathMtuChanged(notice))]));
    let _ = SM::<Up<ip::Output<Buf>>>::step(&mut seam, Time(0), &mut feed);
    assert!(feed.0.is_empty());
    let mut told = Vec::new();
    while let Some(Up(input)) = Source::<Up<IpInput<Buf>>>::next(&mut seam) {
        match input {
            IpInput::PathMtu { pair, mtu } => {
                assert_eq!(mtu, 1280);
                told.push(pair);
            }
            _ => panic!("only path notices go up"),
        }
    }
    assert_eq!(
        told, on_path,
        "each connection on the path once, oldest first"
    );
    assert!(Source::<Down<ip::Message<Buf>>>::next(&mut seam).is_none());
}

#[test]
fn only_the_last_connections_are_kept() {
    let mut rng = Rng(0x5eed_0004);
    let mut seam = Seam::new(Net(A4)).expect("a seam");
    let pairs: Vec<SocketPair> = (0..12).map(|i| pair(A4, 40000 + i, B4, 80)).collect();
    for p in &pairs {
        let mut s = segment(&mut rng);
        s.options = Options::absent();
        let _ = through(&mut seam, *p, s);
    }
    let notice = ip::PathNotice {
        source: ip::Address::V4(A4),
        destination: ip::Address::V4(B4),
        tos: 0,
        mtu: 1400,
    };
    let mut feed = Feed(VecDeque::from([Up(ip::Output::PathMtuChanged(notice))]));
    let _ = SM::<Up<ip::Output<Buf>>>::step(&mut seam, Time(0), &mut feed);
    let mut told = Vec::new();
    while let Some(Up(IpInput::PathMtu { pair, .. })) = Source::<Up<IpInput<Buf>>>::next(&mut seam)
    {
        told.push(pair);
    }
    assert_eq!(told, pairs[4..], "the last eight, oldest first");
}

#[test]
fn icmp_errors_name_the_quoted_pair() {
    let mut rng = Rng(0x5eed_0005);
    for _ in 0..500 {
        let p = pair(A4, rng.next() as u16, B4, rng.next() as u16);
        let mut header = std::vec![0u8; 20];
        header[0] = 0x45;
        header[9] = 6;
        header[12..16].copy_from_slice(&A4.to_be_bytes());
        header[16..20].copy_from_slice(&B4.to_be_bytes());
        let mut quoted = p.local.port.to_be_bytes().to_vec();
        quoted.extend_from_slice(&p.remote.port.to_be_bytes());
        quoted.extend_from_slice(&rng.bytes(4));
        let kind = [3u8, 4, 5, 11, 12, 0, 8][rng.below(7) as usize];
        let code = rng.below(16) as u8;
        let mtu = rng.next() as u16;
        let mut message = std::vec![kind, code, 0, 0, 0, 0];
        message.extend_from_slice(&mtu.to_be_bytes());
        message.extend_from_slice(&header);
        message.extend_from_slice(&quoted);
        let buf = Buf(Rc::from(message.clone()));
        let all = |b: &Buf| Held {
            buf: b.clone(),
            span: Span {
                start: 0,
                end: b.0.len(),
            },
        };
        let e = ip::TransportError {
            control: ip::Control {
                source: ip::Address::V4(B4),
                destination: ip::Address::V4(A4),
                hop_limit: 64,
                fragment_header: false,
                spec_dest: Some(ip::Address::V4(A4)),
                header: all(&Buf(Rc::from([0u8; 20]))),
                bytes: all(&buf),
            },
            protocol: 6,
            original_header: all(&Buf(Rc::from(header))),
            quoted: all(&Buf(Rc::from(quoted))),
        };
        let mut seam = Seam::new(Net(A4)).expect("a seam");
        let mut feed = Feed(VecDeque::from([Up(ip::Output::TransportError(e))]));
        let _ = SM::<Up<ip::Output<Buf>>>::step(&mut seam, Time(0), &mut feed);
        let error = matches!(kind, 3 | 4 | 5 | 11 | 12);
        match Source::<Up<IpInput<Buf>>>::next(&mut seam) {
            Some(Up(IpInput::Icmp {
                pair: got,
                error: e,
            })) => {
                assert!(error, "only errors go up");
                assert!(got.same(&p));
                assert_eq!((e.kind, e.code, e.ipv6), (kind, code, false));
                let next_hop = (kind == 3) & (code == 4);
                assert_eq!(e.mtu, next_hop.then_some(u32::from(mtu)));
            }
            Some(_) => panic!("an ICMP error goes up as a report"),
            None => {
                assert!(!error, "every error goes up");
                assert_eq!(seam.drops(DropReason::UnreadableReport), 1);
            }
        }
    }
}

// ---- the real IP engine and the real TCP host

type Engine = ip::Ip<Buf, 8, 4, 128, 16>;

#[derive(Clone)]
struct Heap;

impl World<Buf> for Heap {
    fn buffer(&mut self, len: usize) -> Buf {
        Buf(Rc::from(std::vec![0u8; len]))
    }
    fn option_octets(&self, _: &Option<Route>) -> u32 {
        0
    }
}

/// The host's view of IP for one IPv4 address on a 1500-octet link.
struct Net(u32);

impl IpView for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&Address::V4(self.0))
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() {
            Some(Address::V4(self.0))
        } else {
            None
        }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

type Host = TcpHost<Net, Buf, 4, 8, Heap, 16, 8, 32, 129, 8192, 128, 48, 32, 48>;

fn ip_config(address: u32) -> IpConfig {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address,
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = 0x2001_0db8_0000_0000_0000_0000_0000_0000 | u128::from(address);
    own6.len = 1;
    let upper = Set256::EMPTY.with(6).with(17).with(47);
    IpConfig {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6: List {
            items: [ip::Prefix6 {
                prefix: 0x2001_0db8 << 96,
                bits: 64,
            }; ip::ADDRESSES],
            len: 1,
        },
        gateways4: List::<u32>::EMPTY,
        gateways6: List::<u128>::EMPTY,
        upper4: upper,
        upper6: upper,
        known_option6: Set256::EMPTY,
        mtu4: 1500,
        mtu6: 1500,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 30000,
        slots: 4,
        mdl_beyond_minute: 60000,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 10,
        error_burst: 4,
        probe_interval: 600_000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: Some(600_000),
        state_budget: 1 << 24,
        id_seed: [address as u8; 32],
    }
}

/// One host: IP, the seam and TCP, joined by calls in the stack's order.
struct Side {
    ip: Box<Engine>,
    seam: Box<Seam>,
    host: Box<Host>,
    udp: Box<UdpHost>,
}

/// UDP on the seam: its octets are ranges of the seam's buffers.
type UdpHost = udp_engine::Udp<Net, Piece<Buf>, 4, 8>;

/// The seam's inputs for UDP, as UDP takes them.
struct LiftedUdp<'a>(&'a mut Seam);

impl Source<udp_engine::IpInput<Piece<Buf>>> for LiftedUdp<'_> {
    fn next(&mut self) -> Option<udp_engine::IpInput<Piece<Buf>>> {
        Source::<Up<udp_engine::IpInput<Piece<Buf>>>>::next(self.0).map(|Up(x)| x)
    }
}

/// The seam's inputs for the host, as the host takes them.
struct Lifted<'a>(&'a mut Seam);

impl Source<IpInput<Buf>> for Lifted<'_> {
    fn next(&mut self) -> Option<IpInput<Buf>> {
        Source::<Up<IpInput<Buf>>>::next(self.0).map(|Up(x)| x)
    }
}

impl Side {
    fn new(address: u32, seed: u8) -> Self {
        let mut entropy = Stream::new([seed; 32]);
        let config = Config {
            ephemeral_low: 49152,
            ephemeral_high: 65535,
            reset_closed: true,
            recovery: false,
            ttl: 64,
        };
        let settings = Settings {
            config: fictionet_engine_tcp::Config {
                send_capacity: 8192,
                receive_capacity: 8192,
                ..fictionet_engine_tcp::Config::default()
            },
            world: Heap,
        };
        Self {
            ip: Box::new(Engine::new(ip_config(address), 0).expect("a valid IP configuration")),
            seam: Box::new(Seam::new(Net(address)).expect("a seam")),
            host: Box::new(
                Host::new(config, Net(address), settings, &mut entropy).expect("valid settings"),
            ),
            udp: Box::new(
                UdpHost::new(
                    udp_engine::Config {
                        receive_buffer: 56,
                        report_capacity: 1,
                        ephemeral_low: 49152,
                        ephemeral_high: 65535,
                        report_unreachable: true,
                        require_checksum: false,
                    },
                    Net(address),
                )
                .expect("valid UDP settings"),
            ),
        }
    }

    fn command(&mut self, now: u64, c: Command<Buf>) -> Answer {
        let mut feed = Feed(VecDeque::from([c]));
        let _ = SM::<Command<Buf>>::step(&mut *self.host, Time(now), &mut feed);
        assert!(feed.0.is_empty(), "the command was taken");
        Source::<Answer>::next(&mut *self.host).expect("an answer")
    }

    /// Moves what each machine holds for its neighbor once, and gives the
    /// frames for the link. Returns whether anything moved.
    fn pump(&mut self, now: u64, frames: &mut Vec<Vec<u8>>) -> bool {
        let mut moved = false;
        let _ = self.ip.step(ip::Message::Tick(now));
        let _ = SM::<IpInput<Buf>>::step(&mut *self.host, Time(now), &mut Feed(VecDeque::new()));
        // IP's outputs up into the seam, one while it has room.
        while self.seam.room_below() {
            let Some(output) = self.ip.take_received() else {
                break;
            };
            let mut feed = Feed(VecDeque::from([Up(output)]));
            let _ = SM::<Up<ip::Output<Buf>>>::step(&mut *self.seam, Time(now), &mut feed);
            assert!(feed.0.is_empty(), "taken with room");
            moved = true;
            self.down(now);
            self.up(now);
        }
        // The host's requests down through the seam into IP.
        while self.seam.room_above() {
            let Some(request) = Source::<IpOutput<Buf>>::next(&mut *self.host) else {
                break;
            };
            let mut feed = Feed(VecDeque::from([Down(request)]));
            let _ = SM::<Down<IpOutput<Buf>>>::step(&mut *self.seam, Time(now), &mut feed);
            assert!(feed.0.is_empty(), "taken with room");
            moved = true;
            self.down(now);
        }
        // UDP's requests down through the seam into IP.
        while self.seam.room_above() {
            let Some(request) = Source::<udp_engine::IpOutput<Piece<Buf>>>::next(&mut *self.udp)
            else {
                break;
            };
            let mut feed = Feed(VecDeque::from([Down(request)]));
            let _ = SM::<Down<udp_engine::IpOutput<Piece<Buf>>>>::step(
                &mut *self.seam,
                Time(now),
                &mut feed,
            );
            assert!(feed.0.is_empty(), "taken with room");
            moved = true;
            self.down(now);
        }
        // IP encodes the ICMP messages it queued, as its layer does.
        while self.ip.emit_icmp() {}
        while let Some(frame) = self.ip.take_transmitted() {
            let mut packet = frame.head[..frame.head_len as usize].to_vec();
            packet.extend_from_slice(frame.body.bytes());
            frames.push(packet);
            moved = true;
        }
        moved
    }

    fn up(&mut self, now: u64) {
        if Holds::<Up<IpInput<Buf>>>::holds(&*self.seam) {
            let _ =
                SM::<IpInput<Buf>>::step(&mut *self.host, Time(now), &mut Lifted(&mut self.seam));
            assert!(self.seam.tcp_up.is_empty(), "the host takes every input");
        }
        if Holds::<Up<udp_engine::IpInput<Piece<Buf>>>>::holds(&*self.seam) {
            let _ = SM::<udp_engine::IpInput<Piece<Buf>>>::step(
                &mut *self.udp,
                Time(now),
                &mut LiftedUdp(&mut self.seam),
            );
            assert!(self.seam.udp_up.is_none(), "UDP takes every input");
        }
    }

    fn down(&mut self, now: u64) {
        let _ = now;
        while let Some(Down(message)) = Source::<Down<ip::Message<Buf>>>::next(&mut *self.seam) {
            assert!(self.ip.step(message), "IP takes the seam's message");
        }
    }

    fn link(&mut self, packets: Vec<Vec<u8>>) {
        for p in packets {
            assert!(
                self.ip
                    .step(ip::Message::Packet4(Buf(Rc::from(p)), LinkCast::Unicast))
            );
        }
    }
}

/// Runs both hosts and the link between them until nothing moves.
fn settle(a: &mut Side, b: &mut Side, now: &mut u64) {
    for _ in 0..10_000 {
        let mut to_b = Vec::new();
        let mut to_a = Vec::new();
        let moved = a.pump(*now, &mut to_b) | b.pump(*now, &mut to_a);
        if !moved & to_a.is_empty() & to_b.is_empty() {
            return;
        }
        b.link(to_b);
        a.link(to_a);
        *now += 1;
    }
    panic!("the hosts never settled");
}

fn big(test: fn()) {
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(test)
        .expect("thread")
        .join()
        .expect("test passed");
}

/// Writes `sent` on `client` from `a` and reads what `b` delivers on the
/// other end, running both hosts between writes.
fn transfer(a: &mut Side, b: &mut Side, client: SocketPair, sent: &[u8], now: &mut u64) -> Vec<u8> {
    let accepted = SocketPair {
        local: client.remote,
        remote: client.local,
    };
    let mut got = Vec::new();
    let mut at = 0;
    for _ in 0..1000 {
        if at < sent.len() {
            let end = (at + 1000).min(sent.len());
            let call = Call::Write {
                data: octets(&sent[at..end]),
                urgent: false,
            };
            if let Answer::Called { result: Ok(()), .. } =
                a.command(*now, Command::Call { pair: client, call })
            {
                at = end;
            }
        }
        settle(a, b, now);
        while let Some(n) = b.host.read(&accepted) {
            if let Notice::Data(d) = n {
                got.extend_from_slice(d.bytes());
            }
        }
        while a.host.read(&client).is_some() {}
        if got.len() == sent.len() {
            break;
        }
        *now += 50;
    }
    got
}

#[test]
fn a_connection_crosses_ip_both_ways() {
    big(|| {
        let mut a = Side::new(A4, 1);
        let mut b = Side::new(B4, 2);
        let mut now = 0;
        match b.command(
            now,
            Command::Bind {
                address: None,
                port: 80,
                backlog: 4,
            },
        ) {
            Answer::Bound { result, .. } => {
                let _: Binding = result.expect("listening");
            }
            _ => panic!("not a bind answer"),
        }
        let server = Socket {
            address: Address::V4(B4),
            port: 80,
        };
        let client = match a.command(
            now,
            Command::Connect {
                address: None,
                port: 0,
                remote: server,
            },
        ) {
            Answer::Connected(result) => result.expect("a connection"),
            _ => panic!("not a connect answer"),
        };
        // The SYN leaves IP as a frame, the SYN-ACK reaches the host as a
        // segment: both ends are established.
        settle(&mut a, &mut b, &mut now);
        let accepted = SocketPair {
            local: client.remote,
            remote: client.local,
        };
        assert_eq!(a.host.state(&client), Some(State::Established));
        assert_eq!(b.host.state(&accepted), Some(State::Established));
        // More segments than IP has delivery rows (8): each delivery is
        // released, or IP would refuse the ninth.
        let mut rng = Rng(0x5eed_0006);
        let sent = rng.bytes(40_000);
        let got = transfer(&mut a, &mut b, client, &sent, &mut now);
        assert_eq!(got, sent, "every octet arrives, in order");
        assert_eq!(a.seam.drops(DropReason::Undecodable), 0);
        assert_eq!(b.seam.drops(DropReason::Undecodable), 0);
    });
}

#[test]
fn a_corrupt_segment_and_another_protocol_are_released() {
    big(|| {
        let mut b = Side::new(B4, 3);
        let mut now = 0;
        // Ten corrupt TCP segments and ten datagrams of protocol 47, no
        // transport's: more than IP's eight delivery rows, so each must be
        // released.
        for i in 0..10u16 {
            let builder = PacketBuilder::ipv4(A4.to_be_bytes(), B4.to_be_bytes(), 64)
                .tcp(1000 + i, 80, 7, 1000)
                .syn();
            let mut packet = Vec::new();
            builder.write(&mut packet, &[]).expect("written");
            packet[20 + 16] ^= 0xff;
            b.link(std::vec![packet]);
            b.link(std::vec![other_protocol(b"tunnel")]);
            let mut frames = Vec::new();
            for _ in 0..10 {
                let _ = b.pump(now, &mut frames);
                now += 1;
            }
            assert!(
                frames.is_empty(),
                "nothing answers a segment that does not decode"
            );
        }
        assert_eq!(b.seam.drops(DropReason::Undecodable), 10);
        assert_eq!(b.host.connections(), 0);
    });
}

/// An IPv4 packet from A to B of protocol 47, which no transport here
/// takes.
fn other_protocol(payload: &[u8]) -> Vec<u8> {
    let length = u16::try_from(payload.len()).expect("fits");
    let mut header = Ipv4Header::new(length, 64, IpNumber(47), A4.to_be_bytes(), B4.to_be_bytes())
        .expect("a header");
    header.header_checksum = header.calc_header_checksum();
    let mut packet = Vec::new();
    header.write(&mut packet).expect("written");
    packet.extend_from_slice(payload);
    packet
}

/// A UDP datagram from A to B's `port`, from A's port 5000.
fn datagram(port: u16, payload: &[u8]) -> Vec<u8> {
    let builder = PacketBuilder::ipv4(A4.to_be_bytes(), B4.to_be_bytes(), 64).udp(5000, port);
    let mut packet = Vec::new();
    builder.write(&mut packet, payload).expect("written");
    packet
}

fn udp_bind(side: &mut Side, port: u16) -> Binding {
    let mut feed = Feed(VecDeque::from([udp_engine::Command::Bind {
        address: None,
        port,
    }]));
    let _ = SM::<udp_engine::Command<Piece<Buf>>>::step(&mut *side.udp, Time(0), &mut feed);
    match Source::<udp_engine::Answer>::next(&mut *side.udp) {
        Some(udp_engine::Answer::Bound { result, .. }) => result.expect("bound"),
        _ => panic!("not a bind answer"),
    }
}

#[test]
fn a_datagram_for_no_port_comes_back_as_port_unreachable() {
    big(|| {
        let mut b = Side::new(B4, 4);
        let mut now = 0;
        // More datagrams than the seam holds verdicts for (4) and IP has
        // delivery rows (8): each verdict frees its own delivery.
        for i in 0..12u16 {
            let sent = datagram(9000 + i, b"is anyone there");
            b.link(std::vec![sent.clone()]);
            let mut frames = Vec::new();
            for _ in 0..10 {
                let _ = b.pump(now, &mut frames);
                now += 1;
            }
            assert_eq!(frames.len(), 1, "one report for datagram {i}");
            let ip = Ipv4Slice::from_slice(&frames[0]).expect("an IPv4 packet");
            assert_eq!(ip.header().source(), B4.to_be_bytes());
            assert_eq!(ip.header().destination(), A4.to_be_bytes());
            let icmp = Icmpv4Slice::from_slice(ip.payload().payload).expect("ICMP");
            assert_eq!(
                icmp.icmp_type(),
                Icmpv4Type::DestinationUnreachable(DestUnreachableHeader::Port)
            );
            // RFC 792: the report quotes the datagram's header and at least
            // its first eight data octets.
            let quote = icmp.payload();
            assert!(quote.len() >= 28);
            assert_eq!(quote[..28], sent[..28]);
            assert!(b.seam.held.is_empty(), "the verdict freed the delivery");
        }
    });
}

#[test]
fn a_datagram_for_a_bound_port_reaches_its_reader() {
    big(|| {
        let mut b = Side::new(B4, 5);
        let binding = udp_bind(&mut b, 53);
        b.link(std::vec![datagram(53, b"a question")]);
        let mut frames = Vec::new();
        for now in 0..10 {
            let _ = b.pump(now, &mut frames);
        }
        assert!(frames.is_empty(), "nothing answers a delivered datagram");
        match b.udp.read(&binding) {
            Some(udp_engine::Delivery::Datagram(r)) => {
                let bytes = r.bytes.as_ref();
                assert_eq!(&bytes[r.data.start..r.data.end], b"a question");
                assert_eq!(r.source, Address::V4(A4));
                assert_eq!(r.source_port, 5000);
                assert_eq!(r.specific_destination, Address::V4(B4));
            }
            _ => panic!("the datagram reaches its binding"),
        }
    });
}
