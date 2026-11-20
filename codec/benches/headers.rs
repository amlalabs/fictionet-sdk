//! Fixed DNS, IPv4, TCP and UDP headers, and two TCP option lists.
//!
//! Each parse reads every fixed field and sums the same values. Each emit
//! preserves the supplied checksum and sums every output byte. No timed row
//! verifies or computes an Internet checksum. Kept parsers reset per message;
//! output arrays and the Hickory encoder's Vec are reused. Every side sums its
//! value through `black_box`, so each sums the same loads.
//!
//! The `parse` rows drive the byte parser over the message, as a stream
//! reader does. The `read` rows call `Layout::read` on the slice, as a caller
//! holding the whole header does, and use the parser only when it gives
//! nothing; the option `read` rows walk the options with `Layout::read`.
//!
//! These are native API comparisons, with different validation contracts.
//! Fictionet checks DNS's reserved Z bit; Hickory ignores it. Fictionet fixes
//! IPv4 version and IHL to four and five; etherparse accepts larger IHLs and
//! checks version, while smoltcp checks IHL and the entire advertised packet
//! length but not version. The IPv4 input is a complete sixty byte packet.
//! Fictionet's TCP layout checks offset >= five but consumes only the fixed
//! twenty bytes, even when supplied the whole segment. Both references also
//! require all bytes advertised by the offset. The TCP input includes twelve
//! valid option bytes. Options are benchmarked separately through a list
//! layout and native iterators; Fictionet validates the list then reads its
//! values through the list item iterator, so both passes are timed.
//! The fallback Other arm consumes the rest of the list, since a TCP option's
//! inclusive length cannot directly bound a shared layout's following bytes.
//! Neither fixture uses unknown options. Etherparse rejects unknown kinds;
//! smoltcp accepts them and accepts malformed timestamp lengths as unknown.
//!
//! smoltcp representation emitters are omitted: disabling checksum
//! computation zeroes the checksum instead of preserving the supplied value,
//! and their representations cannot retain every arbitrary fixed field.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Borrowed;
use fictionet_codec::{Emit, Fed, Flaw, Layout, Parse, layout};
use fictionet_core::{Piece, Time};
use hickory_proto::op::{Header as HickoryHeader, MessageType};
use hickory_proto::serialize::binary::{BinDecodable, BinDecoder, BinEncodable, BinEncoder};
use smoltcp::wire::{Ipv4Packet, TcpOption, TcpPacket};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// A header rule or shared layout failure.
pub enum Error {
    /// Reserved DNS flag.
    Flags,
    /// IPv4 version.
    Version,
    /// Header or option length.
    Length,
    /// Shared layout failure.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

layout! {
    struct DnsHeader else Error {
        id: u16 be,
        flags: u16 be where { flags & 0x0040 == 0, else Error::Flags },
        questions: u16 be,
        answers: u16 be,
        authorities: u16 be,
        additionals: u16 be,
    }
}

layout! {
    /// The UDP header, as `fictionet-proto-udp` declares it (RFC 768).
    struct UdpHeader else Error {
        source: u16 be,
        destination: u16 be,
        length: u16 be where { length >= 8, else Error::Length },
        checksum: u16 be,
    }
}

layout! {
    /// IPv4 version and header length.
    pub struct Version: u8 else Error {
        /// Protocol version.
        version: 4 where (4, else Error::Version),
        /// Header length in words.
        ihl: 4 where (5, else Error::Length),
    }
}

layout! {
    /// IPv4 flags and fragment position.
    pub struct Fragment: u16 be {
        /// All three flags.
        flags: 3,
        /// Position in eight byte units.
        offset: 13,
    }
}

layout! {
    struct IpHeader else Error {
        version: Version,
        dscp_ecn: u8,
        total_length: u16 be,
        identification: u16 be,
        fragment: Fragment,
        ttl: u8,
        protocol: u8,
        checksum: u16 be,
        source: [u8; 4],
        destination: [u8; 4],
    }
}

layout! {
    /// TCP header length and low bits, including NS.
    pub struct Offset: u8 else Error {
        /// Header length in words.
        offset: 4 where (5..=15, else Error::Length),
        /// The complete low nibble.
        reserved: 4,
    }
}

layout! {
    struct TcpHeader else Error {
        source: u16 be,
        destination: u16 be,
        sequence: u32 be,
        acknowledgment: u32 be,
        offset: Offset,
        flags: u8,
        window: u16 be,
        checksum: u16 be,
        urgent: u16 be,
    }
}

layout! {
    /// Maximum segment size option body.
    pub struct Mss else Error {
        /// Inclusive option length.
        length: u8 where (4, else Error::Length),
        /// Maximum segment size.
        value: u16 be,
    }
}
layout! {
    /// Window scale option body.
    pub struct Scale else Error {
        /// Inclusive option length.
        length: u8 where (3, else Error::Length),
        /// Window scale shift.
        value: u8,
    }
}
layout! {
    /// Selective acknowledgment permission body.
    pub struct Sack else Error {
        /// Inclusive option length.
        length: u8 where (2, else Error::Length),
    }
}
layout! {
    /// Timestamp option body.
    pub struct Stamp else Error {
        /// Inclusive option length.
        length: u8 where (10, else Error::Length),
        /// Sender timestamp.
        value: u32 be,
        /// Echoed timestamp.
        echo: u32 be,
    }
}
layout! {
    /// Known TCP options and the remaining bytes of an unknown option.
    pub enum OptionField: u8 else Error {
        /// End marker.
        End([u8; 0]) = 0,
        /// Padding byte.
        Nop([u8; 0]) = 1,
        /// Maximum segment size.
        Mss(Mss) = 2,
        /// Window scale.
        Scale(Scale) = 3,
        /// Selective acknowledgment permission.
        Sack(Sack) = 4,
        /// Timestamps.
        Stamp(Stamp) = 8,
        _ => Other(bytes),
    }
}
layout! {
    struct Options else Error {
        entries: list(OptionField),
    }
}

const DNS: [u8; 12] = [0x12, 0x34, 0x85, 0xb3, 0, 1, 0, 2, 0, 3, 0, 4];
const TIMESTAMPS: [u8; 12] = [1, 1, 8, 10, 0x12, 0x34, 0x56, 0x78, 0x23, 0x45, 0x67, 0x89];
const SYN: [u8; 20] = [
    2, 4, 5, 180, 1, 3, 3, 7, 4, 2, 8, 10, 0x12, 0x34, 0x56, 0x78, 0, 0, 0, 0,
];
const BATCH: usize = 64;

fn parse<P: Parse>(parser: &mut P, bytes: &[u8]) -> P::Out
where
    P::Error: std::fmt::Debug,
{
    let mut piece = Piece::new(Borrowed(bytes));
    parser.step(Time(0), &mut piece);
    let output = parser.next().unwrap_or_else(|| {
        parser.end().expect("complete message");
        parser.next().expect("one parsed value")
    });
    let Fed::Last(value) = output.expect("valid fixture") else {
        panic!("one complete value");
    };
    parser.reset();
    value
}

fn emit<L: Layout<'static>>(value: &L::Value, output: &mut [u8])
where
    L::Error: std::fmt::Debug,
{
    let mut emitter = L::emitter(value, &[]).expect("valid value");
    emitter.emit(output);
}

fn bytes_sum(bytes: &[u8]) -> u64 {
    bytes.iter().map(|&byte| u64::from(byte)).sum()
}

fn batch<S, F: FnMut(&mut S) -> u64>(
    state: &mut S,
    operation: &mut F,
    expected: u64,
    wrong: &mut u64,
) {
    for _ in 0..BATCH {
        if black_box(operation(state)) != expected {
            *wrong += 1;
        }
    }
}

fn measure<S>(
    bencher: Bencher<'_, '_>,
    case: &str,
    mut state: S,
    expected: u64,
    mut operation: impl FnMut(&mut S) -> u64,
) {
    assert_eq!(operation(&mut state), expected, "fixture fields");
    let mut wrong = 0;
    Bench::new(bencher)
        .steady_state()
        .case(case)
        .items(BATCH)
        .run(|| batch(&mut state, &mut operation, expected, &mut wrong));
    assert_eq!(wrong, 0, "every message matched the fixture");
}

const fn dns_value() -> DnsHeader {
    DnsHeader {
        id: 0x1234,
        flags: 0x85b3,
        questions: 1,
        answers: 2,
        authorities: 3,
        additionals: 4,
    }
}

fn dns_sum(value: DnsHeader) -> u64 {
    // Through memory, so every side sums the same loads.
    let value = black_box(value);
    u64::from(value.id)
        + u64::from(value.flags)
        + u64::from(value.questions)
        + u64::from(value.answers)
        + u64::from(value.authorities)
        + u64::from(value.additionals)
}

fn hickory_value(bytes: &[u8]) -> HickoryHeader {
    HickoryHeader::read(&mut BinDecoder::new(bytes)).expect("valid DNS header")
}

fn hickory_fields(value: HickoryHeader) -> DnsHeader {
    let flags = (u16::from(value.message_type == MessageType::Response) << 15)
        | (u16::from(u8::from(value.op_code)) << 11)
        | (u16::from(value.authoritative) << 10)
        | (u16::from(value.truncation) << 9)
        | (u16::from(value.recursion_desired) << 8)
        | (u16::from(value.recursion_available) << 7)
        | (u16::from(value.authentic_data) << 5)
        | (u16::from(value.checking_disabled) << 4)
        | u16::from(value.response_code.low());
    DnsHeader {
        id: value.id,
        flags,
        questions: value.counts.queries,
        answers: value.counts.answers,
        authorities: value.counts.authorities,
        additionals: value.counts.additionals,
    }
}

#[divan::bench]
fn dns_parse_fictionet(bencher: Bencher<'_, '_>) {
    let mut parser = DnsHeader::parser();
    assert_eq!(parse(&mut parser, &DNS), dns_value());
    measure(
        bencher,
        "dns_parse_fictionet",
        parser,
        dns_sum(dns_value()),
        |parser| dns_sum(parse(parser, black_box(&DNS))),
    );
}

#[divan::bench]
fn dns_parse_hickory(bencher: Bencher<'_, '_>) {
    assert_eq!(hickory_fields(hickory_value(&DNS)), dns_value());
    measure(
        bencher,
        "dns_parse_hickory",
        (),
        dns_sum(dns_value()),
        |()| dns_sum(hickory_fields(hickory_value(black_box(&DNS)))),
    );
}

#[divan::bench]
fn dns_emit_fictionet(bencher: Bencher<'_, '_>) {
    let mut output = [0; 12];
    let value = dns_value();
    emit::<DnsHeader>(&value, &mut output);
    assert_eq!(output, DNS);
    measure(
        bencher,
        "dns_emit_fictionet",
        output,
        bytes_sum(&DNS),
        |output| {
            emit::<DnsHeader>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

const UDP: [u8; 8] = [0x30, 0x39, 0x00, 0x35, 0x00, 0x24, 0xab, 0xcd];

const fn udp_value() -> UdpHeader {
    UdpHeader {
        source: 12345,
        destination: 53,
        length: 36,
        checksum: 0xabcd,
    }
}

#[divan::bench]
fn udp_emit_fictionet(bencher: Bencher<'_, '_>) {
    let mut output = [0; 8];
    let value = udp_value();
    emit::<UdpHeader>(&value, &mut output);
    assert_eq!(output, UDP);
    measure(
        bencher,
        "udp_emit_fictionet",
        output,
        bytes_sum(&UDP),
        |output| {
            emit::<UdpHeader>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn udp_emit_etherparse(bencher: Bencher<'_, '_>) {
    let value = etherparse::UdpHeader {
        source_port: 12345,
        destination_port: 53,
        length: 36,
        checksum: 0xabcd,
    };
    let mut output = [0; 8];
    value
        .write(&mut output.as_mut_slice())
        .expect("output fits");
    assert_eq!(output, UDP);
    measure(
        bencher,
        "udp_emit_etherparse",
        output,
        bytes_sum(&UDP),
        |output| {
            black_box(&value)
                .write(&mut output.as_mut_slice())
                .expect("output fits");
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn dns_emit_hickory(bencher: Bencher<'_, '_>) {
    let value = hickory_value(&DNS);
    let mut output = Vec::with_capacity(12);
    value
        .emit(&mut BinEncoder::new(&mut output))
        .expect("output fits");
    assert_eq!(output, DNS);
    measure(
        bencher,
        "dns_emit_hickory",
        output,
        bytes_sum(&DNS),
        |output| {
            output.clear();
            black_box(&value)
                .emit(&mut BinEncoder::new(output))
                .expect("output fits");
            bytes_sum(output)
        },
    );
}

const fn ip_value() -> IpHeader {
    IpHeader {
        version: Version { version: 4, ihl: 5 },
        dscp_ecn: 0xab,
        total_length: 60,
        identification: 0x1234,
        fragment: Fragment {
            flags: 2,
            offset: 0,
        },
        ttl: 63,
        protocol: 6,
        checksum: 0,
        source: [192, 0, 2, 1],
        destination: [198, 51, 100, 2],
    }
}

fn ip_fixture() -> ([u8; 60], IpHeader) {
    let mut value = ip_value();
    let mut packet = [0; 60];
    packet[..20].copy_from_slice(&[
        0x45, 0xab, 0, 60, 0x12, 0x34, 0x40, 0, 63, 6, 0, 0, 192, 0, 2, 1, 198, 51, 100, 2,
    ]);
    value.checksum = fictionet_codec::checksum::internet(&packet[..20]);
    packet[10..12].copy_from_slice(&value.checksum.to_be_bytes());
    assert_eq!(fictionet_codec::checksum::internet(&packet[..20]), 0);
    (packet, value)
}

fn ip_sum(value: IpHeader) -> u64 {
    // Through memory, so every side sums the same loads.
    let value = black_box(value);
    u64::from(value.version.version)
        + u64::from(value.version.ihl)
        + u64::from(value.dscp_ecn)
        + u64::from(value.total_length)
        + u64::from(value.identification)
        + u64::from(value.fragment.flags)
        + u64::from(value.fragment.offset)
        + u64::from(value.ttl)
        + u64::from(value.protocol)
        + u64::from(value.checksum)
        + bytes_sum(&value.source)
        + bytes_sum(&value.destination)
}

fn ether_ip(bytes: &[u8]) -> IpHeader {
    let value = etherparse::Ipv4HeaderSlice::from_slice(bytes).expect("valid IPv4 header");
    IpHeader {
        version: Version {
            version: value.version(),
            ihl: value.ihl(),
        },
        dscp_ecn: (value.dcp().value() << 2) | value.ecn().value(),
        total_length: value.total_len(),
        identification: value.identification(),
        // Neither reference has a getter for the high reserved flag.
        fragment: Fragment {
            flags: (u16::from(bytes[6] >> 7) << 2)
                | (u16::from(value.dont_fragment()) << 1)
                | u16::from(value.more_fragments()),
            offset: value.fragments_offset().value(),
        },
        ttl: value.ttl(),
        protocol: value.protocol().0,
        checksum: value.header_checksum(),
        source: value.source(),
        destination: value.destination(),
    }
}

fn smol_ip(bytes: &[u8]) -> IpHeader {
    let value = Ipv4Packet::new_checked(bytes).expect("valid IPv4 packet");
    IpHeader {
        version: Version {
            version: value.version(),
            ihl: value.header_len() / 4,
        },
        dscp_ecn: (value.dscp() << 2) | value.ecn(),
        total_length: value.total_len(),
        identification: value.ident(),
        fragment: Fragment {
            flags: (u16::from(bytes[6] >> 7) << 2)
                | (u16::from(value.dont_frag()) << 1)
                | u16::from(value.more_frags()),
            offset: value.frag_offset() / 8,
        },
        ttl: value.hop_limit(),
        protocol: u8::from(value.next_header()),
        checksum: value.checksum(),
        source: value.src_addr().octets(),
        destination: value.dst_addr().octets(),
    }
}

#[divan::bench]
fn ipv4_parse_fictionet(bencher: Bencher<'_, '_>) {
    let (bytes, value) = ip_fixture();
    let mut parser = IpHeader::parser();
    assert_eq!(parse(&mut parser, &bytes), value);
    measure(
        bencher,
        "ipv4_parse_fictionet",
        parser,
        ip_sum(value),
        |parser| ip_sum(parse(parser, black_box(&bytes))),
    );
}

#[divan::bench]
fn ipv4_parse_etherparse(bencher: Bencher<'_, '_>) {
    let (bytes, value) = ip_fixture();
    assert_eq!(ether_ip(&bytes), value);
    measure(bencher, "ipv4_parse_etherparse", (), ip_sum(value), |()| {
        ip_sum(ether_ip(black_box(&bytes)))
    });
}

#[divan::bench]
fn ipv4_parse_smoltcp(bencher: Bencher<'_, '_>) {
    let (bytes, value) = ip_fixture();
    assert_eq!(smol_ip(&bytes), value);
    measure(bencher, "ipv4_parse_smoltcp", (), ip_sum(value), |()| {
        ip_sum(smol_ip(black_box(&bytes)))
    });
}

#[divan::bench]
fn ipv4_emit_fictionet(bencher: Bencher<'_, '_>) {
    let (bytes, value) = ip_fixture();
    let mut output = [0; 20];
    emit::<IpHeader>(&value, &mut output);
    assert_eq!(output, bytes[..20]);
    measure(
        bencher,
        "ipv4_emit_fictionet",
        output,
        bytes_sum(&bytes[..20]),
        |output| {
            emit::<IpHeader>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn ipv4_emit_etherparse(bencher: Bencher<'_, '_>) {
    let (bytes, _) = ip_fixture();
    let value = etherparse::Ipv4HeaderSlice::from_slice(&bytes)
        .expect("valid header")
        .to_header();
    let mut output = [0; 20];
    value
        .write_raw(&mut output.as_mut_slice())
        .expect("output fits");
    assert_eq!(output, bytes[..20]);
    measure(
        bencher,
        "ipv4_emit_etherparse",
        output,
        bytes_sum(&bytes[..20]),
        |output| {
            black_box(&value)
                .write_raw(&mut output.as_mut_slice())
                .expect("output fits");
            bytes_sum(output)
        },
    );
}

const fn tcp_value() -> TcpHeader {
    TcpHeader {
        source: 12345,
        destination: 443,
        sequence: 0x1234_5678,
        acknowledgment: 0x2345_6789,
        offset: Offset {
            offset: 8,
            reserved: 1,
        },
        flags: 0xdb,
        window: 32123,
        checksum: 0x4567,
        urgent: 123,
    }
}

fn tcp_fixture() -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[..20].copy_from_slice(&[
        0x30, 0x39, 0x01, 0xbb, 0x12, 0x34, 0x56, 0x78, 0x23, 0x45, 0x67, 0x89, 0x81, 0xdb, 0x7d,
        0x7b, 0x45, 0x67, 0, 0x7b,
    ]);
    bytes[20..].copy_from_slice(&TIMESTAMPS);
    bytes
}

fn tcp_sum(value: TcpHeader) -> u64 {
    // Through memory, so every side sums the same loads.
    let value = black_box(value);
    u64::from(value.source)
        + u64::from(value.destination)
        + u64::from(value.sequence)
        + u64::from(value.acknowledgment)
        + u64::from(value.offset.offset)
        + u64::from(value.offset.reserved)
        + u64::from(value.flags)
        + u64::from(value.window)
        + u64::from(value.checksum)
        + u64::from(value.urgent)
}

fn ether_tcp(bytes: &[u8]) -> TcpHeader {
    let value = etherparse::TcpHeaderSlice::from_slice(bytes).expect("valid TCP header");
    TcpHeader {
        source: value.source_port(),
        destination: value.destination_port(),
        sequence: value.sequence_number(),
        acknowledgment: value.acknowledgment_number(),
        // Getters expose NS but not the other three reserved bits.
        offset: Offset {
            offset: value.data_offset(),
            reserved: (value.slice()[12] & 0x0e) | u8::from(value.ns()),
        },
        flags: u8::from(value.fin())
            | (u8::from(value.syn()) << 1)
            | (u8::from(value.rst()) << 2)
            | (u8::from(value.psh()) << 3)
            | (u8::from(value.ack()) << 4)
            | (u8::from(value.urg()) << 5)
            | (u8::from(value.ece()) << 6)
            | (u8::from(value.cwr()) << 7),
        window: value.window_size(),
        checksum: value.checksum(),
        urgent: value.urgent_pointer(),
    }
}

fn smol_tcp(bytes: &[u8]) -> TcpHeader {
    let value = TcpPacket::new_checked(bytes).expect("valid TCP segment");
    TcpHeader {
        source: value.src_port(),
        destination: value.dst_port(),
        sequence: u32::from_ne_bytes(value.seq_number().0.to_ne_bytes()),
        acknowledgment: u32::from_ne_bytes(value.ack_number().0.to_ne_bytes()),
        offset: Offset {
            offset: value.header_len() / 4,
            reserved: (bytes[12] & 0x0e) | u8::from(value.ns()),
        },
        flags: u8::from(value.fin())
            | (u8::from(value.syn()) << 1)
            | (u8::from(value.rst()) << 2)
            | (u8::from(value.psh()) << 3)
            | (u8::from(value.ack()) << 4)
            | (u8::from(value.urg()) << 5)
            | (u8::from(value.ece()) << 6)
            | (u8::from(value.cwr()) << 7),
        window: value.window_len(),
        checksum: value.checksum(),
        urgent: value.urgent_at(),
    }
}

#[divan::bench]
fn tcp_parse_fictionet(bencher: Bencher<'_, '_>) {
    let bytes = tcp_fixture();
    let value = tcp_value();
    let mut parser = TcpHeader::parser();
    assert_eq!(parse(&mut parser, &bytes), value);
    assert_eq!(parse(&mut parser, &bytes[..20]), value);
    measure(
        bencher,
        "tcp_parse_fictionet",
        parser,
        tcp_sum(value),
        |parser| tcp_sum(parse(parser, black_box(&bytes))),
    );
}

#[divan::bench]
fn tcp_parse_etherparse(bencher: Bencher<'_, '_>) {
    let bytes = tcp_fixture();
    assert_eq!(ether_tcp(&bytes), tcp_value());
    assert!(etherparse::TcpHeaderSlice::from_slice(&bytes[..20]).is_err());
    measure(
        bencher,
        "tcp_parse_etherparse",
        (),
        tcp_sum(tcp_value()),
        |()| tcp_sum(ether_tcp(black_box(&bytes))),
    );
}

#[divan::bench]
fn tcp_parse_smoltcp(bencher: Bencher<'_, '_>) {
    let bytes = tcp_fixture();
    assert_eq!(smol_tcp(&bytes), tcp_value());
    assert!(TcpPacket::new_checked(&bytes[..20]).is_err());
    measure(
        bencher,
        "tcp_parse_smoltcp",
        (),
        tcp_sum(tcp_value()),
        |()| tcp_sum(smol_tcp(black_box(&bytes))),
    );
}

const fn tcp_emit_value() -> TcpHeader {
    let mut value = tcp_value();
    value.offset.offset = 5;
    value
}

#[divan::bench]
fn tcp_emit_fictionet(bencher: Bencher<'_, '_>) {
    let value = tcp_emit_value();
    let mut bytes = tcp_fixture();
    bytes[12] = 0x51;
    let mut output = [0; 20];
    emit::<TcpHeader>(&value, &mut output);
    assert_eq!(output, bytes[..20]);
    measure(
        bencher,
        "tcp_emit_fictionet",
        output,
        bytes_sum(&bytes[..20]),
        |output| {
            emit::<TcpHeader>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn tcp_emit_etherparse(bencher: Bencher<'_, '_>) {
    let mut bytes = tcp_fixture();
    bytes[12] = 0x51;
    let value = etherparse::TcpHeaderSlice::from_slice(&bytes[..20])
        .expect("valid header")
        .to_header();
    let mut output = [0; 20];
    value
        .write(&mut output.as_mut_slice())
        .expect("output fits");
    assert_eq!(output, bytes[..20]);
    measure(
        bencher,
        "tcp_emit_etherparse",
        output,
        bytes_sum(&bytes[..20]),
        |output| {
            black_box(&value)
                .write(&mut output.as_mut_slice())
                .expect("output fits");
            bytes_sum(output)
        },
    );
}

fn options(case: usize) -> &'static [u8] {
    match case {
        12 => &TIMESTAMPS,
        20 => &SYN,
        _ => panic!("known option fixture"),
    }
}

fn options_expected(case: usize) -> u64 {
    match case {
        12 => 1 + 1 + 8 + 10 + 0x1234_5678 + 0x2345_6789,
        20 => 2 + 4 + 1460 + 1 + 3 + 3 + 7 + 4 + 2 + 8 + 10 + 0x1234_5678,
        _ => panic!("known option fixture"),
    }
}

fn fictionet_options(parser: &mut <Options as Layout<'static>>::Parser, bytes: &[u8]) -> u64 {
    let value = parse(parser, bytes);
    value
        .entries
        .items(bytes)
        .map(|option| match option {
            OptionField::End(_) => 0,
            OptionField::Nop(_) => 1,
            OptionField::Mss(value) => 2 + u64::from(value.length) + u64::from(value.value),
            OptionField::Scale(value) => 3 + u64::from(value.length) + u64::from(value.value),
            OptionField::Sack(value) => 4 + u64::from(value.length),
            OptionField::Stamp(value) => {
                8 + u64::from(value.length) + u64::from(value.value) + u64::from(value.echo)
            }
            OptionField::Other(tag, span) => {
                u64::from(tag) + bytes_sum(span.of(bytes).expect("valid span"))
            }
        })
        .sum()
}

fn smol_options(mut bytes: &[u8]) -> u64 {
    let mut sum = 0;
    while !bytes.is_empty() {
        let (rest, option) = TcpOption::parse(bytes).expect("valid TCP option");
        sum += match option {
            TcpOption::EndOfList => 0,
            TcpOption::NoOperation => 1,
            TcpOption::MaxSegmentSize(value) => 2 + 4 + u64::from(value),
            TcpOption::WindowScale(value) => 3 + 3 + u64::from(value),
            TcpOption::SackPermitted => 4 + 2,
            TcpOption::TimeStamp { tsval, tsecr } => 8 + 10 + u64::from(tsval) + u64::from(tsecr),
            TcpOption::SackRange(_) | TcpOption::Unknown { .. } => panic!("fixture option"),
        };
        bytes = rest;
    }
    sum
}

fn ether_options(bytes: &[u8]) -> u64 {
    etherparse::TcpOptionsIterator::from_slice(bytes)
        .map(|option| match option.expect("valid TCP option") {
            etherparse::TcpOptionElement::Noop => 1,
            etherparse::TcpOptionElement::MaximumSegmentSize(value) => 2 + 4 + u64::from(value),
            etherparse::TcpOptionElement::WindowScale(value) => 3 + 3 + u64::from(value),
            etherparse::TcpOptionElement::SelectiveAcknowledgementPermitted => 4 + 2,
            etherparse::TcpOptionElement::Timestamp(value, echo) => {
                8 + 10 + u64::from(value) + u64::from(echo)
            }
            etherparse::TcpOptionElement::SelectiveAcknowledgement(..) => panic!("fixture option"),
        })
        .sum()
}

fn validate_options(case: usize) {
    let bytes = options(case);
    let stamp = Stamp {
        length: 10,
        value: 0x1234_5678,
        echo: if case == 12 { 0x2345_6789 } else { 0 },
    };
    let expected = if case == 12 {
        vec![
            OptionField::Nop([]),
            OptionField::Nop([]),
            OptionField::Stamp(stamp),
        ]
    } else {
        vec![
            OptionField::Mss(Mss {
                length: 4,
                value: 1460,
            }),
            OptionField::Nop([]),
            OptionField::Scale(Scale {
                length: 3,
                value: 7,
            }),
            OptionField::Sack(Sack { length: 2 }),
            OptionField::Stamp(stamp),
        ]
    };
    let mut parser = Options::parser();
    let value = parse(&mut parser, bytes);
    assert_eq!(value.entries.items(bytes).collect::<Vec<_>>(), expected);
    let mut rest = bytes;
    let mut ether = etherparse::TcpOptionsIterator::from_slice(bytes);
    for option in expected {
        let (next, found) = TcpOption::parse(rest).expect("valid option");
        let (smol, ether_expected) = match option {
            OptionField::Nop(_) => (TcpOption::NoOperation, etherparse::TcpOptionElement::Noop),
            OptionField::Mss(value) => (
                TcpOption::MaxSegmentSize(value.value),
                etherparse::TcpOptionElement::MaximumSegmentSize(value.value),
            ),
            OptionField::Scale(value) => (
                TcpOption::WindowScale(value.value),
                etherparse::TcpOptionElement::WindowScale(value.value),
            ),
            OptionField::Sack(_) => (
                TcpOption::SackPermitted,
                etherparse::TcpOptionElement::SelectiveAcknowledgementPermitted,
            ),
            OptionField::Stamp(value) => (
                TcpOption::TimeStamp {
                    tsval: value.value,
                    tsecr: value.echo,
                },
                etherparse::TcpOptionElement::Timestamp(value.value, value.echo),
            ),
            OptionField::End(_) | OptionField::Other(..) => panic!("fixture option"),
        };
        assert_eq!(found, smol);
        assert_eq!(ether.next(), Some(Ok(ether_expected)));
        rest = next;
    }
    assert_eq!(rest, []);
    assert!(ether.next().is_none());
}

#[divan::bench(args = [12, 20])]
fn tcp_options_fictionet(bencher: Bencher<'_, '_>, case: usize) {
    validate_options(case);
    let bytes = options(case);
    let mut parser = Options::parser();
    let value = parse(&mut parser, bytes);
    assert_eq!(value.entries.count, if case == 12 { 3 } else { 5 });
    assert_eq!(value.entries.span.of(bytes), Some(bytes));
    measure(
        bencher,
        if case == 12 {
            "tcp_options_fictionet_timestamps"
        } else {
            "tcp_options_fictionet_syn"
        },
        parser,
        options_expected(case),
        |parser| fictionet_options(parser, black_box(bytes)),
    );
}

#[divan::bench(args = [12, 20])]
fn tcp_options_smoltcp(bencher: Bencher<'_, '_>, case: usize) {
    validate_options(case);
    let bytes = options(case);
    measure(
        bencher,
        if case == 12 {
            "tcp_options_smoltcp_timestamps"
        } else {
            "tcp_options_smoltcp_syn"
        },
        (),
        options_expected(case),
        |()| smol_options(black_box(bytes)),
    );
}

#[divan::bench(args = [12, 20])]
fn tcp_options_etherparse(bencher: Bencher<'_, '_>, case: usize) {
    validate_options(case);
    let bytes = options(case);
    measure(
        bencher,
        if case == 12 {
            "tcp_options_etherparse_timestamps"
        } else {
            "tcp_options_etherparse_syn"
        },
        (),
        options_expected(case),
        |()| ether_options(black_box(bytes)),
    );
}

/// The value read straight from the slice, or through the parser when the
/// slice read gives none, as a caller holding a whole message does.
fn read<L: Layout<'static>, R>(
    parser: &mut L::Parser,
    bytes: &[u8],
    consume: impl Fn(L::Value) -> R,
) -> R
where
    <L::Parser as Parse>::Error: std::fmt::Debug,
{
    match L::read(bytes) {
        Some((value, _)) => consume(value),
        None => consume(parse(parser, bytes)),
    }
}

#[divan::bench]
fn dns_read_fictionet(bencher: Bencher<'_, '_>) {
    let parser = DnsHeader::parser();
    assert_eq!(DnsHeader::read(&DNS), Some((dns_value(), 12)));
    measure(
        bencher,
        "dns_read_fictionet",
        parser,
        dns_sum(dns_value()),
        |parser| read::<DnsHeader, _>(parser, black_box(&DNS), dns_sum),
    );
}

#[divan::bench]
fn ipv4_read_fictionet(bencher: Bencher<'_, '_>) {
    let (bytes, value) = ip_fixture();
    let parser = IpHeader::parser();
    assert_eq!(IpHeader::read(&bytes), Some((value, 20)));
    measure(
        bencher,
        "ipv4_read_fictionet",
        parser,
        ip_sum(value),
        |parser| read::<IpHeader, _>(parser, black_box(&bytes), ip_sum),
    );
}

#[divan::bench]
fn tcp_read_fictionet(bencher: Bencher<'_, '_>) {
    let bytes = tcp_fixture();
    let value = tcp_value();
    let parser = TcpHeader::parser();
    assert_eq!(TcpHeader::read(&bytes), Some((value, 20)));
    measure(
        bencher,
        "tcp_read_fictionet",
        parser,
        tcp_sum(value),
        |parser| read::<TcpHeader, _>(parser, black_box(&bytes), tcp_sum),
    );
}

fn option_value(option: OptionField, bytes: &[u8]) -> u64 {
    match option {
        OptionField::End(_) => 0,
        OptionField::Nop(_) => 1,
        OptionField::Mss(value) => 2 + u64::from(value.length) + u64::from(value.value),
        OptionField::Scale(value) => 3 + u64::from(value.length) + u64::from(value.value),
        OptionField::Sack(value) => 4 + u64::from(value.length),
        OptionField::Stamp(value) => {
            8 + u64::from(value.length) + u64::from(value.value) + u64::from(value.echo)
        }
        OptionField::Other(tag, span) => {
            u64::from(tag) + bytes_sum(span.of(bytes).expect("valid span"))
        }
    }
}

/// Each option read straight from the slice, one after another.
fn read_options(mut bytes: &[u8]) -> u64 {
    let mut sum = 0;
    while !bytes.is_empty() {
        let (option, used) = OptionField::read(bytes).expect("valid TCP option");
        sum += option_value(option, bytes);
        bytes = &bytes[used..];
    }
    sum
}

#[divan::bench(args = [12, 20])]
fn tcp_options_read_fictionet(bencher: Bencher<'_, '_>, case: usize) {
    validate_options(case);
    let bytes = options(case);
    measure(
        bencher,
        if case == 12 {
            "tcp_options_read_fictionet_timestamps"
        } else {
            "tcp_options_read_fictionet_syn"
        },
        (),
        options_expected(case),
        |()| read_options(black_box(bytes)),
    );
}

// The UDP header twice: as `layout!` writes it today (a field-by-field
// record parser), and as `layout_fixed!` writes it (the shared `Gathered`
// parser over the struct's own decode, encode and rule). Same fields, same
// rule, same API.

layout! {
    struct UdpRecord else Error {
        source: u16 be,
        destination: u16 be,
        length: u16 be where { length >= 8, else Error::Length },
        checksum: u16 be,
    }
}

fictionet_codec::layout_fixed! {
    struct UdpFixed else Error {
        source: u16 be,
        destination: u16 be,
        length: u16 be where { length >= 8, else Error::Length },
        checksum: u16 be,
    }
}

const UDP: [u8; 8] = [0x00, 0x35, 0xc3, 0x50, 0x00, 0x24, 0xab, 0xcd];

fn udp_sum(source: u16, destination: u16, length: u16, checksum: u16) -> u64 {
    u64::from(source) + u64::from(destination) + u64::from(length) + u64::from(checksum)
}

fn udp_expected() -> u64 {
    udp_sum(0x35, 0xc350, 0x24, 0xabcd)
}

fn udp_record_sum(value: UdpRecord) -> u64 {
    udp_sum(
        value.source,
        value.destination,
        value.length,
        value.checksum,
    )
}

fn udp_fixed_sum(value: UdpFixed) -> u64 {
    udp_sum(
        value.source,
        value.destination,
        value.length,
        value.checksum,
    )
}

fn ether_udp(bytes: &[u8]) -> u64 {
    let value = etherparse::UdpHeaderSlice::from_slice(bytes).expect("valid UDP header");
    udp_sum(
        value.source_port(),
        value.destination_port(),
        value.length(),
        value.checksum(),
    )
}

#[divan::bench]
fn udp_parse_fictionet(bencher: Bencher<'_, '_>) {
    let parser = UdpRecord::parser();
    measure(
        bencher,
        "udp_parse_fictionet",
        parser,
        udp_expected(),
        |parser| udp_record_sum(parse(parser, black_box(&UDP))),
    );
}

#[divan::bench]
fn udp_parse_fictionet_fixed(bencher: Bencher<'_, '_>) {
    let parser = UdpFixed::parser();
    measure(
        bencher,
        "udp_parse_fictionet_fixed",
        parser,
        udp_expected(),
        |parser| udp_fixed_sum(parse(parser, black_box(&UDP))),
    );
}

#[divan::bench]
fn udp_read_fictionet(bencher: Bencher<'_, '_>) {
    let parser = UdpRecord::parser();
    measure(
        bencher,
        "udp_read_fictionet",
        parser,
        udp_expected(),
        |parser| read::<UdpRecord, _>(parser, black_box(&UDP), udp_record_sum),
    );
}

#[divan::bench]
fn udp_read_fictionet_fixed(bencher: Bencher<'_, '_>) {
    let parser = UdpFixed::parser();
    measure(
        bencher,
        "udp_read_fictionet_fixed",
        parser,
        udp_expected(),
        |parser| read::<UdpFixed, _>(parser, black_box(&UDP), udp_fixed_sum),
    );
}

#[divan::bench]
fn udp_parse_etherparse(bencher: Bencher<'_, '_>) {
    measure(bencher, "udp_parse_etherparse", (), udp_expected(), |()| {
        ether_udp(black_box(&UDP))
    });
}

#[divan::bench]
fn udp_emit_fictionet(bencher: Bencher<'_, '_>) {
    let value = UdpRecord {
        source: 0x35,
        destination: 0xc350,
        length: 0x24,
        checksum: 0xabcd,
    };
    let mut output = [0; 8];
    emit::<UdpRecord>(&value, &mut output);
    assert_eq!(output, UDP);
    measure(
        bencher,
        "udp_emit_fictionet",
        output,
        bytes_sum(&UDP),
        |output| {
            emit::<UdpRecord>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn udp_emit_fictionet_fixed(bencher: Bencher<'_, '_>) {
    let value = UdpFixed {
        source: 0x35,
        destination: 0xc350,
        length: 0x24,
        checksum: 0xabcd,
    };
    let mut output = [0; 8];
    emit::<UdpFixed>(&value, &mut output);
    assert_eq!(output, UDP);
    measure(
        bencher,
        "udp_emit_fictionet_fixed",
        output,
        bytes_sum(&UDP),
        |output| {
            emit::<UdpFixed>(black_box(&value), output);
            bytes_sum(output)
        },
    );
}

#[divan::bench]
fn udp_emit_etherparse(bencher: Bencher<'_, '_>) {
    let value = etherparse::UdpHeader {
        source_port: 0x35,
        destination_port: 0xc350,
        length: 0x24,
        checksum: 0xabcd,
    };
    measure(bencher, "udp_emit_etherparse", (), bytes_sum(&UDP), |()| {
        bytes_sum(&black_box(&value).to_bytes())
    });
}
