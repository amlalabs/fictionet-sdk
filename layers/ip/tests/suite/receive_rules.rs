//! What IP answers to IPv6 packets it takes for no transport: `IPsec`
//! headers at a node without `IPsec`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Holds, Layer, PairRefusal, Takes};
use fictionet_interface_packets::{IpInput, ToIp};
use fictionet_layer_ip::{
    Arenas, BURST, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

fn heap(limits: &Limits) -> Arenas<Heap> {
    let need = layout(limits);
    Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    }
}

const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const PEER6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

fn build() -> Ip<Heap> {
    let limits = Limits::new(1500, 1504);
    let mine = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[mine],
        &[],
        &[],
    )
    .expect("builds")
}

fn v6(next: u8, source: u128, destination: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&source.to_be_bytes());
    p[24..40].copy_from_slice(&destination.to_be_bytes());
    p[40..].copy_from_slice(payload);
    p
}

/// A fragment from the peer to this host: the Fragment header, then `data`,
/// which starts `offset` eights into the packet.
fn frag6(offset: u16, more: bool, next: u8, data: &[u8]) -> Vec<u8> {
    let word = (offset << 3) | u16::from(more);
    let mut payload = vec![next, 0];
    payload.extend_from_slice(&word.to_be_bytes());
    payload.extend_from_slice(&7u32.to_be_bytes());
    payload.extend_from_slice(data);
    v6(44, PEER6, ME6, &payload)
}

/// The messages IP owes once `p` has arrived from the link, sent as a link
/// multicast or not, and no transport took what IP handed up.
fn answers(ip: &mut Ip<Heap>, p: &[u8], multicast: bool) -> Vec<Vec<u8>> {
    match ip.arrive(
        0,
        ToIp::Packet(IpInput::Ipv6 {
            bytes: p,
            multicast,
        }),
    ) {
        Arrival::Up(up) => ip.refused(0, PairRefusal::Neither(up)),
        Arrival::Held => {
            let up = ip.held().expect("the packet held");
            let kept = ip.held_refused(PairRefusal::Neither(up));
            ip.release(0, Some(kept));
        }
        _ => {}
    }
    let mut out = Vec::new();
    while let Some(header) = ip.prepare(0) {
        let mut message = vec![0u8; header.len];
        ip.emit(0, &mut message);
        out.push(message);
    }
    out
}

/// `sent` is one Parameter Problem, code 1, whose pointer is `pointer`,
/// about the packet `about`.
fn next_header_unrecognized(sent: &[Vec<u8>], pointer: u32, about: &[u8], what: &str) {
    assert_eq!(sent.len(), 1, "messages about {what}");
    let message = &sent[0];
    assert_eq!((message[40], message[41]), (4, 1), "{what}");
    assert_eq!(&message[44..48], &pointer.to_be_bytes(), "{what}");
    assert_eq!(&message[48..], about, "{what}");
}

const AH: u8 = 51;
const ESP: u8 = 50;

/// Headers a node with `IPsec` reads: SPI 256, sequence number 1.
const WHOLE: [(&str, u8, &[u8]); 2] = [
    (
        "an AH",
        AH,
        &[59, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ),
    (
        "an ESP",
        ESP,
        &[0, 0, 1, 0, 0, 0, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9],
    ),
];

/// Authentication Headers RFC 4302 does not allow, of whole eights but for
/// the first.
const MALFORMED_AH: [(&str, u8, &[u8]); 4] = [
    ("an AH cut short", AH, &[59, 2, 0, 0]),
    (
        "an AH longer than the packet",
        AH,
        &[59, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ),
    (
        "an AH of twelve octets",
        AH,
        &[59, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ),
    (
        "an AH of SPI 0",
        AH,
        &[59, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ),
];

/// ESP headers RFC 4303 does not allow, the first cut short.
const MALFORMED_ESP: [(&str, u8, &[u8]); 2] = [
    ("an ESP cut short", ESP, &[0, 0, 1, 0]),
    (
        "an ESP of SPI 0",
        ESP,
        &[0, 0, 0, 0, 0, 0, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9],
    ),
];

/// Each of `headers` after the IPv6 header, and after a Destination Options
/// header.
fn earn_code_1_whole(headers: &[(&str, u8, &[u8])]) {
    for &(what, next, header) in headers {
        let p = v6(next, PEER6, ME6, header);
        next_header_unrecognized(&answers(&mut build(), &p, false), 6, &p, what);
        let mut after = vec![next, 0, 1, 4, 0, 0, 0, 0];
        after.extend_from_slice(header);
        let p = v6(60, PEER6, ME6, &after);
        next_header_unrecognized(&answers(&mut build(), &p, false), 40, &p, what);
    }
}

/// Each of `headers`, then sixteen octets, in two fragments: the message is
/// about the packet they make, which has no Fragment header.
fn earn_code_1_reassembled(headers: &[(&str, u8, &[u8])]) {
    for &(what, next, header) in headers {
        let mut data = header.to_vec();
        data.extend_from_slice(&[0; 16]);
        let mut ip = build();
        assert!(answers(&mut ip, &frag6(0, true, next, &data[..16]), false).is_empty());
        let sent = answers(&mut ip, &frag6(2, false, next, &data[16..]), false);
        next_header_unrecognized(&sent, 6, &v6(next, PEER6, ME6, &data), what);
    }
}

/// RFC 8200 section 4: "If, as a result of processing a header, the
/// destination node is required to proceed to the next header but the Next
/// Header value in the current header is unrecognized by the node, it
/// should discard the packet and send an ICMP Parameter Problem message to
/// the source of the packet, with an ICMP Code value of 1 (\"unrecognized
/// Next Header type encountered\") and the ICMP Pointer field containing
/// the offset of the unrecognized value within the original packet". This
/// node has no `IPsec`: 50 and 51 are values it does not recognize.
#[test]
fn esp_at_a_node_without_ipsec_earns_parameter_problem_code_1() {
    earn_code_1_whole(&WHOLE);
}

#[test]
fn reassembled_ipsec_headers_earn_parameter_problem_code_1() {
    earn_code_1_reassembled(&WHOLE);
}

/// The value is unrecognized whatever follows it: Linux without a handler
/// for 50 or 51 answers in `ip6_protocol_deliver_rcu` and reads no octet of
/// the header.
#[test]
fn a_malformed_ah_earns_parameter_problem_code_1() {
    earn_code_1_whole(&MALFORMED_AH);
}

#[test]
fn a_malformed_esp_earns_parameter_problem_code_1() {
    earn_code_1_whole(&MALFORMED_ESP);
}

/// The last of each. The octets after them would complete the ones cut short,
/// and an AH of a length that is not there, or of twelve octets, makes a first
/// fragment without the whole header chain, which is answered with code 3
/// (RFC 7112 section 5).
#[test]
fn reassembled_malformed_ipsec_headers_earn_parameter_problem_code_1() {
    earn_code_1_reassembled(&MALFORMED_AH[3..]);
    earn_code_1_reassembled(&MALFORMED_ESP[1..]);
}

/// An atomic fragment, then an AH that says 704
/// octets where 24 are left.
#[test]
fn a_malformed_ah_in_an_atomic_fragment_earns_parameter_problem_code_1() {
    let body = [
        0x33, 0x9e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x11, 0xae, 0x00, 0x00, 0x2b, 0x0c, 0x78,
        0x53, 0xf3, 0x74, 0x65, 0x14, 0xc7, 0x66, 0xfd, 0xc3, 0x5a, 0x67, 0x46, 0xdc, 0xf7, 0x4d,
        0x7a, 0x0a,
    ];
    let p = v6(44, PEER6, ME6, &body);
    next_header_unrecognized(&answers(&mut build(), &p, false), 40, &p, "the packet");
}

/// RFC 4443 section 2.4 (e): no error about a packet to a group, sent as a
/// link multicast, from the unspecified address or a group, or that carries
/// an `ICMPv6` error.
#[test]
fn ipsec_headers_no_error_may_answer_earn_none() {
    for (what, next, header) in WHOLE.into_iter().chain(MALFORMED_AH).chain(MALFORMED_ESP) {
        for (source, destination, multicast) in [
            (PEER6, ALL_NODES, false),
            (PEER6, ME6, true),
            (0, ME6, false),
            (ALL_NODES, ME6, false),
        ] {
            let p = v6(next, source, destination, header);
            let sent = answers(&mut build(), &p, multicast);
            assert!(sent.is_empty(), "{what} from {source:x} to {destination:x}");
        }
    }
    let error = [
        58, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    ];
    let p = v6(AH, PEER6, ME6, &error);
    assert!(answers(&mut build(), &p, false).is_empty());
}

/// RFC 4443 section 2.4 (f): "an IPv6 node MUST limit the rate of `ICMPv6`
/// error messages it originates".
#[test]
fn messages_about_ipsec_headers_cut_short_are_rate_limited() {
    for (what, next, header) in [MALFORMED_AH[0], MALFORMED_ESP[0]] {
        let p = v6(next, PEER6, ME6, header);
        let mut ip = build();
        let mut sent = 0;
        for _ in 0..(BURST + 5) {
            sent += answers(&mut ip, &p, false).len() as u64;
        }
        assert_eq!(sent, BURST, "{what}");
    }
}
