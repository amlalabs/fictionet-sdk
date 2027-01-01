//! IPv6 Path MTU Discovery (RFC 8201): a path starts at the link's MTU, a
//! Packet Too Big a transport takes lowers it for its path and never raises
//! it, one below 1280 octets is discarded, echo replies longer than the path's
//! PMTU leave in fragments, and an owed reply that outgrew its path is dropped.
//! IP handles reports about its own Echo Replies.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Holds, Layer, Retry, Sending, Takes};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, Up, Upward};
use fictionet_interface_packets::{AddressUnreachable, IpInput, ToIp, UnreachableReason};
use fictionet_layer_ip::{
    Arenas, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE,
    NO_ROUTE4, NO_ROUTE6, PMTU6_SLOTS, Route4, Route6, Slot, layout,
};
use fictionet_proto_ip::{icmp, ipv6};

/// The Path MTU entry that serves `destination`.
const fn entry_of(destination: u128) -> usize {
    (destination % PMTU6_SLOTS as u128) as usize
}

/// What a transport that took `record` as about a packet it sent hands IP:
/// the path a Fragmentation Needed or Packet Too Big in it reports.
fn report(record: &fictionet_layer_ip::Above<'_>) -> Option<fictionet_interface_datagrams::TooBig> {
    match record {
        Up::Upward(Upward::Error { e, .. }) => e.too_big(),
        _ => None,
    }
}

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<fictionet_layer_ip::Cidr4>;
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

const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const PEER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0003;
const ROUTER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;

fn build() -> Ip<Heap> {
    build_with(Limits::new(1504))
}

fn build_with(limits: Limits) -> Ip<Heap> {
    Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[Cidr6 {
            address: ME6,
            prefix: 64,
        }],
        &[],
        &[],
    )
    .expect("IPv6 at MTU 1500 builds")
}

fn send(destination: u128, payload: u32) -> IpSend<u32, Leading> {
    IpSend {
        source: Address::V6(ME6.to_be_bytes()),
        destination: Address::V6(destination.to_be_bytes()),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Dont,
        options: Leading::NONE,
        payload,
        receiver_limit: None,
        initializing: false,
    }
}

fn fits(ip: &Ip<Heap>, destination: u128, payload: u32) -> bool {
    match ip.host.header_for(&send(destination, payload)) {
        Sending::Now(_) => true,
        Sending::Never(_) => false,
        Sending::Later => panic!("no route lookup is pending"),
    }
}

/// An ICMPv6 message from `source` to this node: `message`, then `data`.
fn icmp6(source: u128, message: icmp::Message, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 48 + data.len()];
    p[48..].copy_from_slice(data);
    let header = icmp::Header {
        checksum: 0,
        message,
    };
    assert!(matches!(icmp::write(&header, &mut p[40..]), Ok(8)));
    assert!(icmp::seal6(source, ME6, &mut p[40..]));
    let outer = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: 58,
        hop_limit: 64,
        source,
        destination: ME6,
    };
    assert!(ipv6::write(&mut p, &outer));
    p
}

/// A Packet Too Big reporting `mtu` about a UDP packet this node sent to
/// `destination`: its fixed header and UDP header quoted.
fn too_big(destination: u128, mtu: u32) -> Vec<u8> {
    too_big_quoting(destination, mtu, 17)
}

/// A Packet Too Big reporting `mtu` about a packet of upper layer `next`
/// this node sent to `destination`.
fn too_big_quoting(destination: u128, mtu: u32, next: u8) -> Vec<u8> {
    let mut quote = vec![0u8; 1452];
    let sent = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: next,
        hop_limit: 64,
        source: ME6,
        destination,
    };
    assert!(ipv6::write(&mut quote, &sent));
    quote[40..42].copy_from_slice(&5000u16.to_be_bytes());
    quote[42..44].copy_from_slice(&5001u16.to_be_bytes());
    quote[44..46].copy_from_slice(&1412u16.to_be_bytes());
    quote.truncate(1232);
    icmp6(ROUTER6, icmp::Message::V6PacketTooBig { mtu }, &quote)
}

fn arrive(ip: &mut Ip<Heap>, now: u64, p: &[u8]) -> bool {
    matches!(
        ip.arrive(
            now,
            ToIp::Packet(IpInput::Ipv6 {
                bytes: p,
                multicast: false,
            })
        ),
        Arrival::Up(_)
    )
}

/// `p` arrives at `now`, and a transport takes what IP hands up as about
/// a packet it sent: IP learns the path a Packet Too Big in it reports.
fn taken(ip: &mut Ip<Heap>, now: u64, p: &[u8]) -> bool {
    let arrival = ip.arrive(
        now,
        ToIp::Packet(IpInput::Ipv6 {
            bytes: p,
            multicast: false,
        }),
    );
    let Arrival::Up(record) = arrival else {
        return false;
    };
    if let Some(t) = report(&record) {
        ip.path_too_big(now, t);
    }
    true
}

#[test]
fn a_path_starts_at_the_link_mtu() {
    let ip = build();
    assert_eq!(ip.host.payload_max.1, 1460);
    assert!(fits(&ip, PEER6, 1452));
    assert!(fits(&ip, PEER6, 1460));
    assert!(!fits(&ip, PEER6, 1461));
}

#[test]
fn packet_too_big_lowers_its_path_only() {
    let mut ip = build();
    assert!(taken(&mut ip, 10, &too_big(PEER6, 1400)));
    assert_eq!(ip.host.payload_max6(PEER6), 1360);
    assert!(fits(&ip, PEER6, 1360));
    assert!(!fits(&ip, PEER6, 1361));
    let other = PEER6 + 1;
    assert_ne!(entry_of(other), entry_of(PEER6));
    assert!(fits(&ip, other, 1460));
    // The same entry holds the least PMTU learned for the paths it serves.
    let shared = PEER6 + PMTU6_SLOTS as u128;
    assert_eq!(entry_of(shared), entry_of(PEER6));
    assert!(!fits(&ip, shared, 1361));
}

#[test]
fn packet_too_big_never_raises_and_below_1280_is_discarded() {
    let mut ip = build();
    assert!(taken(&mut ip, 10, &too_big(PEER6, 1400)));
    // RFC 8201 4: "A node must not increase its estimate of the Path MTU in
    // response to the contents of a Packet Too Big message."
    assert!(taken(&mut ip, 20, &too_big(PEER6, 1450)));
    assert_eq!(ip.host.payload_max6(PEER6), 1360);
    // RFC 8201 4: a report below the minimum link MTU is discarded.
    assert!(!taken(&mut ip, 30, &too_big(PEER6, 1000)));
    assert_eq!(ip.host.payload_max6(PEER6), 1360);
    assert!(taken(&mut ip, 40, &too_big(PEER6, 1280)));
    assert_eq!(ip.host.payload_max6(PEER6), 1240);
    assert_eq!(ip.host.pmtu6_entries()[entry_of(PEER6)].too_big_at, 40);
}

fn echo_request(size: usize) -> Vec<u8> {
    let data: Vec<u8> = (0..size).map(|i| i as u8).collect();
    icmp6(
        PEER6,
        icmp::Message::V6EchoRequest {
            code: 0,
            echo: icmp::Echo {
                identifier: 7,
                sequence: 1,
            },
        },
        &data,
    )
}

/// Echo Replies are not held back by the limit on ICMPv6 errors: twenty
/// requests in one millisecond, twice the errors that may leave at once, are
/// each answered (RFC 4443 section 2.4 (f) limits error messages).
#[test]
fn echo_replies_are_not_rate_limited() {
    let mut ip = build();
    for k in 0..20 {
        let _ = arrive(&mut ip, 10, &echo_request(4));
        let h = ip.prepare(10).unwrap_or_else(|| panic!("no reply {k}"));
        let mut out = vec![0u8; h.len];
        ip.emit(10, &mut out);
        assert_eq!(out[40], 129, "an Echo Reply");
    }
}

#[test]
fn echo_replies_follow_the_path_mtu() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(1400));
    let first = ip.prepare(10).expect("the whole reply is owed");
    assert_eq!(first.len, 1448);
    let mut out = vec![0u8; first.len];
    ip.emit(10, &mut out);
    let first_reply = &out[40..];
    assert!(ip.prepare(10).is_none());
    assert!(taken(&mut ip, 20, &too_big(PEER6, 1400)));
    // RFC 4443 section 4.2: the data "MUST be returned entirely and
    // unmodified", so a reply over the path's PMTU leaves in fragments (RFC
    // 8200 section 4.5), each reply with an Identification of its own.
    let mut identifications = Vec::new();
    for _ in 0..2 {
        let _ = arrive(&mut ip, 30, &echo_request(1400));
        let mut data = Vec::new();
        for (len, field) in [(1400, 1u16), (104, 1352)] {
            assert_eq!(ip.prepare(30).expect("a fragment").len, len);
            let mut out = vec![0u8; len];
            ip.emit(30, &mut out);
            assert_eq!((out[6], out[40]), (44, 58));
            assert_eq!(out[42..44], field.to_be_bytes());
            identifications.push(out[44..48].to_vec());
            data.extend_from_slice(&out[48..]);
        }
        assert!(ip.prepare(30).is_none());
        assert_eq!(data, first_reply);
    }
    assert_eq!(identifications[0], identifications[1]);
    assert_eq!(identifications[2], identifications[3]);
    assert_ne!(identifications[0], identifications[2]);
    let _ = arrive(&mut ip, 40, &echo_request(1352));
    assert_eq!(ip.prepare(40).expect("a reply that fits").len, 1400);
}

#[test]
fn a_packet_too_big_about_an_echo_reply_lowers_its_path_mtu() {
    let mut ip = build();
    let request = echo_request(1400);
    assert!(!arrive(&mut ip, 10, &request));
    let first = ip.prepare(10).expect("the whole Echo Reply");
    assert_eq!(first.len, 1448);
    let mut reply = vec![0; first.len];
    ip.emit(10, &mut reply);
    assert_eq!((reply[6], reply[40]), (58, 129));
    assert!(ip.prepare(10).is_none());

    let report = icmp6(
        ROUTER6,
        icmp::Message::V6PacketTooBig { mtu: 1280 },
        &reply[..1232],
    );
    assert!(!arrive(&mut ip, 20, &report));

    assert!(!arrive(&mut ip, 30, &request));
    let mut data = Vec::new();
    let mut identification = None;
    for (len, field) in [(1280, 1u16), (224, 1232)] {
        let next = ip.prepare(30).expect("an Echo Reply fragment");
        assert_eq!(next.len, len);
        let mut packet = vec![0; len];
        ip.emit(30, &mut packet);
        assert_eq!((packet[6], packet[40]), (44, 58));
        assert_eq!(packet[42..44], field.to_be_bytes());
        let id = [packet[44], packet[45], packet[46], packet[47]];
        assert_eq!(*identification.get_or_insert(id), id);
        data.extend_from_slice(&packet[48..]);
    }
    assert!(ip.prepare(30).is_none());
    assert_eq!(data, reply[40..]);
}

fn echo_reply_quote(source: u128, extension: Option<(u8, [u8; 8])>) -> Vec<u8> {
    let mut reply = echo_request(1400);
    reply[40] = 129;
    assert!(icmp::seal6(source, PEER6, &mut reply[40..]));
    let next_header = if let Some((kind, header)) = extension {
        reply.splice(40..40, header);
        if kind == 44 {
            reply.truncate(1448);
        }
        kind
    } else {
        58
    };
    assert!(ipv6::write(
        &mut reply,
        &ipv6::Outgoing {
            traffic_class: 0,
            flow_label: 0,
            next_header,
            hop_limit: 64,
            source,
            destination: PEER6,
        }
    ));
    reply.truncate(1232);
    reply
}

fn next_echo_length(ip: &mut Ip<Heap>, quote: &[u8]) -> usize {
    let report = icmp6(ROUTER6, icmp::Message::V6PacketTooBig { mtu: 1280 }, quote);
    assert!(!arrive(ip, 20, &report));
    assert!(!arrive(ip, 30, &echo_request(1400)));
    ip.prepare(30).expect("an Echo Reply").len
}

#[test]
fn echo_reply_feedback_uses_the_quoted_source_held_when_the_report_arrives() {
    let mut ip = build();
    let quote = echo_reply_quote(ME6, None);
    assert_eq!(next_echo_length(&mut ip, &quote), 1280, "no reply was sent");
}

#[test]
fn echo_reply_feedback_ignores_a_quoted_source_the_host_gave_up() {
    let mut ip = build();
    let old = ME6 + 10;
    let addresses = [
        Cidr6 {
            address: ME6,
            prefix: 64,
        },
        Cidr6 {
            address: old,
            prefix: 64,
        },
    ];
    ip.configure6(0, &addresses, 0);
    let quote = echo_reply_quote(old, None);
    ip.configure6(10, &addresses[..1], 0);
    assert_eq!(next_echo_length(&mut ip, &quote), 1448);
}

#[test]
fn echo_reply_feedback_takes_a_quote_of_the_first_fragment() {
    let mut ip = build();
    let quote = echo_reply_quote(ME6, Some((44, [58, 0, 0, 1, 0, 0, 0, 7])));
    assert_eq!(next_echo_length(&mut ip, &quote), 1280);
}

#[test]
fn a_reassembled_report_about_an_echo_reply_lowers_the_path_on_completion() {
    let mut ip = build();
    let quote = echo_reply_quote(ME6, None);
    let report = icmp6(
        ROUTER6,
        icmp::Message::V6PacketTooBig { mtu: 1280 },
        &quote[..1232],
    );
    let [first, last] = fragments(&report);
    assert!(!arrive(&mut ip, 10, &first));
    assert_eq!(ip.host.payload_max6(PEER6), 1460);
    assert!(!arrive(&mut ip, 20, &last));
    assert!(ip.held().is_none());
    assert_eq!(ip.host.payload_max6(PEER6), 1240);
}

#[test]
fn echo_reply_feedback_needs_the_whole_header_and_the_minimum_mtu() {
    let mut ip = build();
    let quote = echo_reply_quote(ME6, None);
    for (mtu, len) in [(1279, 48), (1280, 47)] {
        let report = icmp6(
            ROUTER6,
            icmp::Message::V6PacketTooBig { mtu },
            &quote[..len],
        );
        assert!(!arrive(&mut ip, 10, &report));
        assert_eq!(ip.host.payload_max6(PEER6), 1460);
    }
}

#[test]
fn echo_reply_feedback_ignores_other_headers_and_noninitial_fragments() {
    for (kind, header) in [
        (60, [58, 0, 0, 0, 0, 0, 0, 0]),
        (44, [58, 0, 0, 8, 0, 0, 0, 7]),
    ] {
        let mut ip = build();
        let quote = echo_reply_quote(ME6, Some((kind, header)));
        assert_eq!(
            next_echo_length(&mut ip, &quote),
            1448,
            "{kind}, {header:?}"
        );
    }
}

/// What is left of a reply in fragments keeps its place in the queue: the
/// message behind it leaves after its last fragment, and the ones to a next
/// hop that does not resolve are dropped with what is left of them.
#[test]
fn a_reply_in_fragments_keeps_its_place() {
    let mut ip = build();
    assert!(taken(&mut ip, 10, &too_big(PEER6, 1400)));
    let _ = arrive(&mut ip, 20, &echo_request(1400));
    let _ = arrive(&mut ip, 20, &echo_request(4));
    let mut lengths = Vec::new();
    while let Some(h) = ip.prepare(20) {
        lengths.push(h.len);
        ip.emit(20, &mut vec![0u8; h.len]);
    }
    assert_eq!(lengths, [1400, 104, 52]);
    let _ = arrive(&mut ip, 30, &echo_request(1400));
    ip.emit(30, &mut [0u8; 1400]);
    assert_eq!(ip.prepare(30).expect("the last fragment").len, 104);
    ip.host.icmp.drop_to(Address::V6(PEER6.to_be_bytes()));
    assert!(ip.prepare(30).is_none());
}

#[test]
fn an_owed_reply_that_outgrew_its_path_is_dropped() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(1400));
    assert!(taken(&mut ip, 20, &too_big(PEER6, 1300)));
    assert!(ip.prepare(30).is_none());
    assert_eq!(ip.host.icmp.len, 0);
    // The drop happened at 30: the clock follows it.
    assert_eq!(ip.host.now, 30);
}

/// A reply in fragments of which one no longer fits the path is dropped whole,
/// the shorter last fragment with it: no receiver can put the rest together.
#[test]
fn a_reply_in_fragments_that_outgrew_its_path_is_dropped_whole() {
    for sent in [0, 1] {
        let mut ip = build();
        assert!(taken(&mut ip, 10, &too_big(PEER6, 1400)));
        let _ = arrive(&mut ip, 20, &echo_request(1400));
        for _ in 0..sent {
            ip.emit(20, &mut [0u8; 1400]);
        }
        assert!(taken(&mut ip, 20, &too_big(PEER6, 1300)));
        let left = ip.prepare(30).map(|h| h.len);
        assert_eq!(left, (sent == 1).then_some(104), "{sent} sent");
    }
}

#[test]
fn packet_too_big_quoting_other_icmp_changes_no_path() {
    let mut ip = build();
    // The quoted message is not an Echo Reply.
    assert!(!taken(&mut ip, 10, &too_big_quoting(PEER6, 1400, 58)));
    assert_eq!(ip.host.payload_max6(PEER6), 1460);
}

#[test]
fn an_arrival_left_for_a_full_queue_first_drops_what_outgrew_its_path() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(1400));
    assert!(taken(&mut ip, 20, &too_big(PEER6, 1300)));
    for _ in 1..ip.host.icmp.most {
        let _ = arrive(&mut ip, 30, &echo_request(1200));
    }
    assert_eq!(ip.host.icmp.len, ip.host.icmp.most);
    // The queue is full, but its head outgrew its path: it is dropped, and
    // the new request is answered.
    let _ = arrive(&mut ip, 40, &echo_request(1000));
    assert_eq!(ip.host.icmp.len, ip.host.icmp.most);
    assert_eq!(
        ip.prepare(50).expect("the 1200-octet echo's reply").len,
        1248
    );
}

#[test]
fn an_arrival_left_for_a_full_queue_reads_the_paths_at_its_own_time() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(1400));
    for _ in 1..ip.host.icmp.most {
        let _ = arrive(&mut ip, 15, &echo_request(1400));
    }
    assert_eq!(ip.host.icmp.len, ip.host.icmp.most);
    // A transport reports a path of 1300 octets: all owed replies (1448
    // octets) are over it while the estimate holds.
    let learned_at = 20;
    ip.path_too_big(
        learned_at,
        fictionet_interface_datagrams::TooBig {
            destination: Address::V6(PEER6.to_be_bytes()),
            mtu: 1300,
            quoted: (0, 0),
        },
    );
    let clock = ip.host.now;
    assert_eq!(ip.host.payload_max6(PEER6), 1260);
    // An ICMPv6 arrival once the estimate has expired: settled at the
    // arrival's time, all replies fit the link again, nothing is dropped,
    // the queue stays full and the arrival is left for later. The host clock
    // does not move, and at it the estimate still holds.
    let later = learned_at + fictionet_layer_ip::PATH_MTU_EXPIRY_MS;
    assert!(!arrive(&mut ip, later, &echo_request(1000)));
    assert_eq!(ip.host.icmp.len, ip.host.icmp.most);
    assert_eq!(ip.host.now, clock);
    assert_eq!(ip.host.payload_max6(PEER6), 1260);
    // `prepare` at that time answers the head reply.
    assert_eq!(ip.prepare(later).expect("the first reply").len, 1448);
}

/// `p`, an IPv6 packet with no extension header, sent as two fragments
/// (RFC 8200 4.5): the first 1000 octets of its payload, then the rest.
fn fragments(p: &[u8]) -> [Vec<u8>; 2] {
    let piece = |offset: usize, more: bool, data: &[u8]| {
        let mut f = p[..40].to_vec();
        f[4..6].copy_from_slice(&((8 + data.len()) as u16).to_be_bytes());
        f[6] = 44;
        f.extend_from_slice(&[p[6], 0]);
        let word = ((offset / 8) as u16) << 3 | u16::from(more);
        f.extend_from_slice(&word.to_be_bytes());
        f.extend_from_slice(&9u32.to_be_bytes());
        f.extend_from_slice(data);
        f
    };
    [piece(0, true, &p[40..1040]), piece(1000, false, &p[1040..])]
}

/// A Packet Too Big reporting `mtu` about a UDP packet sent to `PEER6`,
/// arriving in two fragments at `now`: the layer holds it, reassembled.
fn hold_too_big(ip: &mut Ip<Heap>, now: u64, mtu: u32) {
    let [first, last] = fragments(&too_big(PEER6, mtu));
    for (f, done) in [(first, true), (last, false)] {
        let a = ip.arrive(
            now,
            ToIp::Packet(IpInput::Ipv6 {
                bytes: &f,
                multicast: false,
            }),
        );
        if done {
            assert!(matches!(a, Arrival::Done));
        } else {
            assert!(matches!(a, Arrival::Held));
        }
    }
}

#[test]
fn a_held_packet_too_big_no_transport_took_changes_no_path() {
    let mut ip = build();
    hold_too_big(&mut ip, 20, 1400);
    ip.release(20, None);
    assert_eq!(ip.host.payload_max6(PEER6), 1460);
}

#[test]
fn a_held_packet_too_big_that_is_taken_lowers_its_path() {
    let mut ip = build();
    hold_too_big(&mut ip, 20, 1400);
    assert!(ip.held().is_some(), "an error for the transport it quotes");
    let report = ip.held().and_then(|r| report(&r)).unwrap();
    ip.path_too_big(20, report);
    ip.release(20, None);
    assert_eq!(ip.host.pmtu6_entries()[entry_of(PEER6)].too_big_at, 20);
    assert_eq!(ip.host.payload_max6(PEER6), 1360);
    assert!(!fits(&ip, PEER6, 1361));
}

/// The link's parameters handed up, as the link hands them after a Router
/// Advertisement.
fn parameters(ip: &mut Ip<Heap>, now: u64, link_mtu: u32, cur_hop_limit: u8) {
    let _ = ip.arrive(
        now,
        ToIp::Parameters(fictionet_interface_packets::LinkParameters {
            link_mtu,
            cur_hop_limit,
            router: 0,
        }),
    );
}

#[test]
fn the_link_mtu_handed_up_is_the_one_used() {
    // RFC 4861 6.3.4: "hosts SHOULD copy the option's value into LinkMTU".
    // The link hands it up and IP uses the last one handed up: no packet
    // over the link's MTU.
    let mut ip = build();
    parameters(&mut ip, 10, 1280, 0);
    assert!(fits(&ip, PEER6, 1240));
    assert!(!fits(&ip, PEER6, 1241));
    // Below the minimum link MTU, it changes nothing.
    parameters(&mut ip, 20, 1000, 0);
    assert!(fits(&ip, PEER6, 1240));
    assert!(!fits(&ip, PEER6, 1241));
    // The link's MTU rises again: so does the path's.
    parameters(&mut ip, 30, 1500, 0);
    assert!(fits(&ip, PEER6, 1460));
}

#[test]
fn path_mtu_buckets_use_the_selected_capacity() {
    let mut limits = Limits::new(1504);
    limits.path_mtu_entries = (2, 2);
    let mut ip = build_with(limits);
    assert!(taken(&mut ip, 10, &too_big(PEER6, 1400)));
    assert!(fits(&ip, PEER6 + 1, 1460));
    assert!(fits(&ip, PEER6 + 2, 1360));
    assert!(!fits(&ip, PEER6 + 2, 1361));

    limits.path_mtu_entries = (0, 0);
    let mut without_cache = build_with(limits);
    assert!(taken(&mut without_cache, 10, &too_big(PEER6, 1400)));
    assert!(fits(&without_cache, PEER6, 1460));
}

/// `Machines.Calls.NoHangs` (`crates/base/core/verification/proofs/LayerNoHangs.lean`):
/// an echo reply owed, the layer below answering "later" each time
/// `prepare` offers it. A message deferred at a time is not offered again
/// at that time.
#[test]
fn an_owed_reply_the_layer_below_defers_is_not_offered_again_at_that_time() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(100));
    let mut silent = 0;
    for _ in 0..10_000 {
        let Some(_) = ip.prepare(10) else { break };
        ip.deferred(10);
        silent += 1;
    }
    println!(
        "ip at now=10: {silent} silent prepare/deferred steps in a row; wake {}",
        ip.wake()
    );
    assert!(
        silent < 10_000,
        "IP offers a deferred message again at the same time for ever"
    );
}

/// An ICMP message the layer below answers "later" for (`deferred`) is not
/// offered again at the same time; IP asks to be polled at the next time
/// and offers it then.
#[test]
fn an_owed_reply_the_layer_below_defers_waits_until_time_moves() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(100));
    assert!(ip.prepare(10).is_some(), "the echo reply is owed");
    ip.deferred(10);
    assert!(ip.prepare(10).is_none(), "not offered again at 10");
    assert_eq!(ip.wake(), 11, "polled again at the next time");
    assert!(ip.prepare(11).is_some(), "offered again at 11");
}

/// The deferral is keyed on the clock of the call that deferred, not on the
/// last time IP acted at: a reply owed since 10 and deferred at 20 waits
/// until 21.
#[test]
fn a_deferral_at_a_later_call_waits_until_the_time_after_that_call() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(100));
    assert!(ip.prepare(20).is_some(), "the echo reply is owed");
    ip.deferred(20);
    assert!(ip.prepare(20).is_none(), "not offered again at 20");
    assert_eq!(ip.wake(), 21, "polled again at the time after 20");
    assert!(ip.prepare(21).is_some(), "offered again at 21");
}

/// A reply put off until 1000 is dropped when its hop does not resolve, and
/// its wait ends with it: the next reply to that hop is offered at once.
#[test]
fn a_reply_put_off_and_dropped_takes_its_wait_with_it() {
    let mut ip = build();
    let _ = arrive(&mut ip, 10, &echo_request(100));
    let next_hop = ip.prepare(10).expect("owed").requested.next_hop;
    ip.deferred_for(10, Retry::At(1000));
    assert!(matches!(
        ip.arrive(20, unreachable(next_hop)),
        Arrival::Done
    ));
    assert_eq!(ip.host.icmp.len, 0, "dropped with its hop");
    let _ = arrive(&mut ip, 30, &echo_request(100));
    assert_eq!(ip.wake(), 0);
    assert!(ip.prepare(30).is_some());
}

/// A reply put off until 1000 waits on when another hop does not resolve,
/// unless the layer below says it may go.
#[test]
fn a_reply_put_off_waits_on_when_another_hop_does_not_resolve() {
    for told in [false, true] {
        let mut ip = build();
        let _ = arrive(&mut ip, 10, &echo_request(100));
        let next_hop = ip.prepare(10).expect("owed").requested.next_hop;
        ip.deferred_for(10, Retry::At(1000));
        let other = Address::V6(ME6.to_be_bytes());
        assert_ne!(next_hop, other);
        assert!(matches!(ip.arrive(20, unreachable(other)), Arrival::Done));
        assert_eq!(ip.host.icmp.len, 1, "still owed");
        assert!(ip.prepare(30).is_none());
        assert_eq!(ip.wake(), 1000);
        if told {
            ip.unblocked();
            assert!(ip.prepare(30).is_some());
        } else {
            assert!(ip.prepare(999).is_none());
            assert!(ip.prepare(1000).is_some());
        }
    }
}

/// The link's report that `next_hop` does not resolve.
const fn unreachable(next_hop: Address) -> ToIp<&'static [u8]> {
    ToIp::Unreachable(AddressUnreachable {
        next_hop,
        reason: UnreachableReason::NoAnswer,
        packet: &[],
    })
}

/// An Echo Request with a code other than 0 (RFC 4443 4.1 gives 0 and says
/// nothing of another) is answered, as Linux answers it. The Echo Reply has
/// code 0 (RFC 4443 4.2).
#[test]
fn an_echo_request_of_code_1_is_answered() {
    let mut ip = build();
    let mut p = echo_request(4);
    p[41] = 1;
    p[42..44].fill(0);
    assert!(icmp::seal6(PEER6, ME6, &mut p[40..]));
    let _ = arrive(&mut ip, 10, &p);
    let h = ip.prepare(10).expect("a reply is owed");
    let mut out = vec![0u8; h.len];
    ip.emit(10, &mut out);
    assert_eq!((out[40], out[41]), (129, 0));
}

/// The same Echo Request in two fragments is answered too.
#[test]
fn a_reassembled_echo_request_of_code_1_is_answered() {
    let mut ip = build();
    let mut p = echo_request(1200);
    p[41] = 1;
    p[42..44].fill(0);
    assert!(icmp::seal6(PEER6, ME6, &mut p[40..]));
    for f in fragments(&p) {
        let _ = arrive(&mut ip, 10, &f);
    }
    let h = ip.prepare(10).expect("a reply is owed");
    let mut out = vec![0u8; h.len];
    ip.emit(10, &mut out);
    assert_eq!((out[40], out[41]), (129, 0));
}

/// The layer with one place for a message it owes: an Echo Reply takes it at
/// 10, and the layer below answers "later" for it then.
fn full() -> Ip<Heap> {
    let mut limits = Limits::new(1504);
    limits.messages = 1 + limits.slots;
    let mut ip = build_with(limits);
    let _ = arrive(&mut ip, 10, &echo_request(4));
    assert!(ip.prepare(10).is_some(), "the echo reply is owed");
    ip.deferred(10);
    assert_eq!(ip.wake(), 11, "polled again at the next time");
    ip
}

/// An Echo Request waits for a place, and time does not move for it.
#[test]
fn an_echo_request_waits_while_no_place_is_free() {
    let mut ip = full();
    let _ = arrive(&mut ip, 20, &echo_request(8));
    assert_eq!(ip.wake(), 11);
}

/// An `ICMPv6` message whose checksum does not verify (RFC 4443 2.3), or that
/// ends before its fixed octets, is dropped at once, whatever its type octet:
/// time moves as for any other packet, a free place or none.
#[test]
fn a_damaged_echo_request_is_dropped_while_no_place_is_free() {
    for kind in [129, 128] {
        let mut wrong = echo_request(4);
        wrong[40] = kind;
        wrong[42] ^= 0x55;
        let mut short = echo_request(4);
        short.truncate(44);
        short[4..6].copy_from_slice(&4u16.to_be_bytes());
        short[40..].copy_from_slice(&[kind, 0, 0, 0]);
        let sum = icmp::checksum6(PEER6, ME6, &short[40..]);
        short[42..44].copy_from_slice(&sum.to_be_bytes());
        for (name, p) in [("short", short), ("checksum", wrong)] {
            let mut ip = full();
            let _ = arrive(&mut ip, 20, &p);
            assert_eq!(ip.wake(), 0, "type {kind}, {name}: the time is 20 now");
        }
    }
}

/// The same for one that comes in fragments.
#[test]
fn a_damaged_echo_request_in_fragments_is_dropped_while_no_place_is_free() {
    for kind in [129, 128] {
        let mut wrong = echo_request(1400);
        wrong[40] = kind;
        wrong[42] ^= 0x55;
        let mut ip = full();
        for f in fragments(&wrong) {
            let _ = arrive(&mut ip, 20, &f);
        }
        assert_eq!(ip.wake(), 0, "type {kind}: the time is 20 now");
        assert!(ip.held().is_none());
    }
}
