//! Property tests. Packets are built and frames are read by an independent
//! implementation (etherparse); each test checks a relation the spec states
//! over many random inputs, never a fixed output.

use std::rc::Rc;
use std::vec::Vec;

use etherparse::{
    Icmpv4Slice, Icmpv4Type, Icmpv6Slice, Icmpv6Type, IpFragOffset, IpNumber, Ipv4Header,
    Ipv4Slice, Ipv6Header, PacketBuilder,
};

use crate::engine::{
    delivered_storage, frame_storage, outgoing_storage, output_storage, slot_storage,
};
use crate::{
    Address, Buffer, Config, Held, Ip, LinkCast, List, Local4, Message, Output, Send, Set256,
};

#[derive(Clone, Debug)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Buffer for Buf {
    fn copy_of(bytes: &[u8]) -> Self {
        Buf(Rc::from(bytes))
    }
}

type Engine = Ip<Buf, 64, 8, 64, 256>;

/// xorshift64*: the tests' random source, seeded per test.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// `base` plus up to `spread` random octets.
    fn sized(&mut self, base: usize, spread: u64) -> Vec<u8> {
        let n = base + self.below(spread) as usize;
        self.bytes(n)
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

const HOST4: [u8; 4] = [192, 0, 2, 1];
const GATEWAY4: [u8; 4] = [192, 0, 2, 254];
const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

fn config() -> Config {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: u32::from_be_bytes(HOST4),
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut gateways4 = List::<u32>::EMPTY;
    gateways4.items[0] = u32::from_be_bytes(GATEWAY4);
    gateways4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = u128::from_be_bytes(HOST6);
    own6.len = 1;
    let upper = Set256::EMPTY.with(6).with(17);
    Config {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6: List {
            items: [crate::Prefix6 {
                prefix: u128::from_be_bytes(HOST6),
                bits: 64,
            }; crate::ADDRESSES],
            len: 1,
        },
        gateways4,
        gateways6: List::<u128>::EMPTY,
        upper4: upper,
        upper6: upper,
        known_option6: Set256::EMPTY,
        mtu4: 1500,
        mtu6: 1500,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 30000,
        slots: 8,
        mdl_beyond_minute: 60000,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 10,
        error_burst: 4,
        probe_interval: 600000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: Some(600000),
        state_budget: 1 << 30,
    }
}

fn engine() -> Engine {
    match Engine::new(config(), 0) {
        Some(e) => e,
        None => panic!("a valid configuration is refused"),
    }
}

fn buf(bytes: Vec<u8>) -> Buf {
    Buf(Rc::from(bytes))
}

/// The storage the spec counts for everything the engine holds, summed
/// afresh from its contents.
fn recount(e: &mut Engine) -> u64 {
    let mut total = 0;
    for i in 0..e.delivered.len() {
        total += delivered_storage(e.delivered.get(i).unwrap());
    }
    for i in 0..e.slots.len() {
        total += slot_storage(e.slots.get(i).unwrap());
    }
    for i in 0..e.icmp.len() {
        total += 1 + outgoing_storage(e.icmp.get(i).unwrap());
    }
    for i in 0..e.recent.len() {
        total += 1 + e.recent.get(i).unwrap().key.storage();
    }
    for i in 0..e.sent.len() {
        total += 1 + frame_storage(&e.sent.get(i).unwrap().frame);
    }
    for i in 0..e.paths.len() {
        let p = e.paths.get(i).unwrap();
        total += 1 + p.source.octets() + p.destination.octets();
    }
    for i in 0..e.routes.len() {
        let r = e.routes.get(i).unwrap();
        total += 1 + r.destination.octets() + r.gateway.octets();
    }
    for i in 0..e.failed.len() {
        total += 1 + e.failed.get(i).unwrap().octets();
    }
    // The two queues without a peek: take every item and put it back.
    let mut outputs = Vec::new();
    while let Some(o) = e.received.pop() {
        total += 1 + output_storage(&o);
        outputs.push(o);
    }
    for o in outputs {
        assert!(e.received.push(o).is_ok());
    }
    let mut frames = Vec::new();
    while let Some(f) = e.transmitted.pop() {
        total += 1 + frame_storage(&f);
        frames.push(f);
    }
    for f in frames {
        assert!(e.transmitted.push(f).is_ok());
    }
    total
}

fn ipv4_datagram(rng: &mut Rng, source: [u8; 4], protocol: IpNumber, payload: &[u8]) -> Vec<u8> {
    let mut header = Ipv4Header::new(
        payload.len() as u16,
        1 + rng.below(255) as u8,
        protocol,
        source,
        HOST4,
    )
    .unwrap();
    header.identification = rng.next() as u16;
    let mut out = Vec::new();
    header.write(&mut out).unwrap();
    out.extend_from_slice(payload);
    out
}

fn remote4(rng: &mut Rng) -> [u8; 4] {
    [198, 51, 100, 1 + rng.below(250) as u8]
}

/// The one's-complement sum check of RFC 1071, written independently of the
/// engine's checksum.
fn sums_to_ones(chunks: &[&[u8]]) -> bool {
    let mut all = Vec::new();
    for c in chunks {
        all.extend_from_slice(c);
    }
    if all.len() % 2 == 1 {
        all.push(0);
    }
    let mut sum: u32 = 0;
    for w in all.chunks(2) {
        sum += u32::from(u16::from_be_bytes([w[0], w[1]]));
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum == 0xffff
}

fn frame_bytes(f: &crate::Frame<Buf>) -> Vec<u8> {
    let mut out = f.head[..f.head_len as usize].to_vec();
    out.extend_from_slice(f.body.bytes());
    out
}

#[test]
fn a_well_formed_datagram_is_delivered_whole() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let mut e = engine();
    for _ in 0..300 {
        let payload = rng.sized(0, 1400);
        let protocol = if rng.below(2) == 0 {
            IpNumber::TCP
        } else {
            IpNumber::UDP
        };
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, protocol, &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        match e.take_received() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(d.payload.bytes(), &payload[..]);
                assert_eq!(d.header.bytes(), &packet[..20]);
                assert_eq!(d.invoking.bytes(), &packet[..]);
                assert!(d.source.same(&Address::V4(u32::from_be_bytes(source))));
                assert!(d.reportable);
                assert!(e.take_received().is_none());
                // The context stays until the transport releases it.
                assert!(e.delivered_at(handle).is_some());
                assert!(e.step(Message::ReleaseDelivery(handle)));
                assert!(e.delivered_at(handle).is_none());
            }
            _ => panic!("no delivery"),
        }
        assert_eq!(recount(&mut e), e.storage());
    }
    assert_eq!(e.storage(), 0);
}

#[test]
fn a_damaged_header_is_discarded_and_changes_nothing() {
    let mut rng = Rng(0x0bad_cafe_f00d_0001);
    let mut e = engine();
    for _ in 0..300 {
        let payload = rng.sized(0, 200);
        let source = remote4(&mut rng);
        let mut packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
        // A single flipped bit always changes the one's-complement sum.
        let bit = rng.below(160);
        packet[(bit / 8) as usize] ^= 1 << (bit % 8);
        let before = e.storage();
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert!(e.take_received().is_none());
        assert_eq!(e.storage(), before);
    }
    // A datagram longer than what arrived.
    let source = remote4(&mut rng);
    let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &[1, 2, 3, 4]);
    assert!(e.step(Message::Packet4(
        buf(packet[..22].to_vec()),
        LinkCast::Unicast
    )));
    assert!(e.take_received().is_none());
}

/// The fragments of `payload`, cut at random multiples of eight.
fn fragments(rng: &mut Rng, id: u16, source: [u8; 4], payload: &[u8]) -> Vec<Vec<u8>> {
    let mut cuts = std::vec![0usize];
    let mut at = 0;
    while at < payload.len() {
        let step = 8 * (1 + rng.below(40) as usize);
        at = (at + step).min(payload.len());
        cuts.push(at);
    }
    let mut out = Vec::new();
    for w in cuts.windows(2) {
        let part = &payload[w[0]..w[1]];
        let mut header =
            Ipv4Header::new(part.len() as u16, 64, IpNumber::UDP, source, HOST4).unwrap();
        header.identification = id;
        header.more_fragments = w[1] < payload.len();
        header.fragment_offset = IpFragOffset::try_new((w[0] / 8) as u16).unwrap();
        let mut packet = Vec::new();
        header.write(&mut packet).unwrap();
        packet.extend_from_slice(part);
        out.push(packet);
    }
    out
}

#[test]
fn fragments_in_any_order_reassemble_to_the_original() {
    let mut rng = Rng(0x5eed_0000_0000_0042);
    let mut e = engine();
    for round in 0..120 {
        let payload = rng.sized(9, 4000);
        let source = remote4(&mut rng);
        let mut parts = fragments(&mut rng, round as u16, source, &payload);
        if parts.len() < 2 {
            continue;
        }
        // Shuffle, and repeat one fragment before the last arrives:
        // duplicates and overlaps are allowed. (A copy arriving after the
        // datagram is complete starts a new reassembly, as the spec allows.)
        for i in (1..parts.len()).rev() {
            let j = rng.below(i as u64 + 1) as usize;
            parts.swap(i, j);
        }
        let last = parts.len() - 1;
        let again = parts[rng.below(last as u64) as usize].clone();
        parts.insert(last, again);
        let mut delivered = Vec::new();
        for p in parts {
            assert!(e.step(Message::Packet4(buf(p), LinkCast::Unicast)));
            assert_eq!(recount(&mut e), e.storage());
            while let Some(o) = e.take_received() {
                delivered.push(o);
            }
        }
        // Exactly one datagram, equal to the original, and nothing held for it.
        assert_eq!(delivered.len(), 1);
        match delivered.pop() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(d.payload.bytes(), &payload[..]);
                let h = d.header.bytes();
                assert_eq!(
                    usize::from(u16::from_be_bytes([h[2], h[3]])),
                    20 + payload.len()
                );
                assert_eq!(h[6] & 0x3f, 0);
                assert_eq!(h[7], 0);
                assert!(e.step(Message::ReleaseDelivery(handle)));
            }
            _ => panic!("no delivery"),
        }
        assert!(e.slots.is_empty());
    }
    assert_eq!(e.storage(), 0);
}

#[test]
fn an_unfinished_datagram_expires_with_time_exceeded() {
    let mut rng = Rng(0x7177_0000_0000_0003);
    for _ in 0..40 {
        let mut e = engine();
        let payload = rng.sized(100, 1000);
        let source = remote4(&mut rng);
        let parts = fragments(&mut rng, 7, source, &payload);
        if parts.len() < 2 {
            continue;
        }
        assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
        assert_eq!(e.slots.len(), 1);
        // Before the timeout it stays; at the timeout it goes.
        assert!(e.step(Message::Tick(29_999)));
        assert_eq!(e.slots.len(), 1);
        assert!(e.step(Message::Tick(30_000)));
        assert!(e.slots.is_empty());
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().destination(), source);
        assert_eq!(ip.header().source(), HOST4);
        assert_eq!(
            ip.header().header_checksum(),
            ip.header().to_header().calc_header_checksum()
        );
        let icmp = Icmpv4Slice::from_slice(ip.payload().payload).unwrap();
        assert!(sums_to_ones(&[ip.payload().payload]));
        assert!(matches!(icmp.icmp_type(), Icmpv4Type::TimeExceeded(_)));
        // The quote starts with the offset-zero fragment's header.
        assert_eq!(&icmp.payload()[..20], &parts[0][..20]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn a_send_goes_out_as_the_spec_describes() {
    let mut rng = Rng(0x5e4d_0000_0000_0005);
    let mut e = engine();
    for _ in 0..300 {
        let payload = rng.sized(0, 1400);
        let on_link = rng.below(2) == 0;
        let destination = if on_link {
            [192, 0, 2, 2 + rng.below(250) as u8]
        } else {
            remote4(&mut rng)
        };
        let dont_fragment = rng.below(2) == 0;
        let tos = rng.next() as u8;
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes(destination)),
            protocol: 17,
            tos,
            hop_limit: None,
            dont_fragment,
            payload: Held {
                buf: buf(payload.clone()),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: payload.len(),
                },
            },
            receiver_limit: None,
            initializing: false,
        };
        // Off-link sends are at most 576 octets without Path MTU discovery.
        let fits = on_link || 20 + payload.len() <= 576;
        assert!(e.step(Message::Send(request)));
        if !fits {
            assert!(matches!(e.take_received(), Some(Output::Refused(_))));
            continue;
        }
        let frame = e.take_transmitted().unwrap();
        let hop = if on_link { destination } else { GATEWAY4 };
        assert!(frame.next_hop.same(&Address::V4(u32::from_be_bytes(hop))));
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        let h = ip.header();
        assert_eq!(h.ihl(), 5);
        assert_eq!(usize::from(h.total_len()), bytes.len());
        assert_eq!(h.ttl(), 64);
        assert_eq!(h.protocol(), IpNumber::UDP);
        assert_eq!(h.source(), HOST4);
        assert_eq!(h.destination(), destination);
        assert_eq!(h.dont_fragment(), dont_fragment);
        assert!(!h.more_fragments());
        assert_eq!(bytes[1], tos);
        assert_eq!(h.header_checksum(), h.to_header().calc_header_checksum());
        assert_eq!(ip.payload().payload, &payload[..]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn non_atomic_sends_never_repeat_an_identification_within_its_lifetime() {
    // An engine with a 1024-entry history is larger than a test thread's stack.
    let run = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(fresh_identifications)
        .unwrap();
    run.join().unwrap();
}

fn fresh_identifications() {
    let mut rng = Rng(0x1d1d_0000_0000_0006);
    let mut e: Ip<Buf, 64, 8, 64, 1024> = Ip::new(config(), 0).unwrap();
    let mut seen = std::collections::HashSet::new();
    for _ in 0..800 {
        let payload = rng.sized(1, 100);
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes([192, 0, 2, 9])),
            protocol: 17,
            tos: 0,
            hop_limit: Some(9),
            dont_fragment: false,
            payload: Held {
                buf: buf(payload.clone()),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: payload.len(),
                },
            },
            receiver_limit: None,
            initializing: false,
        };
        assert!(e.step(Message::Send(request)));
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert!(seen.insert(ip.header().identification()));
    }
}

#[test]
fn an_echo_request_is_answered_with_its_data() {
    let mut rng = Rng(0xec40_0000_0000_0007);
    let mut e = engine();
    for _ in 0..200 {
        let id = rng.next() as u16;
        let seq = rng.next() as u16;
        let data = rng.sized(0, 1000);
        let source = [192, 0, 2, 2 + rng.below(250) as u8];
        let mut packet = Vec::new();
        PacketBuilder::ipv4(source, HOST4, 64)
            .icmpv4_echo_request(id, seq)
            .write(&mut packet, &data)
            .unwrap();
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().source(), HOST4);
        assert_eq!(ip.header().destination(), source);
        let icmp = Icmpv4Slice::from_slice(ip.payload().payload).unwrap();
        assert!(sums_to_ones(&[ip.payload().payload]));
        match icmp.icmp_type() {
            Icmpv4Type::EchoReply(echo) => {
                assert_eq!(echo.id, id);
                assert_eq!(echo.seq, seq);
            }
            _ => panic!("not an echo reply"),
        }
        assert_eq!(icmp.payload(), &data[..]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

fn ipv6_packet(source: [u8; 16], next: IpNumber, payload: &[u8]) -> Vec<u8> {
    let header = Ipv6Header {
        traffic_class: 0,
        flow_label: Default::default(),
        payload_length: payload.len() as u16,
        next_header: next,
        hop_limit: 64,
        source,
        destination: HOST6,
    };
    let mut out = Vec::new();
    header.write(&mut out).unwrap();
    out.extend_from_slice(payload);
    out
}

#[test]
fn ipv6_delivers_and_answers_echo() {
    let mut rng = Rng(0x6666_0000_0000_0008);
    let mut e = engine();
    for _ in 0..200 {
        let mut source = HOST6;
        source[15] = 2 + rng.below(200) as u8;
        let payload = rng.sized(0, 1200);
        let packet = ipv6_packet(source, IpNumber::UDP, &payload);
        assert!(e.step(Message::Packet6(buf(packet), false)));
        match e.take_received() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(d.payload.bytes(), &payload[..]);
                assert!(e.step(Message::ReleaseDelivery(handle)));
            }
            _ => panic!("no delivery"),
        }
        let id = rng.next() as u16;
        let seq = rng.next() as u16;
        let mut packet = Vec::new();
        PacketBuilder::ipv6(source, HOST6, 64)
            .icmpv6_echo_request(id, seq)
            .write(&mut packet, &payload)
            .unwrap();
        assert!(e.step(Message::Packet6(buf(packet), false)));
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let icmp = Icmpv6Slice::from_slice(&bytes[40..]).unwrap();
        assert!(icmp.is_checksum_valid(HOST6, source));
        match icmp.icmp_type() {
            Icmpv6Type::EchoReply(echo) => {
                assert_eq!(echo.id, id);
                assert_eq!(echo.seq, seq);
            }
            _ => panic!("not an echo reply"),
        }
        assert_eq!(icmp.payload(), &payload[..]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn ipv6_errors_are_rate_limited() {
    let mut rng = Rng(0x7a7e_0000_0000_0009);
    let mut e = engine();
    let mut sent = 0u64;
    let mut now = 0u64;
    for _ in 0..400 {
        let mut source = HOST6;
        source[15] = 2 + rng.below(200) as u8;
        // Next Header 253 is no protocol of this host: Parameter Problem.
        let packet = ipv6_packet(source, IpNumber(253), &rng.bytes(16));
        assert!(e.step(Message::Packet6(buf(packet), false)));
        while e.emit_icmp() {
            sent += 1;
            assert!(e.take_transmitted().is_some());
        }
        if rng.below(10) == 0 {
            now += rng.below(500);
            assert!(e.step(Message::Tick(now)));
        }
        // RFC 4443 2.4(f): at most the burst plus the rate over the time passed.
        assert!(sent * 1000 <= 4 * 1000 + now * 10);
    }
    assert!(sent > 0);
}

#[test]
fn settings_out_of_range_are_refused_and_change_nothing() {
    let mut rng = Rng(0x5e77_0000_0000_000a);
    let mut e = engine();
    for _ in 0..200 {
        let value = rng.below(600) as u32;
        let ttl = e.ttl;
        assert!(e.step(Message::SetTtl(value)));
        if value >= 1 && value <= 255 {
            assert_eq!(u32::from(e.ttl), value);
            assert!(e.take_received().is_none());
        } else {
            assert_eq!(e.ttl, ttl);
            assert!(matches!(e.take_received(), Some(Output::RefusedSetting(v)) if v == value));
        }
    }
}
