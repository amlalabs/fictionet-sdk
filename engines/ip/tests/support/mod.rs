#![allow(dead_code)]

use std::rc::Rc;

use etherparse::{Ipv4Slice, Ipv6Slice};
use fictionet_codec::{checksum::Internet, parse::Bytewise, parse::Span};
pub use fictionet_core::net::Address;
pub use fictionet_engine_ip::{
    Buffer, Config, Delivery, Frame, Held, Ip, LinkCast, List, Local4, Message, Output, Prefix6,
    Send, Set256,
};

pub const HOST4: u32 = u32::from_be_bytes([192, 0, 2, 1]);
pub const PEER4: u32 = u32::from_be_bytes([192, 0, 2, 2]);
pub const GATEWAY4: u32 = u32::from_be_bytes([192, 0, 2, 254]);
pub const BROADCAST4: u32 = u32::from_be_bytes([192, 0, 2, 255]);
pub const HOST6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
pub const PEER6: u128 = HOST6 + 1;
pub const LINK6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
pub const ALL6: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
pub const SOLICITED6: u128 = 0xff02_0000_0000_0000_0000_0001_ff00_0001;

#[derive(Clone, Debug)]
pub struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Buffer for Buf {
    type Draft = Vec<u8>;

    fn draft(len: usize) -> Self::Draft {
        vec![0; len]
    }

    fn write(draft: &mut Self::Draft, at: usize, bytes: &[u8]) {
        if at < draft.len() {
            let count = bytes.len().min(draft.len() - at);
            draft[at..at + count].copy_from_slice(&bytes[..count]);
        }
    }

    fn seal(draft: Self::Draft) -> Self {
        buf(draft)
    }
}

pub type Engine = Ip<Buf, 32, 8, 1536, 64>;

pub fn buf(bytes: Vec<u8>) -> Buf {
    Buf(Rc::from(bytes))
}

pub fn held(bytes: &[u8]) -> Held<Buf> {
    Held {
        buf: buf(bytes.to_vec()),
        span: Span {
            start: 0,
            end: bytes.len(),
        },
    }
}

pub fn config() -> Config {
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
    gateways4.len = 1;
    let mut gateways6 = List::<u128>::EMPTY;
    gateways6.items[0] = HOST6 + 254;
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
        timeout4: 30000,
        slots: 8,
        mdl_beyond_minute: 60000,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 100,
        error_burst: 16,
        probe_interval: 600000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: Some(600000),
        state_budget: 1 << 30,
        id_seed: [7; 32],
    }
}

pub fn engine(c: Config) -> Box<Engine> {
    Box::new(Engine::new(c, 0).expect("valid host configuration"))
}

pub fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = Internet::new();
    sum.run(bytes);
    sum.value()
}

pub fn checksum6(source: u128, destination: u128, protocol: u8, bytes: &[u8]) -> u16 {
    let mut sum = Internet::new();
    sum.run(&source.to_be_bytes());
    sum.run(&destination.to_be_bytes());
    sum.run(&(bytes.len() as u32).to_be_bytes());
    sum.run(&[0, 0, 0, protocol]);
    sum.run(bytes);
    sum.value()
}

pub fn fix4(packet: &mut [u8]) {
    let header = usize::from(packet[0] & 15) * 4;
    packet[10..12].fill(0);
    let sum = checksum(&packet[..header]);
    packet[10..12].copy_from_slice(&sum.to_be_bytes());
}

pub fn ipv4(
    source: u32,
    destination: u32,
    protocol: u8,
    id: u16,
    flags: u16,
    options: &[u8],
    payload: &[u8],
) -> Vec<u8> {
    assert!(options.len().is_multiple_of(4) && options.len() <= 40);
    let header = 20 + options.len();
    let mut packet = vec![0; header];
    packet[0] = 0x40 | (header / 4) as u8;
    packet[2..4].copy_from_slice(&u16::try_from(header + payload.len()).unwrap().to_be_bytes());
    packet[4..6].copy_from_slice(&id.to_be_bytes());
    packet[6..8].copy_from_slice(&flags.to_be_bytes());
    packet[8] = 64;
    packet[9] = protocol;
    packet[12..16].copy_from_slice(&source.to_be_bytes());
    packet[16..20].copy_from_slice(&destination.to_be_bytes());
    packet[20..].copy_from_slice(options);
    fix4(&mut packet);
    packet.extend_from_slice(payload);
    packet
}

pub fn packet4(protocol: u8, payload: &[u8]) -> Vec<u8> {
    ipv4(PEER4, HOST4, protocol, 71, 0, &[], payload)
}

pub fn ipv6(source: u128, destination: u128, next: u8, payload: &[u8]) -> Vec<u8> {
    let mut packet = vec![0x60, 0, 0, 0];
    packet.extend_from_slice(&u16::try_from(payload.len()).unwrap().to_be_bytes());
    packet.extend_from_slice(&[next, 64]);
    packet.extend_from_slice(&source.to_be_bytes());
    packet.extend_from_slice(&destination.to_be_bytes());
    packet.extend_from_slice(payload);
    packet
}

pub fn packet6(next: u8, payload: &[u8]) -> Vec<u8> {
    ipv6(PEER6, HOST6, next, payload)
}

pub fn icmp4(kind: u8, code: u8, rest: u32, data: &[u8]) -> Vec<u8> {
    let mut message = vec![kind, code, 0, 0];
    message.extend_from_slice(&rest.to_be_bytes());
    message.extend_from_slice(data);
    let sum = checksum(&message);
    message[2..4].copy_from_slice(&sum.to_be_bytes());
    message
}

pub fn icmp6(
    source: u128,
    destination: u128,
    kind: u8,
    code: u8,
    rest: u32,
    data: &[u8],
) -> Vec<u8> {
    let mut message = vec![kind, code, 0, 0];
    message.extend_from_slice(&rest.to_be_bytes());
    message.extend_from_slice(data);
    let sum = checksum6(source, destination, 58, &message);
    message[2..4].copy_from_slice(&sum.to_be_bytes());
    message
}

pub fn udp(data: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0x12, 0x34, 0x56, 0x78];
    bytes.extend_from_slice(&u16::try_from(8 + data.len()).unwrap().to_be_bytes());
    bytes.extend_from_slice(&[0, 0]);
    bytes.extend_from_slice(data);
    bytes
}

pub fn udp6(data: &[u8]) -> Vec<u8> {
    udp6_for(PEER6, HOST6, data)
}

pub fn udp6_for(source: u128, destination: u128, data: &[u8]) -> Vec<u8> {
    let mut bytes = udp(data);
    let sum = checksum6(source, destination, 17, &bytes);
    bytes[6..8].copy_from_slice(&if sum == 0 { 0xffff } else { sum }.to_be_bytes());
    bytes
}

pub fn fragment4(id: u16, start: usize, more: bool, payload: &[u8]) -> Vec<u8> {
    assert!(start.is_multiple_of(8));
    ipv4(
        PEER4,
        HOST4,
        17,
        id,
        (start / 8) as u16 | if more { 0x2000 } else { 0 },
        &[],
        payload,
    )
}

pub fn fragment6(next: u8, id: u32, start: usize, more: bool, data: &[u8]) -> Vec<u8> {
    assert!(start.is_multiple_of(8));
    let mut payload = vec![next, 0];
    payload.extend_from_slice(&((start as u16) | u16::from(more)).to_be_bytes());
    payload.extend_from_slice(&id.to_be_bytes());
    payload.extend_from_slice(data);
    packet6(44, &payload)
}

pub fn fragments(payload: &[u8], size: usize, ipv6: bool, id: u32) -> Vec<Vec<u8>> {
    assert!(size.is_multiple_of(8) && size > 0);
    payload
        .chunks(size)
        .enumerate()
        .map(|(index, part)| {
            let start = index * size;
            let more = start + part.len() < payload.len();
            if ipv6 {
                fragment6(17, id, start, more, part)
            } else {
                fragment4(id as u16, start, more, part)
            }
        })
        .collect()
}

pub fn receive4(e: &mut Engine, packet: Vec<u8>, link: LinkCast) {
    let taken = e.step(Message::Packet4(buf(packet), link));
    assert_taken(e, taken);
}

pub fn receive6(e: &mut Engine, packet: Vec<u8>, group: bool) {
    let taken = e.step(Message::Packet6(buf(packet), group));
    assert_taken(e, taken);
}

pub fn assert_taken(e: &mut Engine, taken: bool) {
    assert!(
        taken,
        "step returned false; outputs: {}; frames: {:?}",
        outputs(e)
            .iter()
            .map(output_name)
            .collect::<Vec<_>>()
            .join(", "),
        frames(e)
    );
}

pub fn output_name(o: &Output<Buf>) -> &'static str {
    match o {
        Output::Ipsec(_) => "Ipsec",
        Output::Deliver(_, _) => "Deliver",
        Output::Icmp(_) => "Icmp",
        Output::IcmpUser(_) => "IcmpUser",
        Output::Neighbor(_) => "Neighbor",
        Output::TransportError(_) => "TransportError",
        Output::PathMtuChanged(_) => "PathMtuChanged",
        Output::PathMtuProbeDue(_) => "PathMtuProbeDue",
        Output::RouteChanged { .. } => "RouteChanged",
        Output::Refused(_) => "Refused",
        Output::RefusedSetting(_) => "RefusedSetting",
        Output::Sizes { .. } => "Sizes",
        Output::Source(_) => "Source",
    }
}

pub fn outputs(e: &mut Engine) -> Vec<Output<Buf>> {
    std::iter::from_fn(|| e.take_received()).collect()
}

pub fn no_output(e: &mut Engine) {
    let upper = outputs(e);
    assert!(
        upper.is_empty(),
        "unexpected outputs: {:?}",
        upper.iter().map(output_name).collect::<Vec<_>>()
    );
}

pub fn frame_bytes(frame: &Frame<Buf>) -> Vec<u8> {
    let mut bytes = frame.head[..usize::from(frame.head_len)].to_vec();
    bytes.extend_from_slice(frame.body.bytes());
    bytes
}

pub fn frames(e: &mut Engine) -> Vec<Vec<u8>> {
    while e.holds_icmp() {
        assert!(
            e.emit_icmp(),
            "ICMP encoder refused with an empty frame queue"
        );
    }
    std::iter::from_fn(|| e.take_transmitted())
        .map(|f| frame_bytes(&f))
        .collect()
}

pub fn silent(e: &mut Engine) {
    no_output(e);
    assert!(frames(e).is_empty(), "unexpected transmission");
}

pub fn delivery(
    e: &mut Engine,
    source: Address,
    destination: Address,
    protocol: u8,
    payload: &[u8],
) -> Delivery<Buf> {
    let o = e.take_received().expect("datagram was not delivered");
    match o {
        Output::Deliver(d, handle) => {
            assert_eq!(
                (d.source, d.destination, d.protocol),
                (source, destination, protocol)
            );
            assert_eq!(d.payload.bytes(), payload, "delivered payload differs");
            assert!(e.step(Message::ReleaseDelivery(handle)));
            d
        }
        other => panic!("expected Deliver, got {}", output_name(&other)),
    }
}

pub fn delivered4(e: &mut Engine, payload: &[u8]) {
    delivery(e, Address::V4(PEER4), Address::V4(HOST4), 17, payload);
    silent(e);
}

pub fn delivered6(e: &mut Engine, payload: &[u8]) {
    delivery(e, Address::V6(PEER6), Address::V6(HOST6), 17, payload);
    silent(e);
}

pub fn request(source: Address, destination: Address, payload: &[u8]) -> Send<Buf> {
    Send {
        source,
        destination,
        protocol: 17,
        tos: 0,
        hop_limit: None,
        dont_fragment: true,
        options: held(&[]),
        payload: held(payload),
        receiver_limit: Some(65535),
        initializing: false,
    }
}

#[derive(Debug)]
pub struct Packet<'a> {
    pub source: Address,
    pub destination: Address,
    pub protocol: u8,
    pub payload: &'a [u8],
}

pub fn parse(bytes: &[u8]) -> Packet<'_> {
    match bytes[0] >> 4 {
        4 => {
            let p = Ipv4Slice::from_slice(bytes).expect("invalid output IPv4 frame");
            let h = p.header();
            assert_eq!(usize::from(h.total_len()), bytes.len());
            assert_eq!(checksum(h.slice()), 0, "invalid output IP checksum");
            Packet {
                source: Address::V4(u32::from_be_bytes(h.source())),
                destination: Address::V4(u32::from_be_bytes(h.destination())),
                protocol: p.payload().ip_number.0,
                payload: p.payload().payload,
            }
        }
        6 => {
            let p = Ipv6Slice::from_slice(bytes).expect("invalid output IPv6 frame");
            let h = p.header();
            assert_eq!(40 + usize::from(h.payload_length()), bytes.len());
            Packet {
                source: Address::V6(u128::from_be_bytes(h.source())),
                destination: Address::V6(u128::from_be_bytes(h.destination())),
                protocol: p.payload().ip_number.0,
                payload: p.payload().payload,
            }
        }
        version => panic!("output IP version {version}"),
    }
}

pub fn icmp(bytes: &[u8], source: Address, destination: Address, kind: u8, code: u8) -> &[u8] {
    let p = parse(bytes);
    assert_eq!((p.source, p.destination), (source, destination));
    assert!(p.payload.len() >= 8);
    assert_eq!(&p.payload[..2], &[kind, code]);
    match (source, destination) {
        (Address::V4(_), Address::V4(_)) => {
            assert_eq!(p.protocol, 1);
            assert_eq!(checksum(p.payload), 0, "invalid ICMP checksum");
        }
        (Address::V6(s), Address::V6(d)) => {
            assert_eq!(p.protocol, 58);
            assert_eq!(checksum6(s, d, 58, p.payload), 0, "invalid ICMPv6 checksum");
        }
        _ => panic!("different address families"),
    }
    p.payload
}

pub fn error4(e: &mut Engine, packet: &[u8], source: u32, code: u8) {
    let sent = frames(e);
    assert_eq!(sent.len(), 1, "expected an ICMP error: {sent:?}");
    let message = icmp(&sent[0], Address::V4(HOST4), Address::V4(source), 3, code);
    let minimum = (usize::from(packet[0] & 15) * 4 + 8).min(packet.len());
    assert!(message.len() >= 8 + minimum);
    assert_eq!(&message[8..], &packet[..message.len() - 8]);
    no_output(e);
}

pub fn error6(e: &mut Engine, packet: &[u8], code: u8, pointer: u32) {
    let sent = frames(e);
    assert_eq!(sent.len(), 1, "expected a Parameter Problem: {sent:?}");
    let message = icmp(&sent[0], Address::V6(HOST6), Address::V6(PEER6), 4, code);
    assert_eq!(&message[4..8], &pointer.to_be_bytes());
    assert_eq!(&message[8..], &packet[..packet.len().min(1280 - 48)]);
    assert!(sent[0].len() <= 1280);
    no_output(e);
}

pub fn payload(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| (i.wrapping_mul(71) ^ (i >> 7)) as u8)
        .collect()
}

pub fn sent_packet(e: &mut Engine, destination: Address, tos: u8, size: usize) -> Vec<u8> {
    let source = if destination.is_v6() {
        Address::V6(HOST6)
    } else {
        Address::V4(HOST4)
    };
    let data = payload(size);
    let mut send = request(source, destination, &data);
    send.tos = tos;
    let taken = e.step(Message::Send(send));
    assert_taken(e, taken);
    let sent = frames(e);
    assert_eq!(sent.len(), 1, "send did not produce one whole packet");
    let p = parse(&sent[0]);
    assert_eq!(
        (p.source, p.destination, p.protocol),
        (source, destination, 17)
    );
    assert_eq!(p.payload, data);
    no_output(e);
    sent.into_iter().next().unwrap()
}

pub fn mtu_report(e: &mut Engine, quote: &[u8], mtu: u32) {
    if quote[0] >> 4 == 6 {
        let quote = &quote[..quote.len().min(1280 - 48)];
        let m = icmp6(PEER6, HOST6, 2, 0, mtu, quote);
        receive6(e, packet6(58, &m), false);
    } else {
        let minimum = (usize::from(quote[0] & 15) * 4 + 8).min(quote.len());
        let quote = &quote[..minimum];
        let m = icmp4(3, 4, mtu, quote);
        receive4(e, packet4(1, &m), LinkCast::Unicast);
    }
}

pub fn path_mtu(e: &Engine, destination: Address, tos: u8) -> u64 {
    let (source, header) = if destination.is_v6() {
        (Address::V6(HOST6), 40)
    } else {
        (Address::V4(HOST4), 20)
    };
    e.max_sizes(&source, &destination, tos).1 + header
}

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.next() as usize % (i + 1));
        }
    }
}

pub fn overlap4(protocol: u8, pieces: &[(usize, bool, Vec<u8>)]) {
    let mut e = engine(config());
    let mut delivered = Vec::new();
    for (start, more, data) in pieces {
        receive4(
            &mut e,
            ipv4(
                PEER4,
                HOST4,
                protocol,
                83,
                (*start / 8) as u16 | if *more { 0x2000 } else { 0 },
                &[],
                data,
            ),
            LinkCast::Unicast,
        );
        for o in outputs(&mut e) {
            match o {
                Output::Deliver(d, handle) => {
                    assert_eq!(
                        (d.source, d.destination, d.protocol),
                        (Address::V4(PEER4), Address::V4(HOST4), protocol)
                    );
                    delivered.push(d.payload.bytes().to_vec());
                    assert!(e.step(Message::ReleaseDelivery(handle)));
                }
                other => panic!("unexpected {}", output_name(&other)),
            }
        }
    }
    assert!(delivered.len() <= 1);
    for data in delivered {
        let total = pieces
            .iter()
            .find(|(_, more, _)| !more)
            .map(|(at, _, p)| at + p.len())
            .unwrap();
        assert_eq!(data.len(), total);
        for (at, octet) in data.iter().enumerate() {
            assert!(
                pieces
                    .iter()
                    .any(|(start, _, copy)| at >= *start && copy.get(at - start) == Some(octet)),
                "octet at {at} did not occur in any received copy"
            );
        }
    }
    silent(&mut e);
}
