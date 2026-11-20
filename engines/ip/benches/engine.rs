//! What one operation costs in the IP engine. One call is one operation:
//!
//! - `receive4`: an IPv4 UDP datagram of 1400 data octets is received,
//!   delivered, taken and released; with `held` deliveries already
//!   outstanding (0 or Q - 1), so the cost can be seen not to grow with the
//!   table's fill.
//! - `receive4_options`: the same datagram carrying a Record Route and a
//!   Timestamp, which the host stamps (RFC 1122 3.2.1.8(e)) into a copy of
//!   the header.
//! - `receive6`: the same over IPv6.
//! - `receive6_extensions`: UDP after Hop-by-Hop, Destination Options and
//!   a Routing header with no remaining segments.
//! - `receive6_jumbo`: 70000 UDP octets in a Jumbo Payload packet.
//! - `reassemble6`: 2800 UDP octets in two or eight IPv6 fragments, in
//!   order or reversed. The completed buffer is drafted from the world's pool.
//! - `too_big6`: Packet Too Big against sent history, hit or miss.
//! - `echo4`: an ICMP Echo Request of 56 data octets is received, answered,
//!   encoded and the reply frame taken.
//! - `send4`: a 1400-octet send to an on-link host, the frame taken, at a
//!   fixed clock.
//! - `send4_fragmented`: a 3000-octet send over an MTU of 1500, in three
//!   fragments, every frame taken.
//! - `tick`: the clock moves on an empty engine, on one holding 8
//!   reassemblies and 256 history rows none of which is due, and on the
//!   same engine with every row due (each reassembly reports).
//! - `too_big4`: a Fragmentation Needed quoting a sent datagram, its
//!   notices drained.
//! - `reassemble4`: a 2800-octet datagram in `pieces` fragments (2 in
//!   order, 8 last first) is reassembled, delivered, taken and released.
//!
//! Every packet is built once, before timing; each call hands the engine a
//! shared handle to it (a clone), as a link would hand over a received
//! buffer. The counts include the calls that take the engine's output: what
//! a transport or link above and below does with it is not counted.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::{Bench, Pooled};
use fictionet_codec::parse::Span;
use fictionet_core::net::Address;
use fictionet_engine_ip::{
    Buffer, Config, Held, Ip, LinkCast, List, Local4, Message, Output, Prefix6, Send, Set256,
};

fn main() {
    println!(
        "engine {} bytes, message {}, output {}, frame {}",
        size_of::<Engine>(),
        size_of::<Message<Buf>>(),
        size_of::<Output<Buf>>(),
        size_of::<fictionet_engine_ip::Frame<Buf>>(),
    );
    println!(
        "items: delivery {}, fragment {}, reassembly {}, sent {}, icmp {}, path {}, route {}, recent {}, address {}",
        size_of::<fictionet_engine_ip::Delivery<Buf>>(),
        size_of::<fictionet_engine_ip::Fragment<Buf>>(),
        size_of::<fictionet_engine_ip::Reassembly<Buf>>(),
        size_of::<fictionet_engine_ip::Sent<Buf>>(),
        size_of::<fictionet_engine_ip::IcmpOutgoing<Buf>>(),
        size_of::<fictionet_engine_ip::PathMtu>(),
        size_of::<fictionet_engine_ip::Route>(),
        size_of::<fictionet_engine_ip::Recent>(),
        size_of::<Address>(),
    );
    fictionet_bench_support::main();
}

/// The world's buffers. A draft is taken from the world's pool, zeroed, and
/// filled and sealed in place; its storage goes back to the pool when the
/// last handle to it goes, wherever that is (a released delivery, a sent
/// history row the engine forgets). Packets the bench builds are copies
/// taken from the pool before timing.
#[derive(Clone)]
struct Buf(Pooled);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl Buffer for Buf {
    type Draft = Pooled;

    fn draft(len: usize) -> Pooled {
        Pooled::take(len)
    }

    fn write(draft: &mut Pooled, at: usize, bytes: &[u8]) {
        let draft = draft.as_mut();
        let end = (at + bytes.len()).min(draft.len());
        if at < end {
            draft[at..end].copy_from_slice(&bytes[..end - at]);
        }
    }

    fn seal(draft: Pooled) -> Self {
        Buf(draft)
    }
}

const Q: usize = 64;

/// The rows of sent history the engine keeps.
const HISTORY: usize = 2048;

type Engine = Ip<Buf, Q, 8, 128, HISTORY>;

const HOST4: [u8; 4] = [192, 0, 2, 1];
const PEER4: [u8; 4] = [192, 0, 2, 7];
const HOST6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
const PEER6: [u8; 16] = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7];

fn config(mtu4: u32) -> Config {
    let mut local4 = List::<Local4>::EMPTY;
    local4.items[0] = Local4 {
        address: u32::from_be_bytes(HOST4),
        mask: 0xffff_ff00,
    };
    local4.len = 1;
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = u128::from_be_bytes(HOST6);
    own6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: u128::from_be_bytes(HOST6),
        bits: 64,
    };
    on_link6.len = 1;
    let upper = Set256::EMPTY.with(6).with(17);
    Config {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4: List::<u32>::EMPTY,
        gateways6: List::<u128>::EMPTY,
        upper4: upper,
        upper6: upper,
        known_option6: Set256::EMPTY,
        mtu4,
        mtu6: 9000,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 60000,
        slots: 8,
        mdl_beyond_minute: 0,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 1000,
        error_burst: 100,
        probe_interval: 600000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: None,
        state_budget: u64::MAX / 2,
        id_seed: [7; 32],
    }
}

fn engine(mtu4: u32) -> Box<Engine> {
    Box::new(Engine::new(config(mtu4), 0).expect("valid configuration"))
}

/// The RFC 1071 checksum to write into a header whose checksum field is zero.
fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for w in bytes.chunks(2) {
        let word = if w.len() == 2 {
            u16::from_be_bytes([w[0], w[1]])
        } else {
            u16::from_be_bytes([w[0], 0])
        };
        sum += u32::from(word);
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An IPv4 datagram from the peer with the options area `options` (a
/// multiple of four octets).
fn ipv4(protocol: u8, id: u16, flags: u16, options: &[u8], payload: &[u8]) -> Vec<u8> {
    let header = 20 + options.len();
    let total = header + payload.len();
    let mut p = vec![
        0x40 | (header / 4) as u8,
        0,
        (total >> 8) as u8,
        total as u8,
    ];
    p.extend_from_slice(&id.to_be_bytes());
    p.extend_from_slice(&flags.to_be_bytes());
    p.extend_from_slice(&[64, protocol, 0, 0]);
    p.extend_from_slice(&PEER4);
    p.extend_from_slice(&HOST4);
    p.extend_from_slice(options);
    let sum = checksum(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(payload);
    p
}

fn ipv6(next: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(payload.len() as u16).to_be_bytes());
    p.extend_from_slice(&[next, 64]);
    p.extend_from_slice(&PEER6);
    p.extend_from_slice(&HOST6);
    p.extend_from_slice(payload);
    p
}

fn checksum6(protocol: u8, payload: &[u8]) -> u16 {
    let mut pseudo = Vec::with_capacity(40 + payload.len());
    pseudo.extend_from_slice(&PEER6);
    pseudo.extend_from_slice(&HOST6);
    pseudo.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, protocol]);
    pseudo.extend_from_slice(payload);
    checksum(&pseudo)
}

/// Complete UDP octets, including the header and a valid IPv6 checksum.
fn udp6(len: usize) -> Vec<u8> {
    let mut payload = vec![0x04, 0xd2, 0x16, 0x2e, 0, 0, 0, 0];
    let length = u16::try_from(len).unwrap_or(0);
    payload[4..6].copy_from_slice(&length.to_be_bytes());
    payload.extend((8..len).map(|i| i as u8));
    let sum = checksum6(17, &payload);
    payload[6..8].copy_from_slice(&if sum == 0 { u16::MAX } else { sum }.to_be_bytes());
    payload
}

fn extensions6(payload: &[u8]) -> Vec<u8> {
    let mut body = vec![60, 0, 1, 4, 0, 0, 0, 0];
    body.extend_from_slice(&[43, 0, 1, 4, 0, 0, 0, 0]);
    body.extend_from_slice(&[17, 0, 253, 0, 0, 0, 0, 0]);
    body.extend_from_slice(payload);
    ipv6(0, &body)
}

fn fragments6(payload: &[u8], pieces: usize, reverse: bool) -> Vec<Buf> {
    let size = payload.len() / pieces / 8 * 8;
    let mut packets: Vec<Buf> = (0..pieces)
        .map(|k| {
            let start = k * size;
            let end = if k + 1 == pieces {
                payload.len()
            } else {
                start + size
            };
            let offset = start as u16 | u16::from(k + 1 < pieces);
            let mut body = vec![17, 0];
            body.extend_from_slice(&offset.to_be_bytes());
            body.extend_from_slice(&11u32.to_be_bytes());
            body.extend_from_slice(&payload[start..end]);
            buf(ipv6(44, &body))
        })
        .collect();
    if reverse {
        packets.reverse();
    }
    packets
}

fn data() -> Vec<u8> {
    (0..3000).map(|i| i as u8).collect()
}

fn buf(bytes: Vec<u8>) -> Buf {
    Buf(Pooled::copy_of(&bytes))
}

/// The octets of a frame: the headers the engine wrote, then the body.
trait Length {
    fn length(&self) -> usize;
}

impl Length for fictionet_engine_ip::Frame<Buf> {
    fn length(&self) -> usize {
        usize::from(self.head_len) + self.body.len() as usize
    }
}

/// Takes the delivery the engine made and releases it; gives its length.
fn take_delivery(e: &mut Engine) -> usize {
    match e.take_received() {
        Some(Output::Deliver(d, handle)) => {
            let len = d.payload.len();
            assert!(e.step(Message::ReleaseDelivery(handle)), "release refused");
            len as usize
        }
        _ => panic!("no delivery"),
    }
}

fn check_delivery(e: &mut Engine, payload: &[u8]) {
    match e.take_received() {
        Some(Output::Deliver(d, handle)) => {
            assert_eq!(d.protocol, 17);
            assert_eq!(d.payload.bytes(), payload);
            assert!(e.step(Message::ReleaseDelivery(handle)));
        }
        _ => panic!("no preflight delivery"),
    }
    assert!(e.take_received().is_none());
}

fn deliver6(e: &mut Engine, packet: &Buf) -> usize {
    assert!(e.step(Message::Packet6(packet.clone(), false)));
    take_delivery(e)
}

fn receive_packet6(bencher: Bencher, name: &str, packet: Vec<u8>, payload: &[u8]) {
    let mut e = engine(9000);
    let packet = buf(packet);
    assert!(e.step(Message::Packet6(packet.clone(), false)));
    check_delivery(&mut e, payload);
    let mut octets = 0usize;
    let calls = Bench::new(bencher)
        .case(name)
        .bytes(payload.len())
        .steady_state()
        .run(|| octets += deliver6(black_box(&mut e), &packet));
    assert_eq!(
        octets as u64,
        payload.len() as u64 * calls,
        "every datagram delivered"
    );
}

/// Receives `packet` and takes its delivery.
fn deliver4(e: &mut Engine, packet: &Buf) -> usize {
    assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
    take_delivery(e)
}

#[divan::bench(args = [0, Q - 1])]
fn receive4(bencher: Bencher, held: usize) {
    let mut e = engine(9000);
    let packet = buf(ipv4(17, 1, 0x4000, &[], &data()[..1400]));
    for _ in 0..held {
        assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
        black_box(e.take_received().expect("a delivery"));
    }
    let mut octets = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(held)
        .bytes(1400)
        .run(|| octets += deliver4(black_box(&mut e), &packet));
    assert_eq!(octets as u64, 1400 * calls, "every datagram delivered");
}

#[divan::bench]
fn receive4_options(bencher: Bencher) {
    let mut e = engine(9000);
    // Record Route with room for one address, a Timestamp of flag 0 with
    // room for one stamp, and End of Option List: 20 octets.
    let options = [7, 7, 4, 0, 0, 0, 0, 68, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let packet = buf(ipv4(17, 1, 0x4000, &options, &data()[..1400]));
    let mut octets = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .bytes(1400)
        .run(|| octets += deliver4(black_box(&mut e), &packet));
    assert_eq!(octets as u64, 1400 * calls, "every datagram delivered");
}

#[divan::bench]
fn receive6(bencher: Bencher) {
    let payload = udp6(1400);
    receive_packet6(bencher, "receive6", ipv6(17, &payload), &payload);
}

#[divan::bench]
fn receive6_extensions(bencher: Bencher) {
    let payload = udp6(1400);
    receive_packet6(
        bencher,
        "receive6_extensions",
        extensions6(&payload),
        &payload,
    );
}

#[divan::bench]
fn receive6_jumbo(bencher: Bencher) {
    let payload = udp6(70000);
    let mut body = vec![17, 0, 194, 4];
    body.extend_from_slice(&((8 + payload.len()) as u32).to_be_bytes());
    body.extend_from_slice(&payload);
    let mut packet = ipv6(0, &body);
    packet[4..6].fill(0);
    receive_packet6(bencher, "receive6_jumbo", packet, &payload);
}

#[divan::bench(args = [2, 8], consts = [false, true])]
fn reassemble6<const REVERSE: bool>(bencher: Bencher, pieces: usize) {
    let mut e = engine(9000);
    let payload = udp6(2800);
    let packets = fragments6(&payload, pieces, REVERSE);
    for packet in &packets {
        assert!(e.step(Message::Packet6(packet.clone(), false)));
    }
    check_delivery(&mut e, &payload);
    let mut octets = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(pieces)
        .bytes(payload.len())
        .run(|| {
            let e = black_box(&mut *e);
            for packet in &packets {
                assert!(e.step(Message::Packet6(packet.clone(), false)));
            }
            octets += take_delivery(e);
        });
    assert_eq!(
        octets as u64,
        payload.len() as u64 * calls,
        "every datagram delivered"
    );
}

#[divan::bench(args = [true, false])]
fn too_big6(bencher: Bencher, hit: bool) {
    let mut c = config(9000);
    c.discover6 = true;
    let mut e = Box::new(Engine::new(c, 0).expect("valid configuration"));
    let payload = buf(udp6(1400));
    let mut request = request4(&payload, 1400, true);
    request.source = Address::V6(u128::from_be_bytes(HOST6));
    request.destination = Address::V6(u128::from_be_bytes(PEER6));
    request.receiver_limit = Some(9000);
    assert!(e.step(Message::Send(request)));
    let frame = e.take_transmitted().expect("a sent IPv6 frame");
    let mut quote = frame.head[..usize::from(frame.head_len)].to_vec();
    quote.extend_from_slice(&frame.body.bytes()[..8]);
    assert_eq!(quote[0] >> 4, 6);
    if !hit {
        quote[39] = 9;
    }
    let mut icmp = vec![2, 0, 0, 0];
    icmp.extend_from_slice(&1400u32.to_be_bytes());
    icmp.extend_from_slice(&quote);
    let sum = checksum6(58, &icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let packet = buf(ipv6(58, &icmp));
    assert!(e.step(Message::Packet6(packet.clone(), false)));
    if hit {
        assert!(matches!(e.take_received(), Some(Output::PathMtuChanged(n)) if n.mtu == 1400));
        assert!(matches!(e.take_received(), Some(Output::TransportError(_))));
    }
    assert!(e.take_received().is_none());
    Bench::new(bencher)
        .case(if hit { "hit" } else { "miss" })
        .steady_state()
        .run(|| {
            let e = black_box(&mut *e);
            assert!(e.step(Message::Packet6(packet.clone(), false)));
            if hit {
                assert!(matches!(e.take_received(), Some(Output::TransportError(_))));
            }
            assert!(e.take_received().is_none());
        });
}

#[divan::bench]
fn echo4(bencher: Bencher) {
    let mut e = engine(9000);
    let mut icmp = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    icmp.extend((0..56).map(|i| i as u8));
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let packet = buf(ipv4(1, 1, 0, &[], &icmp));
    // Echo Replies are not atomic, so each takes an identification for one
    // MDL; the clock moves on every 1024 replies.
    let mut now = 0u64;
    let mut replies = 0u64;
    let mut octets = 0usize;
    let calls = Bench::new(bencher).steady_state().run(|| {
        let e = black_box(&mut *e);
        if replies % 1024 == 1023 {
            now += 130_000;
            assert!(e.step(Message::Tick(now)));
        }
        assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
        assert!(e.emit_icmp());
        octets += e.take_transmitted().expect("a reply").length();
        replies += 1;
    });
    assert_eq!(octets as u64, 84 * calls, "every request answered");
}

/// A send of the first `len` octets of `payload` from this host to the peer.
fn request4(payload: &Buf, len: usize, dont_fragment: bool) -> Send<Buf> {
    Send {
        source: Address::V4(u32::from_be_bytes(HOST4)),
        destination: Address::V4(u32::from_be_bytes(PEER4)),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        dont_fragment,
        options: Held {
            buf: payload.clone(),
            span: Span { start: 0, end: 0 },
        },
        payload: Held {
            buf: payload.clone(),
            span: Span { start: 0, end: len },
        },
        receiver_limit: None,
        initializing: false,
    }
}

#[divan::bench]
fn send4(bencher: Bencher) {
    // At a fixed clock: the sent history keeps the newest H, so sending
    // never waits for time to pass.
    let mut e = engine(9000);
    let payload = buf(data());
    let mut octets = 0usize;
    let calls = Bench::new(bencher).steady_state().bytes(1400).run(|| {
        let e = black_box(&mut *e);
        assert!(e.step(Message::Send(request4(&payload, 1400, true))));
        octets += e.take_transmitted().expect("a frame").length();
    });
    assert_eq!(octets as u64, 1420 * calls, "every datagram sent whole");
}

#[divan::bench]
fn send4_discover(bencher: Bencher) {
    // As `send4`, with Path MTU Discovery on: the sent history keeps the
    // prefix a quote can cover (548 octets), copied out of the payload's
    // larger buffer (`sent_prefix`). A datagram over 576 octets goes only
    // with the receiver's assurance (RFC 1122 3.3.3), so the send gives one.
    let mut c = config(9000);
    c.discover4 = true;
    let mut e = Box::new(Engine::new(c, 0).expect("valid configuration"));
    let payload = buf(data());
    let request = || {
        let mut r = request4(&payload, 1400, true);
        r.receiver_limit = Some(9000);
        r
    };
    // Fill the history first: from then on each send forgets the oldest
    // prefix, whose storage the next send's draft takes back.
    for _ in 0..HISTORY {
        assert!(e.step(Message::Send(request())));
        assert!(e.take_transmitted().is_some(), "a frame");
    }
    let mut octets = 0usize;
    let calls = Bench::new(bencher).steady_state().bytes(1400).run(|| {
        let e = black_box(&mut *e);
        assert!(e.step(Message::Send(request())));
        octets += e.take_transmitted().expect("a frame").length();
    });
    assert_eq!(octets as u64, 1420 * calls, "every datagram sent whole");
}

#[divan::bench]
fn send4_fragmented(bencher: Bencher) {
    // 3000 octets over an MTU of 1500: 1480, 1480 and 40 data octets.
    let mut e = engine(1500);
    let payload = buf(data());
    let mut frames = 0u64;
    let mut now = 0u64;
    let mut sends = 0u64;
    let calls = Bench::new(bencher).steady_state().bytes(3000).run(|| {
        let e = black_box(&mut *e);
        // Each send takes an identification for one MDL.
        if sends % 1024 == 1023 {
            now += 130_000;
            assert!(e.step(Message::Tick(now)));
        }
        assert!(e.step(Message::Send(request4(&payload, 3000, false))));
        while let Some(frame) = e.take_transmitted() {
            black_box(frame);
            frames += 1;
        }
        sends += 1;
    });
    assert_eq!(frames, 3 * calls, "every send in three fragments");
}

#[divan::bench(args = [2, 8])]
fn reassemble4(bencher: Bencher, pieces: usize) {
    let mut e = engine(9000);
    let data = data();
    // 2800 octets in `pieces` fragments of equal size (a multiple of 8, the
    // last taking the rest); eight arrive last first.
    let size = 2800 / pieces / 8 * 8;
    let mut fragments: Vec<Buf> = (0..pieces)
        .map(|k| {
            let start = k * size;
            let end = if k == pieces - 1 { 2800 } else { start + size };
            let more = if k == pieces - 1 { 0 } else { 0x2000 };
            buf(ipv4(
                17,
                11,
                more | (start / 8) as u16,
                &[],
                &data[start..end],
            ))
        })
        .collect();
    if pieces > 2 {
        fragments.reverse();
    }
    let mut octets = 0usize;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(pieces)
        .bytes(2800)
        .run(|| {
            let e = black_box(&mut *e);
            for p in &fragments {
                assert!(e.step(Message::Packet4(p.clone(), LinkCast::Unicast)));
            }
            octets += take_delivery(e);
        });
    assert_eq!(octets as u64, 2800 * calls, "every datagram reassembled");
}

/// The engine of the tick rows: fewer history rows, so a batch of filled
/// engines made before timing stays small.
type TickEngine = Ip<Buf, Q, 8, 128, 256>;

/// The tick rows' host: discovery on, so sends keep sent rows.
fn tick_config() -> Config {
    let mut c = config(9000);
    c.discover4 = true;
    c
}

/// An engine at 0 on `c` holding every row a tick looks at: 8 reassemblies,
/// each a first fragment of 8 data octets with an identification of its
/// own, and its 256 history rows, each a non-atomic send of 8 octets (one
/// recent and one sent row). Nothing is queued.
fn filled(c: Config) -> Box<TickEngine> {
    let mut e = Box::new(TickEngine::new(c, 0).expect("valid configuration"));
    let payload = buf(data());
    for _ in 0..256 {
        assert!(e.step(Message::Send(request4(&payload, 8, false))));
        black_box(e.take_transmitted().expect("a frame"));
    }
    for id in 0..8u16 {
        let first = buf(ipv4(17, 100 + id, 0x2000, &[], &data()[..8]));
        assert!(e.step(Message::Packet4(first, LinkCast::Unicast)));
    }
    e
}

/// One tick: `empty`, the clock moved by one on an engine holding nothing;
/// `live`, the clock moved to 1000 on a filled engine, nothing due;
/// `due`, the clock moved past every lifetime on a filled engine, so every
/// row goes and each reassembly queues its Time Exceeded.
#[divan::bench(args = ["empty", "live", "due"])]
fn tick(bencher: Bencher, case: &str) {
    match case {
        "empty" => {
            let mut e = engine(9000);
            let mut now = 0u64;
            Bench::new(bencher).steady_state().case(case).run(|| {
                now += 1;
                assert!(black_box(&mut *e).step(Message::Tick(now)));
            });
        }
        "live" => {
            // The clock moves by one on each call until just before the
            // reassembly timeout (one minute, the shortest lifetime here),
            // then stays, so every row stays live.
            let mut e = filled(tick_config());
            let before = e.storage();
            let mut now = 0u64;
            Bench::new(bencher)
                .steady_state()
                .case(case)
                .items(8 + 2 * 256)
                .run(|| {
                    if now < 59_000 {
                        now += 1;
                    }
                    assert!(black_box(&mut *e).step(Message::Tick(now)));
                });
            assert_eq!(e.storage(), before, "nothing due");
        }
        _ => {
            Bench::new(bencher).case(case).items(8 + 2 * 256).run_with(
                || filled(tick_config()),
                |mut e| {
                    let before = e.storage();
                    assert!(black_box(&mut *e).step(Message::Tick(240_000)));
                    assert!(e.storage() < before, "the due rows went");
                    e
                },
            );
        }
    }
}

/// A Fragmentation Needed (RFC 1191) from the peer quoting a datagram the
/// host sent, with the next-hop MTU 1400: the first lowers the path's
/// estimate, each later one finds the sent packet and the path row again.
/// The upper queue is drained after each.
#[divan::bench]
fn too_big4(bencher: Bencher) {
    let mut c = config(9000);
    c.discover4 = true;
    let mut e = Box::new(Engine::new(c, 0).expect("valid configuration"));
    let payload = buf(data());
    // With discovery on, a datagram over 576 octets needs the receiver's
    // limit (RFC 1191 3; `receiver_limit`).
    let mut request = request4(&payload, 1400, true);
    request.receiver_limit = Some(1500);
    assert!(e.step(Message::Send(request)));
    let frame = e.take_transmitted().expect("a frame");
    let mut quote = frame.head[..usize::from(frame.head_len)].to_vec();
    quote.extend_from_slice(&data()[..8]);
    let mut icmp = vec![3, 4, 0, 0, 0, 0];
    icmp.extend_from_slice(&1400u16.to_be_bytes());
    icmp.extend_from_slice(&quote);
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let packet = buf(ipv4(1, 9, 0, &[], &icmp));
    assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
    assert!(
        matches!(e.take_received(), Some(Output::PathMtuChanged(n)) if n.mtu == 1400),
        "the first lowers the path to 1400"
    );
    Bench::new(bencher).steady_state().run(|| {
        let e = black_box(&mut *e);
        assert!(e.step(Message::Packet4(packet.clone(), LinkCast::Unicast)));
        while let Some(o) = e.take_received() {
            black_box(o);
        }
    });
}
