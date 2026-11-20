//! Property tests. Packets are built and frames are read by an independent
//! implementation (etherparse); each test checks a relation the spec states
//! over many random inputs, never a fixed output.

use std::rc::Rc;
use std::vec::Vec;

use etherparse::{
    Icmpv4Slice, Icmpv4Type, Icmpv6Slice, Icmpv6Type, IpFragOffset, IpNumber, Ipv4Header,
    Ipv4Slice, Ipv6Header, PacketBuilder,
};

use crate::config::MIN_STATE_BUDGET;
use crate::engine::{
    ID_LANES, Pending, delivered_storage, frame_storage, id_lane, id_row, outgoing_storage,
    output_storage, parking, slot_storage,
};
use crate::send::{beyond, sent_storage, uncountable};
use crate::{
    Buffer, Chain, Config, END, Handle, Held, Ip, Key, LinkCast, Links, List, Local4, Message,
    Output, Recent, Send, Set256,
};
use fictionet_core::net::Address;

#[derive(Clone, Debug)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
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
        Buf(Rc::from(draft))
    }
}

type Engine = Ip<Buf, 64, 8, 128, 256>;

// The IPv6 receive properties (`receive6.rs`, `walk6.rs`, `reassembly6.rs`,
// `too_big6`), with the helpers above.
mod ipv6;
mod ipv6_send;
// The deadline properties (`wake.rs`).
mod wake;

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
        timeout4: 60000,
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
        id_seed: [7; 32],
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

/// No IP options.
fn empty() -> Held<Buf> {
    Held {
        buf: buf(Vec::new()),
        span: fictionet_codec::parse::Span { start: 0, end: 0 },
    }
}

/// The rows of `chain`, first to last, read off the links and checked
/// against them: each row is held, and its neighbors point back.
fn chain_rows<T, const N: usize>(links: &Links<T, N>, chain: Chain) -> Vec<usize> {
    let mut rows = Vec::new();
    let mut row = chain.head;
    let mut before = END;
    while row != END {
        assert!(links.get(row).is_some());
        assert_eq!(links.prev(row), before);
        rows.push(row);
        before = row;
        row = links.next(row);
        assert!(rows.len() <= N);
    }
    assert_eq!(before, chain.tail);
    assert_eq!(rows.len(), chain.len);
    rows
}

/// The storage the spec counts for everything the engine holds, summed
/// afresh from its contents.
fn recount(e: &mut Engine) -> u64 {
    let mut total = 0;
    for row in chain_rows(&e.delivered, e.delivered_chain) {
        let charge = delivered_storage(e.delivered.get(row).unwrap());
        assert_eq!(e.charges[row], charge, "the kept charge of row {row}");
        total += charge;
    }
    assert_eq!(e.delivered.len(), e.delivered_chain.len);
    let mut fragments = 0;
    for row in chain_rows(&e.slots, e.slot_chain) {
        let r = e.slots.get(row).unwrap();
        let mut held = 0;
        let mut arrivals = Vec::new();
        let mut start = 0;
        for f in chain_rows(&e.fragments, r.fragments) {
            let f = e.fragments.get(f).unwrap();
            // Sorted by where they start, numbered in arrival order.
            assert!(f.start >= start);
            start = f.start;
            arrivals.push(f.arrival);
            held += 1 + f.data.len();
            fragments += 1;
        }
        arrivals.sort();
        assert_eq!(arrivals, (0..arrivals.len() as u32).collect::<Vec<_>>());
        assert_eq!(held, r.held);
        total += slot_storage(r);
    }
    assert_eq!(e.slots.len(), e.slot_chain.len);
    assert_eq!(e.fragments.len(), fragments);
    for i in 0..e.icmp.len() {
        total += 1 + outgoing_storage(e.icmp.get(i).unwrap());
    }
    // `Engine` keeps 256 history rows: the newest row of each bucket.
    let held = e.recent.len();
    let mut newest = std::vec![[None; ID_LANES]; 256];
    for i in 0..held {
        let key = e.recent.get(i).unwrap().key;
        total += 1 + key.storage();
        if let Key::V4 { id, .. } = key {
            let row = id_row::<256>(id);
            let lane = id_lane::<256>(id);
            newest[row][lane] = Some(i);
        }
    }
    // `id_stamps` puts each bucket a row holds at its newest row.
    for (row, lanes) in newest.iter().enumerate() {
        for (lane, at) in lanes.iter().enumerate() {
            if let Some(i) = at {
                let back = e.id_stamps.next.wrapping_sub(e.id_stamps.last[row][lane]);
                assert_eq!(usize::from(back), held - i, "bucket {row} {lane}");
            }
        }
    }
    for i in 0..e.sent.len() {
        total += sent_storage(e.sent.get(i).unwrap());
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
    // The upper queue: a delivery is kept once, in its row or parked, and
    // counts once more for its place in the queue; the deliveries waiting
    // there are the serials from `handed` on, one after another.
    let mut outs = 0;
    let mut serial = e.handed;
    for i in 0..e.received.len() {
        match e.received.get(i).unwrap() {
            Pending::Out => {
                total += 1 + output_storage(e.outputs.get(outs).unwrap());
                outs += 1;
            }
            Pending::Deliver(h) => {
                assert_eq!(h.serial, serial, "waiting deliveries in serial order");
                serial += 1;
                let row = e.delivered_at(*h);
                total += if row < 64 {
                    delivered_storage(e.delivered.get(row).unwrap())
                } else {
                    delivered_storage(e.parked[parking(h.serial, 64)].as_ref().unwrap())
                };
            }
        }
    }
    assert_eq!(serial, e.next_serial, "every delivery after `handed` waits");
    assert_eq!(outs, e.outputs.len());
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

/// A transport may release a delivery by its handle before it takes the
/// delivery from the upper queue (`IpSpec.Machine.release` does not look at
/// the queue). The delivery still goes up, whole, in its place in the queue,
/// and its handle names nothing once taken. Rounds of many deliveries, some
/// released early and in any order, wrap the serials past the parking slots
/// many times.
#[test]
fn a_delivery_released_before_it_is_taken_still_goes_up() {
    let mut rng = Rng(0x0e1e_a5ed_0000_0001);
    let mut e = engine();
    for _ in 0..40 {
        let count = 1 + rng.below(64) as usize;
        let mut sent = Vec::new();
        for _ in 0..count {
            let payload = rng.sized(0, 600);
            let source = remote4(&mut rng);
            let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
            assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
            sent.push(payload);
        }
        assert_eq!(recount(&mut e), e.storage());
        // The handles the queued deliveries carry, as the transport could
        // name them before taking them: row and serial.
        let mut early = Vec::new();
        for i in 0..e.received.len() {
            if let Some(Pending::Deliver(h)) = e.received.get(i) {
                if rng.below(2) == 0 {
                    early.push(*h);
                }
            }
        }
        while !early.is_empty() {
            let h = early.swap_remove(rng.below(early.len() as u64) as usize);
            assert!(e.step(Message::ReleaseDelivery(h)));
            assert_eq!(e.delivered_at(h), END);
            assert_eq!(recount(&mut e), e.storage());
        }
        for payload in &sent {
            match e.take_received() {
                Some(Output::Deliver(d, handle)) => {
                    assert_eq!(d.payload.bytes(), &payload[..]);
                    if e.delivered_at(handle) < 64 {
                        assert!(e.step(Message::ReleaseDelivery(handle)));
                    } else {
                        // Released early: a second release finds nothing.
                        assert!(!e.step(Message::ReleaseDelivery(handle)));
                    }
                    assert_eq!(e.delivered_at(handle), END);
                }
                _ => panic!("a delivery released early did not go up"),
            }
            assert_eq!(recount(&mut e), e.storage());
        }
        assert!(e.take_received().is_none());
        assert_eq!(e.storage(), 0);
    }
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
                assert!(e.delivered_at(handle) < 64);
                assert!(e.step(Message::ReleaseDelivery(handle)));
                assert_eq!(e.delivered_at(handle), END);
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
    fragments_at(id, source, payload, &cuts)
}

/// The fragments of `payload` between the offsets `cuts` (from 0 to its
/// length).
fn fragments_at(id: u16, source: [u8; 4], payload: &[u8], cuts: &[usize]) -> Vec<Vec<u8>> {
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

/// Fragments whose headers carry options (RFC 791 3.2): the offset-zero
/// fragment has a Record Route and a Timestamp, later ones only No
/// Operations. The datagram goes up with the whole offset-zero header
/// (`IpSpec.zero4of`), Total Length set from it, the fragment fields cleared
/// (`reassembled4`) and its Timestamp stamped (`stampHeader4`).
#[test]
fn fragments_with_options_keep_the_first_header() {
    let mut rng = Rng(0x0f7a_0000_0000_0031);
    let mut e = engine();
    let mut now = 0;
    for round in 0..80 {
        now += 1 + rng.below(1000);
        assert!(e.step(Message::Tick(now)));
        let payload = rng.sized(9, 3000);
        let source = remote4(&mut rng);
        let mut parts = fragments(&mut rng, round as u16, source, &payload);
        if parts.len() < 2 {
            continue;
        }
        let first = [7, 7, 4, 0, 0, 0, 0, 1, 68, 8, 5, 0, 0, 0, 0, 0];
        let later = [1, 1, 1, 1];
        for p in parts.iter_mut() {
            let offset = u16::from_be_bytes([p[6], p[7]]) & 0x1fff;
            let options: &[u8] = if offset == 0 {
                &first[..]
            } else if rng.below(2) == 0 {
                &later[..]
            } else {
                &[]
            };
            let ip = Ipv4Slice::from_slice(p).unwrap();
            let mut header = ip.header().to_header();
            let data = ip.payload().payload.to_vec();
            header.options = options.try_into().unwrap();
            header.set_payload_len(data.len()).unwrap();
            header.header_checksum = header.calc_header_checksum();
            let mut packet = Vec::new();
            header.write(&mut packet).unwrap();
            packet.extend_from_slice(&data);
            *p = packet;
        }
        for i in (1..parts.len()).rev() {
            let j = rng.below(i as u64 + 1) as usize;
            parts.swap(i, j);
        }
        let zero = parts
            .iter()
            .find(|p| u16::from_be_bytes([p[6], p[7]]) & 0x1fff == 0)
            .unwrap()
            .clone();
        let mut delivered = Vec::new();
        for p in parts {
            assert!(e.step(Message::Packet4(buf(p), LinkCast::Unicast)));
            assert_eq!(recount(&mut e), e.storage());
            while let Some(o) = e.take_received() {
                delivered.push(o);
            }
        }
        assert_eq!(delivered.len(), 1);
        match delivered.pop() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(d.payload.bytes(), &payload[..]);
                let mut expected = zero[..36].to_vec();
                let total = (36 + payload.len()) as u16;
                expected[2..4].copy_from_slice(&total.to_be_bytes());
                expected[6] &= 0xc0;
                expected[7] = 0;
                expected[30] = 9;
                let stamp = (0x8000_0000 | (now % 0x8000_0000) as u32).to_be_bytes();
                expected[32..36].copy_from_slice(&stamp);
                assert_eq!(d.header.bytes(), &expected[..]);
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
        assert!(e.step(Message::Tick(59_999)));
        assert_eq!(e.slots.len(), 1);
        assert!(e.step(Message::Tick(60_000)));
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

/// A datagram completed while the upper queue is full has no room for its
/// result: it is dropped and its reassembly freed (`Transition.finishFull4`,
/// RFC 1122 3.2.2.3). With room the same datagram is delivered.
#[test]
fn a_finished_datagram_without_room_is_dropped_and_freed() {
    let mut rng = Rng(0x0f11_0000_0000_0077);
    for round in 0..40 {
        let full = round % 2 == 0;
        let mut e = engine();
        let payload = rng.sized(40, 1000);
        let source = remote4(&mut rng);
        let cut = 8 * (1 + rng.below(4) as usize);
        let parts = fragments_at(round as u16, source, &payload, &[0, cut, payload.len()]);
        assert!(e.step(Message::Packet4(buf(parts[1].clone()), LinkCast::Unicast)));
        assert_eq!(e.slots.len(), 1);
        if full {
            while e.received.len() < 64 {
                assert!(e.step(Message::SetTtl(0)));
            }
        }
        let queued = e.received.len();
        assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
        assert!(e.slots.is_empty());
        assert!(e.fragments.is_empty());
        assert_eq!(recount(&mut e), e.storage());
        if full {
            assert_eq!(e.received.len(), queued);
        } else {
            assert_eq!(e.received.len(), queued + 1);
            match e.take_received() {
                Some(Output::Deliver(d, _)) => assert_eq!(d.payload.bytes(), &payload[..]),
                _ => panic!("no delivery"),
            }
        }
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
            options: empty(),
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
        // Off-link sends are at most 576 octets without Path MTU discovery;
        // a larger one goes in fragments unless Don't Fragment is set.
        let fits = on_link || 20 + payload.len() <= 576;
        assert!(e.step(Message::Send(request)));
        if !fits && dont_fragment {
            assert!(matches!(e.take_received(), Some(Output::Refused(_))));
            continue;
        }
        if !fits {
            let mut frames = Vec::new();
            while let Some(f) = e.take_transmitted() {
                frames.push(frame_bytes(&f));
            }
            assert_eq!(tiled(&frames, 576, &[], &[]), payload);
            assert_eq!(recount(&mut e), e.storage());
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

/// Either link-local endpoint keeps the packet on the link (RFC 3927 2.6.2).
#[test]
fn link_local_sends_bypass_the_gateway_and_route_cache() {
    let host = [192, 0, 2, 10];
    let link_local = [169, 254, 1, 2];
    let link_local_source = [169, 254, 1, 10];
    let remote = [8, 8, 8, 8];
    let mut cfg = config();
    cfg.local4.items[0].address = u32::from_be_bytes(host);
    cfg.local4.items[1] = Local4 {
        address: u32::from_be_bytes(link_local_source),
        mask: 0xffff_0000,
    };
    cfg.local4.len = 2;
    let mut e = Engine::new(cfg, 0).unwrap();
    assert_eq!(e.routes.len(), 0);

    for (source, destination, hop, routes) in [
        (host, link_local, link_local, 0),
        (link_local_source, remote, remote, 0),
        (host, remote, GATEWAY4, 1),
        (link_local_source, remote, remote, 1),
    ] {
        let mut request = udp_send(destination, true, &[1, 2, 3]);
        request.source = Address::V4(u32::from_be_bytes(source));
        assert!(e.step(Message::Send(request)));
        let frame = e.take_transmitted().unwrap();
        assert_eq!(frame.next_hop, Address::V4(u32::from_be_bytes(hop)));
        assert_eq!(e.routes.len(), routes);
        assert!(e.take_transmitted().is_none());
    }

    // A Strict Source Route has the same directly reachable first hop.
    for (source, destination) in [(host, link_local), (link_local_source, remote)] {
        let mut request = udp_send(destination, true, &[1, 2, 3]);
        request.source = Address::V4(u32::from_be_bytes(source));
        request.options = Held {
            buf: buf(std::vec![137, 7, 4, 192, 0, 2, 7]),
            span: fictionet_codec::parse::Span { start: 0, end: 7 },
        };
        assert!(e.step(Message::Send(request)));
        let frame = e.take_transmitted().unwrap();
        assert_eq!(frame.next_hop, Address::V4(u32::from_be_bytes(destination)));
        assert_eq!(e.routes.len(), 1);
        assert!(e.take_transmitted().is_none());
    }
}

#[test]
fn a_send_range_past_its_buffer_sends_the_octets_it_reaches() {
    let mut e = engine();
    let data: Vec<u8> = (0..40).collect();
    // (start, end) of the payload range, and the octets that go out.
    let cases: [(usize, usize, &[u8]); 4] = [
        (10, 100, &data[10..]),
        (50, 100, &[]),
        (30, 20, &[]),
        (5, 15, &data[5..15]),
    ];
    for (start, end, sent) in cases {
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes([192, 0, 2, 2])),
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: true,
            options: Held {
                buf: buf(Vec::new()),
                span: fictionet_codec::parse::Span { start: 3, end: 9 },
            },
            payload: Held {
                buf: buf(data.clone()),
                span: fictionet_codec::parse::Span { start, end },
            },
            receiver_limit: None,
            initializing: false,
        };
        assert!(e.step(Message::Send(request)));
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().ihl(), 5);
        assert_eq!(ip.payload().payload, sent);
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// The stamps of Identifications in use (`id_stamps`) follow the history as
/// rows come and expire, across many tuples, and a send never takes an
/// Identification in use for its tuple (RFC 6864 4.3).
#[test]
fn the_identification_index_follows_the_history() {
    let mut rng = Rng(0x1d1d_0000_0000_0007);
    let mut e = engine();
    let life = e.config.mdl();
    let mut now = 0u64;
    // When each (peer, Identification) was last taken.
    let mut taken = std::collections::HashMap::new();
    for _ in 0..3000 {
        now += rng.below(life / 200);
        assert!(e.step(Message::Tick(now)));
        let peer = [192, 0, 2, 2 + rng.below(6) as u8];
        let payload = rng.sized(1, 60);
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes(peer)),
            protocol: 17,
            tos: 0,
            hop_limit: Some(9),
            dont_fragment: false,
            options: empty(),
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
        if e.step(Message::Send(request)) {
            if let Some(frame) = e.take_transmitted() {
                let bytes = frame_bytes(&frame);
                let id = Ipv4Slice::from_slice(&bytes)
                    .unwrap()
                    .header()
                    .identification();
                if let Some(at) = taken.insert((peer, id), now) {
                    assert!(
                        now - at >= life,
                        "{id} reused for {peer:?} after {}",
                        now - at
                    );
                }
            }
        }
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
    let mut e: Ip<Buf, 64, 8, 128, 1024> = Ip::new(config(), 0).unwrap();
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
            options: empty(),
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

/// RFC 1122 3.2.2.6: an Echo Request larger than the path goes back with
/// all of its data, in fragments, and the fragments put together are the
/// reply.
#[test]
fn an_echo_request_larger_than_the_path_is_answered_whole_in_fragments() {
    let mut rng = Rng(0xec40_0000_0000_0021);
    let mut cfg = config();
    cfg.mtu4 = 300;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    for _ in 0..50 {
        let id = rng.next() as u16;
        let seq = rng.next() as u16;
        let data = rng.sized(300, 1500);
        let source = [192, 0, 2, 2 + rng.below(250) as u8];
        let mut packet = Vec::new();
        PacketBuilder::ipv4(source, HOST4, 64)
            .icmpv4_echo_request(id, seq)
            .write(&mut packet, &data)
            .unwrap();
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert!(e.emit_icmp());
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert!(frames.len() >= 2);
        for f in &frames {
            assert!(f.len() <= 300);
        }
        let message = tiled(&frames, 300, &[], &[]);
        assert!(sums_to_ones(&[&message]));
        let icmp = Icmpv4Slice::from_slice(&message).unwrap();
        match icmp.icmp_type() {
            Icmpv4Type::EchoReply(echo) => {
                assert_eq!(echo.id, id);
                assert_eq!(echo.seq, seq);
            }
            _ => panic!("not an echo reply"),
        }
        assert_eq!(icmp.payload(), &data[..]);
        assert!(e.icmp.is_empty());
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// A waiting message with no next hop goes back up refused, carrying the
/// octets the engine would have sent (`Transition.emitIcmpNoRoute`): the
/// same Echo Reply, sent where a gateway exists, has exactly that ICMP
/// message, checksum included.
#[test]
fn an_unroutable_icmp_message_is_refused_with_its_encoding() {
    let mut rng = Rng(0xec40_0000_0000_0011);
    let mut lone = config();
    lone.gateways4 = List::<u32>::EMPTY;
    let mut lone = match Engine::new(lone, 0) {
        Some(e) => e,
        None => panic!("a valid configuration is refused"),
    };
    let mut routed = engine();
    for _ in 0..100 {
        let id = rng.next() as u16;
        let seq = rng.next() as u16;
        let data = rng.sized(0, 1000);
        let source = [198, 51, 100, 1 + rng.below(250) as u8];
        let mut packet = Vec::new();
        PacketBuilder::ipv4(source, HOST4, 64)
            .icmpv4_echo_request(id, seq)
            .write(&mut packet, &data)
            .unwrap();
        assert!(lone.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        assert!(routed.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert!(lone.emit_icmp());
        assert!(routed.emit_icmp());
        assert!(lone.take_transmitted().is_none());
        let refused = match lone.take_received() {
            Some(Output::Refused(r)) => r,
            _ => panic!("no refusal"),
        };
        // The routed reply goes off-link, so in fragments of 576 octets when
        // larger (RFC 1122 3.3.3); put together they are the refused payload.
        let mut frames = Vec::new();
        while let Some(f) = routed.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert_eq!(refused.payload.bytes(), &tiled(&frames, 576, &[], &[])[..]);
        assert_eq!(refused.protocol, 1);
        assert_eq!(refused.destination, Address::V4(u32::from_be_bytes(source)));
        assert!(sums_to_ones(&[refused.payload.bytes()]));
        assert_eq!(recount(&mut lone), lone.storage());
    }
}

/// A UDP datagram from `source` with the options area `options` (a multiple
/// of four octets, at most 40).
fn with_options(rng: &mut Rng, source: [u8; 4], options: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut header =
        Ipv4Header::new(payload.len() as u16, 64, IpNumber::UDP, source, HOST4).unwrap();
    header.identification = rng.next() as u16;
    header.options = options.try_into().unwrap();
    // Total Length is still the one `new` set, without the options.
    header.set_payload_len(payload.len()).unwrap();
    let mut out = Vec::new();
    header.write(&mut out).unwrap();
    out.extend_from_slice(payload);
    out
}

/// The ICMP message of the one frame the engine sends next: type, code and
/// the octet at offset 4 (a Parameter Problem's pointer), and its quote.
fn sent_error(e: &mut Engine) -> (u8, u8, u8, Vec<u8>) {
    assert!(e.emit_icmp());
    let frame = e.take_transmitted().unwrap();
    let bytes = frame_bytes(&frame);
    let ip = Ipv4Slice::from_slice(&bytes).unwrap();
    let icmp = ip.payload().payload;
    assert!(sums_to_ones(&[icmp]));
    (icmp[0], icmp[1], icmp[4], icmp[8..].to_vec())
}

/// The options of a received datagram (RFC 791 3.1; RFC 1122 3.2.1.8,
/// 3.2.2.5, 3.3.5): a faulty one gets a Parameter Problem pointing at it
/// and an incomplete source route a Source Route Failed, neither delivered;
/// clean ones are delivered with every Timestamp stamped
/// (`IpSpec.stampHeader4`).
#[test]
fn options_are_checked_stamped_and_reported() {
    let mut rng = Rng(0x0971_0000_0000_0029);
    let mut e = engine();
    let mut now = 0;
    for _ in 0..100 {
        now += 1 + rng.below(1 << 40);
        assert!(e.step(Message::Tick(now)));
        let source = remote4(&mut rng);
        let payload = rng.sized(1, 300);
        // A Record Route whose pointer is below its least legal value 4.
        let low = rng.below(4) as u8;
        let packet = with_options(&mut rng, source, &[7, 7, low, 0, 0, 0, 0, 1], &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        assert!(e.take_received().is_none());
        let (kind, code, pointer, quote) = sent_error(&mut e);
        assert_eq!((kind, code, pointer), (12, 0, 22));
        assert_eq!(&quote[..], &packet[..quote.len()]);
        // A Loose Source Route with an address still to visit.
        let hop = remote4(&mut rng);
        let route = [131, 7, 4, hop[0], hop[1], hop[2], hop[3], 1];
        let packet = with_options(&mut rng, source, &route, &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        assert!(e.take_received().is_none());
        let (kind, code, _, quote) = sent_error(&mut e);
        assert_eq!((kind, code), (3, 5));
        assert_eq!(&quote[..], &packet[..quote.len()]);
        // A Timestamp of flag 0 or 1 with room for its next entry.
        let flag = rng.below(2) as u8;
        let entry = 4 + 4 * flag as usize;
        let slots = 1 + rng.below(2) as usize;
        let used = rng.below(slots as u64) as usize;
        let len = 4 + entry * slots;
        let mut area = std::vec![0u8; len.div_ceil(4) * 4];
        area[0] = 68;
        area[1] = len as u8;
        area[2] = (5 + entry * used) as u8;
        area[3] = (rng.below(15) as u8) << 4 | flag;
        let packet = with_options(&mut rng, source, &area, &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        let header = match e.take_received() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(d.payload.bytes(), &payload[..]);
                let header = d.header.bytes().to_vec();
                assert!(e.step(Message::ReleaseDelivery(handle)));
                header
            }
            _ => panic!("no delivery"),
        };
        let at = 20 + 5 + entry * used - 1;
        let mut expected = packet[..header.len()].to_vec();
        expected[22] += entry as u8;
        if flag == 1 {
            expected[at..at + 4].copy_from_slice(&HOST4);
        }
        let stamp = (0x8000_0000 | (now % 0x8000_0000) as u32).to_be_bytes();
        let value = at + entry - 4;
        expected[value..value + 4].copy_from_slice(&stamp);
        assert_eq!(header, expected);
        // A full Timestamp counts one more overflow; at 15 it is a fault.
        let overflow = rng.below(16) as u8;
        let full = [68, 8, 9, overflow << 4, 0, 0, 0, 0];
        let packet = with_options(&mut rng, source, &full, &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        if overflow == 15 {
            assert!(e.take_received().is_none());
            let (kind, _, pointer, _) = sent_error(&mut e);
            assert_eq!((kind, pointer), (12, 23));
        } else {
            match e.take_received() {
                Some(Output::Deliver(d, handle)) => {
                    let mut expected = packet[..28].to_vec();
                    expected[23] = (overflow + 1) << 4;
                    assert_eq!(d.header.bytes(), &expected[..]);
                    assert!(e.step(Message::ReleaseDelivery(handle)));
                }
                _ => panic!("no delivery"),
            }
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// `packet` with the options area `options` (a multiple of four octets)
/// put after its IPv4 header, the header's lengths and checksum set.
fn insert_options(packet: &[u8], options: &[u8]) -> Vec<u8> {
    let ip = Ipv4Slice::from_slice(packet).unwrap();
    let mut header = ip.header().to_header();
    let data = ip.payload().payload.to_vec();
    header.options = options.try_into().unwrap();
    header.set_payload_len(data.len()).unwrap();
    header.header_checksum = header.calc_header_checksum();
    let mut out = Vec::new();
    header.write(&mut out).unwrap();
    out.extend_from_slice(&data);
    out
}

/// An Echo Request with a completed Loose Source Route, a Record Route and
/// a Timestamp is answered with them reflected (RFC 1122 3.2.2.6,
/// 3.2.1.8(c); `IpSpec.echoReply4`, `echoOptions4`): to the last gateway of
/// the route, the route reversed with the sender last, this host recorded
/// in the Record Route, the Timestamp as stamped on arrival.
#[test]
fn an_echo_request_with_options_is_answered_with_them_reflected() {
    let mut rng = Rng(0xec40_0000_0000_0041);
    let mut e = engine();
    let mut now = 0;
    for _ in 0..100 {
        now += 1 + rng.below(1 << 30);
        assert!(e.step(Message::Tick(now)));
        let id = rng.next() as u16;
        let data = rng.sized(0, 400);
        let sender = [192, 0, 2, 2 + rng.below(100) as u8];
        let g1 = [192, 0, 2, 110 + rng.below(50) as u8];
        let g2 = [192, 0, 2, 170 + rng.below(50) as u8];
        let mut options = std::vec![131, 11, 12];
        options.extend_from_slice(&g1);
        options.extend_from_slice(&g2);
        options.extend_from_slice(&[7, 7, 4, 0, 0, 0, 0]);
        options.extend_from_slice(&[68, 8, 5, 0, 0, 0, 0, 0]);
        options.extend_from_slice(&[0, 0]);
        let mut packet = Vec::new();
        PacketBuilder::ipv4(sender, HOST4, 64)
            .icmpv4_echo_request(id, 1)
            .write(&mut packet, &data)
            .unwrap();
        let packet = insert_options(&packet, &options);
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        assert!(frame.next_hop.same(&Address::V4(u32::from_be_bytes(g2))));
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().destination(), g2);
        assert_eq!(
            ip.header().header_checksum(),
            ip.header().to_header().calc_header_checksum()
        );
        let mut expected = std::vec![131, 11, 4];
        expected.extend_from_slice(&g1);
        expected.extend_from_slice(&sender);
        expected.extend_from_slice(&[7, 7, 8]);
        expected.extend_from_slice(&HOST4);
        let stamp = (0x8000_0000 | (now % 0x8000_0000) as u32).to_be_bytes();
        expected.extend_from_slice(&[68, 8, 9, 0]);
        expected.extend_from_slice(&stamp);
        expected.extend_from_slice(&[0, 0]);
        assert_eq!(ip.header().options(), &expected[..]);
        let icmp = Icmpv4Slice::from_slice(ip.payload().payload).unwrap();
        assert!(sums_to_ones(&[ip.payload().payload]));
        assert!(matches!(icmp.icmp_type(), Icmpv4Type::EchoReply(echo) if echo.id == id));
        assert_eq!(icmp.payload(), &data[..]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// A send with options (RFC 791 3.1; RFC 1122 3.2.1.8; `IpSpec.Sendable4`,
/// `Emits4`): sound ones go out padded to IHL, a Timestamp with nothing
/// recorded stamped by the sender; unsound ones are refused.
#[test]
fn sends_with_options_go_out_stamped_or_are_refused() {
    let mut rng = Rng(0x5e4d_0000_0000_0043);
    let mut e = engine();
    let mut now = 0;
    let send = |options: &[u8], destination: [u8; 4]| Send {
        source: Address::V4(u32::from_be_bytes(HOST4)),
        destination: Address::V4(u32::from_be_bytes(destination)),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        dont_fragment: true,
        options: Held {
            buf: buf(options.to_vec()),
            span: fictionet_codec::parse::Span {
                start: 0,
                end: options.len(),
            },
        },
        payload: Held {
            buf: buf(std::vec![9u8; 100]),
            span: fictionet_codec::parse::Span { start: 0, end: 100 },
        },
        receiver_limit: None,
        initializing: false,
    };
    let refused = [
        // Two Record Routes.
        std::vec![7, 7, 4, 0, 0, 0, 0, 7, 7, 4, 0, 0, 0, 0],
        // A Stream Identifier.
        std::vec![136, 4, 0, 1],
        // A Security option with an unassigned level, and one of length 4.
        std::vec![130, 11, 0x12, 0x34, 0, 0, 0, 0, 0, 0, 0],
        std::vec![130, 4, 0, 0],
        // Loose and Strict Source Routes together.
        std::vec![131, 7, 4, 192, 0, 2, 7, 137, 7, 4, 192, 0, 2, 8],
        std::vec![137, 7, 4, 192, 0, 2, 8, 131, 7, 4, 192, 0, 2, 7],
        // A nonzero octet after End of Option List.
        std::vec![0, 0, 1, 0],
        // A Timestamp of flag 2, and a misaligned pointer.
        std::vec![68, 8, 5, 2, 0, 0, 0, 0],
        std::vec![68, 12, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        // More than 40 octets.
        std::vec![1; 44],
    ];
    for options in refused.iter() {
        assert!(e.step(Message::Send(send(options, [192, 0, 2, 9]))));
        assert!(matches!(e.take_received(), Some(Output::Refused(_))));
        assert!(e.take_transmitted().is_none());
    }
    // A Strict Source Route with an ordinary off-link first hop is refused.
    let strict = [137, 7, 4, 192, 0, 2, 7];
    assert!(e.step(Message::Send(send(&strict, [198, 51, 100, 7]))));
    assert!(matches!(e.take_received(), Some(Output::Refused(_))));
    assert!(e.step(Message::Send(send(&strict, [192, 0, 2, 9]))));
    assert!(e.take_transmitted().is_some());
    for _ in 0..50 {
        now += 1 + rng.below(1 << 30);
        assert!(e.step(Message::Tick(now)));
        let flag = [0u8, 1, 3][rng.below(3) as usize];
        let mut options = std::vec![7, 7, 4, 0, 0, 0, 0];
        if flag == 0 {
            options.extend_from_slice(&[68, 8, 5, 0, 0, 0, 0, 0]);
        } else {
            options.extend_from_slice(&[68, 12, 5, flag]);
            let named = if flag == 3 { HOST4 } else { [0; 4] };
            options.extend_from_slice(&named);
            options.extend_from_slice(&[0; 4]);
        }
        assert!(e.step(Message::Send(send(&options, [192, 0, 2, 9]))));
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(
            ip.header().header_checksum(),
            ip.header().to_header().calc_header_checksum()
        );
        assert_eq!(usize::from(ip.header().total_len()), bytes.len());
        let stamp = (0x8000_0000 | (now % 0x8000_0000) as u32).to_be_bytes();
        let mut expected = options.clone();
        if flag == 0 {
            expected[9] = 9;
            expected[11..15].copy_from_slice(&stamp);
        } else {
            expected[9] = 13;
            expected[11..15].copy_from_slice(&HOST4);
            expected[15..19].copy_from_slice(&stamp);
        }
        expected.resize(expected.len().div_ceil(4) * 4, 0);
        assert_eq!(ip.header().options(), &expected[..]);
        assert_eq!(ip.payload().payload, &[9u8; 100][..]);
        assert_eq!(recount(&mut e), e.storage());
    }
    // A Timestamp whose length reaches into the IHL padding: on the wire it is
    // the option its length octet says (RFC 791 3.1), and it goes out stamped.
    for asked in [
        std::vec![68u8, 8, 5, 0, 0, 0, 0],
        std::vec![68u8, 12, 5, 0, 0, 0, 0, 0, 0, 0],
    ] {
        assert!(e.step(Message::Send(send(&asked, [192, 0, 2, 9]))));
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        let stamp = (0x8000_0000 | (now % 0x8000_0000) as u32).to_be_bytes();
        let mut expected = asked.clone();
        expected.resize(expected.len().div_ceil(4) * 4, 0);
        expected[2] = 9;
        expected[4..8].copy_from_slice(&stamp);
        assert_eq!(ip.header().options(), &expected[..]);
    }
}

/// A Fragmentation Needed and DF Set from `router` about `quote`, reporting
/// `mtu` (RFC 1191 4).
fn too_big4(router: [u8; 4], quote: &[u8], mtu: u16) -> Vec<u8> {
    let mut packet = Vec::new();
    PacketBuilder::ipv4(router, HOST4, 64)
        .icmpv4(Icmpv4Type::DestinationUnreachable(
            etherparse::icmpv4::DestUnreachableHeader::FragmentationNeeded { next_hop_mtu: mtu },
        ))
        .write(&mut packet, quote)
        .unwrap();
    packet
}

/// IPv4 Path MTU Discovery (RFC 1191 3, 5, 6.2-6.4; `IpSpec.receivedPmtu`,
/// `reportReceived`): a Too Big whose quote names a sent packet lowers the
/// path's estimate to max(68, min(estimate, reported)), to the plateau below
/// it when the router reports 0, and never raises it; a lower estimate is
/// noticed before the transport error. A quote of nothing sent changes no
/// estimate; the transport error still goes up.
#[test]
fn too_big_lowers_the_estimate_of_a_sent_path() {
    let mut cfg = config();
    cfg.discover4 = true;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    let destination = [192, 0, 2, 9];
    let payload = std::vec![5u8; 1000];
    let request = || Send {
        source: Address::V4(u32::from_be_bytes(HOST4)),
        destination: Address::V4(u32::from_be_bytes(destination)),
        protocol: 17,
        tos: 0,
        hop_limit: None,
        dont_fragment: true,
        options: empty(),
        payload: Held {
            buf: buf(payload.clone()),
            span: fictionet_codec::parse::Span {
                start: 0,
                end: payload.len(),
            },
        },
        receiver_limit: Some(1500),
        initializing: false,
    };
    assert!(e.step(Message::Send(request())));
    let sent = frame_bytes(&e.take_transmitted().unwrap());
    let estimate = |e: &Engine| {
        e.emtu_s4(
            u32::from_be_bytes(HOST4),
            u32::from_be_bytes(destination),
            0,
        )
    };
    assert_eq!(estimate(&e), 1500);
    let router = [192, 0, 2, 254];
    // In turn: reported, the estimate after it, whether it is noticed.
    let steps: [(u16, u64, bool); 5] = [
        (1200, 1200, true),
        (1400, 1200, false),
        // Reported 0: the quote's Total Length (1028) is below 1200, so
        // the plateau below 1028.
        (0, 1006, true),
        (30, 68, true),
        (68, 68, false),
    ];
    for (reported, after, noticed) in steps {
        let packet = too_big4(router, &sent[..28], reported);
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert_eq!(estimate(&e), after);
        if noticed {
            match e.take_received() {
                Some(Output::PathMtuChanged(n)) => assert_eq!(n.mtu as u64, after),
                _ => panic!("no notice"),
            }
        }
        assert!(matches!(e.take_received(), Some(Output::TransportError(_))));
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
    // RFC 1191 3: "it MUST reduce its estimate of the PMTU for the relevant
    // path". A quote that names nothing in the sent history (this engine
    // sent nothing) lowers the estimate of the path its header names.
    let mut foreign = sent[..28].to_vec();
    foreign[27] ^= 1;
    let mut fresh: Engine = Ip::new(cfg, 0).unwrap();
    assert!(fresh.step(Message::Packet4(
        buf(too_big4(router, &foreign, 600)),
        LinkCast::Unicast
    )));
    assert_eq!(estimate(&fresh), 600);
    match fresh.take_received() {
        Some(Output::PathMtuChanged(n)) => assert_eq!(n.mtu, 600),
        _ => panic!("no notice"),
    }
    assert!(matches!(
        fresh.take_received(),
        Some(Output::TransportError(_))
    ));
    assert!(fresh.take_received().is_none());
    assert_eq!(recount(&mut fresh), fresh.storage());
    // A quote too short to hold an IPv4 header names no path.
    let mut headless: Engine = Ip::new(cfg, 0).unwrap();
    assert!(headless.step(Message::Packet4(
        buf(too_big4(router, &sent[..19], 600)),
        LinkCast::Unicast
    )));
    assert_eq!(estimate(&headless), 1500);
    assert!(headless.paths.is_empty());
    assert!(e.step(Message::Packet4(
        buf(too_big4(router, &foreign, 600)),
        LinkCast::Unicast
    )));
    assert_eq!(estimate(&e), 68);
    assert!(matches!(e.take_received(), Some(Output::TransportError(_))));
    assert!(e.take_received().is_none());
    // A quote with any other version holds no IPv4 header and names no
    // path; the same quote with version 4 does.
    for version in 0u8..16 {
        let mut other: Engine = Ip::new(cfg, 0).unwrap();
        assert!(other.step(Message::Send(request())));
        assert!(other.take_transmitted().is_some());
        let mut quote = sent[..28].to_vec();
        quote[0] = (quote[0] & 15) | (version << 4);
        assert!(other.step(Message::Packet4(
            buf(too_big4(router, &quote, 600)),
            LinkCast::Unicast
        )));
        assert_eq!(estimate(&other), if version == 4 { 600 } else { 1500 });
        while other.take_received().is_some() {}
        assert_eq!(recount(&mut other), other.storage());
    }
    // The history tells which path a quote is about when the quoted
    // header no longer does: the TOS octet can change in transit (RFC 3168
    // 5). Here the quote comes back with TOS 3. A quote of the whole
    // 1020-octet packet, longer than the 548 octets the history keeps, is
    // compared on those 548: it names the packet even when an octet past
    // them differs, and the path lowered is the one of the TOS it was sent
    // with (0). With an octet inside them changed the history does not name
    // it, and the path lowered is the one of the quoted TOS.
    assert_eq!(sent.len(), 1020);
    for (flip, lowered) in [(None, 0u8), (Some(700), 0), (Some(500), 3)] {
        let mut long: Engine = Ip::new(cfg, 0).unwrap();
        assert!(long.step(Message::Send(request())));
        assert!(long.take_transmitted().is_some());
        let mut quote = sent.clone();
        quote[1] = 3;
        if let Some(at) = flip {
            quote[at] ^= 1;
        }
        assert!(long.step(Message::Packet4(
            buf(too_big4(router, &quote, 1200)),
            LinkCast::Unicast
        )));
        for tos in [0u8, 3] {
            let estimate = long.emtu_s4(
                u32::from_be_bytes(HOST4),
                u32::from_be_bytes(destination),
                tos,
            );
            assert_eq!(estimate, if tos == lowered { 1200 } else { 1500 });
        }
        assert_eq!(recount(&mut long), long.storage());
    }
}

#[test]
fn a_probe_goes_out_only_when_the_path_allows_it() {
    let mut cfg = config();
    cfg.discover4 = true;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    let source = Address::V4(u32::from_be_bytes(HOST4));
    let destination = Address::V4(u32::from_be_bytes([192, 0, 2, 9]));
    let request = |size: usize, dont_fragment: bool| {
        let payload = std::vec![5u8; size];
        Send {
            source,
            destination,
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment,
            options: empty(),
            payload: Held {
                buf: buf(payload.clone()),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: payload.len(),
                },
            },
            receiver_limit: Some(1500),
            initializing: false,
        }
    };
    let paths = |e: &Engine| {
        (0..e.paths.len())
            .map(|i| {
                e.paths.get(i).map(|p| {
                    (
                        p.source,
                        p.destination,
                        p.tos,
                        p.mtu,
                        p.last_error,
                        p.last_increase,
                        p.last_probe,
                        p.probe_mtu,
                    )
                })
            })
            .collect::<Vec<_>>()
    };
    let refused = |e: &mut Engine, size: usize, dont_fragment: bool, mtu: u32| {
        let before = paths(e);
        let storage = e.storage();
        assert!(e.step(Message::Probe(request(size, dont_fragment), mtu)));
        assert!(matches!(e.take_received(), Some(Output::Refused(_))));
        assert!(e.take_received().is_none());
        assert!(e.take_transmitted().is_none());
        assert_eq!(paths(e), before);
        assert_eq!(e.storage(), storage);
    };
    // No entry for the path: its estimate is the first-hop MTU, which no
    // probe may exceed (`ProbeSendable`).
    refused(&mut e, 1480, true, 1500);
    // A Too Big at 0 lowers the path to 1200.
    assert!(e.step(Message::Send(request(1000, true))));
    let sent = frame_bytes(&e.take_transmitted().unwrap());
    let router = [192, 0, 2, 254];
    let packet = too_big4(router, &sent[..28], 1200);
    assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
    while e.take_received().is_some() {}
    // Within five minutes of the error no probe goes (RFC 1191 3).
    refused(&mut e, 1480, true, 1500);
    assert!(e.step(Message::Tick(300000)));
    // A size that is not the packet's, one above the first-hop MTU, one not
    // above the estimate, and one without Don't Fragment are refused.
    refused(&mut e, 1000, true, 1500);
    refused(&mut e, 1481, true, 1501);
    refused(&mut e, 1180, true, 1200);
    refused(&mut e, 1480, false, 1500);
    // A 1500-octet probe goes whole, with Don't Fragment and ID 0, and the
    // path records it; the estimate stays until it is confirmed.
    let storage = e.storage();
    assert!(e.step(Message::Probe(request(1480, true), 1500)));
    assert!(e.take_received().is_none());
    let frame = frame_bytes(&e.take_transmitted().unwrap());
    assert_eq!(frame.len(), 1500);
    assert_eq!(frame[6] & 0x40, 0x40);
    assert_eq!(&frame[4..6], &[0, 0]);
    let path = *e.paths.get(e.paths.len() - 1).unwrap();
    assert_eq!(path.mtu, 1200);
    assert_eq!(path.last_probe, Some(300000));
    assert_eq!(path.probe_mtu, Some(1500));
    assert_eq!(recount(&mut e), e.storage());
    assert!(e.storage() >= storage);
    // The next probe waits for the probe interval.
    refused(&mut e, 1480, true, 1500);
    // The transport confirms the probe: the estimate rises to it.
    assert!(e.step(Message::ProbeSucceeded {
        source,
        destination,
        tos: 0,
        mtu: 1500,
    }));
    let path = *e.paths.get(e.paths.len() - 1).unwrap();
    assert_eq!(path.mtu, 1500);
    assert_eq!(path.probe_mtu, None);
    assert_eq!(recount(&mut e), e.storage());
}

/// Checks the fragments `frames` of one datagram against RFC 791 3.2
/// (`IpSpec.Fragments4`) and returns its data in order: each within `emtu`
/// with a valid checksum, one Identification, Don't Fragment clear, More
/// Fragments on all but the last, offsets that tile the data, each but the
/// last a multiple of eight octets, the first with `first` as its options
/// and later ones with `later`.
fn tiled(frames: &[Vec<u8>], emtu: usize, first: &[u8], later: &[u8]) -> Vec<u8> {
    let mut data = Vec::new();
    let id = Ipv4Slice::from_slice(&frames[0])
        .unwrap()
        .header()
        .identification();
    for (k, bytes) in frames.iter().enumerate() {
        assert!(bytes.len() <= emtu);
        let ip = Ipv4Slice::from_slice(bytes).unwrap();
        let h = ip.header();
        assert_eq!(h.header_checksum(), h.to_header().calc_header_checksum());
        assert_eq!(usize::from(h.total_len()), bytes.len());
        assert_eq!(h.identification(), id);
        assert!(!h.dont_fragment());
        assert_eq!(h.more_fragments(), k + 1 < frames.len());
        assert_eq!(usize::from(h.fragments_offset().byte_offset()), data.len());
        let part = ip.payload().payload;
        assert!(!part.is_empty());
        if k + 1 < frames.len() {
            assert_eq!(part.len() % 8, 0);
        }
        let options = if k == 0 { first } else { later };
        assert_eq!(h.options(), options);
        data.extend_from_slice(part);
    }
    data
}

/// A send too large for EMTU_S with Don't Fragment clear goes in fragments
/// (RFC 791 3.2; RFC 1122 3.3.3; `Transition.sendFragments4`): the first
/// carries every option, later ones the copied ones (here the Loose Source
/// Route, not the Record Route).
#[test]
fn a_large_send_goes_in_fragments() {
    let mut rng = Rng(0xf4a6_0000_0000_0051);
    let mut e = engine();
    for _ in 0..40 {
        let payload = rng.sized(1500, 9000);
        let options = [131, 7, 4, 192, 0, 2, 7, 1, 7, 7, 4, 0, 0, 0, 0, 0];
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes([192, 0, 2, 9])),
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: false,
            options: Held {
                buf: buf(options.to_vec()),
                span: fictionet_codec::parse::Span { start: 0, end: 16 },
            },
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
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert!(frames.len() >= 2);
        let data = tiled(&frames, 1500, &options, &[131, 7, 4, 192, 0, 2, 7, 0]);
        assert_eq!(data, payload);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
    // With discovery on and a history of four rows, a send of more than four
    // fragments pushes out its own first ones; the history keeps
    // the newest four and is charged for those alone.
    let mut cfg = config();
    cfg.discover4 = true;
    let mut small: Ip<Buf, 64, 8, 128, 4> = Ip::new(cfg, 0).unwrap();
    for _ in 0..20 {
        let payload = rng.sized(1500, 9000);
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes([192, 0, 2, 9])),
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: false,
            options: empty(),
            payload: Held {
                buf: buf(payload.clone()),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: payload.len(),
                },
            },
            receiver_limit: Some(65535),
            initializing: false,
        };
        assert!(small.step(Message::Send(request)));
        let mut frames = Vec::new();
        while let Some(f) = small.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert_eq!(tiled(&frames, 1500, &[], &[]), payload);
        assert_eq!(small.sent.len(), frames.len().min(4));
        let mut kept = 0;
        for i in 0..small.sent.len() {
            kept += sent_storage(small.sent.get(i).unwrap());
        }
        // Only the history and the identification are left.
        assert_eq!(small.storage(), kept + 9);
        assert!(small.step(Message::Tick(small.now() + 10_000_000)));
        assert_eq!(small.storage(), 0);
    }
}

/// The fragments follow RFC 791 3.2's procedure: the first carries its room
/// cut to a multiple of eight, and each remainder goes whole when it fits
/// after a later header. 97 data octets at an MTU of 70 with 20-octet headers
/// go as 48 then 49 (not 48, 48 and 1); every length is checked against the
/// procedure computed here.
#[test]
fn fragments_follow_the_rfc_791_procedure() {
    let mut cfg = config();
    cfg.mtu4 = 70;
    let mut e = Engine::new(cfg, 0).unwrap();
    for length in 51..400usize {
        let payload = std::vec![7u8; length];
        let request = udp_send([192, 0, 2, 9], false, &payload);
        assert!(e.step(Message::Send(request)));
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        let mut expected = std::vec![48usize];
        let mut rest = length - 48;
        while rest > 50 {
            expected.push(48);
            rest -= 48;
        }
        expected.push(rest);
        let sizes: Vec<usize> = frames.iter().map(|f| f.len() - 20).collect();
        assert_eq!(sizes, expected, "length {length}");
        assert_eq!(tiled(&frames, 70, &[], &[]), payload);
        if length == 97 {
            assert_eq!(sizes, [48, 49]);
        }
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
        assert!(e.step(Message::Tick(e.now() + 10_000_000)));
    }
}

/// A send the host can fragment is never refused (`IpSpec.Fragmentable4`,
/// `Transition.refuse`): at MTU 100 with discovery on and the sent history
/// full, 120 data octets go as RFC 791 3.2's two fragments (80 and 40 data
/// octets) when the budget holds them. With one octet less the send waits:
/// `step` returns false, the engine is unchanged and nothing is handed back
/// refused.
#[test]
fn a_fragmentable_send_waits_for_room() {
    let mut cfg = config();
    cfg.mtu4 = 100;
    cfg.discover4 = true;
    let fill = |e: &mut Engine| {
        for k in 0..256usize {
            let small = udp_send([192, 0, 2, 9], true, &std::vec![1u8; k % 9]);
            assert!(e.step(Message::Send(small)));
            assert!(e.take_transmitted().is_some());
        }
        assert_eq!(e.sent.len(), 256);
    };
    let payload = std::vec![7u8; 120];
    let mut roomy: Engine = Ip::new(cfg, 0).unwrap();
    fill(&mut roomy);
    let before = roomy.storage();
    assert!(roomy.step(Message::Send(udp_send([192, 0, 2, 9], false, &payload))));
    let after = roomy.storage();
    for (budget, taken) in [(after, true), (after - 1, false)] {
        cfg.state_budget = budget;
        let mut e: Engine = Ip::new(cfg, 0).unwrap();
        fill(&mut e);
        assert_eq!(e.storage(), before);
        let recent = e.recent.len();
        let step = e.step(Message::Send(udp_send([192, 0, 2, 9], false, &payload)));
        assert_eq!(step, taken, "budget {budget}");
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert!(e.take_received().is_none());
        if taken {
            let sizes: Vec<usize> = frames.iter().map(|f| f.len()).collect();
            assert_eq!(sizes, [100, 60]);
            assert_eq!(tiled(&frames, 100, &[], &[]), payload);
            assert_eq!(e.recent.len(), recent + 1);
        } else {
            assert!(frames.is_empty());
            assert_eq!(e.storage(), before);
            assert_eq!(e.recent.len(), recent);
            assert_eq!(e.sent.len(), 256);
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// A fragmentable send whose plan has more fragments than the transmit
/// queue has rows can never go, so it is refused (`IpSpec.Fragmentable4`
/// counts the rows; RFC 1122 3.4: SEND may return an error), while a plan
/// of exactly as many fragments as rows goes. MTU 100: 80 data octets a
/// fragment, so 64 * 80 octets make 64 fragments and one more octet 65.
#[test]
fn a_send_with_more_fragments_than_rows_is_refused() {
    let mut cfg = config();
    cfg.mtu4 = 100;
    for (length, goes) in [(64 * 80, true), (64 * 80 + 1, false)] {
        let mut e: Engine = Ip::new(cfg, 0).unwrap();
        let payload = std::vec![5u8; length];
        let taken = e.step(Message::Send(udp_send([192, 0, 2, 9], false, &payload)));
        assert!(taken, "length {length}");
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        if goes {
            assert_eq!(frames.len(), 64);
            assert_eq!(tiled(&frames, 100, &[], &[]), payload);
            assert!(e.take_received().is_none());
        } else {
            assert!(frames.is_empty());
            assert!(matches!(e.take_received(), Some(Output::Refused(_))));
            assert_eq!(e.recent.len(), 0);
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// An ICMP message whose plan has more fragments than the transmit queue
/// has rows can never go, so it goes back up refused with the queue emptied
/// (`Transition.emitIcmpTooMany`), while a plan of exactly as many
/// fragments as rows goes. MTU 100: 80 data octets a fragment, so an Echo
/// Reply of 64 * 80 octets makes 64 fragments and one more octet 65.
#[test]
fn an_icmp_message_with_more_fragments_than_rows_is_refused() {
    let mut cfg = config();
    cfg.mtu4 = 100;
    for (length, goes) in [(64 * 80, true), (64 * 80 + 1, false)] {
        let mut e: Engine = Ip::new(cfg, 0).unwrap();
        let data = std::vec![7u8; length - 8];
        assert!(e.step(Message::Packet4(
            buf(echo_request4(3, &data)),
            LinkCast::Unicast
        )));
        assert_eq!(e.icmp.len(), 1);
        assert!(e.emit_icmp(), "length {length}");
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        if goes {
            assert_eq!(frames.len(), 64);
            let message = tiled(&frames, 100, &[], &[]);
            assert_eq!(message.len(), length);
            assert_eq!(&message[8..], &data[..]);
            assert!(e.take_received().is_none());
        } else {
            assert!(frames.is_empty());
            match e.take_received() {
                Some(Output::Refused(r)) => assert_eq!(r.payload.len(), length as u64),
                _ => panic!("not refused"),
            }
            assert_eq!(e.recent.len(), 0);
        }
        assert_eq!(e.icmp.len(), 0);
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// An IPv4 message too large to go whole and not marked to go in fragments
/// goes back up refused with the queue emptied
/// (`Transition.emitIcmpTooLarge`), and the message behind it goes next.
/// Every message the engine queues itself is marked to go in fragments, so
/// the head is unmarked here by hand. MTU 100: an Echo Reply with 200 data
/// octets is 228 octets whole.
#[test]
fn an_icmp_message_too_large_to_go_whole_is_refused() {
    let mut cfg = config();
    cfg.mtu4 = 100;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    let data = std::vec![9u8; 200];
    for _ in 0..2 {
        assert!(e.step(Message::Packet4(
            buf(echo_request4(3, &data)),
            LinkCast::Unicast
        )));
    }
    assert_eq!(e.icmp.len(), 2);
    let mut head = match e.icmp.pop_front() {
        Some(o) => o,
        None => panic!("no message queued"),
    };
    head.fragment = false;
    let behind = match e.icmp.pop_front() {
        Some(o) => o,
        None => panic!("no second message queued"),
    };
    assert!(e.icmp.push_back(head).is_ok());
    assert!(e.icmp.push_back(behind).is_ok());
    assert!(e.emit_icmp());
    assert!(e.take_transmitted().is_none());
    match e.take_received() {
        Some(Output::Refused(r)) => assert_eq!(r.payload.len(), 8 + data.len() as u64),
        _ => panic!("not refused"),
    }
    assert_eq!(e.icmp.len(), 1);
    assert_eq!(recount(&mut e), e.storage());
    // The message behind it is marked, and goes in fragments.
    assert!(e.emit_icmp());
    assert!(e.take_transmitted().is_some());
    assert_eq!(e.icmp.len(), 0);
    assert_eq!(recount(&mut e), e.storage());
}

/// An ICMP error larger than the link MTU goes in fragments
/// (`Transition.emitIcmp4Fragments`): with an MTU of 300, a Protocol
/// Unreachable quoting 548 octets no longer stalls the queue.
#[test]
fn a_large_error_goes_in_fragments() {
    let mut rng = Rng(0xf4a6_0000_0000_0052);
    let mut cfg = config();
    cfg.mtu4 = 300;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    for _ in 0..20 {
        let data = rng.sized(600, 1200);
        let mut packet = Vec::new();
        PacketBuilder::ipv4([192, 0, 2, 9], HOST4, 64)
            .write(&mut packet, IpNumber(99), &data)
            .unwrap();
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        assert!(e.emit_icmp());
        let mut frames = Vec::new();
        while let Some(f) = e.take_transmitted() {
            frames.push(frame_bytes(&f));
        }
        assert!(frames.len() >= 2);
        let message = tiled(&frames, 300, &[], &[]);
        assert!(sums_to_ones(&[&message]));
        assert_eq!((message[0], message[1]), (3, 2));
        assert_eq!(&message[8..], &packet[..message.len() - 8]);
        assert!(e.icmp.is_empty());
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// The error builder writes the next-hop MTU of a Fragmentation Needed in
/// the low 16 bits of the second word (RFC 1191 4) and the MTU of a Packet
/// Too Big as the whole word, with code 0 (RFC 4443 3.2), as
/// `IpSpec.errorMessage` and `IpSpec.IcmpEncoded` say.
#[test]
fn the_error_builder_writes_the_mtu_of_a_size_report() {
    let mut rng = Rng(0x3104_0000_0000_0002);
    for _ in 0..50 {
        let mut e = engine();
        let source4 = [192, 0, 2, 9];
        let data = rng.sized(8, 64);
        let mut packet = Vec::new();
        PacketBuilder::ipv4(source4, HOST4, 64)
            .write(&mut packet, IpNumber(99), &data)
            .unwrap();
        let mtu = rng.next() as u32;
        let report = crate::engine::Report {
            ipv6: false,
            kind: 3,
            code: 4,
            pointer: mtu,
            invoking: Held {
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: packet.len(),
                },
                buf: buf(packet),
            },
        };
        e.error_action(report, crate::engine::Quote::Longest);
        assert!(e.emit_icmp());
        let bytes = frame_bytes(&e.take_transmitted().unwrap());
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        let icmp = Icmpv4Slice::from_slice(ip.payload().payload).unwrap();
        match icmp.icmp_type() {
            Icmpv4Type::DestinationUnreachable(
                etherparse::icmpv4::DestUnreachableHeader::FragmentationNeeded { next_hop_mtu },
            ) => assert_eq!(next_hop_mtu as u32, mtu & 0xffff),
            _ => panic!("not a Fragmentation Needed"),
        }
        assert_eq!(recount(&mut e), e.storage());

        let source6 = [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9];
        let packet = ipv6_packet(source6, IpNumber(99), &data);
        let mtu = rng.next() as u32;
        let report = crate::engine::Report {
            ipv6: true,
            kind: 2,
            code: rng.next() as u8,
            pointer: mtu,
            invoking: Held {
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: packet.len(),
                },
                buf: buf(packet),
            },
        };
        e.error_action(report, crate::engine::Quote::Longest);
        assert!(e.emit_icmp());
        let bytes = frame_bytes(&e.take_transmitted().unwrap());
        let icmp = Icmpv6Slice::from_slice(&bytes[40..]).unwrap();
        assert!(icmp.is_checksum_valid(HOST6, source6));
        match icmp.icmp_type() {
            Icmpv6Type::PacketTooBig { mtu: written } => assert_eq!(written, mtu),
            _ => panic!("not a Packet Too Big"),
        }
        assert_eq!(icmp.code_u8(), 0);
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// An Echo Request from an on-link host, `data` its data.
fn echo_request4(id: u16, data: &[u8]) -> Vec<u8> {
    let mut packet = Vec::new();
    PacketBuilder::ipv4([192, 0, 2, 9], HOST4, 64)
        .icmpv4_echo_request(id, 1)
        .write(&mut packet, data)
        .unwrap();
    packet
}

/// Room for an encoded ICMP message is room for the state after it: the
/// message's own storage goes in the same step (`Transition.emitIcmp4` and
/// `Admitted`). With the budget at the successor's storage it goes; one
/// below, it stays, with the engine unchanged. A delivery held first lifts
/// both budgets above the least valid one (`MIN_STATE_BUDGET`).
#[test]
fn an_encoded_icmp_message_needs_room_only_for_its_successor() {
    let mut rng = Rng(0x1c40_0000_0000_0023);
    for round in 0..50 {
        let data = rng.sized(0, 200);
        let packet = echo_request4(round, &data);
        let source = remote4(&mut rng);
        let filler = rng.bytes(1000);
        let pad = ipv4_datagram(&mut rng, source, IpNumber::UDP, &filler);
        // The storage after the reply is encoded, with room to spare.
        let mut wide = engine();
        assert!(wide.step(Message::Packet4(buf(pad.clone()), LinkCast::Unicast)));
        assert!(wide.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        let waiting = wide.storage();
        assert!(wide.emit_icmp());
        let after = wide.storage();
        assert!(waiting < after);
        assert!(MIN_STATE_BUDGET < after - 1);
        for (budget, goes) in [(after, true), (after - 1, false)] {
            let mut cfg = config();
            cfg.state_budget = budget;
            let mut e = Engine::new(cfg, 0).unwrap();
            assert!(e.step(Message::Packet4(buf(pad.clone()), LinkCast::Unicast)));
            assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
            assert_eq!(e.storage(), waiting);
            assert_eq!(e.emit_icmp(), goes);
            if goes {
                assert_eq!(e.storage(), after);
                assert!(e.icmp.is_empty());
                assert_eq!(e.transmitted.len(), 1);
            } else {
                assert_eq!(e.storage(), waiting);
                assert_eq!(e.icmp.len(), 1);
                assert!(e.transmitted.is_empty());
                assert!(e.recent.is_empty());
            }
            assert_eq!(recount(&mut e), e.storage());
        }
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

/// Takes every output and returns the delivery handles among them.
fn handles(e: &mut Engine) -> Vec<Handle> {
    let mut out = Vec::new();
    while let Some(o) = e.take_received() {
        if let Output::Deliver(_, handle) = o {
            out.push(handle);
        }
    }
    out
}

#[test]
fn equal_deliveries_are_released_by_their_own_handles() {
    let mut rng = Rng(0x5a3e_0000_0000_0011);
    for _ in 0..50 {
        let mut e = engine();
        let payload = rng.sized(0, 300);
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
        let copies = 2 + rng.below(4) as usize;
        for _ in 0..copies {
            assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        }
        let held = handles(&mut e);
        assert_eq!(held.len(), copies);
        // Release in a random order: each handle names its own delivery,
        // however equal the deliveries are.
        let mut order = held.clone();
        for i in (1..order.len()).rev() {
            order.swap(i, rng.below(i as u64 + 1) as usize);
        }
        for (k, handle) in order.iter().enumerate() {
            assert!(e.step(Message::ReleaseDelivery(*handle)));
            assert_eq!(e.delivered_at(*handle), END);
            // A released handle is stale: releasing it again is not taken.
            assert!(!e.step(Message::ReleaseDelivery(*handle)));
            for other in &order[k + 1..] {
                assert!(e.delivered_at(*other) < 64);
            }
            assert_eq!(recount(&mut e), e.storage());
        }
        assert_eq!(e.storage(), 0);
    }
}

#[test]
fn a_stale_handle_never_names_a_later_delivery() {
    let mut rng = Rng(0x57a1_e000_0000_0017);
    let mut e = engine();
    let mut stale: Vec<Handle> = Vec::new();
    for _ in 0..300 {
        let payload = rng.sized(0, 200);
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        let held = handles(&mut e);
        assert_eq!(held.len(), 1);
        let handle = held[0];
        // The freed row is taken again, but no earlier handle names it.
        for old in &stale {
            assert_eq!(e.delivered_at(*old), END);
            assert!(!e.step(Message::ReleaseDelivery(*old)));
            assert_ne!(*old, handle);
        }
        assert!(e.delivered_at(handle) < 64);
        assert!(e.step(Message::ReleaseDelivery(handle)));
        stale.push(handle);
        assert_eq!(recount(&mut e), e.storage());
    }
    // One row served every delivery.
    assert!(stale.iter().all(|h| h.row == stale[0].row));
}

#[test]
fn deliveries_stop_at_the_last_serial() {
    let mut rng = Rng(0x5e71_a100_0000_0019);
    let mut e = engine();
    e.next_serial = u64::MAX - 1;
    let payload = rng.sized(0, 200);
    let source = remote4(&mut rng);
    let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
    assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
    let held = handles(&mut e);
    assert_eq!(held.len(), 1);
    assert_eq!(held[0].serial, u64::MAX - 1);
    assert!(e.step(Message::ReleaseDelivery(held[0])));
    // Every serial is spent: no received packet is taken, IPv4 or IPv6,
    // and the engine is as it was.
    assert_eq!(e.next_serial, u64::MAX);
    assert!(!e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
    let packet6 = ipv6_packet(HOST6, IpNumber::UDP, &payload);
    assert!(!e.step(Message::Packet6(buf(packet6), false)));
    assert_eq!(e.next_serial, u64::MAX);
    assert!(e.take_received().is_none());
    assert!(e.take_transmitted().is_none());
    assert_eq!(e.storage(), 0);
}

#[test]
fn port_unreachable_names_its_delivery_by_handle() {
    let mut rng = Rng(0x9017_0000_0000_0013);
    let mut e = engine();
    for _ in 0..100 {
        let payload = rng.sized(8, 900);
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
        assert!(e.step(Message::Packet4(buf(packet.clone()), LinkCast::Unicast)));
        let held = handles(&mut e);
        assert_eq!(held.len(), 1);
        assert!(e.step(Message::PortUnreachable4(held[0], LinkCast::Unicast)));
        // The delivery is gone; the handle no longer names anything.
        assert_eq!(e.delivered_at(held[0]), END);
        assert!(!e.step(Message::PortUnreachable4(held[0], LinkCast::Unicast)));
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().destination(), source);
        let icmp = Icmpv4Slice::from_slice(ip.payload().payload).unwrap();
        assert!(sums_to_ones(&[ip.payload().payload]));
        match icmp.icmp_type() {
            Icmpv4Type::DestinationUnreachable(_) => {}
            _ => panic!("not a Destination Unreachable"),
        }
        assert_eq!(icmp.code_u8(), 3);
        // The quote is a prefix of the datagram, at least its header and
        // eight octets.
        let quote = icmp.payload();
        assert!(quote.len() >= (20 + 8).min(packet.len()));
        assert_eq!(quote, &packet[..quote.len()]);
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn sends_at_a_fixed_clock_keep_going_past_the_history() {
    let mut cfg = config();
    cfg.discover4 = true;
    let mut e: Ip<Buf, 64, 8, 128, 16> = Ip::new(cfg, 0).unwrap();
    let payload = buf(std::vec![7u8; 1000]);
    for _ in 0..200 {
        let request = Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes([192, 0, 2, 9])),
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: true,
            options: empty(),
            payload: Held {
                buf: payload.clone(),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: 1000,
                },
            },
            receiver_limit: Some(1500),
            initializing: false,
        };
        assert!(e.step(Message::Send(request)));
        assert!(e.take_transmitted().is_some());
        // The history keeps the newest 16, each only the octets a quote
        // can cover, in a buffer that holds nothing more: the 1000-octet
        // payload is not kept alive by it.
        assert!(e.sent.len() <= 16);
        for i in 0..e.sent.len() {
            let p = e.sent.get(i).unwrap();
            assert!(p.head_len as u64 + p.body.len() <= 548);
            assert_eq!(p.body.buf.as_ref().len() as u64, p.body.len());
        }
    }
    assert_eq!(e.sent.len(), 16);
    assert_eq!(e.now(), 0);
}

#[test]
fn a_full_engine_takes_packets_and_changes_nothing() {
    let mut rng = Rng(0xf011_0000_0000_0017);
    let mut e = engine();
    // Fill the upper queue: nothing is taken from it.
    for _ in 0..64 {
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &[1, 2, 3, 4]);
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
    }
    let before = e.storage();
    let held = e.delivered.len();
    for _ in 0..20 {
        let source = remote4(&mut rng);
        let packet = ipv4_datagram(&mut rng, source, IpNumber::UDP, &[5, 6, 7, 8]);
        // Taken (`Admitted.congested`), with the engine as it was.
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
        assert_eq!(e.storage(), before);
        assert_eq!(e.delivered.len(), held);
    }
    assert_eq!(recount(&mut e), e.storage());
}

#[test]
fn time_moves_when_its_reports_do_not_fit() {
    let mut rng = Rng(0x71c4_0000_0000_0019);
    let mut e = engine();
    // A first fragment, whose reassembly will time out with a report.
    let payload = rng.sized(200, 600);
    let source = remote4(&mut rng);
    let parts = fragments(&mut rng, 9, source, &payload);
    assert!(parts.len() >= 2);
    assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
    assert_eq!(e.slots.len(), 1);
    // Fill the ICMP queue with Echo Replies nobody encodes.
    for _ in 0..64 {
        let mut packet = Vec::new();
        PacketBuilder::ipv4([192, 0, 2, 7], HOST4, 64)
            .icmpv4_echo_request(1, 1)
            .write(&mut packet, &[1, 2, 3])
            .unwrap();
        assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
    }
    assert_eq!(e.icmp.len(), 64);
    // The clock still moves; the reassembly goes without its report
    // (`Transition.tickFull`).
    assert!(e.step(Message::Tick(60_000)));
    assert_eq!(e.now(), 60_000);
    assert!(e.slots.is_empty());
    assert_eq!(e.fragments.len(), 0);
    assert_eq!(e.icmp.len(), 64);
    assert_eq!(recount(&mut e), e.storage());
    // A clock running backwards is not taken.
    assert!(!e.step(Message::Tick(59_999)));
}

/// Any 64-bit clock works (owner decision 1): no time is added to, so a
/// reassembly, an Identification and a sent packet written one MDL before
/// 2^62, or before `u64::MAX`, each live exactly their lifetimes, the sent
/// packet across the tick to that clock.
#[test]
fn rows_live_their_lifetimes_up_to_the_last_clock() {
    let mut cfg = config();
    cfg.discover4 = true;
    let mdl = cfg.mdl();
    let source = [198, 51, 100, 7];
    let payload = std::vec![5u8; 64];
    let parts = fragments_at(9, source, &payload, &[0, 32, 64]);
    for last in [1u64 << 62, u64::MAX] {
        let start = last - mdl;
        let mut e: Engine = Ip::new(cfg, start).unwrap();
        assert!(e.step(Message::Send(udp_send([192, 0, 2, 9], false, &[1]))));
        assert!(e.take_transmitted().is_some());
        assert!(e.step(Message::Packet4(buf(parts[0].clone()), LinkCast::Unicast)));
        let rows = |e: &Engine| (e.slots.len(), e.recent.len(), e.sent.len());
        assert_eq!(rows(&e), (1, 1, 1));
        assert!(e.step(Message::Tick(start + 59_999)));
        assert_eq!(rows(&e), (1, 1, 1));
        // The reassembly's timeout: it goes with its Time Exceeded.
        assert!(e.step(Message::Tick(start + 60_000)));
        assert_eq!(rows(&e), (0, 1, 1));
        assert!(e.emit_icmp());
        let frame = e.take_transmitted().unwrap();
        let bytes = frame_bytes(&frame);
        let ip = Ipv4Slice::from_slice(&bytes).unwrap();
        assert_eq!(ip.header().destination(), source);
        // The report is a datagram of its own, with its own two rows.
        assert_eq!(rows(&e), (0, 2, 2));
        assert!(e.step(Message::Tick(last - 1)));
        assert_eq!(rows(&e), (0, 2, 2));
        // One MDL after the send its Identification is free; its sent
        // packet lives on across the tick to `last`.
        assert!(e.step(Message::Tick(last)));
        assert_eq!(rows(&e), (0, 1, 2));
        assert_eq!(e.now(), last);
        if last < u64::MAX {
            assert!(e.step(Message::Tick(last + 60_000 - 1)));
            assert_eq!(rows(&e), (0, 1, 2));
            assert!(e.step(Message::Tick(last + 60_000)));
            assert_eq!(rows(&e), (0, 0, 2));
            assert!(e.step(Message::Tick(last + mdl - 1)));
            assert_eq!(rows(&e), (0, 0, 2));
            assert!(e.step(Message::Tick(last + mdl)));
            assert_eq!(rows(&e), (0, 0, 1));
            assert!(e.step(Message::Tick(last + mdl + 60_000)));
            assert_eq!(rows(&e), (0, 0, 0));
        } else {
            // The clock stays at its last value; time does not go back.
            assert!(e.step(Message::Tick(last)));
            assert!(!e.step(Message::Tick(last - 1)));
            assert_eq!(rows(&e), (0, 1, 2));
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// `paths` paths lowered by a Too Big at 0; a one-octet send at 300000
/// whose history row expires at 540000; with `due_slot`, a lone later
/// fragment at 450000 whose reassembly is due at 570000 (no report: it has
/// no offset-zero fragment); two live first fragments at 539000. Then the
/// clock moves to 600000 with a budget `below` octets under the storage
/// after the same tick on an engine with room for everything. Returns the
/// engine after the tick and the storage before it.
fn aging_tick(paths: u8, due_slot: bool, below: u64) -> (Engine, u64) {
    let mut cfg = config();
    cfg.discover4 = true;
    cfg.timeout4 = 120000;
    let send = |destination: [u8; 4], size: usize| {
        let payload = std::vec![5u8; size];
        Send {
            source: Address::V4(u32::from_be_bytes(HOST4)),
            destination: Address::V4(u32::from_be_bytes(destination)),
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: true,
            options: empty(),
            payload: Held {
                buf: buf(payload.clone()),
                span: fictionet_codec::parse::Span {
                    start: 0,
                    end: payload.len(),
                },
            },
            receiver_limit: Some(1500),
            initializing: false,
        }
    };
    let fillers =
        [3u16, 4].map(|id| fragments_at(id, [192, 0, 2, 77], &[9u8; 1400], &[0, 1200, 1400]));
    let lone = fragments_at(5, [192, 0, 2, 78], &[9u8; 16], &[0, 8, 16]);
    let setup = |e: &mut Engine| {
        for i in 0..paths {
            assert!(e.step(Message::Send(send([192, 0, 2, 9 + i], 8))));
            let sent = frame_bytes(&e.take_transmitted().unwrap());
            let packet = too_big4([192, 0, 2, 254], &sent[..28], 1200);
            assert!(e.step(Message::Packet4(buf(packet), LinkCast::Unicast)));
            assert!(matches!(e.take_received(), Some(Output::PathMtuChanged(_))));
            assert!(matches!(e.take_received(), Some(Output::TransportError(_))));
            assert!(e.take_received().is_none());
        }
        assert_eq!(e.paths.len(), paths as usize);
        // The rows of those sends expire; no path is due yet.
        assert!(e.step(Message::Tick(300000)));
        assert!(e.sent.is_empty());
        assert!(e.take_received().is_none());
        assert!(e.step(Message::Send(send([192, 0, 2, 100], 1))));
        assert!(e.take_transmitted().is_some());
        assert_eq!(e.sent.len(), 1);
        assert_eq!(sent_storage(e.sent.get(0).unwrap()), 22);
        if due_slot {
            assert!(e.step(Message::Tick(450000)));
            assert!(e.step(Message::Packet4(buf(lone[1].clone()), LinkCast::Unicast)));
        }
        assert!(e.step(Message::Tick(539000)));
        for filler in &fillers {
            assert!(e.step(Message::Packet4(buf(filler[0].clone()), LinkCast::Unicast)));
        }
        assert_eq!(e.slots.len(), 2 + due_slot as usize);
        assert!(e.take_received().is_none());
    };
    let mut roomy: Engine = Ip::new(cfg, 0).unwrap();
    setup(&mut roomy);
    let before = roomy.storage();
    assert!(roomy.step(Message::Tick(600000)));
    cfg.state_budget = roomy.storage() - below;
    let mut e: Engine = Ip::new(cfg, 0).unwrap();
    setup(&mut e);
    assert_eq!(e.storage(), before);
    assert!(e.step(Message::Tick(600000)));
    assert_eq!(e.now(), 600000);
    assert!(e.sent.is_empty());
    assert_eq!(e.slots.len(), 2);
    assert!(e.icmp.is_empty());
    assert_eq!(recount(&mut e), e.storage());
    (e, before)
}

/// The aging notices `e` queued, each for an estimate of 1200.
fn aging_notices(e: &mut Engine) -> usize {
    let mut notices = 0;
    while let Some(o) = e.take_received() {
        assert!(matches!(o, Output::PathMtuProbeDue(ref n) if n.mtu == 1200));
        notices += 1;
    }
    notices
}

/// `Machine.tick` releases the expired histories before it queues, so a
/// notice fits in the storage they free. The three notices take 27 octets
/// and the expired row frees 22: at a budget 5 octets over the storage
/// before the tick they fill it exactly; one octet below, nothing is
/// queued (`Transition.tickFull`) and the row is released all the same.
#[test]
fn aging_notices_fit_in_the_storage_the_tick_releases() {
    let (mut fits, before) = aging_tick(3, false, 0);
    assert_eq!(fits.config.state_budget, before + 5);
    assert_eq!(fits.storage(), fits.config.state_budget);
    assert_eq!(aging_notices(&mut fits), 3);
    let (mut full, before) = aging_tick(3, false, 1);
    assert_eq!(aging_notices(&mut full), 0);
    assert_eq!(full.storage(), before - 22);
}

/// A due reassembly finances the aging notices of the same tick: ten
/// notices (90 octets) fit only once the expired row and the due slot are
/// released, and fill the budget exactly; one octet below, nothing is
/// queued and both are released.
#[test]
fn aging_notices_fit_in_the_storage_a_due_slot_frees() {
    let (mut fits, before) = aging_tick(10, true, 0);
    let budget = fits.config.state_budget;
    assert!(budget >= before);
    assert!(before - 22 + 90 > budget);
    assert_eq!(fits.storage(), budget);
    assert_eq!(aging_notices(&mut fits), 10);
    let (mut full, _) = aging_tick(10, true, 1);
    assert_eq!(aging_notices(&mut full), 0);
    assert_eq!(full.storage() + 90, budget);
}

#[test]
fn the_queries_answer_as_the_messages_do() {
    let mut rng = Rng(0x9e7a_0000_0000_0023);
    let mut e = engine();
    for _ in 0..100 {
        let remote = remote4(&mut rng);
        let local = Address::V4(u32::from_be_bytes(HOST4));
        let far = Address::V4(u32::from_be_bytes(remote));
        let tos = rng.next() as u8;
        let sizes = e.max_sizes(&local, &far, tos);
        assert!(e.step(Message::MaxSizes4 {
            source: u32::from_be_bytes(HOST4),
            destination: u32::from_be_bytes(remote),
            tos,
        }));
        match e.take_received() {
            Some(Output::Sizes { receive, send }) => assert_eq!((receive, send), sizes),
            _ => panic!("no sizes"),
        }
        let source = e.source(&far, tos);
        assert!(e.step(Message::SourceFor4 {
            remote: u32::from_be_bytes(remote),
            tos,
        }));
        match e.take_received() {
            Some(Output::Source(a)) => assert_eq!(a, source),
            _ => panic!("no source"),
        }
        assert!(e.is_local(&local));
        assert!(!e.is_local(&far));
    }
    let local6 = Address::V6(u128::from_be_bytes(HOST6));
    assert_eq!(e.source(&local6, 0), Some(local6));
    assert_eq!(e.max_sizes(&local6, &Address::V4(1), 0), (0, 0));
}

/// `IpSpec.Config.Valid` gives every table a row, discovery on or off: the
/// queues (RFC 1122 3.2.2.3), the fragments (70 rows: RFC 791 3.2, RFC 1122
/// 3.2.1.4 and 3.3.2, a 576-octet datagram in 8-octet fragments) and the tables
/// sized by the history (RFC 6864 4.3; RFC 1122 3.3.1.2 and 3.3.1.4).
#[test]
fn every_table_has_a_row() {
    for discover in [false, true] {
        let mut cfg = config();
        cfg.discover4 = discover;
        cfg.discover6 = discover;
        assert!(Ip::<Buf, 1, 8, 70, 1>::new(cfg, 0).is_some());
        assert!(Ip::<Buf, 1, 8, 69, 1>::new(cfg, 0).is_none());
        assert!(Ip::<Buf, 0, 8, 128, 4>::new(cfg, 0).is_none());
        assert!(Ip::<Buf, 64, 8, 0, 4>::new(cfg, 0).is_none());
        assert!(Ip::<Buf, 64, 8, 128, 0>::new(cfg, 0).is_none());
    }
}

/// The least state budget (`IpSpec.datagramBudget`, RFC 791 3.2 and RFC
/// 1122 3.3.2) holds a 576-octet datagram whole, and in fragments whether
/// the first piece is short (8 octets) or long (552, the largest invoking
/// datagram); one octet less is not a valid configuration.
#[test]
fn the_least_budget_holds_a_576_octet_datagram() {
    let mut low = config();
    low.state_budget = MIN_STATE_BUDGET - 1;
    assert!(Engine::new(low, 0).is_none());
    let mut cfg = config();
    cfg.state_budget = MIN_STATE_BUDGET;
    let mut rng = Rng(0x0576_0000_0000_0031);
    let payload = rng.bytes(556);
    let source = remote4(&mut rng);
    let whole = ipv4_datagram(&mut rng, source, IpNumber::UDP, &payload);
    assert_eq!(whole.len(), 576);
    let shapes = [
        std::vec![whole],
        fragments_at(7, source, &payload, &[0, 8, 556]),
        fragments_at(8, source, &payload, &[0, 552, 556]),
    ];
    for parts in shapes {
        let mut e = Engine::new(cfg, 0).unwrap();
        for part in parts {
            assert!(e.step(Message::Packet4(buf(part), LinkCast::Unicast)));
            assert!(e.storage() <= MIN_STATE_BUDGET);
        }
        assert_eq!(e.delivered.len(), 1);
        match e.take_received() {
            Some(Output::Deliver(d, _)) => assert_eq!(d.payload.bytes(), &payload[..]),
            _ => panic!("no delivery"),
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// A non-atomic UDP send of `payload` from the host to `destination`.
fn udp_send(destination: [u8; 4], dont_fragment: bool, payload: &[u8]) -> Send<Buf> {
    Send {
        source: Address::V4(u32::from_be_bytes(HOST4)),
        destination: Address::V4(u32::from_be_bytes(destination)),
        protocol: 17,
        tos: 0,
        hop_limit: Some(9),
        dont_fragment,
        options: empty(),
        payload: Held {
            buf: buf(payload.to_vec()),
            span: fictionet_codec::parse::Span {
                start: 0,
                end: payload.len(),
            },
        },
        receiver_limit: None,
        initializing: false,
    }
}

/// The Identification of the next frame out.
fn sent_id<const H: usize>(e: &mut Ip<Buf, 64, 8, 128, H>) -> u16 {
    let frame = e.take_transmitted().unwrap();
    let bytes = frame_bytes(&frame);
    Ipv4Slice::from_slice(&bytes)
        .unwrap()
        .header()
        .identification()
}

/// RFC 7739 5: non-atomic Identifications are drawn from the engine's
/// stream, not counted. The same seed gives the same draws; another seed
/// gives others; and no Identification is the one before it plus one, as a
/// counter's would be. Atomic datagrams carry zero (RFC 6864 4.1).
#[test]
fn identifications_are_drawn_from_the_seed() {
    let ids = |seed: u8| {
        let mut cfg = config();
        cfg.id_seed = [seed; 32];
        let mut e = Engine::new(cfg, 0).unwrap();
        let mut out = Vec::new();
        for k in 0..40u8 {
            assert!(e.step(Message::Send(udp_send([192, 0, 2, 9], false, &[k]))));
            out.push(sent_id(&mut e));
        }
        assert!(e.step(Message::Send(udp_send([192, 0, 2, 9], true, &[1]))));
        assert_eq!(sent_id(&mut e), 0);
        out
    };
    let first = ids(1);
    assert_eq!(first, ids(1));
    assert_ne!(first, ids(2));
    assert!(first.windows(2).all(|w| w[1] != w[0].wrapping_add(1)));
}

/// A send refused for want of room draws nothing: after the queue drains,
/// the retry carries the Identification a run with the same seed and no
/// refusal gives its next send.
#[test]
fn a_refused_send_leaves_the_identification_stream() {
    let fill = || {
        let mut e = Engine::new(config(), 0).unwrap();
        let mut k = 0u8;
        while e.step(Message::Send(udp_send([192, 0, 2, 9], false, &[k]))) {
            k += 1;
        }
        (e, k)
    };
    // Control: the queue fills, drains, and the next send goes.
    let (mut control, sent) = fill();
    while control.take_transmitted().is_some() {}
    assert!(control.step(Message::Send(udp_send([192, 0, 2, 9], false, &[0]))));
    let expected = sent_id(&mut control);
    // The same, with one more refused send before the drain.
    let (mut e, again) = fill();
    assert_eq!(again, sent);
    assert!(!e.step(Message::Send(udp_send([192, 0, 2, 9], false, &[0]))));
    while e.take_transmitted().is_some() {}
    assert!(e.step(Message::Send(udp_send([192, 0, 2, 9], false, &[0]))));
    assert_eq!(sent_id(&mut e), expected);
}

/// RFC 6864 4.3, per tuple: with every Identification but one in use for a
/// tuple, a send on that tuple gets the one left, and a send on another
/// tuple gets one too. The history holds all 65536 rows the spec allows.
#[test]
fn the_last_free_identification_of_a_tuple_is_found() {
    let run = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(last_free_identification)
        .unwrap();
    run.join().unwrap();
}

fn last_free_identification() {
    let host = u32::from_be_bytes(HOST4);
    let peer = [192, 0, 2, 9];
    let free = 12345u16;
    let fill = || {
        let mut e: Ip<Buf, 64, 8, 128, 65536> = Ip::new(config(), 0).unwrap();
        for id in 0..=u16::MAX {
            if id != free {
                let kept = Recent {
                    key: Key::V4 {
                        source: host,
                        destination: u32::from_be_bytes(peer),
                        protocol: 17,
                        id,
                    },
                    at: 0,
                };
                assert!(e.recent.push_back(kept).is_ok());
                // The engine counts every row it keeps (`take_id`).
                e.stamp_id(&kept.key);
            }
        }
        e
    };
    let mut e = fill();
    assert!(e.step(Message::Send(udp_send(peer, false, &[1]))));
    assert_eq!(sent_id(&mut e), free);
    let mut e = fill();
    assert!(e.step(Message::Send(udp_send([192, 0, 2, 10], false, &[1]))));
    let _ = sent_id(&mut e);
}

/// With one default gateway, negative advice moves no route and queues no
/// notice (`IpSpec.Rerouted` leaves the entry), so a full upper queue does
/// not stop the gateway being marked failed (`Transition.adviseNegative`).
#[test]
fn negative_advice_with_one_gateway_needs_no_queue_room() {
    let mut e = engine();
    let remote = [198, 51, 100, 7];
    assert!(e.step(Message::Send(udp_send(remote, false, &[1]))));
    let _ = e.take_transmitted();
    while e.received.len() < 64 {
        assert!(e.step(Message::SetTtl(0)));
    }
    let gateway = Address::V4(u32::from_be_bytes(GATEWAY4));
    assert!(!e.failed_gateway(&gateway));
    let before = e.storage();
    assert!(e.step(Message::Advise {
        positive: false,
        local: Address::V4(u32::from_be_bytes(HOST4)),
        remote: Address::V4(u32::from_be_bytes(remote)),
        tos: 0,
    }));
    assert!(e.failed_gateway(&gateway));
    assert_eq!(e.received.len(), 64);
    assert_eq!(e.storage(), before + 1 + gateway.octets());
    assert_eq!(recount(&mut e), e.storage());
}

#[test]
fn a_redirect_to_a_gateway_of_the_other_family_is_discarded() {
    let mut e = engine();
    let remote = [198, 51, 100, 7];
    let destination = Address::V4(u32::from_be_bytes(remote));
    let gateway = Address::V4(u32::from_be_bytes(GATEWAY4));
    assert!(e.step(Message::Send(udp_send(remote, false, &[1]))));
    let _ = e.take_transmitted();
    let before = e.storage();
    assert!(e.step(Message::Redirect {
        sender: gateway,
        destination,
        tos: None,
        gateway: Address::V6(u128::from_be_bytes(HOST6) + 1),
    }));
    assert_eq!(e.route(&destination, 0), Some(gateway));
    assert!(e.take_received().is_none());
    assert_eq!(e.storage(), before);
    let next = Address::V4(u32::from_be_bytes([192, 0, 2, 253]));
    assert!(e.step(Message::Redirect {
        sender: gateway,
        destination,
        tos: None,
        gateway: next,
    }));
    assert_eq!(e.route(&destination, 0), Some(next));
    assert!(matches!(
        e.take_received(),
        Some(Output::RouteChanged { gateway: g, .. }) if g == next
    ));
    assert_eq!(recount(&mut e), e.storage());
}

/// RFC 1122 3.2.2.2: a Redirect is discarded when its new gateway is not on
/// the connected network it arrived through, which is its sender's. With
/// two local networks on the one interface, a gateway on the other one is
/// refused although it is on a local network; one on the sender's is taken.
#[test]
fn a_redirect_to_a_gateway_on_another_local_network_is_discarded() {
    let mut cfg = config();
    cfg.local4.items[1] = Local4 {
        address: u32::from_be_bytes([198, 18, 0, 1]),
        mask: 0xffff_ff00,
    };
    cfg.local4.len = 2;
    let mut e = match Engine::new(cfg, 0) {
        Some(e) => e,
        None => panic!("a valid configuration is refused"),
    };
    let remote = [198, 51, 100, 7];
    let destination = Address::V4(u32::from_be_bytes(remote));
    let gateway = Address::V4(u32::from_be_bytes(GATEWAY4));
    assert!(e.step(Message::Send(udp_send(remote, false, &[1]))));
    let _ = e.take_transmitted();
    let before = e.storage();
    for elsewhere in [[198, 18, 0, 253], [203, 0, 113, 253]] {
        assert!(e.step(Message::Redirect {
            sender: gateway,
            destination,
            tos: None,
            gateway: Address::V4(u32::from_be_bytes(elsewhere)),
        }));
        assert_eq!(e.route(&destination, 0), Some(gateway));
        assert!(e.take_received().is_none());
        assert_eq!(e.storage(), before);
    }
    let next = Address::V4(u32::from_be_bytes([192, 0, 2, 253]));
    assert!(e.step(Message::Redirect {
        sender: gateway,
        destination,
        tos: None,
        gateway: next,
    }));
    assert_eq!(e.route(&destination, 0), Some(next));
    assert!(matches!(
        e.take_received(),
        Some(Output::RouteChanged { gateway: g, .. }) if g == next
    ));
    assert_eq!(recount(&mut e), e.storage());
}

/// A Redirect from a gateway judged failed drops its mark
/// (`IpSpec.Machine.redirect`), so the notice needs only the storage the
/// mark does not free: 9 octets of notice less 5 of mark.
#[test]
fn a_redirect_from_a_failed_gateway_reuses_its_mark() {
    let remote = [198, 51, 100, 7];
    let destination = Address::V4(u32::from_be_bytes(remote));
    let gateway = Address::V4(u32::from_be_bytes(GATEWAY4));
    let next = Address::V4(u32::from_be_bytes([192, 0, 2, 253]));
    let mut rng = Rng(0x0792_0000_0000_0005);
    let source = remote4(&mut rng);
    let filler = rng.bytes(1000);
    let pad = ipv4_datagram(&mut rng, source, IpNumber::UDP, &filler);
    let setup = |e: &mut Engine| {
        assert!(e.step(Message::Send(udp_send(remote, false, &[1]))));
        let _ = e.take_transmitted();
        assert!(e.step(Message::Advise {
            positive: false,
            local: Address::V4(u32::from_be_bytes(HOST4)),
            remote: destination,
            tos: 0,
        }));
        assert!(e.failed_gateway(&gateway));
        assert!(e.step(Message::Packet4(buf(pad.clone()), LinkCast::Unicast)));
    };
    let redirect = || Message::Redirect {
        sender: gateway,
        destination,
        tos: None,
        gateway: next,
    };
    let mut wide = engine();
    setup(&mut wide);
    let before = wide.storage();
    assert!(MIN_STATE_BUDGET <= before);
    let added = 1 + destination.octets() + next.octets() - (1 + gateway.octets());
    for (budget, goes) in [(before + added, true), (before + added - 1, false)] {
        let mut cfg = config();
        cfg.state_budget = budget;
        let mut e = Engine::new(cfg, 0).unwrap();
        setup(&mut e);
        assert_eq!(e.storage(), before);
        assert_eq!(e.step(redirect()), goes);
        if goes {
            assert_eq!(e.route(&destination, 0), Some(next));
            assert!(!e.failed_gateway(&gateway));
            assert_eq!(e.storage(), budget);
        } else {
            assert_eq!(e.route(&destination, 0), Some(gateway));
            assert!(e.failed_gateway(&gateway));
            assert_eq!(e.storage(), before);
        }
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// The size tests of a send never add two lengths in 64 bits: `beyond` is
/// the sum compared in 128 bits, and `uncountable` says whether the refusal's
/// charge passes `u64::MAX`, for lengths up to the largest a range declares.
#[test]
fn send_sizes_are_compared_without_overflow() {
    let mut rng = Rng(0x5eed_0b16);
    let edge = |rng: &mut Rng| match rng.below(4) {
        0 => rng.below(70_000),
        1 => u64::MAX - rng.below(70_000),
        2 => (1 << 63) + rng.below(70_000) - 35_000,
        _ => rng.next(),
    };
    for _ in 0..20_000 {
        let (head, payload, limit) = (rng.below(61), edge(&mut rng), edge(&mut rng));
        assert_eq!(
            beyond(head, payload, limit),
            head as u128 + payload as u128 > limit as u128
        );
        let options = edge(&mut rng);
        let ipv6 = rng.below(2) == 0;
        let address = if ipv6 { Address::V6(1) } else { Address::V4(1) };
        let declared = |len: u64| Held {
            buf: buf(Vec::new()),
            span: fictionet_codec::parse::Span {
                start: 0,
                end: len as usize,
            },
        };
        let request = Send {
            source: address,
            destination: address,
            protocol: 17,
            tos: 0,
            hop_limit: None,
            dont_fragment: true,
            options: declared(options),
            payload: declared(payload),
            receiver_limit: None,
            initializing: false,
        };
        let charge = 1
            + 2 * address.octets() as u128
            + request.options.len() as u128
            + request.payload.len() as u128;
        assert_eq!(uncountable(&request), charge > u64::MAX as u128);
    }
}

/// `IpSpec.quotedUpper` with `p.len() + 1` steps, its sums taken in 128
/// bits.
fn quoted_upper_model(p: &[u8], first: u8, start: usize) -> Option<(u8, usize)> {
    let length = p.len() as u128;
    let (mut nh, mut position) = (first, start as u128);
    for _ in 0..=p.len() {
        if matches!(nh, 0 | 43 | 60 | 51) {
            if position + 2 > length {
                return None;
            }
            let units = p[position as usize + 1] as u128;
            let size = if nh == 51 {
                4 * (units + 2)
            } else {
                8 * (units + 1)
            };
            if nh == 51 && (size < 12 || size % 8 != 0) {
                return None;
            }
            if position + size > length {
                return None;
            }
            nh = p[position as usize];
            position += size;
        } else if nh == 44 {
            let at = position as usize;
            if position + 8 > length || u16::from_be_bytes([p[at + 2], p[at + 3]]) / 8 != 0 {
                return None;
            }
            nh = p[at];
            position += 8;
        } else if nh == 50 || nh == 59 {
            return None;
        } else {
            return Some((nh, position as usize));
        }
    }
    None
}

/// The walk of a quoted IPv6 header chain compares every bound without a
/// sum that can pass `usize::MAX`: it agrees with the spec's walk for any
/// start, including starts near `usize::MAX`, where `position + 2` and
/// `position + size` would overflow.
#[test]
fn quoted_upper_walks_without_overflow() {
    let mut rng = Rng(0x0907_ed09);
    let kinds = [0u8, 43, 60, 51, 44, 50, 59, 6, 17, 58];
    for _ in 0..50_000 {
        let length = rng.below(120) as usize;
        let mut p = rng.bytes(length);
        for octet in p.iter_mut() {
            match rng.below(4) {
                0 => *octet = kinds[rng.below(kinds.len() as u64) as usize],
                1 => *octet = rng.below(3) as u8,
                _ => {}
            }
        }
        let first = kinds[rng.below(kinds.len() as u64) as usize];
        let start = match rng.below(4) {
            0 => usize::MAX - rng.below(16) as usize,
            1 => length + rng.below(4) as usize,
            _ => rng.below(length as u64 + 1) as usize,
        };
        assert_eq!(
            crate::receive::quoted_upper(&p, first, start),
            quoted_upper_model(&p, first, start)
        );
    }
}
