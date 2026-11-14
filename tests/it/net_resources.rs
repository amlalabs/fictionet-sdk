//! Resource properties of TCP and below, on sessions built to stress them
//! (verification/README.md, "Resource properties"): fragment reassembly
//! under floods of tiny fragments, in and out of order, and of first
//! fragments that time out; UDP sockets under floods of tiny datagrams;
//! and the blocks a sandbox's packets arrive in. Every step is costed
//! with verification/resources/cost.rs: what is live at any moment stays
//! within the charge, and the bytes a step asks for stay linear in its
//! input. The bounds and their constants are in
//! verification/packet-udp/README.md, "Resource properties".

use std::net::{IpAddr, Ipv4Addr};

use fictionet::stdlib::network::ip::{self, Fields, Intake, Reassembly};
use fictionet::time::{Duration, Instant};
use fictionet::{Chunk, Packet};

use crate::common::cost::{Charged, Costs, Linear};

/// An IPv4 fragment from `src` with identification `id`: `data` at
/// `offset` bytes, with "more fragments" set when `more`.
fn fragment(src: u32, id: u16, offset: usize, more: bool, data: &[u8]) -> Chunk {
    let p = ip::packet_with(
        IpAddr::V4(Ipv4Addr::from(src)),
        IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)),
        17,
        Fields {
            id,
            dont_fragment: false,
            ..Fields::default()
        },
        data,
    );
    let mut bytes = p.into_vec();
    let word = ((offset / 8) as u16) | if more { 0x2000 } else { 0 };
    bytes[6..8].copy_from_slice(&word.to_be_bytes());
    bytes[10..12].copy_from_slice(&[0, 0]);
    let sum = ip::checksum(&bytes[..20]);
    bytes[10..12].copy_from_slice(&sum.to_be_bytes());
    Packet::new(bytes).into_chunk()
}

/// A step's linear bound. The packet the step takes in is built inside it,
/// as cost.rs asks, so that freeing it is the step's: its bytes and two
/// chunk headers (`fragment`). Then the fragment's data and the first
/// fragment's headers are copied once each, and they are disjoint parts
/// of the packet: two bytes asked for each byte of input in all. Besides,
/// an entry added to a `BTreeMap` may split a node at every level: three
/// trees (the packets, their deadlines, and a packet's pieces, or the
/// first fragments kept), at most 8 levels for the entries 4 MiB can
/// count, and at most 2 KiB a node.
const REASSEMBLY_STEP: Linear = Linear {
    num: 2,
    den: 1,
    fixed: 3 * 8 * 2048 + 2 * Chunk::HEADER,
};

/// What a step hands out, which its taker pays for when it takes it in:
/// a whole packet, or a first fragment kept for an answer, each in a chunk
/// of its own.
fn handed_out(chunk: &Chunk) -> usize {
    chunk.len() + Chunk::HEADER
}

/// One fragment for [`push`]: [`fragment`]'s arguments.
struct Frag<'a> {
    src: u32,
    id: u16,
    offset: usize,
    more: bool,
    data: &'a [u8],
}

/// A push's linear bound at `now`: a fragment's ([`REASSEMBLY_STEP`]),
/// and, when a packet is due by then, what expiring the packets due asks
/// for first, as [`expire`] does: at most a byte for each byte counted.
fn push_bound(r: &Reassembly, now: Instant) -> Linear {
    let expiring = match r.next_expiry() {
        Some(due) if due <= now => r.counted(),
        _ => 0,
    };
    Linear {
        fixed: REASSEMBLY_STEP.fixed + expiring,
        ..REASSEMBLY_STEP
    }
}

/// Builds `f` and pushes it at `now` as one costed step: within
/// `Reassembly::MOST_HELD`, and within [`push_bound`].
fn push(costs: &mut Costs, r: &mut Reassembly, f: Frag<'_>, now: Instant) -> &'static str {
    let input = 20 + f.data.len();
    let bound = push_bound(r, now);
    costs.step(input, Reassembly::MOST_HELD, bound, || {
        let packet = fragment(f.src, f.id, f.offset, f.more, f.data);
        let intake = r.push(packet, now);
        let (value, charged) = match &intake {
            Intake::Whole(whole) => ("whole", handed_out(whole)),
            Intake::Waiting => ("waiting", 0),
            Intake::Discarded => ("discarded", 0),
            Intake::Refused { packet, answer } => (
                "refused",
                handed_out(packet) + answer.as_ref().map_or(0, handed_out),
            ),
        };
        drop(intake);
        Charged::new(value, charged)
    })
}

/// Expires what is due at `now` as one costed step. It copies nothing: it
/// moves each first fragment it keeps, and asks only for the nodes of the
/// map that keeps them, which their count covers. That count is never more
/// than their packets counted, so the step's input is what was counted
/// before it ([`Reassembly::counted`]), one byte asked for each at most.
fn expire(costs: &mut Costs, r: &mut Reassembly, now: Instant) {
    let counted = r.counted();
    let moved = Linear {
        num: 1,
        den: 1,
        fixed: 0,
    };
    costs.step(counted, Reassembly::MOST_HELD, moved, || {
        r.expire(now);
        Charged::new((), 0)
    });
}

/// Expires what is due at `now`, then takes every first fragment kept, as
/// costed steps.
fn expire_and_take(costs: &mut Costs, r: &mut Reassembly, now: Instant) -> usize {
    expire(costs, r, now);
    let mut taken = 0;
    while costs.step(0, Reassembly::MOST_HELD, REASSEMBLY_STEP, || {
        let first = r.take_expired();
        let charged = first.as_ref().map_or(0, handed_out);
        Charged::new(first.is_some(), charged)
    }) {
        taken += 1;
    }
    taken
}

fn at(secs: u64) -> Instant {
    Instant::from_since_start(Duration::from_secs(secs))
}

/// The cap's own work: more unfinished packets than 4 MiB can count, each
/// one fragment of eight bytes, so every one counts mostly bookkeeping.
#[test]
fn many_tiny_packets_stay_within_most_held() {
    let mut costs = Costs::new("tiny packets");
    let mut r = Reassembly::default();
    for i in 0..40_000u32 {
        let f = Frag {
            src: 0x0a00_0100 + (i >> 16),
            id: i as u16,
            offset: 8,
            more: true,
            data: &[7; 8],
        };
        assert_eq!(push(&mut costs, &mut r, f, at(0)), "waiting");
    }
    expire_and_take(&mut costs, &mut r, at(31));
    costs.print();
}

/// Many pieces of eight bytes in each packet, with a gap after each so
/// that none completes, in three orders: ascending, descending, and the
/// even pieces up then the odd ones down.
#[test]
fn many_small_pieces_in_any_order_stay_within_most_held() {
    let pieces: Vec<usize> = (0..4000).map(|k| 8 + 16 * k).collect();
    let descending: Vec<usize> = pieces.iter().rev().copied().collect();
    let (even, odd): (Vec<usize>, Vec<usize>) = pieces.iter().partition(|o| (*o / 16) % 2 == 0);
    let interleaved: Vec<usize> = even.into_iter().chain(odd.into_iter().rev()).collect();
    for (name, order) in [
        ("ascending", pieces.clone()),
        ("descending", descending),
        ("interleaved", interleaved),
    ] {
        let mut costs = Costs::new(format!("pieces, {name}"));
        let mut r = Reassembly::default();
        for src in 0..20u32 {
            for &offset in &order {
                let f = Frag {
                    src: 0x0a00_0100 + src,
                    id: 1,
                    offset,
                    more: true,
                    data: &[7; 8],
                };
                push(&mut costs, &mut r, f, at(0));
            }
        }
        costs.print();
    }
}

/// First fragments that time out are kept for their answers; with no one
/// taking them, new packets keep arriving, and the kept fragments count
/// against the cap with what keeps them.
#[test]
fn first_fragments_kept_for_answers_stay_within_most_held() {
    let mut costs = Costs::new("expired first fragments");
    let mut r = Reassembly::default();
    for round in 0..4u64 {
        for i in 0..20_000u32 {
            let src = 0x0a00_0100 + (round as u32) * 4 + (i >> 16);
            let f = Frag {
                src,
                id: i as u16,
                offset: 0,
                more: true,
                data: &[7; 8],
            };
            push(&mut costs, &mut r, f, at(40 * round));
        }
        expire(&mut costs, &mut r, at(40 * round + 31));
    }
    let taken = expire_and_take(&mut costs, &mut r, at(1000));
    assert!(taken > 0, "no first fragment was kept");
    costs.print();
}

/// First fragments that time out while nothing calls `expire`: the next
/// push expires them all before it takes its fragment, and keeps each for
/// its answer. That one step asks for the nodes of the map that keeps
/// them, more than a fragment's own bound allows, and stays within
/// [`push_bound`].
#[test]
fn first_fragments_expired_inside_one_push_stay_within_its_bound() {
    let mut costs = Costs::new("first fragments expired by a push");
    let mut r = Reassembly::default();
    for i in 0..20_000u32 {
        let f = Frag {
            src: 0x0a00_0100 + (i >> 16),
            id: i as u16,
            offset: 0,
            more: true,
            data: &[7; 8],
        };
        assert_eq!(push(&mut costs, &mut r, f, at(0)), "waiting");
    }
    let mut late = Costs::new("the push that expires them");
    let f = Frag {
        src: 0x0a00_0200,
        id: 1,
        offset: 0,
        more: true,
        data: &[7; 8],
    };
    let input = 20 + f.data.len();
    assert_eq!(push(&mut late, &mut r, f, at(31)), "waiting");
    let asked = late.line().linear.used;
    assert!(
        asked > REASSEMBLY_STEP.at(input),
        "the push that expired 20,000 packets asked for {asked} bytes, within a fragment's \
         own bound: it did not reach what expiring adds"
    );
    // The fragment just pushed is not due yet: every first fragment taken
    // was kept by that one push, as many as the cap leaves room for.
    let taken = expire_and_take(&mut late, &mut r, at(31));
    assert!(taken > 1, "the push kept {taken} first fragments");
    costs.absorb(&late);
    costs.print();
}

/// Packets of 8,000 bytes sent as a thousand pieces of eight, shuffled:
/// each completes on its last piece and is handed out whole.
#[test]
fn packets_completed_from_small_pieces_stay_within_most_held() {
    let mut costs = Costs::new("completed from small pieces");
    let mut r = Reassembly::default();
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut whole = 0;
    for src in 0..20u32 {
        let mut offsets: Vec<usize> = (0..1000).map(|k| 8 * k).collect();
        for i in (1..offsets.len()).rev() {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            offsets.swap(i, (state % (i as u64 + 1)) as usize);
        }
        for offset in offsets {
            let more = offset != 8 * 999;
            let data = [src as u8; 8];
            let f = Frag {
                src: 0x0a00_0100 + src,
                id: 9,
                offset,
                more,
                data: &data,
            };
            if push(&mut costs, &mut r, f, at(0)) == "whole" {
                whole += 1;
            }
        }
    }
    assert_eq!(whole, 20);
    costs.print();
}

/// UDP sockets under floods of datagrams, through the IP layer as a host
/// runs them: what a socket keeps is paid for by the layer's budget.
mod udp {
    use std::cell::Cell;
    use std::convert::Infallible;
    use std::net::SocketAddr;
    use std::rc::Rc;
    use std::task::Poll;

    use fictionet::stdlib::layer::{Admit, Budget, DatagramEvent, DatagramCommand, Datagrams, Env as LayerEnv, Layer, Top};
    use fictionet::stdlib::network::{Network, NetState, Port, Protocol, udp, ip::{self, protocol}};
    use fictionet::world::{Env, LinkEnd, ProcId, Step as WorldStep, World};
    use fictionet::{Chunk, Packet, Seed, Stream};
    use crate::common::cost::{Charged, Costs, Linear};

    // The proc and the reusable queue descriptors beside paid packets.
    const STACK: usize = 4096;
    const STEP: Linear = Linear { num: 2, den: 1, fixed: 2 * Chunk::HEADER + STACK };

    struct Reader(Rc<Cell<u64>>);
    impl Layer for Reader {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut LayerEnv<'_, Infallible>, event: DatagramEvent<SocketAddr>) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            if matches!(event, DatagramEvent::Datagram(_)) {
                if self.0.get() == 0 { return Ok(Admit::Blocked(event)); }
                self.0.set(self.0.get() - 1);
            }
            Ok(Admit::Taken)
        }
        fn on_command(&mut self, _: &mut LayerEnv<'_, Infallible>, never: Infallible) -> Result<Admit<Infallible>, Infallible> { match never {} }
        fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<DatagramCommand<SocketAddr>> { None }
        fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> { None }
    }
    #[derive(Default)]
    struct State(NetState);
    impl Network for State {
        type Connection = ();
        fn network(&mut self) -> &mut NetState { &mut self.0 }
    }
    enum Proc { Owner, Socket(udp::SocketProc<Reader>) }
    impl From<udp::SocketProc<Reader>> for Proc { fn from(socket: udp::SocketProc<Reader>) -> Self { Self::Socket(socket) } }
    impl WorldStep<State, Proc> for Proc {
        type Output = ();
        fn step(&mut self, env: &mut Env<'_, State, Proc>) -> Poll<()> {
            match self { Self::Owner => Poll::Pending, Self::Socket(socket) => socket.step(env) }
        }
        fn cancel(self, env: &mut Env<'_, State, Proc>) {
            if let Self::Socket(socket) = self { socket.cancel(env); }
        }
    }
    struct Host {
        world: World<State, Proc>,
        owner: ProcId,
        socket: ProcId,
        inbox: LinkEnd,
        credit: Rc<Cell<u64>>,
        local: SocketAddr,
    }
    impl Host {
        fn used(&self) -> usize {
            self.world.view().nodes().filter(|node| node.parent.is_none()).map(|node| node.used).sum()
        }
    }
    fn host(limit: usize) -> Host {
        let mut world = World::new(State::default());
        let owner = world.spawn(None, Proc::Owner);
        let credit = Rc::new(Cell::new(0));
        let local: SocketAddr = "10.0.0.1:53".parse().unwrap();
        let (socket, inbox) = world.enter(owner, |env| {
            let machine = env.state().network().add_machine();
            let port = Port { machine, protocol: Protocol::Udp, number: local.port() };
            let node = env.child_budget(limit);
            let (_, output) = env.inbox(None);
            let socket = udp::open(env, node, limit, udp::Parts {
                port, addr: local.ip(), to_net: output, stack: Reader(credit.clone()),
                entropy: Stream::new(Seed::from_u64(7)), ip_id: 0,
                budget: Budget::new(limit), wake: (),
            }).unwrap();
            (socket, env.state().network().receiver(&port).unwrap())
        }).unwrap();
        assert!(matches!(world.step(world.now()).unwrap(), fictionet::world::Turn::Settled));
        Host { world, owner, socket, inbox, credit, local }
    }

    /// A UDP packet from `from` to `to`, its checksum filled in.
    fn datagram(from: SocketAddr, to: SocketAddr, payload: &[u8]) -> Vec<u8> {
        let mut udp = [
            &from.port().to_be_bytes()[..],
            &to.port().to_be_bytes(),
            &((8 + payload.len()) as u16).to_be_bytes(),
            &[0, 0],
            payload,
        ]
        .concat();
        let sum = ip::transport_checksum(from.ip(), to.ip(), protocol::UDP, &udp);
        udp[6..8].copy_from_slice(&sum.to_be_bytes());
        ip::packet(from.ip(), to.ip(), protocol::UDP, &udp).into_vec()
    }

    /// Runs `f` on the host as one costed step: within what the budget
    /// paid before it, what the step charged, and [`STACK`]. Of what it
    /// charged, all but `kept` (a datagram's bytes and its chunk's header)
    /// is places the queue grew by; growing to at least twice its places,
    /// it moved no more than that.
    fn step(costs: &mut Costs, h: &mut Host, input: usize, kept: usize, f: impl FnOnce(&mut Host)) {
        let before = h.used();
        costs.step(input, before + STACK, STEP, || {
            f(h);
            let charged = h.used().saturating_sub(before);
            Charged::new((), charged).moved(charged.saturating_sub(kept))
        });
    }

    /// A datagram of `payload` from `peer` arrives, as one costed step.
    fn arrive(costs: &mut Costs, h: &mut Host, peer: SocketAddr, payload: &[u8]) {
        let input = 28 + payload.len();
        let kept = payload.len() + Chunk::HEADER;
        step(costs, h, input, kept, |h| {
            let packet = Packet::new(datagram(peer, h.local, payload));
            h.world.enter(h.owner, |env| { let _ = env.send(h.inbox, packet); }).unwrap();
            assert!(matches!(h.world.step(h.world.now()).unwrap(), fictionet::world::Turn::Settled));
        });
    }

    /// The port above takes `n` datagrams, as one costed step.
    fn take(costs: &mut Costs, h: &mut Host, n: u64) {
        step(costs, h, 0, 0, |h| {
            h.credit.set(n);
            h.world.ring(h.socket);
            assert!(matches!(h.world.step(h.world.now()).unwrap(), fictionet::world::Turn::Settled));
        });
    }

    /// Floods of tiny datagrams, then of mixed sizes, each past what one
    /// socket keeps; then the port above takes them all and the flood
    /// comes again, into places the queue already paid for.
    #[test]
    fn floods_of_tiny_datagrams_stay_within_what_the_budget_paid() {
        let mut costs = Costs::new("udp floods");
        let mut h = host(64 << 20);
        let peer: SocketAddr = "10.0.0.2:1234".parse().unwrap();
        for round in 0..2 {
            for size in [0usize, 1, 7] {
                for _ in 0..3000 {
                    arrive(&mut costs, &mut h, peer, &vec![round as u8; size]);
                }
            }
            for i in 0..3000usize {
                arrive(&mut costs, &mut h, peer, &vec![1; i % 1400]);
            }
            take(&mut costs, &mut h, 20_000);
        }
        costs.print();
    }

    /// A budget smaller than a flood: datagrams are dropped once it is
    /// spent, and what is kept stays within it.
    #[test]
    fn a_flood_past_the_budget_stays_within_it() {
        let mut costs = Costs::new("udp budget");
        let mut h = host(256 << 10);
        let peer: SocketAddr = "10.0.0.2:1234".parse().unwrap();
        for i in 0..5000usize {
            arrive(&mut costs, &mut h, peer, &vec![2; i % 300]);
        }
        assert!(h.used() <= 256 << 10);
        costs.print();
    }
}

/// DNS queries as a server parses them (`Request::parse`), with records
/// whose names are compression pointers: two octets on the wire for a
/// name of up to 255 octets in memory.
mod dns {
    use fictionet::stdlib::network::Transport;
    use fictionet::stdlib::protocols::dns::rr::Record;
    use fictionet::stdlib::protocols::dns::{Parsed, Request};

    use crate::common::cost::{Charged, Costs, Linear};

    /// The most a decoded record holds besides its place in its section:
    /// its name, up to 255 octets and an index of up to 128 label ends.
    const NAME: usize = 255 + 128;

    /// The fewest octets a record takes on the wire: a compression pointer
    /// for its name, its type, class, TTL and RDATA length.
    const WIRE: usize = 12;

    /// What a parse holds at any moment: every record of the message
    /// decoded, its place in a section that may have doubled (twice a
    /// `Record`) and its name; and the question, whose name is at most
    /// [`NAME`] and whose octets the request copies, at most the message.
    fn holds(len: usize) -> usize {
        len.div_ceil(WIRE) * (2 * size_of::<Record>() + NAME) + len + 4 * NAME
    }

    /// What a parse asks for: the records' places in sections that double
    /// as they grow, each place asked for twice over all the growth, and
    /// their names; and the question as in [`holds`].
    const fn asks(len: usize) -> Linear {
        Linear {
            num: 4 * size_of::<Record>() + NAME,
            den: WIRE,
            fixed: len + 4 * NAME,
        }
    }

    /// What a request keeps once parsed: its question's name and octets
    /// and its header, none of the records.
    fn keeps(len: usize) -> usize {
        len + 4 * NAME
    }

    /// A query for a name of 255 octets, with `records` A records in the
    /// section at `section` (answer, authority or additional) whose names
    /// point back at it.
    fn query(records: usize, section: usize) -> Vec<u8> {
        let mut counts = [0u16; 3];
        counts[section] = records as u16;
        let mut bytes = vec![0x12, 0x34, 0x01, 0x00, 0, 1];
        for count in counts {
            bytes.extend_from_slice(&count.to_be_bytes());
        }
        for label in [63u8, 63, 63, 61] {
            bytes.push(label);
            bytes.extend(std::iter::repeat_n(b'a', label as usize));
        }
        bytes.push(0);
        bytes.extend_from_slice(&[0, 1, 0, 1]);
        for i in 0..records {
            bytes.extend_from_slice(&[0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4]);
            bytes.extend_from_slice(&(i as u32).to_be_bytes());
        }
        bytes
    }

    /// Each query parsed as one costed step, up to a TCP message of 64 KiB:
    /// within [`holds`] at any moment, within [`asks`], and keeping no more
    /// than [`keeps`] in the request it makes.
    #[test]
    fn queries_full_of_compressed_names_keep_none_of_them() {
        let mut all = Costs::new("dns queries");
        for section in 0..3 {
            for records in [0usize, 1, 10, 100, 1000, 4000] {
                let bytes = query(records, section);
                let len = bytes.len();
                let mut costs = Costs::new(format!("dns query, {records} records"));
                let parsed = costs.step(len, holds(len), asks(len), || {
                    Charged::new(Request::parse(&bytes, Transport::Tcp), 0)
                });
                let Parsed::Request(_) = &parsed else {
                    panic!("{records} records in section {section}: not a request");
                };
                // What the step left allocated is the request.
                let kept = costs.live();
                assert!(
                    kept <= keeps(len),
                    "{records} records in section {section}: the request keeps {kept} \
                     bytes, past {}",
                    keeps(len)
                );
                all.absorb(&costs);
            }
        }
        all.print();
    }
}

/// The resolver's cache: what it keeps is charged to its budget, by its
/// own estimate, before it is kept.
mod cache {
    use std::net::Ipv4Addr;

    use fictionet::stdlib::layer::Budget;
    use fictionet::stdlib::protocols::dns::dnssec::Validation;
    use fictionet::stdlib::protocols::dns::rr::rdata::A;
    use fictionet::stdlib::protocols::dns::rr::{Name, RData, Record, RecordSet, RecordType};
    use fictionet::stdlib::protocols::dns::serialize::binary::{BinDecoder, Restrict};
    use fictionet::stdlib::services::dns::resolver::{Cache, Limits, Offer, Rank};
    use fictionet::time::{Duration, Instant};

    use crate::common::cost::{Charged, Costs, Linear};

    /// A step's linear bound, over the session ([`Costs::amortized`]): an
    /// offer's records are built in the step ([`built`], its input). The
    /// cache keeps a normalized copy (`normalized` in cache.rs): its records
    /// cloned into a vector that doubles as it grows, then set into the
    /// copy, at most three times what was built. What it keeps is charged
    /// in the step, or grows its maps into room charged when the cache was
    /// made (`Cache::storage`), the first step's charge.
    const STEP: Linear = Linear {
        num: 4,
        den: 1,
        fixed: 0,
    };

    /// RRsets of one to 32 addresses at 3,000 names, each offered as it
    /// arrives from an authority, every insert a costed step: what the
    /// cache holds stays within what its budget was charged.
    /// What building an offer of `per` addresses allocates, at most: its
    /// records in a vector that doubles as it grows, the RRset's own copy
    /// of the name and type, and the name's text.
    fn built(per: u32) -> usize {
        (2 * per as usize + 2) * size_of::<Record>() + 64
    }

    const LIMITS: Limits = Limits {
        max_ttl: Duration::from_secs(1000),
        max_negative_ttl: Duration::from_secs(100),
        failure_ttl: Duration::from_secs(1),
        stale: Duration::ZERO,
        max_entries: 4096,
    };

    #[test]
    fn rrsets_offered_stay_within_what_the_cache_charged() {
        let limits = LIMITS;
        for per in [1u32, 4, 32] {
            let budget = Budget::new(64 << 20);
            let mut costs = Costs::amortized(format!("cache, {per} a set"));
            let storage = Cache::storage(limits.max_entries).unwrap();
            let mut cache = costs.step(storage, 0, STEP, || {
                Charged::new(Cache::new(limits, &budget).expect("room"), budget.used())
                    // The maps double as they grow into that room: over all
                    // their growth they ask for it twice, once charged and
                    // once moved.
                    .moved(storage)
            });
            for i in 0..3000u32 {
                let before = budget.used();
                costs.step(built(per), before, STEP, || {
                    let name = Name::from_ascii(format!("n{i}.a-long-label.example.")).unwrap();
                    let mut set = RecordSet::with_ttl(name.clone(), RecordType::A, 300);
                    for k in 0..per {
                        let address = RData::A(A(Ipv4Addr::from(k)));
                        set.insert(Record::from_rdata(name.clone(), 300, address), 0);
                    }
                    let offer = Offer::Positive {
                        set,
                        rank: Rank::AuthAnswer,
                        validation: Validation::NotPerformed,
                        proof: Vec::new(),
                        truncated: false,
                    };
                    cache.insert(Instant::ZERO, offer);
                    Charged::new((), budget.used().saturating_sub(before))
                });
            }
            costs.print();
        }
    }

    /// RDATA of `rtype` as it arrives on the wire, decoded.
    fn decoded(rtype: RecordType, wire: &[u8]) -> RData {
        let mut decoder = BinDecoder::new(wire);
        RData::read(&mut decoder, rtype, Restrict::new(wire.len() as u16)).unwrap()
    }

    /// A name of 255 octets: four labels of 63, 63, 63 and 61.
    fn long_name() -> Vec<u8> {
        let mut wire = Vec::new();
        for label in [63u8, 63, 63, 61] {
            wire.push(label);
            wire.extend(std::iter::repeat_n(b'a', label as usize));
        }
        wire.push(0);
        wire
    }

    /// RDATA that holds the most in memory for its octets, one type each:
    /// strings and lists whose every octet or two is a vector, a boxed
    /// slice or a string, sets of types, and names long enough to spill.
    fn largest_for_their_octets() -> Vec<(&'static str, RecordType, Vec<u8>)> {
        let name = long_name();
        // TXT: 60,000 empty strings, each a boxed slice for one octet.
        let empty_strings = vec![0u8; 60_000];
        // TXT: 255 strings of 255 octets.
        let full_strings: Vec<u8> = (0..255)
            .flat_map(|_| std::iter::once(255u8).chain(std::iter::repeat_n(b'x', 255)))
            .collect();
        // HTTPS: an ALPN of 30,000 empty protocols, a string each, and a
        // long target.
        let mut https = vec![0, 1];
        https.extend_from_slice(&name);
        https.extend_from_slice(&[0, 1]);
        https.extend_from_slice(&30_000u16.to_be_bytes());
        https.extend(std::iter::repeat_n(0u8, 30_000));
        // NSEC: every type in all 256 windows, in a set of types, after a
        // long next name.
        let mut nsec = name.clone();
        for window in 0..=255u8 {
            nsec.extend_from_slice(&[window, 32]);
            nsec.extend(std::iter::repeat_n(0xffu8, 32));
        }
        // NAPTR: three strings of 255 octets and a long replacement.
        let mut naptr = vec![0, 1, 0, 1];
        for _ in 0..3 {
            naptr.push(255);
            naptr.extend(std::iter::repeat_n(b'n', 255));
        }
        naptr.extend_from_slice(&name);
        // SOA: two long names.
        let mut soa = name.clone();
        soa.extend_from_slice(&name);
        soa.extend_from_slice(&[0; 20]);
        // An unknown type: its octets as they are.
        let unknown = vec![9u8; 60_000];
        vec![
            ("TXT, 60,000 empty strings", RecordType::TXT, empty_strings),
            ("TXT, 255 strings of 255", RecordType::TXT, full_strings),
            ("HTTPS, 30,000 empty protocols", RecordType::HTTPS, https),
            ("NSEC, every type", RecordType::NSEC, nsec),
            ("NAPTR, long strings", RecordType::NAPTR, naptr),
            ("SOA, long names", RecordType::SOA, soa),
            ("CNAME, a long name", RecordType::CNAME, name),
            ("unknown type", RecordType::Unknown(65_280), unknown),
        ]
    }

    /// A step's linear bound, for a cache whose index takes `storage`: an
    /// insert copies the record once, which the cache charges (counted
    /// with the step's charge), and writes its RDATA out at most twice to
    /// measure a set of types (`heap.rs`), each in a vector that doubles
    /// as it grows: at most four bytes for each octet of it. Besides, the
    /// copy's vector of records ([`SPARE`]) and its cut to length, and the
    /// first nodes of the index's maps, which grow into the room charged
    /// when the cache was made.
    fn insert(storage: usize) -> Linear {
        Linear {
            num: 4,
            den: 1,
            fixed: SPARE + size_of::<Record>() + storage,
        }
    }

    /// Making the cache asks for its own fields and nothing it does not
    /// charge.
    const STORAGE: Linear = Linear {
        num: 0,
        den: 1,
        fixed: 256,
    };

    /// What an insert holds at once besides what the cache charged for
    /// the record: the vector of the copy's records before it is cut to its
    /// length (four places), and the octets of its RDATA written out to
    /// measure it, at most twice those octets in a vector that doubles.
    const SPARE: usize = 4 * size_of::<Record>();

    /// Each record above, at a name of its own, offered to a cache with
    /// room for all of them, one costed step each: what the cache keeps
    /// stays within what it charged, record by record, whatever the type.
    #[test]
    fn records_largest_in_memory_for_their_octets_stay_within_what_the_cache_charged() {
        let mut all = Costs::new("cache, records largest for their octets");
        // One entry, so that the room charged for the cache's index, which
        // its first insert grows into, is small beside the records.
        let limits = Limits {
            max_entries: 1,
            ..LIMITS
        };
        for (what, rtype, wire) in largest_for_their_octets() {
            let budget = Budget::new(64 << 20);
            let mut costs = Costs::new(format!("cache, {what}"));
            let storage = Cache::storage(limits.max_entries).unwrap();
            let mut cache = costs.step(storage, 0, STORAGE, || {
                Charged::new(Cache::new(limits, &budget).expect("room"), budget.used())
            });
            let owner = Name::from_ascii("held.example.").unwrap();
            let mut set = RecordSet::with_ttl(owner.clone(), rtype, 300);
            set.insert(Record::from_rdata(owner, 300, decoded(rtype, &wire)), 0);
            let offer = Offer::Positive {
                set,
                rank: Rank::AuthAnswer,
                validation: Validation::NotPerformed,
                proof: Vec::new(),
                truncated: false,
            };
            let before = budget.used();
            let charge = before + SPARE + 2 * wire.len();
            costs.step(wire.len(), charge, insert(storage), || {
                cache.insert(Instant::ZERO, offer);
                Charged::new((), budget.used() - before)
            });
            assert!(budget.used() > before, "{what}: the cache kept nothing");
            costs.print();
            all.absorb(&costs);
        }
        all.print();
    }
}
