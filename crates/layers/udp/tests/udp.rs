//! The UDP layer alone: datagrams checked and queued for the socket bound
//! to their port, refused for none, and queued datagrams written.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Pulled, Takes};
use fictionet_interface_datagrams::{
    Datagram, DfMode, Errored, Query, Reply, SendRefusal, SendResult, Specific, Up, Upward,
};
use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRefusal, BindRequest, BootstrapOutcome, FromUdp, SendOutcome,
    SendRefusal as UdpSendRefusal, SendRequest, ToUdp,
};
use fictionet_interface_packets::LinkCast;
use fictionet_layer_udp::{
    Addresses, Arenas, Bootstrap, BootstrapRefusal, Config, EPHEMERAL_MAX, EPHEMERAL_MIN, Entry,
    FromIp, HostConfig, MIN_RECEIVE_BUFFER, Memory, Meta, Queue, RowMemory, Socket, SourceCheck,
    Udp,
};
use fictionet_proto_udp::datagram::{self, Checksum};

type Row = Socket<Vec<Meta>, Vec<u8>>;

/// The layer's arenas in vectors, sized once when it is made.
struct Heap;

/// The same arenas in a memory whose sockets may never hold the bootstrap
/// permission (`Memory::BOOTSTRAP` is `Off`).
struct NoBootstrap;

impl Memory for NoBootstrap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Row>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

impl Memory for Heap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Row>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Acquiring;
}

const CONFIG: Config = Config { sockets: 2 };

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;

/// An empty queue of `entries` datagrams and `octets` octets.
fn queue(entries: usize, octets: usize) -> Queue<Vec<Meta>, Vec<u8>> {
    Queue::new(vec![Meta::EMPTY; entries], vec![0; octets])
}

/// A socket on `port` with four entries and 1452 octets a queue (RFC 8200
/// section 5 minimum).
fn row(port: u16) -> Row {
    Socket {
        port,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: queue(4, MIN_RECEIVE_BUFFER),
        tx: queue(4, MIN_RECEIVE_BUFFER),
    }
}

/// A send's entry from `port`, with IP's TOS and TTL.
fn out(port: u16) -> Entry {
    Entry::Outbound {
        source_port: port,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Want,
        source: SourceCheck::Unchecked,
    }
}

fn layer() -> Udp<Heap> {
    let rows = vec![row(0), row(0)];
    let mut u: Udp<Heap> = Udp::new(
        &CONFIG,
        &HostConfig::ZERO,
        Arenas {
            rows,
            addresses: Addresses::NONE,
        },
    )
    .expect("the arenas fit");
    assert!(matches!(
        u.rows[0].bind(&BindRequest {
            address: None,
            port: 53,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    u
}

#[test]
fn resolution_failure_does_not_report_an_empty_socket() {
    let mut udp = layer();
    udp.chosen = 0;
    udp.waiting_for_v6(1);
    udp.failed_v6(0, 1);
    assert!(matches!(udp.pull(0), Pulled::Nothing));
}

/// A failed resolution takes only the datagrams that waited for it: the one
/// between them keeps its turn, and each loss is told once.
#[test]
fn a_failed_resolution_takes_only_its_own_datagrams() {
    const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    let (gone, there) = (Address::v6(ME6 + 1), Address::v6(ME6 + 2));
    let mut u = layer();
    u.source6 = ME6;
    u.set_sizes(1480, 1440);
    for (to, data) in [(gone, b"1"), (there, b"2"), (gone, b"3")] {
        assert!(u.rows[0].tx.push(Address::v6(ME6), to, 9, out(53), data));
    }
    for (hop, to) in [(7, gone), (8, there), (7, gone)] {
        assert_eq!(u.prepare(5).unwrap().requested.destination, to);
        u.waiting_for_v6(hop);
        u.deferred(5);
    }
    assert!(u.prepare(5).is_none());
    u.failed_v6(6, 7);
    for _ in 0..2 {
        let Pulled::Up(FromUdp::IpResult { handle, .. }) = u.pull(6) else {
            panic!("a loss is told");
        };
        assert_eq!(handle, Some(0));
    }
    assert!(matches!(u.pull(6), Pulled::Nothing));
    let next = u.prepare(6).expect("the other datagram");
    assert_eq!(next.requested.destination, there);
    let mut buf = vec![0; next.len];
    u.emit(6, &mut buf);
    assert_eq!(buf.last(), Some(&b'2'));
    assert_eq!(u.rows[0].tx.len, 0);
}

/// Datagrams taken out at any place leave the others in their order with
/// their data, and no octets free between two of them.
#[test]
fn a_datagram_taken_from_the_middle_leaves_no_hole() {
    let mut q = Queue::new(vec![Meta::EMPTY; 5], vec![0u8; 24]);
    let mut held: Vec<Vec<u8>> = Vec::new();
    let mut seed = 1u32;
    let mut draw = |below: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % below
    };
    let (a, mut taken, mut refused) = (Address::v4(ME), 0, 0);
    for step in 0..200_000 {
        if draw(2) == 0 {
            let data = vec![step as u8; draw(12)];
            let total: usize = held.iter().map(Vec::len).sum();
            if q.push(a, a, 9, out(53), &data) {
                held.push(data);
            } else {
                refused += 1;
                assert!(held.len() == 5 || total + 2 * data.len() > 24);
            }
        } else if !held.is_empty() {
            let at = draw(held.len());
            q.remove(at);
            held.remove(at);
            taken += usize::from(at > 0);
        }
        let now: Vec<&[u8]> = (0..q.len).map(|i| q.data(q.at(i).unwrap())).collect();
        assert_eq!(now, held);
    }
    assert!(taken > 10_000 && refused > 10_000, "{taken} {refused}");
}

/// A datagram waits for the address of its next hop, which is found, and it
/// goes. The next lookup of that address fails: the datagram behind it, which
/// did not wait for that lookup, is not refused.
#[test]
fn a_later_lookup_that_fails_refuses_no_datagram_once_the_one_that_waited_went() {
    const HOP: u128 = 7;
    let host = HostConfig {
        source6: 0x2001_0db8 << 96 | 1,
        size6_max: 1280,
        ..HostConfig::ZERO
    };
    let arenas = Arenas {
        rows: vec![row(53), row(0)],
        addresses: Addresses::NONE,
    };
    let mut udp: Udp<Heap> = Udp::new(&CONFIG, &host, arenas).expect("the arenas fit");
    let ToUdp::Send(request) = send_req(53, b"x") else {
        unreachable!("a send")
    };
    let request = SendRequest {
        destination: Address::v6(0x2001_0db8 << 96 | 2),
        ..request
    };
    for _ in 0..2 {
        let sent = udp.call(0, ToUdp::Send(request), &mut []);
        let Some(FromUdp::Sent(SendOutcome::Sent { .. })) = sent else {
            panic!("the send is taken")
        };
    }
    assert!(udp.prepare(0).is_some(), "the first datagram");
    udp.waiting_for_v6(HOP);
    udp.deferred(0);
    udp.unblocked();
    let len = udp.prepare(1).expect("the first datagram goes now").len;
    udp.emit(1, &mut vec![0; len]);

    udp.failed_v6(2, HOP);
    assert!(matches!(udp.pull(2), Pulled::Nothing));
    assert!(udp.prepare(2).is_some(), "the second datagram still goes");
}

/// The layer takes its arenas once and refuses too few sockets, and a socket
/// whose two queues differ in size or are too small or too large. Two sockets
/// may differ, and one may have no memory.
#[test]
fn arenas_that_do_not_fit_are_refused() {
    let make = |rows: Vec<Row>| {
        Udp::<Heap>::new(
            &CONFIG,
            &HostConfig::ZERO,
            Arenas {
                rows,
                addresses: Addresses::NONE,
            },
        )
        .is_some()
    };
    let of = |rx: (usize, usize), tx: (usize, usize)| {
        let mut made = row(0);
        made.rx = queue(rx.0, rx.1);
        made.tx = queue(tx.0, tx.1);
        vec![row(53), made]
    };
    const LEAST: usize = MIN_RECEIVE_BUFFER;
    assert!(make(vec![row(53), row(0)]));
    assert!(!make(vec![row(53)]));
    for sizes in [(0, 0), (1, LEAST), (9, LEAST + 1)] {
        assert!(make(of(sizes, sizes)), "{sizes:?}");
    }
    for sizes in [(0, LEAST), (1, 0), (4, LEAST - 1)] {
        assert!(!make(of(sizes, sizes)), "{sizes:?}");
    }
    for other in [(3, LEAST), (5, LEAST), (4, LEAST + 1), (0, 0)] {
        assert!(!make(of(other, (4, LEAST))), "rx {other:?}");
        assert!(!make(of((4, LEAST), other)), "tx {other:?}");
    }
    // Multicast/broadcast host source addresses are refused.
    let bad_host = HostConfig {
        source4: 0xe000_0001,
        ..HostConfig::ZERO
    };
    assert!(
        Udp::<Heap>::new(
            &CONFIG,
            &bad_host,
            Arenas {
                rows: vec![row(0), row(0)],
                addresses: Addresses::NONE,
            }
        )
        .is_none()
    );
}

/// A socket without memory is bound by no call. One bound to nothing takes
/// other queues, which are empty then; a bound one and one with a datagram to
/// send keep theirs, whatever the other sockets have to send.
#[test]
fn a_socket_is_bound_once_it_has_memory() {
    let memory = |entries, octets| RowMemory {
        rx: queue(entries, octets),
        tx: queue(entries, octets),
    };
    let mut bare = row(0);
    (bare.rx, bare.tx) = (queue(0, 0), queue(0, 0));
    let mut u: Udp<Heap> = Udp::new(
        &CONFIG,
        &HostConfig {
            source4: ME,
            size4_max: 1480,
            ..HostConfig::ZERO
        },
        Arenas {
            rows: vec![bare, row(0)],
            addresses: Addresses::NONE,
        },
    )
    .expect("the arenas fit");
    let ask = |port| BindRequest {
        address: None,
        port,
        remote: None,
    };
    let full = BindRefusal::TableFull;
    for port in [0, 53] {
        assert!(matches!(u.bind_at(0, &ask(port)), BindOutcome::Refused(why) if why == full));
    }
    let bound = u.call(0, ToUdp::Bind(ask(53)), &mut []);
    assert!(matches!(
        bound,
        Some(FromUdp::Bound {
            handle: Some(1),
            ..
        })
    ));
    for port in [0, 54] {
        let refused = u.call(0, ToUdp::Bind(ask(port)), &mut []);
        assert!(matches!(
            refused,
            Some(FromUdp::Bound { outcome: BindOutcome::Refused(why), handle: None }) if why == full
        ));
    }
    let sizes = |u: &Udp<Heap>, at| u.queue_sizes(at).map(|s| (s.entries, s.payload_bytes));
    assert!(!u.refit(0, memory(1, MIN_RECEIVE_BUFFER - 1)), "too small");
    assert_eq!(sizes(&u, 0), Some((0, 0)));
    let mut used = memory(7, 3000);
    let (from, to) = (Address::v4(ME), Address::v4(YOU));
    assert!(used.tx.push(from, to, 9, out(54), b"old"));
    assert!(u.refit(0, used));
    assert_eq!(sizes(&u, 0), Some((7, 3000)));
    assert!(matches!(u.bind_at(0, &ask(54)), BindOutcome::Bound(_)));
    assert!(u.prepare(0).is_none(), "what the queue held is gone");
    assert!(!u.refit(0, memory(0, 0)), "it is bound");
    assert!(u.rows[0].tx.push(from, to, 9, out(54), b"new"));
    u.rows[0].close();
    assert!(!u.refit(0, memory(0, 0)), "it has a datagram to send");
    u.rows[0].tx.clear();
    assert!(u.refit(0, memory(0, 0)));
    assert_eq!(sizes(&u, 0), Some((0, 0)));
    assert!(u.rows[1].tx.push(from, to, 9, out(53), b"new"));
    assert!(u.refit(0, memory(1, 1500)), "the other socket has one");
    assert_eq!(sizes(&u, 0), Some((1, 1500)));
    assert!(!u.refit(2, memory(0, 0)), "there is no such socket");
    assert_eq!(sizes(&u, 2), None);
}

/// Storage whose places may be empty, exercising custom `Rows` tables.
struct OptionalRows(Vec<Option<Row>>);

impl fictionet_core::layer::Rows<Row> for OptionalRows {
    fn count(&self) -> usize {
        self.0.len()
    }

    fn row(&self, at: usize) -> Option<&Row> {
        self.0.get(at).and_then(Option::as_ref)
    }

    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        self.0.get_mut(at).and_then(Option::as_mut)
    }
}

struct SparseHeap;

impl Memory for SparseHeap {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = OptionalRows;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

/// `Udp::new` refuses storage that has any empty place below its `count()`,
/// and accepts a custom table whose places are all populated.
#[test]
fn storage_with_an_empty_place_below_count_is_refused() {
    let one = Config { sockets: 1 };
    let make = |cfg: &Config, rows: Vec<Option<Row>>| {
        Udp::<SparseHeap>::new(
            cfg,
            &HostConfig::ZERO,
            Arenas {
                rows: OptionalRows(rows),
                addresses: Addresses::NONE,
            },
        )
    };
    // Two places with an empty second place for a two-socket config: refused.
    assert!(make(&CONFIG, vec![Some(row(0)), None]).is_none());
    // One place, empty: refused.
    assert!(make(&one, vec![None]).is_none());
    // Two places with a hole, even when asking for one socket: refused.
    assert!(make(&one, vec![Some(row(0)), None]).is_none());
    assert!(make(&one, vec![None, Some(row(0))]).is_none());
    // All places populated: accepted, and every place can be bound.
    let mut u = make(&CONFIG, vec![Some(row(0)), Some(row(0))]).expect("populated custom rows fit");
    let mut scratch = [0u8; 64];
    for port in [53, 54] {
        assert!(matches!(
            u.call(
                0,
                ToUdp::Bind(BindRequest {
                    address: None,
                    port,
                    remote: None,
                }),
                &mut scratch
            ),
            Some(FromUdp::Bound {
                outcome: BindOutcome::Bound(_),
                ..
            })
        ));
    }
}

fn udp_addresses(source: Address, destination: Address) -> datagram::Addresses {
    match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => datagram::Addresses::V4 {
            source,
            destination,
        },
        (Address::V6(source), Address::V6(destination)) => datagram::Addresses::V6 {
            source,
            destination,
        },
        _ => panic!("one family"),
    }
}

/// A UDP datagram's octets.
fn udp(
    source: Address,
    destination: Address,
    from: u16,
    to: u16,
    data: &[u8],
    checksum: Checksum,
) -> Vec<u8> {
    let mut o = vec![0u8; 8 + data.len()];
    o[8..].copy_from_slice(data);
    assert!(datagram::write(
        &udp_addresses(source, destination),
        from,
        to,
        checksum,
        &mut o
    ));
    o
}

/// An IP packet carrying `payload` (its header fields only as UDP reads
/// them: the addresses).
fn packet(source: Address, destination: Address, payload: &[u8]) -> Vec<u8> {
    let mut p = match (source, destination) {
        (Address::V4(s), Address::V4(d)) => {
            let mut p = vec![0u8; 20];
            p[0] = 0x45;
            p[12..16].copy_from_slice(&s);
            p[16..20].copy_from_slice(&d);
            p
        }
        (Address::V6(s), Address::V6(d)) => {
            let mut p = vec![0u8; 40];
            p[0] = 0x60;
            p[8..24].copy_from_slice(&s);
            p[24..40].copy_from_slice(&d);
            p
        }
        _ => panic!("one family"),
    };
    p.extend_from_slice(payload);
    p
}

/// What IP hands up with the packet `p`: the datagram after its fixed
/// header, to this host alone.
fn below(p: &[u8]) -> FromIp<'_> {
    let start = if p[0] >> 4 == 6 { 40 } else { 20 };
    let endpoints = endpoints(p);
    let d = Datagram {
        endpoints,
        traffic_class: if start == 20 {
            p[1]
        } else {
            (p[0] << 4) | (p[1] >> 4)
        },
        delivery: endpoints.delivery(LinkCast::Unicast, false),
        source_class: endpoints.source_class(false, false),
        packet: p,
        start,
        end: p.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    Up::Upward(Upward::Transport { protocol: 17, d })
}

#[test]
fn a_datagram_is_queued_for_its_port() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let p = packet(
        you,
        me,
        &udp(you, me, 4000, 53, b"query", Checksum::Computed),
    );
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Done));
    let s = &u.rows[0];
    let m = s.rx.front().unwrap();
    assert_eq!((m.port, m.remote, m.local), (4000, you, me));
    assert_eq!(s.rx.front_data(), b"query");
}

#[test]
fn a_datagram_for_no_port_is_refused() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let p = packet(you, me, &udp(you, me, 4000, 54, b"x", Checksum::Computed));
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Refused(_)));
}

#[test]
fn a_bad_checksum_is_dropped_and_none_is_taken_on_ipv4_only() {
    let mut u = layer();
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let mut o = udp(you, me, 4000, 53, b"query", Checksum::Computed);
    o[9] ^= 1;
    let p = packet(you, me, &o);
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Done));
    assert_eq!(u.rows[0].rx.len, 0);
    let p = packet(
        you,
        me,
        &udp(you, me, 4000, 53, b"query", Checksum::Omitted),
    );
    u.arrive(0, below(&p));
    assert_eq!(u.rows[0].rx.len, 1);
    let (you6, me6) = (Address::v6(2), Address::v6(1));
    let p = packet(
        you6,
        me6,
        &udp(you6, me6, 4000, 53, b"query", Checksum::Omitted),
    );
    u.arrive(0, below(&p));
    assert_eq!(
        u.rows[0].rx.len, 1,
        "RFC 8200 8.1: a zero checksum on IPv6 is dropped"
    );
}

#[test]
fn queued_datagrams_are_written_with_their_checksum() {
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    assert!(
        u.rows[0]
            .tx
            .push(Address::V4([0; 4]), you, 4000, out(53), b"answer")
    );
    let h = u.prepare(0).expect("a datagram to send");
    assert_eq!(h.len, 14);
    assert_eq!(
        (
            h.requested.source,
            h.requested.destination,
            h.requested.protocol
        ),
        (me, you, 17)
    );
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    assert_eq!(out, udp(me, you, 53, 4000, b"answer", Checksum::Computed));
    assert!(datagram::verify(&udp_addresses(me, you), &out));
    assert!(u.prepare(0).is_none());
}

#[test]
fn a_queue_wraps_and_refuses_when_full() {
    let mut q: Queue<Vec<Meta>, Vec<u8>> = Queue::new(vec![Meta::EMPTY; 4], vec![0; 16]);
    let (a, b) = (Address::v4(1), Address::v4(2));
    assert!(q.push(a, b, 1, out(1), &[1; 10]));
    assert!(
        !q.push(a, b, 1, out(1), &[2; 10]),
        "no room for a second run of ten"
    );
    q.pop();
    assert!(q.push(a, b, 1, out(1), &[3; 10]));
    assert_eq!(q.front_data(), &[3; 10]);
    for _ in 0..3 {
        assert!(q.push(a, b, 1, out(1), &[]));
    }
    assert!(!q.push(a, b, 1, out(1), &[]), "four entries");
}

/// No length overflows the search for a place: not past the tail while the
/// runs have not wrapped, nor between the tail and the oldest run after.
#[test]
fn a_queue_refuses_every_length_past_its_octets() {
    let mut q: Queue<Vec<Meta>, Vec<u8>> = Queue::new(vec![Meta::EMPTY; 4], vec![0; 16]);
    let (a, b) = (Address::v4(1), Address::v4(2));
    let past = |q: &Queue<Vec<Meta>, Vec<u8>>| {
        for len in (17..40).chain(usize::MAX - 40..=usize::MAX) {
            assert_eq!(q.place(len), None, "{len}");
        }
    };
    past(&q);
    assert!(q.push(a, b, 1, out(1), &[1; 10]));
    assert!(q.push(a, b, 1, out(1), &[2; 5]));
    assert_eq!((q.place(1), q.place(2)), (Some(15), None));
    past(&q);
    q.pop();
    assert_eq!((q.place(9), q.place(10)), (Some(0), None));
    assert!(q.push(a, b, 1, out(1), &[3; 4]));
    // The five octets that wait lie at the end now, so the free ones, seven,
    // are one run.
    assert_eq!((q.place(6), q.place(7)), (Some(4), None), "wrapped");
    past(&q);
    assert_eq!(q.front_data(), &[2; 5]);
}

/// A change to IP's facts about a datagram.
type Edit = fn(&mut Datagram<&[u8]>);

/// What IP hands up with the packet `p`, its facts changed by `edit`.
fn below_with(p: &[u8], edit: impl FnOnce(&mut Datagram<&[u8]>)) -> FromIp<'_> {
    let Up::Upward(Upward::Transport { protocol, mut d }) = below(p) else {
        unreachable!()
    };
    edit(&mut d);
    d.delivery = d.endpoints.delivery(d.link, d.directed_broadcast);
    d.source_class = d
        .endpoints
        .source_class(d.source_directed_broadcast, d.source_anycast);
    Up::Upward(Upward::Transport { protocol, d })
}

#[test]
fn a_datagram_from_an_invalid_source_is_dropped() {
    let me = Address::v4(ME);
    for (source, edit) in [
        (0xe000_0001, (|_: &mut Datagram<&[u8]>| {}) as Edit),
        (u32::MAX, |_| {}),
        (0x7f00_0001, |_| {}),
        (YOU, |d| d.source_directed_broadcast = true),
    ] {
        let mut u = layer();
        let from = Address::v4(source);
        for port in [53, 54] {
            let o = udp(from, me, 4000, port, b"x", Checksum::Computed);
            let p = packet(from, me, &o);
            assert!(
                matches!(u.arrive(0, below_with(&p, edit)), Arrival::Done),
                "RFC 1122 4.1.3.6: {source:#x} to port {port}"
            );
        }
        assert_eq!(u.rows[0].rx.len, 0, "RFC 1122 4.1.3.6: {source:#x}");
    }
    let mut u = layer();
    let lo = Address::v4(0x7f00_0001);
    let o = udp(lo, lo, 4000, 53, b"x", Checksum::Computed);
    let p = packet(lo, lo, &o);
    u.arrive(0, below_with(&p, |d| d.from_outside = false));
    assert_eq!(u.rows[0].rx.len, 1, "loopback from inside the host");
    let (one, two) = (Address::v6(1), Address::v6(2));
    let mut u = layer();
    let o = udp(one, two, 4000, 53, b"x", Checksum::Computed);
    let p = packet(one, two, &o);
    u.arrive(0, below(&p));
    assert_eq!(u.rows[0].rx.len, 0, "RFC 4291 2.5.3: ::1 from outside");
}

#[test]
fn no_port_unreachable_where_rfc_1122_3_2_2_forbids_an_icmp_error() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let cases: [(Address, Address, Edit); 7] = [
        (you, Address::v4(u32::MAX), |_| {}),
        (you, Address::v4(0xe000_00fb), |_| {}),
        (Address::v4(0), me, |_| {}),
        (Address::v4(0xf000_0001), me, |_| {}),
        (you, me, |d| d.directed_broadcast = true),
        (you, me, |d| d.link = LinkCast::Broadcast),
        (Address::v6(2), Address::v6(0xff02 << 112 | 1), |_| {}),
    ];
    for (from, to, edit) in cases {
        let mut u = layer();
        let o = udp(from, to, 4000, 54, b"x", Checksum::Computed);
        let p = packet(from, to, &o);
        assert!(
            matches!(u.arrive(0, below_with(&p, edit)), Arrival::Done),
            "{from:?} to {to:?}"
        );
    }
}

#[test]
fn a_broadcast_goes_to_the_socket_bound_to_its_specific_destination() {
    let (you, me, all) = (Address::v4(YOU), Address::v4(ME), Address::v4(u32::MAX));
    let mut u = layer();
    u.rows[0].address = Some(me);
    let o = udp(you, all, 4000, 53, b"all", Checksum::Computed);
    let p = packet(you, all, &o);
    assert!(matches!(
        u.arrive(
            0,
            below_with(&p, |d| d.specific = Specific::Own4([10, 0, 0, 1]))
        ),
        Arrival::Done
    ));
    assert_eq!(u.rows[0].rx.front_data(), b"all");
    let p = packet(you, all, &o);
    u.arrive(0, below_with(&p, |d| d.specific = Specific::Unknown));
    assert_eq!(
        u.rows[0].rx.len, 1,
        "with no specific destination only a socket of every address takes it"
    );
}

#[test]
fn a_datagram_udp_may_not_send_is_dropped_and_the_next_goes() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let none = Address::V4([0; 4]);
    let mut u = layer();
    u.size4_max = 28 + 8;
    assert!(
        u.rows[0]
            .tx
            .push(none, you, 4000, out(53), b"no source yet")
    );
    assert!(
        u.prepare(0).is_none(),
        "RFC 1122 3.3.4.3: no source address yet"
    );
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::Unsent {
            handle: 0,
            why: UdpSendRefusal::SourceNotLocal,
            ..
        })
    ));
    assert_eq!(u.rows[0].tx.len, 0, "it does not wait");
    u.source4 = ME;
    assert!(u.rows[0].tx.push(none, you, 4000, out(53), b"one now"));
    let h = u.prepare(1).expect("it goes from the address assigned");
    let mut first = vec![0u8; h.len];
    u.emit(1, &mut first);
    assert_eq!(
        first,
        udp(me, you, 53, 4000, b"one now", Checksum::Computed)
    );
    assert_eq!(u.rows[0].tx.len, 0);
    assert!(u.rows[0].tx.push(you, you, 4000, out(53), b"not ours"));
    assert!(
        u.rows[0]
            .tx
            .push(none, Address::v6(2), 4000, out(53), b"two families")
    );
    assert!(u.rows[0].tx.push(none, you, 4000, out(53), &[0; 29]));
    assert!(u.rows[0].tx.push(me, you, 4000, out(53), &[7; 28]));
    for expected in [
        UdpSendRefusal::SourceNotLocal,
        UdpSendRefusal::DoesNotFit,
        UdpSendRefusal::DoesNotFit,
    ] {
        assert!(u.prepare(0).is_none());
        assert!(matches!(
            u.pull(0),
            Pulled::Up(FromUdp::Unsent { handle: 0, why, .. }) if why == expected
        ));
    }
    let h = u.prepare(0).expect("the last one fits");
    assert_eq!(h.len, 36);
    assert_eq!(u.rows[0].tx.len, 1);
    let mut out = vec![0u8; h.len];
    u.emit(0, &mut out);
    assert_eq!(out, udp(me, you, 53, 4000, &[7; 28], Checksum::Computed));
    assert!(u.prepare(0).is_none());
}

/// A datagram goes from any of the host's addresses, not only the
/// interface's source address (RFC 1122 section 3.3.4.2); a source the host
/// does not hold is still refused, and the datagram after it goes.
#[test]
fn a_datagram_goes_from_any_host_address_and_not_from_a_foreign_one() {
    const OTHER: u32 = 0x0a00_0003;
    const FOREIGN: u32 = 0x0a00_0004;
    let (you, other) = (Address::v4(YOU), Address::v4(OTHER));
    let mut u = layer();
    u.source4 = ME;
    u.addresses = Addresses {
        v4: [ME, OTHER, 0, 0],
        v6: [0; 4],
        any_ip: false,
    };
    u.size4_max = 1480;
    assert!(
        u.rows[0]
            .tx
            .push(Address::v4(FOREIGN), you, 4000, out(53), b"not ours")
    );
    assert!(u.rows[0].tx.push(other, you, 4000, out(53), b"second"));
    assert!(u.prepare(0).is_none());
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::Unsent {
            handle: 0,
            why: UdpSendRefusal::SourceNotLocal,
            ..
        })
    ));
    let h = u.prepare(0).expect("the second address is the host's");
    assert_eq!(h.requested.source, other);
    let mut buf = vec![0u8; h.len];
    u.emit(0, &mut buf);
    assert_eq!(
        buf,
        udp(other, you, 53, 4000, b"second", Checksum::Computed)
    );

    // A send through the layer's call and a bind name the second address.
    let mut scratch = [0u8; 64];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(other),
                port: 80,
                remote: None,
            }),
            &mut scratch
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            ..
        })
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Send(SendRequest {
                src_port: 80,
                source: Some(other),
                destination: you,
                dst_port: 4000,
                data: b"call",
                options: &[],
                ttl: None,
                tos: None,
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut scratch
        ),
        Some(FromUdp::Sent(SendOutcome::Sent {
            reported_source: Some(src),
            ..
        })) if src == other
    ));

    // An ICMP error about a datagram sent from the second address reaches
    // the socket bound to it; one quoting a foreign source does not.
    let packet = error_packet(3, OTHER.to_be_bytes(), YOU.to_be_bytes(), 80, 4000);
    assert!(matches!(
        u.arrive(0, below_error(error(&packet))),
        Arrival::Up(FromUdp::Icmp { handle: 1, .. })
    ));
    let packet = error_packet(3, FOREIGN.to_be_bytes(), YOU.to_be_bytes(), 80, 4000);
    assert!(matches!(
        u.arrive(0, below_error(error(&packet))),
        Arrival::Done
    ));

    // A group address is never one of the host's.
    let bad = Addresses {
        v4: [ME, 0xe000_0001, 0, 0],
        v6: [0; 4],
        any_ip: false,
    };
    let arenas = Arenas {
        rows: vec![row(0), row(0)],
        addresses: bad,
    };
    assert!(Udp::<Heap>::new(&CONFIG, &HostConfig::ZERO, arenas).is_none());
}

/// A host that holds an IPv4 address only among its other addresses, with
/// no interface source address, sends from it as any host does: the layer
/// takes the first held IPv4 address as its source whenever the addresses
/// change, so the send is never a `DHCPv4` initialization one (RFC 1122
/// section 3.2.1.3 (a): only a host that does not know its address yet
/// sends from 0.0.0.0).
#[test]
fn a_held_address_without_a_primary_sends_normally() {
    const OTHER: u32 = 0x0a00_0003;
    let (you, other) = (Address::v4(YOU), Address::v4(OTHER));
    let held = Addresses {
        v4: [0, OTHER, 0, 0],
        v6: [0; 4],
        any_ip: false,
    };
    let host = HostConfig {
        size4_max: 1480,
        ..HostConfig::ZERO
    };
    let made = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows: vec![row(0), row(0)],
            addresses: held,
        },
    )
    .expect("arenas fit");
    let mut synced = layer();
    synced.size4_max = 1480;
    synced.addresses = held;
    synced.check_sources();
    for mut u in [made, synced] {
        let mut scratch = [0u8; 64];
        assert!(matches!(
            u.call(
                0,
                ToUdp::Send(SendRequest {
                    src_port: 80,
                    source: Some(other),
                    destination: you,
                    dst_port: 4000,
                    data: b"held",
                    options: &[],
                    ttl: None,
                    tos: None,
                    dont_fragment: false,
                    checksum_off: false,
                }),
                &mut scratch
            ),
            Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if !o.initializing
        ));
        let h = u.prepare(0).expect("the address is the host's");
        assert!(!h.requested.initializing);
        assert_eq!(h.requested.source, other);
        let mut buf = vec![0u8; h.len];
        u.emit(0, &mut buf);
        assert_eq!(buf, udp(other, you, 80, 4000, b"held", Checksum::Computed));
    }
}

/// Under `any_ip` UDP leaves a unicast source it does not hold to IP: a
/// bind to such an address and a datagram from it go, and IP answers for
/// the source. A group address is still never a source, and `Udp::new`
/// refuses addresses that carry `any_ip`: the host the RFC describes holds
/// every address it sends from (RFC 1122 section 3.2.1.3).
#[test]
fn under_any_ip_a_source_the_host_does_not_hold_is_left_to_ip() {
    const SITE: u32 = 0xc633_6405;
    let (you, site) = (Address::v4(YOU), Address::v4(SITE));
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    u.addresses = Addresses {
        v4: [ME, 0, 0, 0],
        v6: [0; 4],
        any_ip: true,
    };
    u.check_sources();
    let mut scratch = [0u8; 64];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(site),
                port: 80,
                remote: None,
            }),
            &mut scratch
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            ..
        })
    ));
    let send = |source| SendRequest::<&[u8]> {
        src_port: 80,
        source: Some(source),
        destination: you,
        dst_port: 4000,
        data: b"site",
        options: &[],
        ttl: None,
        tos: None,
        dont_fragment: false,
        checksum_off: false,
    };
    assert!(matches!(
        u.call(0, ToUdp::Send(send(site)), &mut scratch),
        Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if matches!(o.df_mode, DfMode::Dont)
    ));
    assert!(matches!(
        u.call(0, ToUdp::Send(send(Address::v4(0xe000_0005))), &mut scratch),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::SourceNotLocal
        )))
    ));
    let h = u.prepare(0).expect("IP answers for the source");
    assert_eq!(h.requested.source, site);
    assert!(matches!(h.requested.df_mode, DfMode::Dont));
    let mut buf = vec![0u8; h.len];
    u.emit(0, &mut buf);
    assert_eq!(buf, udp(site, you, 80, 4000, b"site", Checksum::Computed));

    let arenas = Arenas {
        rows: vec![row(0), row(0)],
        addresses: Addresses {
            any_ip: true,
            ..Addresses::NONE
        },
    };
    assert!(Udp::<Heap>::new(&CONFIG, &HostConfig::ZERO, arenas).is_none());
}

/// A bind checks the bound address once, and a datagram queued from it
/// goes without looking it up again; when the host's addresses change and
/// the bound one is gone, the socket's source is no longer checked, and
/// what it queued before or after is refused, never sent from the removed
/// address (RFC 1122 section 3.3.4.2).
#[test]
fn removing_a_host_address_invalidates_a_socket_bound_to_it() {
    const OTHER: u32 = 0x0a00_0003;
    let (you, other) = (Address::v4(YOU), Address::v4(OTHER));
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    u.addresses = Addresses {
        v4: [ME, OTHER, 0, 0],
        v6: [0; 4],
        any_ip: false,
    };
    let mut scratch = [0u8; 64];
    let Some(FromUdp::Bound {
        outcome: BindOutcome::Bound(_),
        handle: Some(h),
    }) = u.call(
        0,
        ToUdp::Bind(BindRequest {
            address: Some(other),
            port: 80,
            remote: None,
        }),
        &mut scratch,
    )
    else {
        panic!("the second address is the host's");
    };
    assert_eq!(u.rows[h].checked4, SourceCheck::Held);
    let from_other = |u: &Udp<Heap>| Entry::Outbound {
        source_port: 80,
        source: u.rows[h].source_of(&other, u.source4, u.source6),
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Want,
    };
    let entry = from_other(&u);
    assert!(u.rows[h].tx.push(other, you, 4000, entry, b"held"));
    let sent = u.prepare(0).expect("the bound address was checked");
    assert_eq!(sent.requested.source, other);
    let mut out = vec![0u8; sent.len];
    u.emit(0, &mut out);
    assert_eq!(out, udp(other, you, 80, 4000, b"held", Checksum::Computed));

    // Queued before the host drops the address, and after.
    let entry = from_other(&u);
    assert!(u.rows[h].tx.push(other, you, 4000, entry, b"before"));
    u.addresses = Addresses {
        v4: [ME, 0, 0, 0],
        v6: [0; 4],
        any_ip: false,
    };
    u.check_sources();
    assert_eq!(u.rows[h].checked4, SourceCheck::Unchecked);
    let entry = from_other(&u);
    assert!(u.rows[h].tx.push(other, you, 4000, entry, b"after"));
    for (data, expected, remaining) in [
        (b"before".as_slice(), UdpSendRefusal::SourceNotLocal, 1),
        (b"after".as_slice(), UdpSendRefusal::SourceNotLocal, 0),
    ] {
        let queue = &u.rows[h].tx;
        let queued = queue.front().expect("the next datagram remains queued");
        assert_eq!(queue.data(queued), data);
        assert!(u.prepare(0).is_none());
        assert!(matches!(
            u.pull(0),
            Pulled::Up(FromUdp::Unsent { handle, why, .. }) if (why == expected) & (handle == h)
        ));
        assert_eq!(u.rows[h].tx.len, remaining);
    }
    assert_eq!(u.rows[h].tx.len, 0);
    assert!(u.prepare(0).is_none());
}

#[test]
fn a_receive_gives_the_data_options_addresses_and_specific_destination() {
    let (you, me, all) = (Address::v4(YOU), Address::v4(ME), Address::v4(u32::MAX));
    let mut u = layer();
    let o = udp(you, all, 4000, 53, b"hello", Checksum::Omitted);
    let mut p = packet(you, all, &o);
    // Four octets of IPv4 options (a Router Alert, RFC 2113) after the
    // fixed header.
    p.splice(20..20, [148, 4, 0, 0]);
    p[0] = 0x46;
    let endpoints = endpoints(&p);
    let d = Datagram {
        endpoints,
        traffic_class: p[1],
        delivery: endpoints.delivery(LinkCast::Broadcast, false),
        source_class: endpoints.source_class(false, false),
        packet: &p[..],
        start: 24,
        end: p.len() as u32,
        specific: Specific::Own4([10, 0, 0, 1]),
        link: LinkCast::Broadcast,
        reply_allowed: false,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    let below: FromIp<'_> = Up::Upward(Upward::Transport { protocol: 17, d });
    assert!(matches!(u.arrive(0, below), Arrival::Done));
    assert_eq!(u.rows[0].rx.front_data(), b"hello");
    let mut out = [0u8; 64];
    let Some(FromUdp::Received {
        handle: 7,
        held: Some(h),
    }) = u.rows[0].receive(7, &mut out)
    else {
        panic!("a datagram is held");
    };
    assert_eq!((h.datagram.data, h.options), (5, 4));
    assert_eq!(&out[..9], b"hello\x94\x04\x00\x00");
    assert_eq!(h.datagram.src_port, Some(4000));
    assert_eq!(h.datagram.dst_port, 53);
    assert_eq!((h.datagram.addrs.src, h.datagram.addrs.dst), (you, all));
    assert_eq!(
        h.datagram.specific_destination,
        Some(me),
        "RFC 1122 4.1.3.5"
    );
    assert!(!h.datagram.checksummed);
    assert_eq!(u.rows[0].rx.len, 0);
    assert!(matches!(
        u.rows[0].receive(7, &mut out),
        Some(FromUdp::Received { held: None, .. })
    ));
}

#[test]
fn a_receive_into_too_short_a_buffer_takes_nothing() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let mut u = layer();
    let p = packet(
        you,
        me,
        &udp(you, me, 4000, 53, b"hello", Checksum::Computed),
    );
    u.arrive(0, below(&p));
    assert!(matches!(
        u.rows[0].receive(0, &mut [0u8; 4]),
        Some(FromUdp::ReceiveTooSmall {
            handle: 0,
            needed: 5
        })
    ));
    assert_eq!(u.rows[0].rx.len, 1);
}

/// The packet of an ICMPv4 error of type `kind` quoting a datagram from
/// `me`, port `from`, to `you`, port `to`: its IP header, the ICMP
/// message header, the quoted IP header, and the quoted UDP header.
fn error_packet(kind: u8, me: [u8; 4], you: [u8; 4], from: u16, to: u16) -> Vec<u8> {
    let mut packet = vec![0u8; 20];
    packet[0] = 0x45;
    packet[12..16].copy_from_slice(&you);
    packet[16..20].copy_from_slice(&me);
    packet.extend_from_slice(&[kind, 3, 0, 0, 0, 0, 0, 0]);
    let mut original = vec![0u8; 20];
    original[0] = 0x45;
    original[9] = 17;
    original[12..16].copy_from_slice(&me);
    original[16..20].copy_from_slice(&you);
    packet.extend_from_slice(&original);
    let mut quoted = vec![0u8; 8];
    quoted[..2].copy_from_slice(&from.to_be_bytes());
    quoted[2..4].copy_from_slice(&to.to_be_bytes());
    packet.extend_from_slice(&quoted);
    packet
}

/// That error in its packet, as IP hands it up.
fn error(packet: &[u8]) -> Errored<&[u8]> {
    quoted_error(packet, 20, 48, 60)
}

/// What IP hands up with the error `e`.
fn below_error<'a>(e: Errored<&'a [u8]>) -> FromIp<'a> {
    Up::Upward(Upward::Error { protocol: 17, e })
}

#[test]
fn an_icmp_error_goes_up_whole_to_the_socket_that_sent_the_datagram() {
    let (me, you) = (ME.to_be_bytes(), YOU.to_be_bytes());
    let mut u = layer();
    u.source4 = ME;
    let packet = error_packet(3, me, you, 53, 4000);
    let e = error(&packet);
    let Arrival::Up(FromUdp::Icmp {
        handle: 0,
        port,
        e: got,
    }) = u.arrive(0, below_error(e))
    else {
        panic!("RFC 1122 4.1.3.3: the error goes up");
    };
    assert_eq!(port.port, 53);
    assert_eq!(
        (
            got.control.header,
            got.control.bytes,
            got.original_header,
            got.quoted
        ),
        (e.header(), e.bytes(), e.original_header(), e.quoted())
    );
    assert_eq!(got.message, e.message());
    assert_eq!(
        (got.control.source, got.control.destination),
        (Address::V4(you), Address::V4(me))
    );
    assert_eq!(got.control.spec_dest, e.specific_destination());
    assert_eq!(u.rows[0].rx.len, 0, "nothing is queued for it");
}

#[test]
fn a_source_quench_or_an_error_no_socket_sent_is_discarded() {
    let (me, you) = (ME.to_be_bytes(), YOU.to_be_bytes());
    let mut u = layer();
    u.source4 = ME;
    let packet = error_packet(4, me, you, 53, 4000);
    assert!(
        matches!(u.arrive(0, below_error(error(&packet))), Arrival::Done),
        "RFC 6633 5"
    );
    let packet = error_packet(3, me, you, 54, 4000);
    assert!(
        matches!(u.arrive(0, below_error(error(&packet))), Arrival::Done),
        "no socket on 54"
    );
}

#[test]
fn a_socket_with_a_remote_takes_only_from_it_and_port_zero_is_refused() {
    let (you, me, other) = (Address::v4(YOU), Address::v4(ME), Address::v4(0x0a00_0003));
    let mut u = layer();
    assert!(matches!(
        u.rows[1].bind(&BindRequest {
            address: None,
            port: 0,
            remote: None
        }),
        BindOutcome::Refused(BindRefusal::PortZero)
    ));
    u.rows[0].close();
    assert!(matches!(
        u.rows[0].bind(&BindRequest {
            address: None,
            port: 53,
            remote: Some((you, 4000))
        }),
        BindOutcome::Bound(_)
    ));
    let p = packet(
        other,
        me,
        &udp(other, me, 4000, 53, b"x", Checksum::Computed),
    );
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Refused(_)));
    let p = packet(you, me, &udp(you, me, 4001, 53, b"x", Checksum::Computed));
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Refused(_)));
    let p = packet(you, me, &udp(you, me, 4000, 53, b"x", Checksum::Computed));
    assert!(matches!(u.arrive(0, below(&p)), Arrival::Done));
    assert_eq!(u.rows[0].rx.len, 1);
}

/// A send from port `from` to YOU, port 4000.
fn send_req(from: u16, data: &[u8]) -> ToUdp<usize, &[u8]> {
    ToUdp::Send(SendRequest {
        src_port: from,
        source: None,
        destination: Address::v4(YOU),
        dst_port: 4000,
        data,
        options: &[],
        ttl: Some(9),
        tos: Some(4),
        dont_fragment: false,
        checksum_off: false,
    })
}

#[test]
fn bind_takes_a_free_socket_and_refuses_what_overlaps() {
    let mut u = layer();
    let mut out = [0u8; 64];
    let req = |port| BindRequest {
        address: None,
        port,
        remote: None,
    };
    assert!(matches!(
        u.call(0, ToUdp::Bind(req(53)), &mut out),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::InUse),
            handle: None
        })
    ));
    // Explicit port 54 binds row 1.
    assert!(matches!(
        u.call(0, ToUdp::Bind(req(54)), &mut out),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            handle: Some(1)
        })
    ));
    assert_eq!(u.rows[1].port, 54);
    assert!(
        matches!(
            u.call(0, ToUdp::Bind(req(55)), &mut out),
            Some(FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::TableFull),
                handle: None
            })
        ),
        "no socket is free"
    );
    // With no socket free, what is wrong with the request comes first.
    assert!(matches!(
        u.call(0, ToUdp::Bind(req(54)), &mut out),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::InUse),
            handle: None
        })
    ));
    let foreign = BindRequest {
        address: Some(Address::v4(YOU)),
        ..req(55)
    };
    assert!(matches!(
        u.call(0, ToUdp::Bind(foreign), &mut out),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::NotLocal),
            handle: None
        })
    ));
    // Closing row 1 frees a slot for RFC 6056 ephemeral port selection (port 0).
    let _ = u.call(0, ToUdp::Close(1), &mut out);
    let Some(FromUdp::Bound {
        outcome: BindOutcome::Bound(ep),
        handle: Some(1),
    }) = u.call(0, ToUdp::Bind(req(0)), &mut out)
    else {
        panic!("RFC 6056: port 0 selects an ephemeral port");
    };
    assert!((EPHEMERAL_MIN..=EPHEMERAL_MAX).contains(&ep.port));
    assert_eq!(u.rows[1].port, ep.port);
}

#[test]
fn a_send_goes_with_its_own_port_tos_and_ttl_even_after_close() {
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    let mut out = [0u8; 64];
    assert!(matches!(
        u.call(0, send_req(53, b"hi"), &mut out),
        Some(FromUdp::Sent(_))
    ));
    assert!(matches!(
        u.call(0, ToUdp::Close(0), &mut out),
        Some(FromUdp::Closed(0))
    ));
    assert_eq!(u.rows[0].port, 0);
    let h = u.prepare(0).expect("the send is still queued");
    assert_eq!((h.requested.tos, h.requested.hop_limit), (4, Some(9)));
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);
    assert_eq!(&frame[..2], &53u16.to_be_bytes(), "its own Source Port");
    assert_eq!(&frame[8..], b"hi");
}

#[test]
fn a_receive_through_call_copies_the_datagram() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let mut u = layer();
    let p = packet(you, me, &udp(you, me, 4000, 53, b"abc", Checksum::Computed));
    u.arrive(0, below(&p));
    let mut out = [0u8; 64];
    assert!(matches!(
        u.call(0, ToUdp::Receive(0), &mut out),
        Some(FromUdp::Received {
            handle: 0,
            held: Some(_)
        })
    ));
    assert_eq!(&out[..3], b"abc");
    assert!(matches!(
        u.call(0, ToUdp::Receive(0), &mut out),
        Some(FromUdp::Received {
            handle: 0,
            held: None
        })
    ));
}

#[test]
fn queries_answer_for_the_interface() {
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    let mut out = [0u8; 4];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Query(Query::SrcAddr {
                remote: Address::v4(YOU),
                tos: 0
            }),
            &mut out
        ),
        Some(FromUdp::Reply(Reply::SrcAddr {
            local_address: Some(Address::V4(a))
        })) if a == ME.to_be_bytes()
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Query(Query::SrcAddr {
                remote: Address::v6(2),
                tos: 0
            }),
            &mut out
        ),
        Some(FromUdp::Reply(Reply::SrcAddr {
            local_address: None
        }))
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Query(Query::MaxSizes {
                local_address: Address::v4(ME),
                remote: Address::v4(YOU),
                tos: 0
            }),
            &mut out
        ),
        Some(FromUdp::Reply(Reply::MaxSizes { send: 1480, .. }))
    ));
}

#[test]
fn explicit_unspecified_source_is_not_sent() {
    let mut u = layer();
    u.source4 = ME;
    u.source6 = 1;
    u.size4_max = 1480;
    u.size6_max = 1480;
    let mut out = [0u8; 64];
    for (src, dst) in [
        (Address::V4([0; 4]), Address::v4(YOU)),
        (Address::V6([0; 16]), Address::v6(2)),
    ] {
        let req: ToUdp<usize, &[u8]> = ToUdp::Send(SendRequest {
            src_port: 53,
            source: Some(src),
            destination: dst,
            dst_port: 4000,
            data: b"hi",
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        });
        assert!(matches!(
            u.call(0, req, &mut out),
            Some(FromUdp::Sent(SendOutcome::Refused(
                UdpSendRefusal::SourceNotLocal
            )))
        ));
        assert!(
            u.prepare(0).is_none(),
            "RFC 1122 4.1.3.6: explicit unspecified source must not be rewritten and sent"
        );
    }
}

#[test]
fn icmp_checks_host_address_remote_filter_and_ipv6_zero_or_short_quote() {
    let (me, you, other) = (
        ME.to_be_bytes(),
        YOU.to_be_bytes(),
        0x0a00_0009u32.to_be_bytes(),
    );
    let mut u = layer();
    u.source4 = ME;
    u.source6 = 1;
    // Wildcard socket must reject spoofed source not belonging to this host.
    let spoofed = error_packet(3, other, you, 53, 4000);
    assert!(matches!(
        u.arrive(0, below_error(error(&spoofed))),
        Arrival::Done
    ));
    // Connected socket filters ICMP errors by quoted remote.
    u.rows[0].close();
    let _ = u.rows[0].bind(&BindRequest {
        address: Some(Address::v4(ME)),
        port: 53,
        remote: Some((Address::v4(YOU), 4000)),
    });
    let wrong_port = error_packet(3, me, you, 53, 4001);
    assert!(matches!(
        u.arrive(0, below_error(error(&wrong_port))),
        Arrival::Done
    ));
    let right_remote = error_packet(3, me, you, 53, 4000);
    assert!(matches!(
        u.arrive(0, below_error(error(&right_remote))),
        Arrival::Up(FromUdp::Icmp { handle: 0, .. })
    ));
    // Truncated 4-byte ICMPv6 quote on an ordinary (non-tunnel) port passes up
    // because ports are identifiable (RFC 4443 §2.4(a), RFC 1122 §4.1.3.3).
    u.rows[0].close();
    let _ = u.rows[0].bind(&BindRequest {
        address: None,
        port: 53,
        remote: None,
    });
    let mut orig6 = vec![0u8; 40];
    orig6[0] = 0x60;
    orig6[6] = 17;
    orig6[23] = 1;
    orig6[39] = 2;
    let icmp6_bytes = [1u8, 4, 0, 0, 0, 0, 0, 0];
    let error6_packet = |quoted: &[u8]| {
        let mut p = Vec::new();
        p.extend_from_slice(&icmp6_bytes);
        p.extend_from_slice(&orig6);
        p.extend_from_slice(quoted);
        p
    };
    let p_short = error6_packet(&[0u8, 53, 0x0f, 0xa0]);
    let e6_short = quoted_error(&p_short[..], 0, 48, 64);
    assert!(matches!(
        u.arrive(0, below_error(e6_short)),
        Arrival::Up(FromUdp::Icmp { handle: 0, .. })
    ));
    // Zero-checksum 8-byte ICMPv6 quote is discarded (RFC 6936 §4 item 10).
    let p_zero = error6_packet(&[0u8, 53, 0x0f, 0xa0, 0, 8, 0, 0]);
    let e6_zero = quoted_error(&p_zero[..], 0, 48, 64);
    assert!(matches!(u.arrive(0, below_error(e6_zero)), Arrival::Done));
    // Nonzero checksum 8-byte ICMPv6 quote passes up.
    let good_q = [0u8, 53, 0x0f, 0xa0, 0, 8, 0x12, 0x34];
    let p_good = error6_packet(&good_q);
    let e6_good = quoted_error(&p_good[..], 0, 48, 64);
    assert!(matches!(
        u.arrive(0, below_error(e6_good)),
        Arrival::Up(FromUdp::Icmp { handle: 0, .. })
    ));
}

#[test]
fn bind_refuses_non_local_and_family_mismatch_and_send_propagates_df_and_errors() {
    let mut u = layer();
    u.source4 = ME;
    u.source6 = 1;
    u.size4_max = 1480;
    u.size6_max = 1480;
    let mut out = [0u8; 64];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(Address::v4(YOU)),
                port: 80,
                remote: None,
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::NotLocal),
            handle: None
        })
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(Address::v4(ME)),
                port: 80,
                remote: Some((Address::v6(2), 443)),
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::FamilyMismatch),
            handle: None
        })
    ));
    let req: ToUdp<usize, &[u8]> = ToUdp::Send(SendRequest {
        src_port: 53,
        source: None,
        destination: Address::v4(YOU),
        dst_port: 4000,
        data: b"df",
        options: &[],
        ttl: Some(64),
        tos: Some(0),
        dont_fragment: true,
        checksum_off: false,
    });
    assert!(matches!(
        u.call(0, req, &mut out),
        Some(FromUdp::Sent(SendOutcome::Sent {
            o,
            reported_source: Some(src)
        })) if matches!(o.df_mode, DfMode::Do) && src == Address::v4(ME)
    ));
    let h = u.prepare(0).expect("queued send");
    assert!(matches!(h.requested.df_mode, DfMode::Do));
    u.unsent(0, SendRefusal::TooLarge(1280));
    assert!(u.prepare(0).is_none(), "waits for pull");
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::IpResult {
            handle: Some(0),
            result: SendResult::Refused(SendRefusal::TooLarge(1280))
        })
    ));
    assert!(matches!(u.pull(0), Pulled::Nothing));
}

#[test]
fn icmp_non_udp_protocol_discarded_and_bind_remote_port_zero_refused() {
    let (me, you) = (ME.to_be_bytes(), YOU.to_be_bytes());
    let mut u = layer();
    u.source4 = ME;
    u.source6 = 1;
    let mut out = [0u8; 64];
    // Remote port 0 is refused with BindRefusal::PortZero.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(Address::v4(ME)),
                port: 80,
                remote: Some((Address::v4(YOU), 0)),
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::PortZero),
            handle: None
        })
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port: 80,
                remote: Some((Address::v4(YOU), 0)),
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::PortZero),
            handle: None
        })
    ));
    // ICMP error quoting a non-UDP protocol (e.g. TCP = 6) is discarded.
    let _ = u.rows[0].bind(&BindRequest {
        address: Some(Address::v4(ME)),
        port: 53,
        remote: None,
    });
    let quoted_pkt = error_packet(3, me, you, 53, 4000);
    let mut tcp_err = error(&quoted_pkt);
    tcp_err.protocol = 6;
    assert!(matches!(u.arrive(0, below_error(tcp_err)), Arrival::Done));
}

#[test]
fn net_zero_source_draws_no_icmp_and_cross_family_sockets_do_not_overlap() {
    let rows = vec![row(0), row(0)];
    let host = HostConfig {
        source4: ME,
        source6: 1,
        size4_max: 200,
        size6_max: 1460,
        ephemeral_key: [7; 32],
    };
    let mut u = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows,
            addresses: Addresses::NONE,
        },
    )
    .expect("the arenas fit");
    let mut out = [0u8; 64];

    // Source 0.0.0.5 ({0, <Host-number>}) must not elicit ICMP Port Unreachable.
    let net0 = Address::V4([0, 0, 0, 5]);
    let dgram = udp(net0, Address::v4(ME), 1234, 9999, b"hi", Checksum::Computed);
    let pkt = packet(net0, Address::v4(ME), &dgram);
    assert!(matches!(u.arrive(0, below(&pkt)), Arrival::Done));

    // Cross-family sockets (v4 local vs wildcard-local + v6 remote) do not overlap.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: Some(Address::v4(ME)),
                port: 5000,
                remote: None,
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            handle: Some(0)
        })
    ));
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port: 5000,
                remote: Some((Address::v6(2), 53)),
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            handle: Some(1)
        })
    ));
}

#[test]
fn dhcp_pre_address_broadcast_send_and_limited_broadcast_receive() {
    let rows = vec![row(0), row(0)];
    let host = HostConfig {
        source4: 0,
        source6: 0,
        size4_max: 1480,
        size6_max: 1460,
        ephemeral_key: [7; 32],
    };
    let mut u = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows,
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut out = [0u8; 64];
    let unspec = Address::V4([0; 4]);
    let bcast = Address::V4([255; 4]);

    // Bind DHCP client port 68 on wildcard address before IPv4 is configured.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port: 68,
                remote: None,
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(p),
            handle: Some(0)
        }) if p.port == 68 && p.address.is_none()
    ));
    // The binding acquires the host's address (RFC 1122 3.2.1.3 (a)).
    assert_eq!(u.permit_bootstrap(0), Ok(()));

    // Pre-address DHCP DISCOVER (0.0.0.0:68 -> 255.255.255.255:67) is accepted with initializing=true.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Send(SendRequest {
                src_port: 68,
                source: Some(unspec),
                destination: bcast,
                dst_port: 67,
                data: b"discover",
                options: &[],
                ttl: Some(64),
                tos: Some(0),
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut out
        ),
        Some(FromUdp::Sent(SendOutcome::Sent {
            o,
            reported_source: Some(src)
        })) if o.initializing && src == unspec && o.destination == bcast
    ));
    let h = u.prepare(0).expect("DHCP discover ready");
    assert!(h.requested.initializing);
    assert_eq!(h.requested.source, unspec);
    assert_eq!(h.requested.destination, bcast);
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);
    assert!(datagram::verify(&udp_addresses(unspec, bcast), &frame));
    assert_eq!(&frame[8..], b"discover");

    // Non-DHCP send from 0.0.0.0 while unconfigured is still refused.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Send(SendRequest {
                src_port: 53,
                source: Some(unspec),
                destination: bcast,
                dst_port: 67,
                data: b"nope",
                options: &[],
                ttl: None,
                tos: None,
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut out
        ),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::SourceNotLocal
        )))
    ));

    // Limited-broadcast DHCP OFFER (server:67 -> 255.255.255.255:68) with Specific::Unknown is delivered to wildcard port 68.
    let server = Address::v4(YOU);
    let offer = udp(server, bcast, 67, 68, b"offer", Checksum::Computed);
    let pkt = packet(server, bcast, &offer);
    let d = below_with(&pkt, |d| {
        d.specific = Specific::Unknown;
        d.link = LinkCast::Broadcast;
    });
    assert!(matches!(u.arrive(0, d), Arrival::Done));
    assert!(matches!(
        u.call(0, ToUdp::Receive(0), &mut out),
        Some(FromUdp::Received {
            handle: 0,
            held: Some(h)
        }) if h.datagram.dst_port == 68
            && h.datagram.src_port == Some(67)
            && h.datagram.specific_destination.is_none()
            && h.datagram.data == 5
    ));
    assert_eq!(&out[..5], b"offer");
}

#[test]
fn admits_true_refusals_options_buffer_full_ephemeral_and_advise() {
    let rows = vec![row(0), row(0)];
    let host = HostConfig {
        source4: ME,
        source6: 0,
        size4_max: 1480,
        size6_max: 0,
        ephemeral_key: [7; 32],
    };
    let mut u = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows,
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut out = [0u8; 64];

    // Two RFC 6056 ephemeral binds produce two distinct ports in 1024..=65535.
    let req0 = BindRequest {
        address: None,
        port: 0,
        remote: None,
    };
    let Some(FromUdp::Bound {
        outcome: BindOutcome::Bound(p1),
        handle: Some(0),
    }) = u.call(0, ToUdp::Bind(req0), &mut out)
    else {
        panic!("first ephemeral bind");
    };
    let Some(FromUdp::Bound {
        outcome: BindOutcome::Bound(p2),
        handle: Some(1),
    }) = u.call(0, ToUdp::Bind(req0), &mut out)
    else {
        panic!("second ephemeral bind");
    };
    assert!((EPHEMERAL_MIN..=EPHEMERAL_MAX).contains(&p1.port));
    assert!((EPHEMERAL_MIN..=EPHEMERAL_MAX).contains(&p2.port));
    assert_ne!(p1.port, p2.port);
    // Third ephemeral bind gets TableFull cleanly.
    assert!(matches!(
        u.call(0, ToUdp::Bind(req0), &mut out),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::TableFull),
            handle: None
        })
    ));

    // Outbound IP options are refused cleanly rather than silently dropped.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Send(SendRequest {
                src_port: p1.port,
                source: None,
                destination: Address::v4(YOU),
                dst_port: 53,
                data: b"x",
                options: &[148, 4, 0, 0],
                ttl: None,
                tos: None,
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut out
        ),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::OptionsUnsupported
        )))
    ));

    // Filling all 8 tx entries (2 sockets * 4 entries) causes the 9th send to return BufferFull.
    for _ in 0..8 {
        assert!(matches!(
            u.call(0, send_req(p1.port, b"hi"), &mut out),
            Some(FromUdp::Sent(SendOutcome::Sent { .. }))
        ));
    }
    assert!(matches!(
        u.call(0, send_req(p1.port, b"overflow"), &mut out),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::BufferFull
        )))
    ));

    // Query::Advise returns Reply::Advise unchanged.
    assert!(matches!(
        u.call(
            0,
            ToUdp::Query(Query::Advise {
                positive: true,
                local_address: Address::v4(ME),
                remote: Address::v4(YOU),
                tos: 0,
            }),
            &mut out
        ),
        Some(FromUdp::Reply(Reply::Advise { positive: true, .. }))
    ));
}

#[test]
fn deferred_skips_blocked_row_and_unblocks_on_event_or_time() {
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 1480;
    let peer_a = Address::v4(YOU);
    let peer_b = Address::v4(0x0a00_0003);
    assert!(
        u.rows[0]
            .tx
            .push(Address::v4(ME), peer_a, 1000, out(53), b"aaa")
    );
    assert!(
        u.rows[1]
            .tx
            .push(Address::v4(ME), peer_b, 2000, out(54), b"bbbb")
    );

    // Row 0 is chosen first; deferring it at t=5 keeps wake() == 0
    // because row 1 is still ready.
    let h0 = u.prepare(5).expect("row 0 prepared");
    assert_eq!(h0.requested.destination, peer_a);
    u.deferred(5);
    assert_eq!(u.wake(), 0, "non-deferred row 1 still wakes immediately");

    // Row 1 is prepared and emitted while row 0 stays deferred at t=5.
    let h1 = u.prepare(5).expect("row 1 prepared");
    assert_eq!(h1.requested.destination, peer_b);
    let mut buf = vec![0u8; h1.len];
    u.emit(5, &mut buf);

    // Only deferred row 0 remains: prepare(5) returns None, pull(5) returns
    // Nothing, and wake() returns u64::MAX - 1 (non-quiescent, not 0).
    assert!(u.prepare(5).is_none());
    assert!(matches!(u.pull(5), Pulled::Nothing));
    assert_eq!(u.wake(), u64::MAX - 1);

    // Layer::unblocked clears the deferral immediately at the same timestamp.
    u.unblocked();
    assert_eq!(u.wake(), 0);
    let h0_again = u.prepare(5).expect("row 0 ready after unblocked");
    assert_eq!(h0_again.requested.destination, peer_a);

    // Deferring again at t=5 and advancing time to t=6 auto-clears deferrals.
    u.deferred(5);
    assert_eq!(u.wake(), u64::MAX - 1);
    let h0_next = u.prepare(6).expect("row 0 ready at t=6");
    assert_eq!(h0_next.requested.destination, peer_a);
    let mut buf0 = vec![0u8; h0_next.len];
    u.emit(6, &mut buf0);
    assert_eq!(u.wake(), u64::MAX);
}

/// RFC 4884 section 5 with RFC 1122 4.1.3.3 and RFC 4443 2.4 (a): an ICMP
/// Time Exceeded carrying an extension structure (length attribute 128
/// octets, the original datagram zero padded to 128 octets, then the
/// structure), as IP hands it up (`crates/layers/ip` test
/// `a_time_exceeded_with_an_rfc_4884_extension_goes_up_to_udp`), reaches the
/// socket that sent the quoted datagram, for IPv4 and IPv6.
#[test]
fn a_time_exceeded_with_an_rfc_4884_extension_reaches_the_socket_that_sent() {
    const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    const YOU6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
    let extension = [0x20u8, 0, 0x41, 0x59, 0, 8, 1, 1, 0xde, 0xad, 0xbe, 0xef];
    let udp = [4u8, 210, 0, 53, 0, 8, 0x12, 0x34];
    let mut u = layer();
    u.source4 = ME;
    u.source6 = ME6;
    assert!(matches!(
        u.rows[1].bind(&BindRequest {
            address: None,
            port: 1234,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    let message = |header: [u8; 8], original: &[u8]| {
        let mut m = header.to_vec();
        m.extend_from_slice(original);
        m.extend_from_slice(&udp);
        m.resize(8 + 128, 0);
        m.extend_from_slice(&extension);
        m
    };

    let mut original = vec![0u8; 20];
    original[0] = 0x45;
    original[9] = 17;
    original[12..16].copy_from_slice(&ME.to_be_bytes());
    original[16..20].copy_from_slice(&YOU.to_be_bytes());
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[9] = 1;
    p[12..16].copy_from_slice(&0x0a00_00feu32.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    p.extend_from_slice(&message([11, 0, 0, 0, 0, 32, 0, 0], &original));
    let e = quoted_error(&p[..], 20, 48, 64);
    let Arrival::Up(FromUdp::Icmp {
        handle: 1,
        port,
        e: got,
    }) = u.arrive(0, below_error(e))
    else {
        panic!("RFC 1122 4.1.3.3: the error goes to the socket on port 1234");
    };
    assert_eq!(port.port, 1234);
    assert_eq!(&got.quoted[..8], &udp);

    let mut original6 = vec![0u8; 40];
    original6[0] = 0x60;
    original6[5] = 8;
    original6[6] = 17;
    original6[8..24].copy_from_slice(&ME6.to_be_bytes());
    original6[24..40].copy_from_slice(&YOU6.to_be_bytes());
    let mut p6 = vec![0u8; 40];
    p6[0] = 0x60;
    p6[6] = 58;
    p6[8..24].copy_from_slice(&0xfe80_0000_0000_0000_0000_0000_0000_00feu128.to_be_bytes());
    p6[24..40].copy_from_slice(&ME6.to_be_bytes());
    p6.extend_from_slice(&message([3, 0, 0, 0, 16, 0, 0, 0], &original6));
    let payload = (p6.len() - 40) as u16;
    p6[4..6].copy_from_slice(&payload.to_be_bytes());
    let e6 = quoted_error(&p6[..], 40, 88, 64);
    let Arrival::Up(FromUdp::Icmp {
        handle: 1,
        port,
        e: got,
    }) = u.arrive(0, below_error(e6))
    else {
        panic!("RFC 4443 2.4 (a): the error goes to the socket on port 1234");
    };
    assert_eq!(port.port, 1234);
    assert_eq!(&got.quoted[..8], &udp);
}

/// A datagram that stopped fitting after it was queued is not prepared once
/// IP's `MMS_S` changes (`set_sizes`): `pull` drops it and reports it once,
/// with its socket and destination, and the datagrams queued behind it go.
#[test]
fn a_queued_datagram_that_stops_fitting_is_dropped_when_the_sizes_change() {
    let (you, me) = (Address::v4(YOU), Address::v4(ME));
    let mut u = layer();
    u.source4 = ME;
    u.size4_max = 28 + 100;
    assert!(u.rows[0].tx.push(me, you, 4000, out(53), &[1; 100]));
    assert!(u.rows[0].tx.push(me, you, 4000, out(53), &[2; 10]));
    // RFC 1191 6.2 / RFC 8201 5.2: a Path MTU decrease; the first queued
    // datagram no longer fits.
    u.set_sizes(28 + 50, u.size6_max);
    let mut reports = 0;
    let mut header = None;
    for _ in 0..4 {
        if let Some(h) = u.prepare(0) {
            header = Some(h);
            break;
        }
        match u.pull(0) {
            Pulled::Up(FromUdp::Unsent {
                handle,
                why,
                destination,
            }) => {
                assert_eq!(
                    (handle, why, destination),
                    (0, UdpSendRefusal::DoesNotFit, you)
                );
                reports += 1;
            }
            Pulled::Nothing => {}
            _ => panic!("only the dropped datagram is reported"),
        }
    }
    assert_eq!(reports, 1, "the dropped datagram is reported once");
    let h = header.expect("the datagram behind it goes");
    assert_eq!(h.len, 18);
    assert_eq!(u.rows[0].tx.len, 1);
}

/// A layer of three rows on a host with no IPv4 address yet (or `source4`),
/// row 0 bound to every address on `port`.
fn acquiring_layer(source4: u32, port: u16) -> Udp<Heap> {
    let host = HostConfig {
        source4,
        source6: 0,
        size4_max: 1480,
        size6_max: 1460,
        ephemeral_key: [7; 32],
    };
    let mut u = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows: vec![row(0), row(0), row(0)],
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut out = [0u8; 8];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Bind(BindRequest {
                address: None,
                port,
                remote: None,
            }),
            &mut out
        ),
        Some(FromUdp::Bound {
            outcome: BindOutcome::Bound(_),
            handle: Some(0)
        })
    ));
    u
}

/// A send from `source` to `destination` on `src_port`, as the layer's call.
fn send_from(
    u: &mut Udp<Heap>,
    src_port: u16,
    source: Option<Address>,
    destination: Address,
    data: &[u8],
) -> Option<fictionet_layer_udp::ToUserCopied> {
    let mut out = [0u8; 8];
    u.call(
        0,
        ToUdp::Send(SendRequest {
            src_port,
            source,
            destination,
            dst_port: 67,
            data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut out,
    )
}

/// Three sockets each queue two datagrams that fit no more after `set_sizes`
/// and one that does. `set_sizes` reports nothing; `pull` answers each of the
/// six once, by its destination, the three that fit go, and then nothing is
/// left to send or report.
#[test]
fn every_datagram_that_stops_fitting_is_reported_once_and_the_rest_go() {
    let mut u = acquiring_layer(ME, 1000);
    let mut out = [0u8; 8];
    for port in [1001, 1002] {
        let request = BindRequest {
            address: None,
            port,
            remote: None,
        };
        assert!(matches!(
            u.call(0, ToUdp::Bind(request), &mut out),
            Some(FromUdp::Bound {
                outcome: BindOutcome::Bound(_),
                ..
            })
        ));
    }
    let last = |a: &Address| match a {
        Address::V4(a) => a[3],
        Address::V6(a) => a[15],
    };
    let to = |port: u16, n: u32| Address::v4(YOU + u32::from(port - 1000) * 8 + n);
    for port in [1000, 1001, 1002] {
        for (n, len) in [(0, 100), (1, 101), (2, 10)] {
            assert!(matches!(
                send_from(&mut u, port, None, to(port, n), &vec![1; len]),
                Some(FromUdp::Sent(SendOutcome::Sent { .. }))
            ));
        }
    }
    u.set_sizes(8 + 50, 1460);
    let (mut dropped, mut went, mut idle) = (vec![], vec![], 0);
    for _ in 0..64 {
        if let Some(h) = u.prepare(0) {
            went.push((h.requested.destination, h.len));
            u.emit(0, &mut vec![0; h.len]);
            idle = 0;
            continue;
        }
        match u.pull(0) {
            Pulled::Up(FromUdp::Unsent {
                why, destination, ..
            }) => {
                assert_eq!(why, UdpSendRefusal::DoesNotFit);
                dropped.push(destination);
                idle = 0;
            }
            Pulled::Nothing => idle += 1,
            _ => panic!("only dropped datagrams are reported"),
        }
        if idle == 2 {
            break;
        }
    }
    assert_eq!(idle, 2, "it comes to rest");
    went.sort_by_key(|(destination, _)| last(destination));
    dropped.sort_by_key(last);
    let ports = [1000, 1001, 1002];
    assert_eq!(went, ports.map(|port| (to(port, 2), 18)));
    let expected: Vec<_> = ports
        .iter()
        .flat_map(|&port| [to(port, 0), to(port, 1)])
        .collect();
    assert_eq!(dropped, expected);
}

/// RFC 1122 3.2.1.3 (a): {0, 0} "MUST NOT be sent, except as a source
/// address as part of an initialization procedure by which the host
/// learns its own IP address". The permission is the binding's, given by
/// the application, and never the port's: port numbers alone, an ordinary
/// wildcard binding, a unicast, a source named on a socket without it,
/// and a datagram prepared after the acquisition ended never go from
/// 0.0.0.0.
#[test]
fn only_an_acquiring_binding_sends_from_the_unspecified_address() {
    let unspec = Address::V4([0; 4]);
    let bcast = Address::V4([255; 4]);
    let server = Address::v4(YOU);

    // DHCP's ports, on an ordinary wildcard binding: refused.
    let mut u = acquiring_layer(0, 68);
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"discover"),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::SourceNotLocal
        )))
    ));
    assert!(u.prepare(0).is_none());

    // Acquiring: the broadcast goes from 0.0.0.0, initializing.
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"discover"),
        Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if o.initializing
    ));
    let h = u.prepare(0).expect("ready");
    assert!(h.requested.initializing);
    assert_eq!(h.requested.source, unspec);
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);
    assert!(datagram::verify(&udp_addresses(unspec, bcast), &frame));

    // Acquiring, but a unicast from 0.0.0.0: refused.
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), server, b"unicast"),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::SourceNotLocal
        )))
    ));
    // A unicast queued from 0.0.0.0 on the acquiring socket directly never
    // goes from 0.0.0.0.
    u.rows[0].tx.push(unspec, server, 67, out(68), b"unicast");
    assert!(u.prepare(0).is_none());
    u.rows[0].tx.clear();

    // The source named on another socket, without the permission: the
    // unspecified address there means the interface's, and with none the
    // datagram does not go.
    u.rows[1].tx.push(unspec, bcast, 67, out(5000), b"forged");
    assert!(u.prepare(0).is_none());
    u.rows[1].tx.clear();

    // Queued while acquiring, prepared after the acquisition ended: not
    // from 0.0.0.0.
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"stale"),
        Some(FromUdp::Sent(SendOutcome::Sent { .. }))
    ));
    u.end_bootstrap(0);
    assert!(u.prepare(0).is_none());
    u.rows[0].tx.clear();
    // Queued, then the socket closed and bound to another port with the
    // permission again: the datagram queued from port 68 goes no more.
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"old"),
        Some(FromUdp::Sent(SendOutcome::Refused(_)))
    ));
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"old"),
        Some(FromUdp::Sent(SendOutcome::Sent { .. }))
    ));
    u.rows[0].close();
    assert!(matches!(
        u.rows[0].bind(&BindRequest {
            address: None,
            port: 69,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(u.prepare(0).is_none());
    // Closing the binding ends it too.
    let mut v = acquiring_layer(0, 68);
    assert_eq!(v.permit_bootstrap(0), Ok(()));
    v.rows[0].close();
    assert_eq!(v.rows[0].bootstrap, Bootstrap::Off);
}

/// With an address held, the forged source goes from the held address and
/// is not initializing, and the stale datagram is refused; a renewal from
/// the held address goes as any datagram (RFC 2131 section 4.4.5).
#[test]
fn with_an_address_held_nothing_but_the_acquisition_goes_from_zero() {
    let me = Address::v4(ME);
    let unspec = Address::V4([0; 4]);
    let bcast = Address::V4([255; 4]);
    let server = Address::v4(YOU);
    let mut u = acquiring_layer(ME, 68);
    u.rows[1].tx.push(unspec, bcast, 67, out(5000), b"forged");
    let h = u.prepare(0).expect("ready");
    assert!(!h.requested.initializing);
    assert_eq!(h.requested.source, me);
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);

    assert!(matches!(
        send_from(&mut u, 68, Some(me), server, b"renew"),
        Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if !o.initializing
    ));
    let h = u.prepare(0).expect("ready");
    assert!(!h.requested.initializing);
    assert_eq!(h.requested.source, me);
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);
    assert!(datagram::verify(&udp_addresses(me, server), &frame));

    // Acquiring while an address is still held: the broadcast from
    // 0.0.0.0 stays from 0.0.0.0, in the SEND and in the checksum.
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"discover"),
        Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if o.initializing
    ));
    let h = u.prepare(0).expect("ready");
    assert!(h.requested.initializing);
    assert_eq!(h.requested.source, unspec);
    let mut frame = vec![0u8; h.len];
    u.emit(0, &mut frame);
    assert!(datagram::verify(&udp_addresses(unspec, bcast), &frame));

    // Queued while acquiring, the acquisition ended before it went: it
    // never goes from the held address in its place, but is refused.
    assert!(matches!(
        send_from(&mut u, 68, Some(unspec), bcast, b"stale"),
        Some(FromUdp::Sent(SendOutcome::Sent { o, .. })) if o.initializing
    ));
    u.end_bootstrap(0);
    assert!(u.prepare(0).is_none());
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::Unsent {
            handle: 0,
            why: UdpSendRefusal::SourceNotLocal,
            ..
        })
    ));
    assert!(u.rows[0].tx.front().is_none());
}

/// The datagram at the front of row 0, queued from 0.0.0.0 under an ended
/// permission: not prepared, and refused as not from the host's address.
fn refused_from_zero(u: &mut Udp<Heap>) {
    assert!(u.prepare(0).is_none());
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::Unsent {
            handle: 0,
            why: UdpSendRefusal::SourceNotLocal,
            ..
        })
    ));
    assert!(u.rows[0].tx.front().is_none());
}

/// Row 0 bound to port 68 and acquiring, with one broadcast queued from
/// 0.0.0.0.
fn queued_from_zero() -> Udp<Heap> {
    let mut u = acquiring_layer(0, 68);
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(matches!(
        send_from(
            &mut u,
            68,
            Some(Address::V4([0; 4])),
            Address::V4([255; 4]),
            b"old"
        ),
        Some(FromUdp::Sent(SendOutcome::Sent { .. }))
    ));
    u
}

/// What a binding queued from 0.0.0.0 under its permission never goes
/// from 0.0.0.0 once the application ends the permission, even when it
/// gives it again before the datagram is prepared.
#[test]
fn a_datagram_queued_under_an_ended_permission_never_goes_from_zero() {
    let mut u = queued_from_zero();
    u.end_bootstrap(0);
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    refused_from_zero(&mut u);
}

/// A permission given again while it still holds is the same one: what was
/// queued under it goes from 0.0.0.0.
#[test]
fn a_permission_given_while_held_keeps_what_was_queued_under_it() {
    let mut u = queued_from_zero();
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    let h = u.prepare(0).expect("ready");
    assert!(h.requested.initializing);
    assert_eq!(h.requested.source, Address::V4([0; 4]));
}

/// The same when the permission ends at close, and the same port is bound
/// again and given it.
#[test]
fn a_datagram_queued_under_a_closed_binding_never_goes_from_zero() {
    let mut u = queued_from_zero();
    u.rows[0].close();
    assert!(matches!(
        u.rows[0].bind(&BindRequest {
            address: None,
            port: 68,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    refused_from_zero(&mut u);
}

/// In a memory whose sockets may never hold the permission, it is refused,
/// and a socket that says it holds it all the same sends nothing from
/// 0.0.0.0 and takes no acquiring unicast.
#[test]
fn a_memory_without_the_permission_never_gives_it() {
    let host = HostConfig {
        source4: 0,
        source6: 0,
        size4_max: 1480,
        size6_max: 1460,
        ephemeral_key: [7; 32],
    };
    let mut u = Udp::<NoBootstrap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows: vec![row(0), row(0)],
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    assert!(matches!(
        u.rows[0].bind(&BindRequest {
            address: None,
            port: 68,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    assert_eq!(u.permit_bootstrap(0), Err(BootstrapRefusal::NotAcquiring));
    u.rows[0].bootstrap = Bootstrap::Acquiring;
    let unspec = Address::V4([0; 4]);
    let bcast = Address::V4([255; 4]);
    let mut answer = [0u8; 8];
    assert!(matches!(
        u.call(
            0,
            ToUdp::Send(SendRequest {
                src_port: 68,
                source: Some(unspec),
                destination: bcast,
                dst_port: 67,
                data: b"discover",
                options: &[],
                ttl: None,
                tos: None,
                dont_fragment: false,
                checksum_off: false,
            }),
            &mut answer,
        ),
        Some(FromUdp::Sent(SendOutcome::Refused(
            UdpSendRefusal::SourceNotLocal
        )))
    ));
    assert!(u.rows[0].tx.push(unspec, bcast, 67, out(68), b"discover"));
    assert!(u.prepare(0).is_none());
}

/// The permission is given and taken back by the application's calls, so
/// both are in what it asked of UDP.
#[test]
fn the_permission_is_a_call() {
    let mut u = acquiring_layer(0, 68);
    let mut out = [0u8; 8];
    assert!(matches!(
        u.call(0, ToUdp::PermitBootstrap(0), &mut out),
        Some(FromUdp::Bootstrap {
            handle: 0,
            outcome: BootstrapOutcome::Permitted
        })
    ));
    assert_eq!(u.rows[0].bootstrap, Bootstrap::Acquiring);
    assert!(matches!(
        u.call(0, ToUdp::PermitBootstrap(1), &mut out),
        Some(FromUdp::Bootstrap {
            handle: 1,
            outcome: BootstrapOutcome::Refused
        })
    ));
    assert!(matches!(
        u.call(0, ToUdp::EndBootstrap(0), &mut out),
        Some(FromUdp::Bootstrap {
            handle: 0,
            outcome: BootstrapOutcome::Ended
        })
    ));
    assert_eq!(u.rows[0].bootstrap, Bootstrap::Off);
}

/// The permission is a wildcard IPv4 binding's, and the port's alone.
#[test]
fn the_permission_needs_an_unshared_wildcard_ipv4_binding() {
    let mut u = acquiring_layer(0, 68);
    assert_eq!(u.permit_bootstrap(1), Err(BootstrapRefusal::NotBound));
    assert_eq!(u.permit_bootstrap(9), Err(BootstrapRefusal::NotBound));
    let mut v = acquiring_layer(0, 68);
    v.rows[0].address = Some(Address::v4(ME));
    assert_eq!(v.permit_bootstrap(0), Err(BootstrapRefusal::NotAnyIpv4));
    v.rows[0].address = Some(Address::V4([0; 4]));
    assert_eq!(v.permit_bootstrap(0), Err(BootstrapRefusal::NotAnyIpv4));
    v.rows[0].address = None;
    v.rows[0].remote = Some((Address::v4(YOU), 67));
    assert_eq!(v.permit_bootstrap(0), Err(BootstrapRefusal::NotAnyIpv4));
    v.rows[0].remote = None;
    v.rows[1].port = 68;
    v.rows[1].address = Some(Address::v4(ME));
    assert_eq!(v.permit_bootstrap(0), Err(BootstrapRefusal::PortShared));
    v.rows[1].port = 0;
    v.rows[1].address = None;
    assert_eq!(v.permit_bootstrap(0), Ok(()));
}

/// RFC 2131 section 4.1: a server may unicast its reply to the address it
/// offers. A unicast IP took only for the acquisition comes to the
/// acquiring binding alone; with none on its port, or once the
/// acquisition ended, it is dropped and never refused (no ICMP error).
#[test]
fn an_acquiring_unicast_reaches_the_acquiring_binding_alone() {
    let offered = Address::v4(0x0a00_0005);
    let server = Address::v4(YOU);
    let offer = udp(server, offered, 67, 68, b"offer", Checksum::Computed);
    let pkt = packet(server, offered, &offer);
    let acquiring = |d: &mut Datagram<&[u8]>| {
        d.specific = Specific::Acquiring;
        d.reply_allowed = false;
    };
    let mut u = acquiring_layer(0, 68);
    // No acquisition: dropped, not refused.
    assert!(matches!(
        u.arrive(0, below_with(&pkt, acquiring)),
        Arrival::Done
    ));
    assert!(!u.rows[0].rx.front().is_some());
    assert_eq!(u.permit_bootstrap(0), Ok(()));
    assert!(matches!(
        u.arrive(0, below_with(&pkt, acquiring)),
        Arrival::Done
    ));
    let mut out = [0u8; 16];
    assert!(matches!(
        u.call(0, ToUdp::Receive(0), &mut out),
        Some(FromUdp::Received { handle: 0, held: Some(h) }) if h.datagram.data == 5
    ));
    // Another port: dropped, not refused.
    let other = udp(server, offered, 67, 69, b"offer", Checksum::Computed);
    let pkt2 = packet(server, offered, &other);
    assert!(matches!(
        u.arrive(0, below_with(&pkt2, acquiring)),
        Arrival::Done
    ));
    // The acquisition ended: dropped.
    u.end_bootstrap(0);
    assert!(matches!(
        u.arrive(0, below_with(&pkt, acquiring)),
        Arrival::Done
    ));
    assert!(u.rows[0].rx.front().is_none());
    // An ordinary wildcard socket never takes one.
    let mut w = acquiring_layer(0, 68);
    assert!(matches!(
        w.arrive(0, below_with(&pkt, acquiring)),
        Arrival::Done
    ));
    assert!(w.rows[0].rx.front().is_none());
}

/// The first port an ephemeral bind takes on a layer whose ports come from
/// `source`.
fn first_ephemeral(source: fictionet_core::UdpPortSource) -> u16 {
    let host = HostConfig {
        ephemeral_key: source.into_key(),
        ..HostConfig::ZERO
    };
    let mut u = Udp::<Heap>::new(
        &CONFIG,
        &host,
        Arenas {
            rows: vec![row(0), row(0)],
            addresses: Addresses::NONE,
        },
    )
    .expect("arenas fit");
    let mut out = [0u8; 64];
    let req = BindRequest {
        address: None,
        port: 0,
        remote: None,
    };
    let Some(FromUdp::Bound {
        outcome: BindOutcome::Bound(p),
        ..
    }) = u.call(0, ToUdp::Bind(req), &mut out)
    else {
        panic!("ephemeral bind");
    };
    p.port
}

#[test]
fn ephemeral_ports_come_from_their_own_keystream() {
    // RFC 6056 section 3.3.1: the start is a draw of the layer's own
    // source, a ChaCha20 keystream under a key no other consumer reads.
    use fictionet_core::Generator;
    for key in [[1u8; 32], [2; 32], [0xa5; 32]] {
        let block = fictionet_core::ChaCha20.block(&key, 0);
        let draw = u32::from_le_bytes([block[0], block[1], block[2], block[3]]);
        let want = EPHEMERAL_MIN + (draw % (u32::from(EPHEMERAL_MAX - EPHEMERAL_MIN) + 1)) as u16;
        assert_eq!(
            first_ephemeral(fictionet_core::UdpPortSource::new(key)),
            want
        );
    }
}

/// A memory whose host addresses are lists of any length.
struct Wide;

impl Memory for Wide {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<Row>;
    type Addresses = Addresses<Vec<u32>, Vec<u128>>;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

/// A host that holds six IPv4 addresses, more than `ADDRESSES`, sends from
/// the sixth and still refuses a source it does not hold.
#[test]
fn a_datagram_goes_from_any_of_six_host_addresses() {
    const FOREIGN: u32 = 0x0a00_0004;
    let held: Vec<u32> = (1..=6).map(|k| 0x0a00_0100 + k).collect();
    let (you, sixth) = (Address::v4(YOU), Address::v4(held[5]));
    let host = HostConfig {
        source4: ME,
        size4_max: 1480,
        ..HostConfig::ZERO
    };
    let mut u: Udp<Wide> = Udp::new(
        &CONFIG,
        &host,
        Arenas {
            rows: vec![row(53), row(0)],
            addresses: Addresses {
                v4: held,
                v6: Vec::new(),
                any_ip: false,
            },
        },
    )
    .expect("the arenas fit");
    assert!(
        u.rows[0]
            .tx
            .push(Address::v4(FOREIGN), you, 4000, out(53), b"not ours")
    );
    assert!(u.rows[0].tx.push(sixth, you, 4000, out(53), b"sixth"));
    assert!(u.prepare(0).is_none());
    assert!(matches!(
        u.pull(0),
        Pulled::Up(FromUdp::Unsent {
            handle: 0,
            why: UdpSendRefusal::SourceNotLocal,
            ..
        })
    ));
    let h = u.prepare(0).expect("the sixth address is the host's");
    assert_eq!(h.requested.source, sixth);
    let mut buf = vec![0u8; h.len];
    u.emit(0, &mut buf);
    assert_eq!(buf, udp(sixth, you, 53, 4000, b"sixth", Checksum::Computed));
}
fn endpoints(p: &[u8]) -> fictionet_interface_datagrams::DatagramEndpoints {
    use fictionet_interface_datagrams::DatagramEndpoints;
    if p[0] >> 4 == 6 {
        DatagramEndpoints::V6 {
            source: u128::from_be_bytes(p[8..24].try_into().unwrap()),
            destination: u128::from_be_bytes(p[24..40].try_into().unwrap()),
        }
    } else {
        DatagramEndpoints::V4 {
            source: u32::from_be_bytes(p[12..16].try_into().unwrap()),
            destination: u32::from_be_bytes(p[16..20].try_into().unwrap()),
        }
    }
}

fn quoted_error(packet: &[u8], start: u32, upper: u32, hop_limit: u8) -> Errored<&[u8]> {
    use fictionet_interface_datagrams::{Errored, IcmpMessage, Specific};
    let original = &packet[start as usize + 8..upper as usize];
    let quoted_endpoints = endpoints(original);
    Errored {
        packet,
        start,
        upper,
        end: packet.len() as u32,
        protocol: 17,
        control_endpoints: if start == 0 {
            quoted_endpoints
        } else {
            endpoints(packet)
        },
        quoted_endpoints,
        quoted_ip_len: if original[0] >> 4 == 6 {
            0
        } else {
            u16::from_be_bytes([original[2], original[3]])
        },
        quoted_header_len: original.len() as u16,
        icmp: IcmpMessage::read_fields(packet, start as usize),
        hop_limit,
        fragment_header: false,
        specific: Specific::Destination,
    }
}

#[test]
fn a_headerless_datagram_returns_the_same_storage_on_port_refusal() {
    use fictionet_interface_datagrams::DatagramEndpoints;
    let mut u = layer();
    let endpoints = DatagramEndpoints::V4 {
        source: YOU,
        destination: ME,
    };
    let bytes = udp(
        Address::v4(YOU),
        Address::v4(ME),
        4000,
        54,
        b"query",
        Checksum::Computed,
    );
    let d = Datagram {
        packet: &bytes[..],
        start: 0,
        end: bytes.len() as u32,
        endpoints,
        traffic_class: 0,
        delivery: endpoints.delivery(LinkCast::Unicast, false),
        source_class: endpoints.source_class(false, false),
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    let Arrival::Refused(refused) = u.arrive(0, Up::Upward(Upward::Transport { protocol: 17, d }))
    else {
        panic!("port is closed")
    };
    assert!(core::ptr::eq(refused.datagram.datagram(), &bytes[..]));
}
