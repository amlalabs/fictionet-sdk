//! Which rows a predicted segment (header prediction) files in
//! `Tcp::flows` and whether each entry takes only segments for its own
//! connection.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Places, Rows};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_FIN, F_RST, F_SYN, FireTimers, Opens, drain_reports, made_rows, pull,
    row_send,
};
use crate::{
    Arenas, Arrived, Bound, Config, Conn, Ends, FLOW_NONE, FLOW_WAYS, Memory, NO_RESET, Owed,
    RESETS, Run, State, Syns, Tcp, flow_of, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

const BYTES: usize = 4096;

/// The ends of the peer's connection from `port` to the host's `to`.
const fn ends(port: u16, to: u16) -> Ends {
    Ends {
        network: A_TO_B,
        local_port: port,
        remote_port: to,
    }
}

/// Moves segments both ways between the peer `q` (at A) and the host `h`
/// (at B) until neither owes one.
fn settle<M: Memory, N: Memory>(q: &mut Tcp<M>, h: &mut Tcp<N>, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let mut moved = false;
        while let Some((n, _)) = pull(q, &mut out, now) {
            let _ = h.take(&A_TO_B, &out[..n], Syns::Taken, now);
            moved = true;
        }
        while let Some((n, _)) = pull(h, &mut out, now) {
            let _ = q.take(&B_TO_A, &out[..n], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
    panic!("no quiet point");
}

/// SEND of `data` on the peer's row `row`: what the host answered to each
/// segment the peer sent, then both settled.
fn send<M: Memory, N: Memory>(
    q: &mut Tcp<M>,
    row: usize,
    data: &[u8],
    h: &mut Tcp<N>,
    now: u64,
) -> Vec<Arrived> {
    assert_eq!(row_send(q, row, data), Ok(data.len()));
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, _)) = pull(q, &mut out, now) {
        got.push(h.take(&A_TO_B, &out[..n], Syns::Taken, now));
    }
    settle(q, h, now);
    got
}

/// Whether every answer is the row at `at`, and there was one.
fn all_row(got: &[Arrived], at: usize) -> bool {
    !got.is_empty() && got.iter().all(|a| *a == Arrived::Row(at))
}

fn state<M: Memory>(h: &Tcp<M>, at: usize) -> State {
    h.rows.row(at).expect("a row").incarnation.state
}

/// The row of the host holding the connection from the peer's `port`.
fn row_of<M: Memory>(h: &Tcp<M>, port: u16) -> usize {
    (0..h.rows.count())
        .find(|&at| {
            h.rows.row(at).is_some_and(|r| {
                !matches!(r.incarnation.state, State::Closed | State::Listen)
                    && r.incarnation.ends.remote_port == port
            })
        })
        .expect("a connection from the port")
}

/// How many ways of `bucket` name `at`.
fn named<M: Memory>(h: &Tcp<M>, bucket: usize, at: usize) -> usize {
    h.flows[bucket]
        .iter()
        .filter(|&&w| w as usize == at)
        .count()
}

/// ABORT of the connection the host's row `at` holds.
fn abort<M: Memory>(h: &mut Tcp<M>, at: usize, now: u64) {
    let generation = h.rows.row(at).expect("a row").generation;
    assert_eq!(
        h.host_call(
            now,
            TcpHostCall::Abort {
                name: TcpName {
                    row: at,
                    generation
                }
            }
        ),
        TcpHostAnswer::Taken
    );
}

/// `n` peer ports whose connections to port 80 fall in one bucket.
fn same_bucket(n: usize) -> Vec<u16> {
    let bucket = flow_of(80, 10000);
    (10000..u16::MAX)
        .filter(|&p| flow_of(80, p) == bucket)
        .take(n)
        .collect()
}

/// A host of 6 rows (place 0 CLOSED) and a peer of 5, with the peer's
/// row `i` connected from `ports[i]` to a listener of the host on port 80,
/// every pair in one bucket.
fn five_in_one_bucket() -> (Tcp<crate::common::Heap>, Tcp<crate::common::Heap>, Vec<u16>) {
    let ports = same_bucket(5);
    let mut h = made_rows(6, BYTES, 1);
    let mut q = made_rows(5, BYTES, 2);
    for at in 1..6 {
        h.listen(at, 80, Bound::Any).unwrap();
    }
    for (i, &p) in ports.iter().enumerate() {
        q.connect(i, ends(p, 80), 1).unwrap();
        settle(&mut q, &mut h, 1);
        assert_eq!(state(&h, row_of(&h, p)), State::Established);
    }
    (q, h, ports)
}

#[test]
fn a_row_is_filed_by_its_first_fast_segment() {
    let mut h = made_rows(8, BYTES, 1);
    let mut q = made_rows(1, BYTES, 2);
    h.listen(5, 80, Bound::Any).unwrap();
    q.connect(0, ends(10000, 80), 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(state(&h, 5), State::Established);
    // The ACK that ends the handshake, on the SYN-RECEIVED row, is the
    // first segment the header-predicted branch takes: it files the row.
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), Some(5), "not filed");
    let bucket = flow_of(80, 10000);
    assert_eq!(named(&h, bucket, 5), 1);
    let got = send(&mut q, 0, b"first", &mut h, 2);
    assert!(all_row(&got, 5), "{got:?}");
    assert_eq!(named(&h, bucket, 5), 1, "filed twice");
    let got = send(&mut q, 0, b"second", &mut h, 3);
    assert!(all_row(&got, 5), "{got:?}");
    assert_eq!(named(&h, bucket, 5), 1, "filed twice");
}

#[test]
fn the_row_at_place_zero_is_never_filed() {
    let mut h = made_rows(2, BYTES, 1);
    let mut q = made_rows(1, BYTES, 2);
    h.listen(0, 80, Bound::Any).unwrap();
    q.connect(0, ends(10000, 80), 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(state(&h, 0), State::Established);
    for (k, data) in [&b"one"[..], b"two", b"three"].iter().enumerate() {
        let got = send(&mut q, 0, data, &mut h, 2 + k as u64);
        assert!(all_row(&got, 0), "{got:?}");
    }
    assert!(h.flows.iter().flatten().all(|&w| w == FLOW_NONE));
}

#[test]
fn a_full_bucket_leaves_the_fifth_row_to_the_scan() {
    let (mut q, mut h, ports) = five_in_one_bucket();
    let bucket = flow_of(80, ports[0]);
    for (i, &p) in ports.iter().enumerate() {
        let got = send(&mut q, i, b"data", &mut h, 2);
        assert!(all_row(&got, row_of(&h, p)), "{got:?}");
    }
    for &p in &ports[..FLOW_WAYS] {
        assert_eq!(named(&h, bucket, row_of(&h, p)), 1, "port {p} not filed");
    }
    let fifth = row_of(&h, ports[4]);
    assert_eq!(
        named(&h, bucket, fifth),
        0,
        "a fifth row in a bucket of four"
    );
    let got = send(&mut q, 4, b"more", &mut h, 3);
    assert!(all_row(&got, fifth), "{got:?}");
}

#[test]
fn a_closed_rows_way_is_reused() {
    let (mut q, mut h, ports) = five_in_one_bucket();
    let bucket = flow_of(80, ports[0]);
    for i in 0..ports.len() {
        let _ = send(&mut q, i, b"data", &mut h, 2);
    }
    let gone = row_of(&h, ports[0]);
    assert_eq!(named(&h, bucket, gone), 1, "not filed");
    abort(&mut h, gone, 3);
    let fifth = row_of(&h, ports[4]);
    let got = send(&mut q, 4, b"more", &mut h, 3);
    assert!(all_row(&got, fifth), "{got:?}");
    assert_eq!(
        named(&h, bucket, fifth),
        1,
        "the closed row's way not reused"
    );
    assert_eq!(named(&h, bucket, gone), 0);
}

#[test]
fn a_stale_entry_never_takes_a_segment() {
    let mut h = made_rows(4, BYTES, 1);
    let mut q = made_rows(1, BYTES, 2);
    h.listen(3, 80, Bound::Any).unwrap();
    q.connect(0, ends(10000, 80), 1).unwrap();
    settle(&mut q, &mut h, 1);
    let got = send(&mut q, 0, b"data", &mut h, 2);
    assert!(all_row(&got, 3), "{got:?}");
    // Once the table is filled the row is filed here; the entry stays when
    // the row is aborted and listens again on the same port.
    abort(&mut h, 3, 3);
    let mut out = vec![0u8; 70000];
    while pull(&mut h, &mut out, 3).is_some() {}
    drain_reports(&mut h);
    h.listen(3, 80, Bound::Any).unwrap();
    assert_eq!(state(&h, 3), State::Listen);
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), None);
    let segment =
        crate::common::pure_ack(&A_TO_B, &q, q.rows[0].incarnation.recv.next, 1000, F_ACK);
    let _ = h.take(&A_TO_B, &segment, Syns::Taken, 4);
    assert_eq!(state(&h, 3), State::Listen);
    let (n, _) = pull(&mut h, &mut out, 4).expect("the LISTEN rule owes a reset");
    let sent = &out[..n];
    assert_eq!(crate::common::flags_of(sent) & F_RST, F_RST);
    // "<SEQ=SEG.ACK><CTL=RST>" (RFC 9293 section 3.10.7.2).
    assert_eq!(crate::common::seq_of(sent), crate::common::ack_of(&segment));
}

type Row = Conn<Vec<u8>, Vec<Run>>;

/// Places that may be empty, as a socket set keeps them.
struct Slots {
    places: Vec<Option<Row>>,
}

impl Rows<Row> for Slots {
    fn count(&self) -> usize {
        self.places.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        self.places.get(at).and_then(Option::as_ref)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        self.places.get_mut(at).and_then(Option::as_mut)
    }
}

impl Places<Row> for Slots {
    fn place(&mut self, at: usize, row: Row) -> Result<(), Row> {
        match self.places.get_mut(at) {
            Some(p @ None) => {
                *p = Some(row);
                Ok(())
            }
            _ => Err(row),
        }
    }
    fn take(&mut self, at: usize) -> Option<Row> {
        self.places.get_mut(at).and_then(Option::take)
    }
}

struct Set;

impl Memory for Set {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Slots;
    type Owed = Vec<Owed>;
}

fn slots_host(places: usize) -> Tcp<Set> {
    let config = Config {
        connections: 0,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
        early_runs: runs_for(BYTES),
        resets: RESETS,
    };
    let need = layout(&config);
    let arenas = Arenas {
        rows: Slots {
            places: (0..places).map(|_| None).collect(),
        },
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config, arenas, [7; 32]).expect("the arenas fit the layout")
}

fn slot_row() -> Row {
    Conn::closed(
        vec![0; BYTES],
        vec![0; BYTES],
        vec![Run::EMPTY; runs_for(BYTES)],
        vec![Run::EMPTY; runs_for(BYTES)],
    )
}

#[test]
fn a_row_seated_again_is_not_found_by_its_old_entry() {
    let mut h = slots_host(3);
    assert!(h.seat(2, slot_row()).is_ok());
    h.listen(2, 80, Bound::Any).unwrap();
    let mut q = made_rows(1, BYTES, 2);
    q.connect(0, ends(10000, 80), 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(state(&h, 2), State::Established);
    let got = send(&mut q, 0, b"data", &mut h, 2);
    assert!(all_row(&got, 2), "{got:?}");
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), Some(2), "not filed");
    abort(&mut h, 2, 3);
    settle(&mut q, &mut h, 3);
    drain_reports(&mut h);
    let back = h.unseat(2).expect("a CLOSED row comes out");
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), None);
    assert!(h.seat(2, back).is_ok());
    h.listen(2, 81, Bound::Any).unwrap();
    let mut q2 = made_rows(1, BYTES, 3);
    q2.connect(0, ends(10001, 81), 4).unwrap();
    settle(&mut q2, &mut h, 4);
    assert_eq!(state(&h, 2), State::Established);
    let got = send(&mut q2, 0, b"data", &mut h, 5);
    assert!(all_row(&got, 2), "{got:?}");
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), None);
}

#[test]
fn a_settled_row_opens_again_in_its_place() {
    let mut h = made_rows(1, BYTES, 2);
    h.listen(0, 80, Bound::Any).unwrap();
    let mut q = made_rows(1, BYTES, 3);
    q.connect(0, ends(10000, 80), 1).unwrap();
    settle(&mut q, &mut h, 1);
    assert_eq!(state(&h, 0), State::Established);
    assert!(!h.settle(0), "an open row does not settle");
    abort(&mut h, 0, 2);
    drain_reports(&mut h);
    assert!(
        h.settle(0),
        "a CLOSED row with its reset in the ring settles"
    );
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), None);
    settle(&mut q, &mut h, 3);
    h.listen(0, 81, Bound::Any).unwrap();
    let mut q2 = made_rows(1, BYTES, 4);
    q2.connect(0, ends(10001, 81), 4).unwrap();
    settle(&mut q2, &mut h, 4);
    assert_eq!(state(&h, 0), State::Established);
    let got = send(&mut q2, 0, b"data", &mut h, 5);
    assert!(all_row(&got, 0), "{got:?}");
}

// The randomized check (`find_filed_agrees_with_the_scan`): a host driven
// by random user calls, segments, timers and pulls, checked after every
// step against the scan.

/// A seeded generator (splitmix64), so a failing seed runs again alike.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// The host's address.
const HOST: u32 = crate::common::B;
/// The peers' addresses.
const PEER_ADDRESSES: [u32; 2] = [crate::common::A, 0x0a00_0003];
/// The host's ports.
const LOCAL_PORTS: [u16; 6] = [80, 81, 443, 8080, 22, 25];

/// A peer: its address and port, and the host's port it talks to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Peer {
    address: u32,
    port: u16,
    local: u16,
}

impl Peer {
    /// The network a segment from the peer arrives over.
    const fn net(&self) -> Network {
        Network::V4 {
            source: self.address,
            destination: HOST,
        }
    }

    /// The ends of the host's connection to the peer.
    const fn ends(&self) -> Ends {
        Ends {
            network: Network::V4 {
                source: HOST,
                destination: self.address,
            },
            local_port: self.local,
            remote_port: self.port,
        }
    }
}

/// The peers' ports: eight whose connections to port 80 share one bucket,
/// and eight more.
fn peer_ports() -> Vec<u16> {
    let bucket = flow_of(80, 40000);
    let mut ports: Vec<u16> = (40000..u16::MAX)
        .filter(|&p| flow_of(80, p) == bucket)
        .take(8)
        .collect();
    ports.extend((0..8).map(|k| 50000 + 37 * k));
    ports
}

/// 40 distinct peers.
fn peers(rng: &mut Rng) -> Vec<Peer> {
    let ports = peer_ports();
    let mut out: Vec<Peer> = Vec::new();
    while out.len() < 40 {
        let p = Peer {
            address: PEER_ADDRESSES[rng.below(PEER_ADDRESSES.len())],
            port: ports[rng.below(ports.len())],
            local: LOCAL_PORTS[rng.below(LOCAL_PORTS.len())],
        };
        if !out.contains(&p) {
            out.push(p);
        }
    }
    out
}

/// What the run saw, so that a run that checked nothing shows.
#[derive(Default, Debug)]
struct Seen {
    steps: usize,
    segments: usize,
    rows_taken: usize,
    found_in_table: usize,
    filings: usize,
    stale_entries: usize,
    full_buckets_left_to_scan: usize,
    timer_closed_before_take: usize,
    most_connections: usize,
    established: usize,
}

type Heap = crate::common::Heap;

fn name_of(h: &Tcp<Heap>, at: usize) -> TcpName {
    TcpName {
        row: at,
        generation: h.rows.row(at).expect("a row").generation,
    }
}

/// The TSval of a segment's Timestamps option, when it has one.
fn ts_value(seg: &[u8]) -> Option<u32> {
    let end = crate::common::header_len(seg).min(seg.len());
    let mut i = 20;
    while i < end {
        match seg[i] {
            0 => return None,
            1 => i += 1,
            8 if i + 10 <= end => {
                return Some(u32::from_be_bytes([
                    seg[i + 2],
                    seg[i + 3],
                    seg[i + 4],
                    seg[i + 5],
                ]));
            }
            _ => {
                if i + 1 >= end {
                    return None;
                }
                i += usize::from(seg[i + 1].max(2));
            }
        }
    }
    None
}

/// A segment from `peer`, its options Timestamps when `ts` holds one and
/// an MSS on a SYN.
#[allow(clippy::too_many_arguments)]
fn segment_from(
    peer: &Peer,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    ts: Option<(u32, u32)>,
    text: &[u8],
) -> Vec<u8> {
    let mut options = Summary::absent();
    if flags & F_SYN != 0 {
        options.mss = Some(1460);
    }
    options.timestamps = ts.map(|(value, echo)| Timestamps { value, echo });
    let out = Outgoing {
        source_port: peer.port,
        destination_port: peer.local,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    };
    let header = segment::encode(&peer.net(), &out, text).expect("fits");
    let mut bytes = header.bytes[..header.len as usize].to_vec();
    bytes.extend_from_slice(text);
    bytes
}

/// The drive: one host of `rows` rows, `steps` random steps.
struct Drive {
    h: Tcp<Heap>,
    rng: Rng,
    peers: Vec<Peer>,
    now: u64,
    tsval: u32,
    seen: Seen,
    seed: u64,
}

impl Drive {
    fn new(rows: usize, seed: u64) -> Self {
        let mut rng = Rng(seed);
        let peers = peers(&mut rng);
        Self {
            h: made_rows(rows, 1024, seed as u32),
            rng,
            peers,
            now: 1,
            tsval: 1,
            seen: Seen::default(),
            seed,
        }
    }

    fn row_count(&self) -> usize {
        self.h.rows.count()
    }

    /// Hands `bytes` from `peer` to the host and checks that a row taking
    /// it is the row the scan names (for any segment but a SYN).
    fn take(&mut self, peer: &Peer, bytes: &[u8]) {
        let net = peer.net();
        let flags = crate::common::flags_of(bytes);
        let want = self.h.find_for(&net, peer.port, peer.local);
        if let Some(at) = self.h.find_filed(&net, peer.port, peer.local)
            && at != 0
        {
            self.seen.found_in_table += 1;
        }
        let before = self.h.flows;
        let states: Vec<State> = (0..self.row_count())
            .map(|at| self.h.rows.row(at).expect("a row").incarnation.state)
            .collect();
        let clock = self.h.clock.max(crate::seq::clock_at(self.now));
        let due: Vec<bool> = (0..self.row_count())
            .map(|at| {
                crate::reached(
                    self.h.rows.row(at).expect("a row").incarnation.timers.wake,
                    clock,
                )
            })
            .collect();
        let got = self.h.take(&net, bytes, Syns::Taken, self.now);
        self.seen.segments += 1;
        if let Arrived::Row(x) = got {
            self.seen.rows_taken += 1;
            if flags & F_SYN == 0 && Some(x) != want {
                // The one way a row other than the scan's takes a segment:
                // the scan's row had a timer due at the segment's time,
                // `tick_row_for_take` ran it and closed the row, and the
                // scan again named a listener (`take_general`).
                let at = want.expect("a row took a segment the scan found no row for");
                let after = |at: usize| self.h.rows.row(at).expect("a row");
                assert!(
                    due[at]
                        && matches!(after(at).incarnation.state, State::Closed)
                        && matches!(
                            crate::matches_peer(after(x), &net, peer.port, peer.local),
                            crate::Match::Listener
                        ),
                    "seed {} step {}: segment from {peer:?} (flags {flags:#x}) taken by row {x} ({:?}), the scan named row {at} ({:?} before, {:?} after)",
                    self.seed,
                    self.seen.steps,
                    after(x).incarnation.state,
                    states[at],
                    after(at).incarnation.state,
                );
                self.seen.timer_closed_before_take += 1;
            }
        }
        let filed = before
            .iter()
            .flatten()
            .zip(self.h.flows.iter().flatten())
            .filter(|(a, b)| a != b)
            .count();
        self.seen.filings += filed;
    }

    /// A random segment from a random peer, built from the state of the
    /// row the scan names for it.
    fn segment(&mut self) {
        let peer = self.peers[self.rng.below(self.peers.len())];
        let net = peer.net();
        let row = self
            .h
            .find_for(&net, peer.port, peer.local)
            .and_then(|at| self.h.rows.row(at))
            .filter(|r| !matches!(r.incarnation.state, State::Listen | State::Closed))
            .map(|r| {
                (
                    crate::wire(r.incarnation.recv.next),
                    crate::wire(r.incarnation.send.una),
                    crate::wire(r.incarnation.send.max),
                    crate::wire(r.incarnation.send.next),
                    matches!(r.incarnation.agreed.stamps, crate::Stamps::On),
                    r.incarnation.ts_recent,
                )
            });
        let (rcv, una, max, nxt, stamps, recent) = match row {
            Some(r) => r,
            None => {
                let x = self.rng.next() as u32;
                (x, x, x, x, self.rng.chance(30), 0)
            }
        };
        self.tsval = self.tsval.wrapping_add(1);
        let ts = if stamps || self.rng.chance(10) {
            Some((self.tsval.max(recent.wrapping_add(1)), 0))
        } else {
            None
        };
        let window = [65535, 65535, 4096, 1][self.rng.below(4)];
        let ack_in = una.wrapping_add((max.wrapping_sub(una) as usize).min(1 << 20) as u32 / 2);
        let text = vec![0x5a; 1 + self.rng.below(300)];
        let bytes = match self.rng.below(9) {
            0 => segment_from(&peer, self.rng.next() as u32, 0, F_SYN, window, ts, &[]),
            1 => segment_from(
                &peer,
                self.rng.next() as u32,
                nxt,
                F_SYN | F_ACK,
                window,
                ts,
                &[],
            ),
            2 => segment_from(&peer, rcv, max, F_ACK, window, ts, &[]),
            3 | 4 => segment_from(&peer, rcv, ack_in, F_ACK, window, ts, &text),
            5 => segment_from(&peer, rcv.wrapping_add(500), max, F_ACK, window, ts, &text),
            6 => segment_from(&peer, rcv, max, F_FIN | F_ACK, window, ts, &[]),
            7 => segment_from(&peer, rcv, 0, F_RST, window, None, &[]),
            _ => segment_from(
                &peer,
                self.rng.next() as u32,
                self.rng.next() as u32,
                F_ACK,
                window,
                ts,
                &[],
            ),
        };
        self.take(&peer, &bytes);
    }

    /// One segment the host owes, and half the time the peer's answer.
    fn pull(&mut self) {
        let mut out = vec![0u8; 4096];
        let Some((n, network)) = pull(&mut self.h, &mut out, self.now) else {
            return;
        };
        if self.rng.chance(50) {
            return;
        }
        let sent = &out[..n];
        let Network::V4 { destination, .. } = network else {
            return;
        };
        let peer = Peer {
            address: destination,
            port: u16::from_be_bytes([sent[2], sent[3]]),
            local: u16::from_be_bytes([sent[0], sent[1]]),
        };
        let flags = crate::common::flags_of(sent);
        let seq = crate::common::seq_of(sent);
        let ack = crate::common::ack_of(sent);
        if flags & F_RST != 0 {
            return;
        }
        self.tsval = self.tsval.wrapping_add(1);
        let ts = ts_value(sent).map(|echo| (self.tsval, echo));
        let length = crate::common::text_len(sent) as u32;
        let bytes = if flags & F_SYN != 0 && flags & F_ACK == 0 {
            segment_from(
                &peer,
                self.rng.next() as u32,
                seq.wrapping_add(1),
                F_SYN | F_ACK,
                65535,
                ts,
                &[],
            )
        } else {
            let consumed = length + u32::from(flags & F_SYN != 0) + u32::from(flags & F_FIN != 0);
            let text = if self.rng.chance(30) {
                vec![0xa5; 1 + self.rng.below(200)]
            } else {
                Vec::new()
            };
            segment_from(
                &peer,
                ack,
                seq.wrapping_add(consumed),
                F_ACK,
                65535,
                ts,
                &text,
            )
        };
        self.take(&peer, &bytes);
    }

    /// One random step.
    fn step(&mut self) {
        drain_reports(&mut self.h);
        let rows = self.row_count();
        let at = self.rng.below(rows);
        let state = self.h.rows.row(at).expect("a row").incarnation.state;
        match self.rng.below(20) {
            0 => {
                if matches!(state, State::Closed) {
                    let port = LOCAL_PORTS[self.rng.below(LOCAL_PORTS.len())];
                    let _ = self.h.listen(at, port, Bound::Any);
                }
            }
            1 => {
                if matches!(state, State::Closed) {
                    let peer = self.peers[self.rng.below(self.peers.len())];
                    let _ = self.h.connect(at, peer.ends(), self.now);
                }
            }
            2..=4 => {
                if !matches!(state, State::Closed) {
                    let name = name_of(&self.h, at);
                    let call = match self.rng.below(3) {
                        0 => TcpHostCall::Close { name },
                        1 => TcpHostCall::Abort { name },
                        _ => TcpHostCall::Release { name },
                    };
                    let _ = self.h.host_call(self.now, call);
                }
            }
            5 => {
                let advance = [1, 200, 1000, 3000, 60_000, 130_000][self.rng.below(6)];
                self.now += advance;
                self.h.fire_timers(self.now);
            }
            6 => {
                if !matches!(state, State::Closed | State::Listen) {
                    let data = vec![0x33; 1 + self.rng.below(500)];
                    let _ = row_send(&mut self.h, at, &data);
                }
            }
            7 => {
                if !matches!(state, State::Closed | State::Listen) {
                    let name = name_of(&self.h, at);
                    let (x, y) = self.h.readable(name);
                    let count = x.len() + y.len();
                    let _ = self
                        .h
                        .host_call(self.now, TcpHostCall::ReceiveRead { name, count });
                }
            }
            8..=12 => self.pull(),
            _ => self.segment(),
        }
        self.seen.steps += 1;
        self.check();
    }

    /// The three assertions of the plan, for every peer.
    fn check(&mut self) {
        let count = self.row_count();
        let mut connections = 0;
        for at in 0..count {
            let state = self.h.rows.row(at).expect("a row").incarnation.state;
            if !matches!(state, State::Closed | State::Listen) {
                connections += 1;
            }
            if matches!(state, State::Established) {
                self.seen.established += 1;
            }
        }
        self.seen.most_connections = self.seen.most_connections.max(connections);
        for peer in &self.peers {
            let net = peer.net();
            let answering: Vec<usize> = (0..count)
                .filter(|&at| {
                    self.h.rows.row(at).is_some_and(|row| {
                        matches!(
                            crate::matches_peer(row, &net, peer.port, peer.local),
                            crate::Match::Connection
                        )
                    })
                })
                .collect();
            assert!(
                answering.len() <= 1,
                "seed {} step {}: rows {answering:?} all answer Connection for {peer:?}",
                self.seed,
                self.seen.steps
            );
            let filed = self.h.find_filed(&net, peer.port, peer.local);
            let scanned = self.h.find_for(&net, peer.port, peer.local);
            assert!(
                filed.is_none() || filed == scanned,
                "seed {} step {}: find_filed {filed:?}, find_for {scanned:?} for {peer:?}",
                self.seed,
                self.seen.steps
            );
            if let Some(&at) = answering.first()
                && at != 0
                && filed.is_none()
            {
                let bucket = flow_of(peer.local, peer.port);
                if (0..FLOW_WAYS)
                    .all(|w| self.h.flow_holds(self.h.flows[bucket][w] as usize, bucket))
                {
                    self.seen.full_buckets_left_to_scan += 1;
                }
            }
        }
        for (bucket, ways) in self.h.flows.iter().enumerate() {
            for (w, &named) in ways.iter().enumerate() {
                if named == FLOW_NONE {
                    continue;
                }
                assert!(named < u32::MAX);
                assert!(
                    !ways[..w].contains(&named),
                    "seed {} step {}: bucket {bucket} names {named} twice: {ways:?}",
                    self.seed,
                    self.seen.steps
                );
                if !self.h.flow_holds(named as usize, bucket) {
                    self.seen.stale_entries += 1;
                }
            }
        }
    }
}

fn agrees(rows: usize, seeds: core::ops::Range<u64>, steps: usize) -> Seen {
    let mut total = Seen::default();
    for seed in seeds {
        let mut d = Drive::new(rows, seed);
        for _ in 0..steps {
            d.step();
        }
        let s = d.seen;
        total.steps += s.steps;
        total.segments += s.segments;
        total.rows_taken += s.rows_taken;
        total.found_in_table += s.found_in_table;
        total.filings += s.filings;
        total.stale_entries += s.stale_entries;
        total.full_buckets_left_to_scan += s.full_buckets_left_to_scan;
        total.timer_closed_before_take += s.timer_closed_before_take;
        total.most_connections = total.most_connections.max(s.most_connections);
        total.established += s.established;
    }
    println!("flow table, {rows} rows: {total:?}");
    total
}

#[test]
fn find_filed_agrees_with_the_scan() {
    let seen = agrees(12, 0..200, 2000);
    assert!(seen.found_in_table > 0 && seen.filings > 0 && seen.stale_entries > 0);
}

#[test]
fn find_filed_agrees_with_the_scan_on_300_rows() {
    let seen = agrees(300, 0..200, 2000);
    assert!(seen.found_in_table > 0 && seen.filings > 0 && seen.full_buckets_left_to_scan > 0);
}
