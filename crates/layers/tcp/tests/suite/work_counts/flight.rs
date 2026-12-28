//! Work counts: the flight, arrive, congestion and quoted loops.
//!
//! Against the bounds of `TcpWork/Loops` and `TcpWork/Flight`, on two sizes
//! each. A storage callback is one step of a counted run, so a loop's
//! callbacks are at most its rounds; where a loop makes none, the run shows
//! the walk its bound covers (the table it walked, the answer it found).
#![allow(clippy::pedantic, clippy::nursery)]

use std::cell::Cell;
use std::rc::Rc;

use crate::Run;
use crate::common::Opens;
use crate::flight::{Flight, SMALLEST_MSS};
use crate::{ACK, Arenas, Config, Conn, Ends, FIN, Memory, NO_RESET, Owed, RESETS, SYN, Syns};
use crate::{State, Tcp, layout, wire};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

/// The run-table and the buffer callbacks counted so far.
#[derive(Default)]
struct Counts {
    runs: Cell<usize>,
    bytes: Cell<usize>,
}

/// One test's counts, shared by every storage value whose callbacks count.
type Tally = Rc<Counts>;

fn hit(c: &Cell<usize>) {
    c.set(c.get() + 1);
}

/// The run-table and buffer callbacks `f` makes on storage holding `tally`.
fn counted<T>(tally: &Counts, f: impl FnOnce() -> T) -> (T, usize, usize) {
    tally.runs.set(0);
    tally.bytes.set(0);
    let out = f();
    (out, tally.runs.get(), tally.bytes.get())
}

/// A run table; `counts` holds the tally of the one whose callbacks are
/// counted.
struct CountRuns {
    runs: Vec<Run>,
    counts: Option<Tally>,
}
impl AsRef<[Run]> for CountRuns {
    fn as_ref(&self) -> &[Run] {
        if let Some(tally) = &self.counts {
            hit(&tally.runs);
        }
        &self.runs
    }
}
impl AsMut<[Run]> for CountRuns {
    fn as_mut(&mut self) -> &mut [Run] {
        if let Some(tally) = &self.counts {
            hit(&tally.runs);
        }
        &mut self.runs
    }
}

/// A byte buffer; `counts` holds the tally of the one whose callbacks are
/// counted.
struct CountBytes {
    bytes: Vec<u8>,
    counts: Option<Tally>,
}
impl AsRef<[u8]> for CountBytes {
    fn as_ref(&self) -> &[u8] {
        if let Some(tally) = &self.counts {
            hit(&tally.bytes);
        }
        &self.bytes
    }
}
impl AsMut<[u8]> for CountBytes {
    fn as_mut(&mut self) -> &mut [u8] {
        if let Some(tally) = &self.counts {
            hit(&tally.bytes);
        }
        &mut self.bytes
    }
}

// ---- flight ----------------------------------------------------------

/// `n` groups of one packet each, lengths alternating so no two join, in
/// a table of `places` groups, two runs each, counting into `tally`.
fn flight(n: usize, places: usize, packet: u64, tally: &Tally) -> (Flight<CountRuns>, Vec<u64>) {
    let mut f = Flight::new(Some(CountRuns {
        runs: vec![Run::EMPTY; 2 * places],
        counts: Some(tally.clone()),
    }));
    let mut starts = Vec::new();
    let mut at = 1_000;
    for k in 0..n {
        let len = packet + (k % 2) as u64;
        starts.push(at);
        f.record(at, at + len, 1_000, 0);
        at += len;
    }
    starts.push(at);
    (f, starts)
}

fn log2(n: usize) -> usize {
    (usize::BITS - 1 - n.leading_zeros()) as usize
}

/// `first_after_loop` (at most `log2 len + 1` rounds) and `oversized_loop`
/// (at most `len` rounds): each round reads one group, at most one callback.
#[test]
fn flight_search_and_walk() {
    let tally = Tally::default();
    for n in [8usize, 64] {
        let (mut f, starts) = flight(n, n, SMALLEST_MSS + 1, &tally);
        let end = starts[n];
        f.begin_retry(1_000, end, u64::MAX / 2, true);
        // From the first group: the search, then a walk of every group.
        let (found, runs, _) = counted(&tally, || f.oversized(1_000, 1_000, u64::MAX / 2));
        assert_eq!(found, None);
        println!("flight n={n}: oversized from the first group: {runs} callbacks");
        assert!(
            runs <= (log2(n) + 1) + n,
            "search and walk past their rounds"
        );
        assert!(runs >= n - 1, "the walk reads every group but the tail");
        // From past the last group: the search alone.
        let (found, runs, _) = counted(&tally, || f.oversized(end, 1_000, u64::MAX / 2));
        assert_eq!(found, None);
        println!("flight n={n}: oversized past the last group: {runs} callbacks");
        assert!(runs <= log2(n) + 1, "search past log2 len + 1 rounds");
    }
}

/// `discard_acked_groups_loop` drops one group a round while more than one
/// is left: `len - 1` rounds at most, one callback for the call.
#[test]
fn flight_discard() {
    let tally = Tally::default();
    for n in [8usize, 64] {
        let (mut f, starts) = flight(n, n, SMALLEST_MSS + 1, &tally);
        let end = starts[n];
        f.begin_retry(1_000, end, u64::MAX / 2, true);
        let una = starts[n - 1];
        let (kept, runs, _) = counted(&tally, || f.acknowledge(una));
        assert!(kept);
        println!("flight n={n}: acknowledge to the last group: {runs} callbacks");
        assert_eq!(runs, 1, "the loop reads the table it was handed");
        // One group is left: a walk from it reads none but the tail.
        let (_, runs, _) = counted(&tally, || f.oversized(una, una, u64::MAX / 2));
        println!("flight n={n}: walk after: {runs} callbacks");
        assert_eq!(runs, 0, "{} groups dropped in {} rounds", n - 1, n - 1);
    }
}

/// `count_non_empty_loop` and `write_parts_loop` walk the five parts,
/// `shift_groups_loop1` the groups after the one replaced: a timer resend
/// of the first group's first part shifts every later group by one.
#[test]
fn flight_replace() {
    let tally = Tally::default();
    let packet = 2 * (SMALLEST_MSS + 1);
    for n in [8usize, 64] {
        let (mut f, starts) = flight(n, n + 1, packet, &tally);
        let end = starts[n];
        let (_, runs, _) = counted(&tally, || {
            f.retransmitted(1_000, 1_000 + SMALLEST_MSS + 1, 1_000)
        });
        println!("flight n={n}: resend of a part of the first group: {runs} callbacks");
        // The discard's read, two searches, two group reads and the write:
        // the parts and the shift make none.
        assert!(
            runs <= 1 + 2 * (log2(n) + 1) + 2 + 1,
            "replacing walks no table by callbacks"
        );
        // Every group is still there, one further on: the walk finds n + 1.
        f.begin_retry(1_000, end, u64::MAX / 2, true);
        let (_, runs, _) = counted(&tally, || f.oversized(1_000, 1_000, u64::MAX / 2));
        println!("flight n={n}: walk after the shift: {runs} callbacks");
        assert!(runs >= n && runs <= (log2(n + 1) + 1) + n + 1);
        // The first group is now two packets of its own: the part resent,
        // then the rest of the original packet.
        let cut = 1_000 + SMALLEST_MSS + 1;
        assert_eq!(
            f.oversized(1_000, 1_000, SMALLEST_MSS),
            Some(Run {
                start: 1_000,
                end: cut
            })
        );
        assert_eq!(
            f.oversized(cut, 1_000, SMALLEST_MSS),
            Some(Run {
                start: cut,
                end: 1_000 + packet
            })
        );
    }
}

// ---- congestion --------------------------------------------------------

/// `icbrt_loop` bisects `[0, 2642246)`, under `2 ^ 22`: it ends on the
/// smallest and the largest `u64` with the floor cube root.
#[cfg(feature = "cubic")]
#[test]
fn icbrt_ends() {
    for n in [0u64, 1, 7, 8, 1_000_000, 2_642_245u64.pow(3), u64::MAX] {
        let r = crate::congestion::icbrt(n);
        println!("icbrt({n}) = {r}");
        assert!(r.pow(3) <= n);
        assert!((r + 1).checked_pow(3).is_none_or(|c| c > n));
    }
}

// ---- arrive ------------------------------------------------------------

struct Counting;

impl Memory for Counting {
    type Buffer = CountBytes;
    type Runs = CountRuns;
    type Rows = Vec<Conn<CountBytes, CountRuns>>;
    type Owed = Vec<Owed>;
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};
const PEER: u64 = 5_000_000;

/// ESTABLISHED with room for `runs` early runs; only the early table and
/// the receive buffer count, into `tally`.
fn established(runs: usize, tally: &Tally) -> Tcp<Counting> {
    let bytes = 1 << 16;
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs,
        early_runs: runs,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                CountBytes {
                    bytes: vec![0; need.receive_bytes],
                    counts: Some(tally.clone()),
                },
                CountBytes {
                    bytes: vec![0; need.send_bytes],
                    counts: None,
                },
                CountRuns {
                    runs: vec![Run::EMPTY; need.early],
                    counts: Some(tally.clone()),
                },
                CountRuns {
                    runs: vec![Run::EMPTY; need.runs],
                    counts: None,
                },
            )
        })
        .collect();
    let mut a: Tcp<Counting> = Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        [3u8; 32],
    )
    .expect("arenas fit");
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 20000,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(false);
    drain(&mut a, 1);
    let iss = a.rows[0].incarnation.send.iss;
    from_b(&mut a, PEER, iss + 1, SYN | ACK, &[], 2);
    drain(&mut a, 2);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    a
}

fn from_b(a: &mut Tcp<Counting>, seq: u64, ack: u64, flags: u8, text: &[u8], now: u64) {
    let seg = Outgoing {
        source_port: 20000,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window: u16::MAX,
        urgent: 0,
        options: Summary::absent(),
    };
    let n = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
    let mut out = vec![0u8; n + text.len()];
    out[n..].copy_from_slice(text);
    assert!(segment::write(&BA, &seg, &[], n, &mut out));
    a.take(&BA, &out, Syns::Taken, now);
}

fn drain(a: &mut Tcp<Counting>, now: u64) {
    let mut out = vec![0u8; 70000];
    while crate::common::pull(a, &mut out, now).is_some() {}
}

/// `n` one-octet runs held ahead of RCV.NXT, with a gap before each.
fn holding(n: usize, tally: &Tally) -> Tcp<Counting> {
    let mut a = established(n, tally);
    let iss = a.rows[0].incarnation.send.iss;
    for k in 0..n as u64 {
        from_b(&mut a, PEER + 2 + 2 * k, iss + 1, ACK, &[9], 3);
        drain(&mut a, 3);
        assert!(a.rows[0].incarnation.recv_cold.sack_recent_len <= 4);
    }
    assert_eq!(a.rows[0].early.len, n);
    a
}

/// `write_uncovered_loop`: text over every held run walks the `len` runs,
/// one early-table callback a round, and writes the gaps through
/// `write_at` (its callbacks on the receive buffer). `record_sack_recent_loop`
/// keeps at most its `4` places. `hold_fin_loop`: a FIN past every held
/// run walks the `len` runs, one callback a round.
#[test]
fn arrive_held_runs() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [4usize, 32] {
        let mut a = holding(n, &tally);
        let iss = a.rows[0].incarnation.send.iss;
        let text = vec![5u8; 2 * n + 1];
        let (_, runs, bytes) = counted(&tally, || from_b(&mut a, PEER + 2, iss + 1, ACK, &text, 4));
        println!(
            "arrive n={n}: text over every held run: {runs} early-table, {bytes} buffer callbacks"
        );
        assert!(a.rows[0].incarnation.recv_cold.sack_recent_len <= 4);
        let mut b = holding(n, &tally);
        let fin_at = PEER + 2 + 2 * n as u64 + 10;
        let ack = iss_of(&b) + 1;
        let (_, fin_runs, _) = counted(&tally, || from_b(&mut b, fin_at, ack, ACK | FIN, &[], 4));
        println!("arrive n={n}: FIN past every held run: {fin_runs} early-table callbacks");
        seen.push((n, runs, bytes, fin_runs));
    }
    // A run more costs each loop a round: callbacks grow by a bounded
    // number a run (`write_uncovered_loop`: one, and `write_at`'s three;
    // `hold_fin_loop`: one), with what the other walks of the same arrival
    // add.
    let (n0, r0, b0, f0) = seen[0];
    let (n1, r1, b1, f1) = seen[1];
    let more = n1 - n0;
    println!(
        "arrive: per extra run: {} early-table, {} buffer, {} FIN callbacks",
        (r1 - r0) as f64 / more as f64,
        (b1 - b0) as f64 / more as f64,
        (f1 - f0) as f64 / more as f64
    );
    assert!(b1 - b0 <= 3 * more, "write_at at most once a round");
    assert!(
        r1 >= r0 + more && f1 >= f0 + more,
        "the loops walk every held run"
    );
    assert!(
        r1 - r0 <= 8 * more && f1 - f0 <= 8 * more,
        "a bounded number of walks a run"
    );
}

fn iss_of(a: &Tcp<Counting>) -> u64 {
    a.rows[0].incarnation.send.iss
}
