//! Work counts: the host row, flow and owed loops.
//!
//! A host whose row table counts its storage callbacks, on 4 rows and on 32.
//! Each round of a row loop reads one row (`row` or `row_mut`), or two when
//! it offers a row twice (`Tcp.offer`'s tick path reads the row again), so a
//! call's row reads are at most the bound's coefficient of the row count
//! times the rows. The flow loops walk the `FLOW_WAYS` ways of one bucket,
//! the same on every table size.
#![allow(clippy::pedantic, clippy::nursery)]

use std::cell::Cell;
use std::rc::Rc;

use fictionet_core::layer::{Places, Rows};
use fictionet_proto_tcp::segment::Network;

use crate::{
    Arenas, Config, Conn, DEFERRED_ROWS, EARLY_RUNS, Ends, FAR, FLOW_WAYS, Memory, NO_RESET, Owed,
    RESETS, Run, Tcp, flow_of, layout, memory, runs_for,
};

/// The `count` reads and the row reads counted so far.
#[derive(Default)]
struct Reads {
    count: Cell<usize>,
    row: Cell<usize>,
}

/// One test's reads, shared by every row table the test makes.
type Tally = Rc<Reads>;

fn hit(c: &Cell<usize>) {
    c.set(c.get() + 1);
}

/// The `count` reads and the row reads `f` makes on tables holding `tally`.
fn counted<T>(tally: &Reads, f: impl FnOnce() -> T) -> (usize, usize, T) {
    tally.count.set(0);
    tally.row.set(0);
    let out = f();
    (tally.count.get(), tally.row.get(), out)
}

type Row = Conn<Vec<u8>, Vec<Run>>;

struct CountRows(Vec<Row>, Tally);
impl Rows<Row> for CountRows {
    fn count(&self) -> usize {
        hit(&self.1.count);
        self.0.len()
    }
    fn row(&self, at: usize) -> Option<&Row> {
        hit(&self.1.row);
        self.0.get(at)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut Row> {
        hit(&self.1.row);
        self.0.get_mut(at)
    }
}
impl Places<Row> for CountRows {
    fn place(&mut self, _at: usize, row: Row) -> Result<(), Row> {
        Err(row)
    }
    fn take(&mut self, _at: usize) -> Option<Row> {
        None
    }
}

struct Counting;
impl Memory for Counting {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = CountRows;
    type Owed = Vec<Owed>;
}

const BYTES: usize = 4096;

fn config(n: usize) -> Config {
    Config {
        connections: n,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: runs_for(BYTES),
        early_runs: EARLY_RUNS,
        resets: RESETS,
    }
}

fn rows(n: usize, tally: &Tally) -> CountRows {
    let need = layout(&config(n));
    CountRows(
        (0..need.rows)
            .map(|_| {
                Conn::closed(
                    vec![0; need.receive_bytes],
                    vec![0; need.send_bytes],
                    vec![Run::EMPTY; need.early],
                    vec![Run::EMPTY; need.runs],
                )
            })
            .collect(),
        tally.clone(),
    )
}

fn host(n: usize, tally: &Tally) -> Tcp<Counting> {
    let need = layout(&config(n));
    let arenas = Arenas {
        rows: rows(n, tally),
        owed: vec![NO_RESET; need.owed],
    };
    Tcp::new(&config(n), arenas, [7; 32]).expect("the arenas fit the layout")
}

const B: u32 = 0x0a00_0002;
const X: u32 = 0x0a00_0063;

const fn ends() -> Ends {
    Ends {
        network: Network::V4 {
            source: B,
            destination: X,
        },
        local_port: 80,
        remote_port: 40000,
    }
}

const TO_B: Network = Network::V4 {
    source: X,
    destination: B,
};

/// One call's counts on `n` rows, printed, with its row reads checked against
/// `per_row` reads a round and `extra` reads besides, and its `count` reads
/// against `counts`.
fn check(
    name: &str,
    n: usize,
    (c, r): (usize, usize),
    per_row: usize,
    extra: usize,
    counts: usize,
) {
    std::println!("{name}: rows {n}: count reads {c}, row reads {r}");
    assert!(
        r <= per_row * n + extra,
        "{name}: {r} row reads on {n} rows"
    );
    assert!(c <= counts, "{name}: {c} count reads on {n} rows");
}

fn run(n: usize) {
    let tally = Tally::default();
    let need = layout(&config(n));
    assert_eq!(need.rows, n);
    // `memory.buffers_fit_loop`, `memory.reset_rows_loop`: one row a round.
    let rs = rows(n, &tally);
    let (c, r, fit) = counted(&tally, || memory::buffers_fit(&rs, &need));
    assert!(fit);
    check("buffers_fit", n, (c, r), 1, 0, 1);
    let mut rs = rows(n, &tally);
    let (c, r, ()) = counted(&tally, || memory::reset_rows(&mut rs));
    check("reset_rows", n, (c, r), 1, 0, 1);

    let mut t = host(n, &tally);
    // `earliest` and `pull_report` check the flights first in test builds
    // (`assert_flights`, not in the translation): its reads are taken off.
    let (fc, fr, ()) = counted(&tally, || t.assert_flights());
    // `Tcp.connection_loop`, `Tcp.connect_conflicts_loop`,
    // `Tcp.find_for_with_loop`: one row a round.
    let (c, r, found) = counted(&tally, || t.connection(&ends()));
    assert!(found.is_none());
    check("connection", n, (c, r), 1, 0, 1);
    let (c, r, conflict) = counted(&tally, || t.connect_conflicts(usize::MAX, &ends()));
    assert!(!conflict);
    check("connect_conflicts", n, (c, r), 1, 0, 1);
    let (c, r, found) = counted(&tally, || t.find_for_with::<false>(&TO_B, 40000, 80));
    assert!(found.is_none());
    check("find_for_with", n, (c, r), 1, 0, 1);
    // `Tcp.persistent_listener_slot_loop`: one row and one count a round,
    // and one count to end.
    let (c, r, found) = counted(&tally, || t.persistent_listener_slot(&TO_B, 80));
    assert!(found.is_none());
    check("persistent_listener_slot", n, (c, r), 1, 0, n + 1);
    // `Tcp.pull_report_loop`: one row a round.
    let (c, r, _) = counted(&tally, || t.pull_report());
    check("pull_report", n, (c - fc, r - fr), 1, 0, 1);
    // `Tcp.choose_len_loop1` (nothing owed): one offer a round, every row once.
    let (c, r, len) = counted(&tally, || t.choose_len(1));
    assert!(len.is_none());
    check("choose_len", n, (c, r), 2, 0, 1);
    // `Tcp.choose_rows_cold_loop`: at most two offers a round.
    let (c, r, chosen) = counted(&tally, || t.choose_rows_cold(1));
    assert!(chosen.is_none());
    check("choose_rows_cold", n, (c, r), 4, 0, 1);
    // `Tcp.earliest_loop`, then `Tcp.earliest_near_max_loop` past `FAR / 2`:
    // two walks of the rows.
    t.clock = FAR / 2;
    let (c, r, wake) = counted(&tally, || t.earliest());
    assert_eq!(wake, FAR);
    check("earliest", n, (c - fc, r - fr), 2, 0, 2);
    let (c, r, _) = counted(&tally, || t.earliest_near_max());
    check("earliest_near_max", n, (c, r), 1, 0, 1);
    // `Tcp.earliest_deferred_loop`, then `Tcp.earliest_near_max_loop`.
    t.deferred_mask = DEFERRED_ROWS;
    t.deferred_at = t.clock;
    let (c, r, wake) = counted(&tally, || t.earliest_deferred());
    assert_eq!(wake, FAR);
    check("earliest_deferred", n, (c, r), 2, 0, 2);
    t.deferred_mask = 0;
    // `Tcp.file_loop`, `Tcp.find_in_flows_loop`: the ways of one bucket,
    // at most one row a way, on any table size.
    let bucket = flow_of(80, 40000);
    let (c, r, ()) = counted(&tally, || t.file(0, bucket));
    check("file", n, (c, r), 0, FLOW_WAYS, 0);
    let (c, r, found) = counted(&tally, || t.find_in_flows(n, &TO_B, 40000, 80));
    assert!(found.is_none());
    check("find_in_flows", n, (c, r), 0, FLOW_WAYS, 0);
    // `Tcp.owed_matches_ends_loop`: rounds below the owed ring's size, no
    // callback a round (the ring is read once).
    t.owed_len = need.owed;
    let (c, r, owed) = counted(&tally, || t.owed_matches_ends(&ends()));
    assert!(!owed);
    check("owed_matches_ends", n, (c, r), 0, 0, 0);
    t.owed_len = 0;
}

#[test]
fn host_loops_read_rows_by_the_bound() {
    run(4);
    run(32);
}
