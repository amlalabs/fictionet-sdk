//! The flow table (`Tcp::flows`): which rows a fast-path segment files, and
//! that an entry never takes a segment for a row that is not its
//! connection.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Places, Rows};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_RST, Opens, drain_reports, made_rows, pull, row_send,
};
use crate::{
    Arenas, Arrived, Bound, Config, Conn, Ends, FLOW_NONE, FLOW_WAYS, Memory, NO_RESET, Owed,
    RESETS, Run, State, Syns, Tcp, flow_of, layout, runs_for,
};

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
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), None);
    let got = send(&mut q, 0, b"first", &mut h, 2);
    assert!(all_row(&got, 5), "{got:?}");
    assert_eq!(h.find_filed(&A_TO_B, 10000, 80), Some(5), "not filed");
    let bucket = flow_of(80, 10000);
    assert_eq!(named(&h, bucket, 5), 1);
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
