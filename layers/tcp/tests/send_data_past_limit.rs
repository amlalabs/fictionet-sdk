//! `RowEmitMinimalStep.send_ceiling`'s first half: a segment that moves
//! SND.MAX ends below `seq::LIMIT`, which `RowsInv.slot_wf` keeps as
//! `SND.MAX < LIMIT`. Every SEND entry point (`Conn::send`,
//! `Conn::send_data` behind the host's SEND, `Conn::send_written_urgent`
//! behind `Call::Send`) refuses text with `InsufficientResources` once
//! `SND.UNA + capacity + 4 + CYCLE >= LIMIT`. The `CYCLE` of headroom covers
//! the ISS seat: before the first SYN, SND.UNA is the placeholder `CYCLE`, and
//! the seat moves it up by less than `CYCLE`.
//!
//! The near-limit row is constructed (every lifted send position moved up by
//! the same amount after the handshake; the peer below is hand-written and
//! acknowledges what the row sends); a real run reaches it only after about
//! 2^62 octets sent. The control run without the move stays far below.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp, layout,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

/// `seq::LIMIT` (layers/tcp/src/seq.rs), the lifted sequence ceiling.
const LIMIT: u64 = 4_611_686_018_427_387_904;
/// `seq::CYCLE`, one sequence-number cycle.
const CYCLE: u64 = 4_294_967_296;
/// The send buffer's capacity in `made` (`Config::send_bytes`).
const CAP: u64 = 8192;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const UP: Network = Network::V4 {
    source: A,
    destination: B,
};
const DOWN: Network = Network::V4 {
    source: B,
    destination: A,
};

fn made() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes: 8192,
        runs: 8,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        [7; 32],
    )
    .expect("the arenas fit the layout")
}

fn from_peer(seq: u32, ack: u32, flags: u8, window: u16) -> Vec<u8> {
    let out = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(&DOWN, &out, 0, 0).expect("header fits");
    let mut buf = vec![0u8; hlen];
    assert!(segment::write(&DOWN, &out, &[], hlen, &mut buf));
    buf
}

/// Opens a connection (no options from the peer); returns the host.
fn opened() -> Host {
    let mut a = made();
    let ends = Ends {
        network: UP,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let mut out = vec![0u8; 70_000];
    let (n, _) = a.pull(&mut out, 1).unwrap();
    let syn = segment::decode(&UP, &out[..n]).unwrap();
    let iss = syn.fields.sequence;
    let syn_ack = from_peer(1000, iss.wrapping_add(1), 0x12, 65535);
    let _ = a.take(&DOWN, &syn_ack, Syns::Taken, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    a
}

/// Moves every lifted send position up by `by` (all equal ISS or ISS + 1 right
/// after the handshake). The peer below writes its acknowledgments from the
/// row's own wire values, so it follows.
fn shift(a: &mut Host, by: u64) {
    let inc = &mut a.rows[0].incarnation;
    let lo = inc.send.iss;
    let hi = inc.send.max;
    let near = |v: u64| v >= lo && v <= hi;
    let s = &mut inc.send;
    s.iss += by;
    s.una += by;
    s.next += by;
    s.max += by;
    if near(s.wl2) {
        s.wl2 += by;
    }
    if near(inc.congestion.recover) {
        inc.congestion.recover += by;
    }
    let c = &mut inc.send_cold;
    for v in [
        &mut c.urgent,
        &mut c.rxt,
        &mut c.ep_last_seq,
        &mut c.timer_resent_end,
    ] {
        if near(*v) {
            *v += by;
        }
    }
    if near(inc.karn.seq) {
        inc.karn.seq += by;
    }
}

/// Queues 2000 octets through the host's SEND (`send_data`) and pulls; returns
/// SND.MAX after the pull and whether SEND took the text.
fn run(near_limit: bool) -> (u64, bool) {
    let mut a = opened();
    if near_limit {
        let una = a.rows[0].incarnation.send.una;
        shift(&mut a, LIMIT - 1000 - una);
        assert_eq!(a.rows[0].incarnation.send.una, LIMIT - 1000);
    }
    let taken = a.rows[0].send_data(&[9u8; 2000], false).is_ok();
    let mut out = vec![0u8; 70_000];
    while a.pull(&mut out, 2).is_some() {}
    (a.rows[0].incarnation.send.max, taken)
}

#[test]
fn control_send_stays_far_below_limit() {
    let (max, taken) = run(false);
    assert!(taken);
    assert!(max < LIMIT / 2, "SND.MAX {max}");
}

/// SEND near the ceiling is refused, and SND.MAX stays below `LIMIT`.
#[test]
fn send_data_near_limit_is_refused() {
    let (max, taken) = run(true);
    assert!(!taken, "send_data refuses text near the ceiling");
    assert!(max < LIMIT, "SND.MAX {max} stays below LIMIT {LIMIT}");
}

/// Which SEND entry point a probe uses.
#[derive(Clone, Copy, Debug)]
enum Entry {
    Send,
    SendData,
    SendWritten,
}

/// Calls `entry` with 100 octets on row 0; returns whether it took them.
fn send_via(a: &mut Host, entry: Entry) -> bool {
    let row = &mut a.rows[0];
    match entry {
        Entry::Send => row.send(&[9u8; 100]).is_ok_and(|n| n > 0),
        Entry::SendData => row.send_data(&[9u8; 100], false).is_ok(),
        Entry::SendWritten => row.send_written_urgent(100, false).is_ok(),
    }
}

const ENTRIES: [Entry; 3] = [Entry::Send, Entry::SendData, Entry::SendWritten];

/// Established, SND.UNA moved so that `SND.UNA + capacity + 4` is just below
/// `LIMIT` but less than a `CYCLE` below it: every entry point refuses.
#[test]
fn every_entry_refuses_within_a_cycle_of_limit() {
    for entry in ENTRIES {
        let mut a = opened();
        let una = a.rows[0].incarnation.send.una;
        shift(&mut a, LIMIT - CAP - 5 - una);
        assert!(a.rows[0].incarnation.send.una + CAP + 4 < LIMIT);
        assert!(
            !send_via(&mut a, entry),
            "{entry:?} takes text within a CYCLE of LIMIT"
        );
    }
}

/// Established, far from the ceiling: every entry point takes text.
#[test]
fn every_entry_takes_far_below_limit() {
    for entry in ENTRIES {
        let mut a = opened();
        assert!(send_via(&mut a, entry), "{entry:?} refuses far below LIMIT");
    }
}

/// The seat case: SYN-SENT before the first SYN (ISS still due, SND.UNA the
/// placeholder). With SND.UNA moved to `LIMIT - CYCLE - capacity - 4`, the
/// seat could move it up by almost a `CYCLE` and the queued text would run
/// past `LIMIT`: every entry point refuses.
#[test]
fn every_entry_refuses_before_the_seat_near_limit() {
    for entry in ENTRIES {
        let mut a = made();
        let ends = Ends {
            network: UP,
            local_port: 10000,
            remote_port: 80,
        };
        a.connect(0, ends, 1).unwrap();
        assert_eq!(a.rows[0].incarnation.state, State::SynSent);
        let s = &mut a.rows[0].incarnation.send;
        let by = LIMIT - CYCLE - CAP - 4 - s.una;
        s.iss += by;
        s.una += by;
        s.next += by;
        s.max += by;
        s.wl2 += by;
        assert!(
            !send_via(&mut a, entry),
            "{entry:?} takes text before the seat near LIMIT"
        );
    }
}
