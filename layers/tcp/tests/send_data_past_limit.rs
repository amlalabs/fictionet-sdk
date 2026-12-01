//! Witness for `RowEmitMinimalStep.send_ceiling`'s first half (a segment that
//! moves SND.MAX ends below `seq::LIMIT`, which `RowsInv.slot_wf` keeps as
//! `SND.MAX < LIMIT`). `Conn::send` refuses text once
//! `SND.UNA + capacity + 4 >= LIMIT` (user.rs), but the host's SEND
//! (`Tcp::call` -> `Conn::send_data`, lib.rs) has no such check, so text
//! queued near the ceiling goes past it and SND.MAX reaches `LIMIT`.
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
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

/// `seq::LIMIT` (layers/tcp/src/seq.rs), the lifted sequence ceiling.
const LIMIT: u64 = 4_611_686_018_427_387_904;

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
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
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

/// SEND near the ceiling is taken, and the text goes past `LIMIT`:
/// SND.MAX = LIMIT + 1000 after the pull.
#[test]
fn send_data_near_limit_moves_snd_max_past_limit() {
    let (max, taken) = run(true);
    assert!(taken, "send_data takes the text: it has no LIMIT check");
    assert!(max >= LIMIT, "SND.MAX {max} reaches LIMIT {LIMIT}");
}
