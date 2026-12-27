//! The row read `TcpLayerTopRowReads.ClosingTwEarly` on native runs: a CLOSING or
//! TIME-WAIT row holds no out-of-order runs (`early.len == 0`). `arrive_fin` clears the
//! runs when it takes the peer's FIN, CLOSING and TIME-WAIT take no text, and the ACK of
//! our FIN moves CLOSING to TIME-WAIT without touching them.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, State, Syns, Tcp,
    layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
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
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 70000];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        if !moved || count > 10_000 {
            return count;
        }
    }
}

/// A (active, port 10000) and B (passive, port 80), established at `now`,
/// both offering Timestamps when `stamps`.
fn pair_at(stamps: bool, now: u64) -> (Host, Host) {
    let mut a = made(1, 65536, 1000);
    let mut b = made(1, 65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, now).unwrap();
    a.rows[0].set_timestamps(stamps);
    b.rows[0].set_timestamps(stamps);
    settle(&mut a, &mut b, now);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].incarnation.agreed.stamps == fictionet_layer_tcp::Stamps::On,
        stamps
    );
    (a, b)
}

fn seg_bytes(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

fn outgoing(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    }
}

fn stamps(value: u32, echo: u32) -> Summary {
    let mut s = Summary::absent();
    s.timestamps = Some(Timestamps { value, echo });
    s
}

fn drain(b: &mut Host, now: u64) -> Vec<segment::Decoded> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(b, &mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("B's own segment decodes"));
    }
    got
}

const F_FIN: u8 = 0x01;
const F_ACK: u8 = 0x10;

fn early_clear_in_closing_and_time_wait(b: &Host) {
    let st = b.rows[0].incarnation.state;
    if matches!(st, State::Closing | State::TimeWait) {
        assert_eq!(b.rows[0].early.len, 0, "a {st:?} row holds runs");
    }
}

/// B holds a run past RCV.NXT, closes (FIN-WAIT-1), and then takes the peer's FIN in
/// order with the run still held: CLOSING, then TIME-WAIT on the ACK of B's FIN.
fn run_case(fin_acked_first: bool, stamps_on: bool) {
    let (_a, mut b) = pair_at(stamps_on, 1);
    let now = 1u64;
    let rn = wire(b.rows[0].incarnation.recv.next);
    let sn = wire(b.rows[0].incarnation.send.next);
    let opts = || {
        if stamps_on {
            stamps(1_000_000, 0)
        } else {
            Summary::absent()
        }
    };
    // A run at RCV.NXT+20.
    let held = seg_bytes(
        &A_TO_B,
        &outgoing(rn.wrapping_add(20), sn, F_ACK, 65535, opts()),
        &[7u8; 5],
    );
    let _ = b.take(&A_TO_B, &held, Syns::Taken, now);
    let _ = drain(&mut b, now);
    assert_eq!(b.rows[0].early.len, 1, "the run is held");
    b.rows[0].close().unwrap();
    let fin = drain(&mut b, now);
    assert!(
        fin.iter().any(|d| d.fields.flags & F_FIN != 0),
        "B sends its FIN"
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let ack = if fin_acked_first {
        let a1 = seg_bytes(
            &A_TO_B,
            &outgoing(rn, sn.wrapping_add(1), F_ACK, 65535, opts()),
            &[],
        );
        let _ = b.take(&A_TO_B, &a1, Syns::Taken, now);
        let _ = drain(&mut b, now);
        assert_eq!(b.rows[0].incarnation.state, State::FinWait2);
        assert_eq!(
            b.rows[0].early.len, 1,
            "the run is still held in FIN-WAIT-2"
        );
        sn.wrapping_add(1)
    } else {
        sn
    };
    // Ten octets at RCV.NXT and the FIN at RCV.NXT+10: in order, the run not reached.
    let f = seg_bytes(
        &A_TO_B,
        &outgoing(rn, ack, F_ACK | F_FIN, 65535, opts()),
        &[3u8; 10],
    );
    let _ = b.take(&A_TO_B, &f, Syns::Taken, now);
    let _ = drain(&mut b, now);
    let st = b.rows[0].incarnation.state;
    assert!(
        matches!(st, State::Closing | State::TimeWait),
        "the FIN is taken: {st:?}"
    );
    early_clear_in_closing_and_time_wait(&b);
    // The peer's segments in CLOSING / TIME-WAIT: text past RCV.NXT, the ACK of our FIN,
    // the FIN again.
    let late = seg_bytes(
        &A_TO_B,
        &outgoing(rn.wrapping_add(30), ack, F_ACK, 65535, opts()),
        &[9u8; 5],
    );
    let _ = b.take(&A_TO_B, &late, Syns::Taken, now);
    let _ = drain(&mut b, now);
    early_clear_in_closing_and_time_wait(&b);
    let a2 = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(11),
            sn.wrapping_add(1),
            F_ACK,
            65535,
            opts(),
        ),
        &[],
    );
    let _ = b.take(&A_TO_B, &a2, Syns::Taken, now);
    let _ = drain(&mut b, now);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    early_clear_in_closing_and_time_wait(&b);
    let again = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(10),
            sn.wrapping_add(1),
            F_ACK | F_FIN,
            65535,
            opts(),
        ),
        &[],
    );
    let _ = b.take(&A_TO_B, &again, Syns::Taken, now);
    let _ = drain(&mut b, now);
    early_clear_in_closing_and_time_wait(&b);
    let late2 = seg_bytes(
        &A_TO_B,
        &outgoing(
            rn.wrapping_add(40),
            sn.wrapping_add(1),
            F_ACK,
            65535,
            opts(),
        ),
        &[4u8; 5],
    );
    let _ = b.take(&A_TO_B, &late2, Syns::Taken, now);
    let _ = drain(&mut b, now);
    early_clear_in_closing_and_time_wait(&b);
}

#[test]
fn closing_row_holds_no_runs() {
    run_case(false, false);
    run_case(false, true);
}

#[test]
fn time_wait_row_holds_no_runs() {
    run_case(true, false);
    run_case(true, true);
}
