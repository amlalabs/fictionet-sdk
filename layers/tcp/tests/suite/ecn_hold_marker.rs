//! RFC 3168 section 6.1.2: an ECN-Echo at cwnd <= SMSS holds new data until
//! the retransmission timer expires. The hold is set with reduced_until at the
//! data end, and the data end does not pass it while the hold lasts.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Arenas, Config, Conn, ECE, Ecn, Ends, FAR, Memory, NO_RESET, Owed, RESETS, Run, SYN,
    State, Syns, Tcp, layout, runs_for, wire,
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

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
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
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit")
}

/// A segment from B to A with no options, carrying `text`.
#[allow(clippy::too_many_arguments)]
fn from_b(
    a: &mut Host,
    out: &mut [u8],
    seq: u64,
    ack: u64,
    flags: u8,
    window: u16,
    text: &[u8],
    now: u64,
) {
    let seg = Outgoing {
        source_port: 20000,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let n = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
    out[n..n + text.len()].copy_from_slice(text);
    assert!(segment::write(
        &BA,
        &seg,
        &[],
        n,
        &mut out[..n + text.len()]
    ));
    a.take(&BA, &out[..n + text.len()], Syns::Taken, now);
}

/// A held sender keeps its data end at or below the reduction marker.
fn check_hold(a: &Host, at: &str) {
    let row = &a.rows[0].incarnation;
    if row.ecn.timer_hold {
        let data_end = row.send.max; // no FIN in this run
        let floor = core::cmp::max(data_end, row.send.iss + 1);
        assert!(
            floor <= row.ecn.reduced_until,
            "{at}: held with max(data end, ISS+1) = {floor} > reduced_until = {}",
            row.ecn.reduced_until
        );
    }
}

/// ECN-Echo cuts until cwnd = SMSS; the next ECN-Echo sets the hold
/// (RFC 3168 section 6.1.2: "The sending TCP will then be able to send a new
/// packet only when the retransmit timer expires"). While the hold lasts, the
/// data end stays at or below the marker; the hold clears at the RTO with
/// nothing outstanding.
#[test]
fn ece_hold_keeps_data_end_under_marker_until_expiry() {
    let mut a = host(1 << 16, 22);
    let mut out = vec![0u8; 70000];
    a.connect(
        0,
        Ends {
            network: AB,
            local_port: 10000,
            remote_port: 20000,
        },
        1,
    )
    .unwrap();
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(true);
    crate::common::pull(&mut a, &mut out, 1).expect("SYN");
    let iss = a.rows[0].incarnation.send.iss;
    let peer_iss: u64 = 7_000_000;
    let w: u16 = 60000;
    from_b(
        &mut a,
        &mut out,
        peer_iss,
        iss + 1,
        SYN | ACK | ECE,
        w,
        &[],
        2,
    );
    while crate::common::pull(&mut a, &mut out, 2).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    let mss = a.rows[0].incarnation.congestion.mss;
    let q = peer_iss + 1;

    // Rounds of new data, each acknowledged in full with ECN-Echo.
    let mut now = 3;
    let mut held_at = None;
    for _ in 0..8 {
        let cwnd = a.rows[0].incarnation.congestion.cwnd;
        let data = vec![b'd'; cwnd as usize];
        crate::common::row_send(&mut a, 0, &data).unwrap();
        while crate::common::pull(&mut a, &mut out, now).is_some() {
            check_hold(&a, "send round");
        }
        let max = a.rows[0].incarnation.send.max;
        // A 3 s round trip: the RTO passes the 1 s SWS override timeout.
        now += 3000;
        from_b(&mut a, &mut out, q, max, ACK | ECE, w, &[], now);
        check_hold(&a, "ECE ACK");
        if a.rows[0].incarnation.ecn.timer_hold {
            held_at = Some(now);
            break;
        }
        while crate::common::pull(&mut a, &mut out, now).is_some() {
            check_hold(&a, "after ECE ACK");
        }
        now += 10;
    }
    let held_at = held_at.expect("the hold is set once cwnd reaches SMSS");
    {
        let row = &a.rows[0].incarnation;
        assert!(row.congestion.cwnd <= mss);
        assert_eq!(row.send.una, row.send.max, "nothing outstanding");
        assert_eq!(row.ecn.reduced_until, row.send.max);
    }
    let rto_due = a.rows[0].incarnation.timers.retransmit;
    assert!(rto_due < FAR);

    // New text waits under the hold. Step through every millisecond up to
    // the RTO; the clause holds at every step.
    crate::common::row_send(&mut a, 0, &[b'e'; 100]).unwrap();
    for t in held_at..rto_due {
        assert!(
            a.rows[0].incarnation.ecn.timer_hold,
            "hold persists until RTO"
        );
        while crate::common::pull(&mut a, &mut out, t).is_some() {
            check_hold(&a, "held pull");
        }
        check_hold(&a, "held tick");
    }
    a.fire_timers(rto_due);
    let row = &a.rows[0].incarnation;
    assert!(!row.ecn.timer_hold, "the hold clears at the RTO");
    let data_end = row.send.max;
    assert_eq!(row.ecn.reduced_until, data_end);

    from_b(&mut a, &mut out, q, data_end, ACK | ECE, w, &[], rto_due);
    assert!(
        !a.rows[0].incarnation.ecn.timer_hold,
        "same-window ECE keeps the hold clear"
    );
    crate::common::pull(&mut a, &mut out, rto_due).expect("queued data is eligible after RTO");
    assert_eq!(a.rows[0].incarnation.send.max, data_end + 100);
}
