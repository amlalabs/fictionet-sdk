//! Regression tests for `tcp-inv-v2` cold-path Rust fixes.
//! Every test in this file fails before its corresponding fix and passes after.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, CYCLE, Config, Conn, Ends, FAR, FIN, MSL_MS, Memory, NO_RESET, Owed,
    RESETS, Reset, Run, SYN, State, Syns, Tcp, layout, wire,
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

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

fn make_host(rows: usize, resets: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: 1024,
        send_bytes: 1024,
        runs: 8,
        resets,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 1600];
    loop {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            break;
        }
    }
}

fn build_seg(
    net: &Network,
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    payload: &[u8],
) -> Vec<u8> {
    let out = Outgoing {
        source_port: src_port,
        destination_port: dst_port,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    let hlen = segment::header_len(net, &out, 0, payload.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + payload.len()];
    buf[hlen..].copy_from_slice(payload);
    assert!(segment::write(net, &out, &[], hlen, &mut buf));
    buf
}

fn establish_pair(a: &mut Host, b: &mut Host, row: usize, a_port: u16, b_port: u16, now: u64) {
    b.listen(row, b_port, Bound::Any).expect("listen");
    a.connect(
        row,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: a_port,
            remote_port: b_port,
        },
        now,
    )
    .expect("connect");
    settle(a, b, now);
    assert_eq!(a.rows[row].state, State::Established);
    assert_eq!(b.rows[row].state, State::Established);
}

/// A1 (p3 G4 + p4 #2/#4): Host-wide monotonic clock prevents cross-row
/// TIME-WAIT early expiry and stale-timestamp prepare misses.
#[test]
fn reg_host_monotonic_clock_time_wait_and_prepare() {
    let mut a = make_host(2, RESETS, 1);
    let mut b = make_host(2, RESETS, 2);
    establish_pair(&mut a, &mut b, 0, 10000, 80, 10);

    // Row 0 on A closes and reaches FIN-WAIT-2 at t = 10.
    a.rows[0].close().expect("close");
    settle(&mut a, &mut b, 10);
    assert_eq!(a.rows[0].state, State::FinWait2);

    // Unrelated activity on host A advances host clock to t = 1000.
    let _ = a.host_call(
        1000,
        TcpHostCall::OpenPassive {
            row: 1,
            local_port: 8080,
            bound: TcpBound::Any,
        },
        &[],
        &mut [],
    );

    // Now B's FIN arrives at A with a backward caller timestamp now = 500.
    // The spec stamps it at max(latest=1000, 500) = 1000, so 2 MSL MUST NOT
    // expire before 1000 + 2 * MSL_MS.
    b.rows[0].close().expect("b close");
    let mut out = vec![0u8; 1600];
    let (len, net) = b.pull(&mut out, 500).expect("b fin");
    let _ = a.take(&net, &out[..len], Syns::Taken, 500);
    assert_eq!(a.rows[0].state, State::TimeWait);
    assert!(
        a.rows[0].timers.time_wait >= 1000 + 2 * MSL_MS,
        "TIME-WAIT deadline {} expired early (expected >= {})",
        a.rows[0].timers.time_wait,
        1000 + 2 * MSL_MS
    );
    // Ticking at 500 + 2 * MSL_MS must NOT close row 0 early.
    a.tick(500 + 2 * MSL_MS);
    assert_eq!(a.rows[0].state, State::TimeWait);
}

/// A2 (p1 #2): `open_active` initializes `congestion.recover == send.iss` (`CYCLE`),
/// not `0` (while keeping `seat_iss` compatible with RFC 6582 / `tcp_tests3` fast retransmit).
#[test]
fn reg_open_active_congestion_recover_at_cycle() {
    let mut c = Conn::closed(
        vec![0; 1024],
        vec![0; 1024],
        vec![Run::EMPTY; 8],
        vec![Run::EMPTY; 8],
    );
    let ends = Ends {
        network: Network::V4 {
            source: A_IP,
            destination: B_IP,
        },
        local_port: 12345,
        remote_port: 80,
    };
    c.open_active(ends, 100).expect("open_active");
    assert_eq!(
        c.congestion.recover, CYCLE,
        "open_active left congestion.recover={} != CYCLE",
        c.congestion.recover
    );
}

/// A4 (p1 #3): `host_open_active` refuses a `State::Listen` row with
/// `InsufficientResources` instead of orphaning the live passive record.
#[test]
fn reg_host_open_active_refuses_listen_row() {
    let mut h = make_host(1, RESETS, 3);
    let mut scratch = [0u8; 16];
    let TcpHostAnswer::Named(ln) = h.host_call(
        10,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
        &[],
        &mut scratch,
    ) else {
        panic!("listen failed");
    };
    let ans = h.host_call(
        20,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(A_IP),
            local_port: 12345,
            remote_address: Address::v4(B_IP),
            remote_port: 80,
        },
        &[],
        &mut scratch,
    );
    assert_eq!(ans, TcpHostAnswer::Refused(TcpError::InsufficientResources));
    assert_eq!(h.rows[0].state, State::Listen);
    assert_eq!(h.rows[0].generation, ln.generation);
}

/// A5 (p2 A1 + p3 G3): `owes` on `Closed` rows strictly equals
/// `!matches!(reset, Reset::None)` across refused calls, `close`, `abort`,
/// `offer_reset`, and fast-path `seq::LIMIT`.
#[test]
fn reg_refused_calls_and_close_row_keep_closed_owes_exact() {
    let mut c = Conn::closed(
        vec![0; 1024],
        vec![0; 1024],
        vec![Run::EMPTY; 8],
        vec![Run::EMPTY; 8],
    );
    assert!(!c.owes);
    // Refused calls on Closed row must NOT set owes = true.
    assert!(c.send_data(b"hi", false).is_err());
    assert!(!c.owes, "refused send_data set owes=true on Closed row");
    assert!(c.send_written_urgent(1, false).is_err());
    assert!(
        !c.owes,
        "refused send_written_urgent set owes=true on Closed row"
    );
    assert!(c.close().is_err());
    assert!(!c.owes, "refused close set owes=true on Closed row");
    assert!(c.abort().is_err());
    assert!(!c.owes, "refused abort set owes=true on Closed row");

    // Closing a Listen row must leave Closed with owes = false.
    c.open_passive(80, Bound::Any).expect("listen");
    c.close().expect("close listen");
    assert_eq!(c.state, State::Closed);
    assert!(!c.owes, "close on Listen left Closed row with owes=true");

    // Aborting an Established row sets Reset::Owed and owes = true;
    // prepare flushing the abort reset clears owes = false on the Closed row.
    let mut a = make_host(1, RESETS, 4);
    let mut b = make_host(1, RESETS, 5);
    establish_pair(&mut a, &mut b, 0, 12000, 80, 10);
    a.rows[0].abort().expect("abort established");
    assert_eq!(a.rows[0].state, State::Closed);
    assert!(matches!(a.rows[0].reset, Reset::Owed { .. }));
    assert!(a.rows[0].owes);
    let _ = a.prepare(20);
    assert_eq!(a.rows[0].state, State::Closed);
    assert_eq!(a.rows[0].reset, Reset::None);
    assert!(
        !a.rows[0].owes,
        "offer_reset left Closed row with owes=true"
    );

    // Fast-path Tcp::take hitting seq::LIMIT must set reports_owed=true and owes=false.
    let mut a2 = make_host(1, RESETS, 6);
    let mut b2 = make_host(1, RESETS, 7);
    establish_pair(&mut a2, &mut b2, 0, 13000, 80, 10);
    a2.rows[0].recv.next = 4_611_686_018_427_387_904 - 2;
    a2.rows[0].recv.edge = a2.rows[0].recv.next + 100;
    a2.rows[0].owes = false;
    a2.reports_owed = false;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let seg = build_seg(
        &peer_net,
        80,
        13000,
        wire(a2.rows[0].recv.next),
        wire(a2.rows[0].send.una),
        ACK,
        1024,
        b"abcd",
    );
    let _ = a2.take(&peer_net, &seg, Syns::Taken, 20);
    assert_eq!(a2.rows[0].state, State::Closed);
    assert!(
        a2.reports_owed,
        "fast-path seq::LIMIT did not set reports_owed"
    );
    assert!(
        !a2.rows[0].owes,
        "fast-path seq::LIMIT left Closed row with owes=true"
    );
}

/// A6 (p2 A2 + p1 #6): `row_would_owe_reset` must NOT drop arriving segments on
/// an Established row just because `timers.ack` (or persist/keep_alive) is due
/// when `self.owed` is full.
#[test]
fn reg_row_would_owe_reset_ignores_ack_persist_keepalive() {
    let mut a = make_host(1, 1, 8);
    let mut b = make_host(1, 1, 9);
    establish_pair(&mut a, &mut b, 0, 14000, 80, 10);

    // Fill A's 1-slot owed-reset ring with an unmatched segment.
    let other_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let stray = build_seg(&other_net, 9999, 9998, 1, 0, SYN, 1024, &[]);
    assert_eq!(
        a.take(&other_net, &stray, Syns::Taken, 20),
        fictionet_layer_tcp::Arrived::Closed
    );
    assert_eq!(a.owed_len, 1);

    // Arm timers.ack at t = 50 on A's Established row (nothing outstanding).
    a.rows[0].set_ack(50);
    assert_eq!(a.rows[0].send.una, a.rows[0].send.max);

    // Send a valid data segment to A at t = 60 (past timers.ack = 50).
    // Fast path is skipped because reached(timers.wake, 60) is true, so it hits
    // take_general -> row_would_owe_reset. It MUST be taken (Arrived::Row(0)),
    // NOT dropped as Arrived::Untaken!
    let data_seg = build_seg(
        &other_net,
        80,
        14000,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"hello",
    );
    let arrived = a.take(&other_net, &data_seg, Syns::Taken, 60);
    assert_eq!(
        arrived,
        fictionet_layer_tcp::Arrived::Row(0),
        "Established data segment dropped as Untaken because timers.ack was due"
    );
    assert_eq!(a.rows[0].recv.buffer.len, 5);
}

/// A7 (p1 #4): `set_challenge_ack_limit` clamps `challenge.count <= limit`.
#[test]
fn reg_set_challenge_ack_limit_clamps_count() {
    let mut c = Conn::closed(
        vec![0; 1024],
        vec![0; 1024],
        vec![Run::EMPTY; 8],
        vec![Run::EMPTY; 8],
    );
    c.challenge.count = 50;
    c.set_challenge_ack_limit(10);
    assert_eq!(c.challenge.limit, 10);
    assert!(
        c.challenge.count <= c.challenge.limit,
        "challenge.count {} > limit {}",
        c.challenge.count,
        c.challenge.limit
    );
}

/// A8 (p2 msg #73): `assemble::reached` pops ALL covered out-of-order runs on a
/// coalesced arrival, and `take_text`/`hold_early` preserve first-received octets.
#[test]
fn reg_assemble_reached_multi_run_and_preserve_first_octets() {
    let mut a = make_host(1, RESETS, 10);
    let mut b = make_host(1, RESETS, 11);
    establish_pair(&mut a, &mut b, 0, 15000, 80, 10);

    let base = a.rows[0].recv.next;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // Out-of-order run 1: [base + 10, base + 20) = "AAAAAAAAAA"
    let seg1 = build_seg(
        &peer_net,
        80,
        15000,
        wire(base + 10),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"AAAAAAAAAA",
    );
    let _ = a.take(&peer_net, &seg1, Syns::Taken, 20);
    // Out-of-order run 2: [base + 30, base + 40) = "CCCCCCCCCC"
    let seg2 = build_seg(
        &peer_net,
        80,
        15000,
        wire(base + 30),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"CCCCCCCCCC",
    );
    let _ = a.take(&peer_net, &seg2, Syns::Taken, 20);
    assert_eq!(a.rows[0].recv.early.len, 2);

    // Coalesced segment [base, base + 35) spanning BOTH runs, with different
    // payload bytes in the overlap [10..20) and [30..35).
    let seg3 = build_seg(
        &peer_net,
        80,
        15000,
        wire(base),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"0123456789BBBBBBBBBBddddddddddEEEEE",
    );
    let _ = a.take(&peer_net, &seg3, Syns::Taken, 30);

    // Both early runs MUST be popped, recv.next MUST reach base + 40, and
    // first-received octets in [10..20) ("A"s) and [30..40) ("C"s) MUST be preserved.
    assert_eq!(a.rows[0].recv.early.len, 0, "second early run left behind");
    assert_eq!(a.rows[0].recv.next, base + 40);
    let mut got = vec![0u8; 40];
    a.rows[0].recv.buffer.read_at(0, &mut got);
    assert_eq!(&got, b"0123456789AAAAAAAAAAddddddddddCCCCCCCCCC");
}

/// A9 (p2 #7 + Claude condition #6): Timer arming near `u64::MAX` must never
/// silently disarm `timers.ack` by aliasing `FAR` or report `wake == FAR` on
/// unfinished `TIME-WAIT`.
#[test]
fn reg_u64_max_timer_saturation_no_far_alias() {
    let mut a = make_host(1, RESETS, 12);
    let mut b = make_host(1, RESETS, 13);
    establish_pair(&mut a, &mut b, 0, 16000, 80, 10);

    a.rows[0].ack_delay_ms = 200;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // Case 1: arrival at now = FAR - 10 with ack_delay_ms = 200.
    // timers.ack must NOT alias FAR; earliest() must be < FAR.
    let seg1 = build_seg(
        &peer_net,
        80,
        16000,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"x",
    );
    let _ = a.take(&peer_net, &seg1, Syns::Taken, FAR - 10);
    assert!(
        a.rows[0].ack_owed || a.rows[0].timers.ack < FAR,
        "timers.ack aliased FAR at now = FAR - 10"
    );
    assert!(
        a.earliest() < FAR,
        "earliest() returned FAR with pending delayed ACK"
    );

    // Drain that ACK, then test Case 2: arrival at now = FAR - 1.
    let mut out = vec![0u8; 1600];
    let _ = a.pull(&mut out, FAR - 1);
    let seg2 = build_seg(
        &peer_net,
        80,
        16000,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        b"y",
    );
    let _ = a.take(&peer_net, &seg2, Syns::Taken, FAR - 1);
    assert!(
        a.rows[0].ack_owed,
        "arrival at FAR - 1 did not set ack_owed=true"
    );
    assert_eq!(a.earliest(), 0);

    // Case 3: TIME-WAIT entered at now = FAR - 100 must NOT report wake == FAR.
    let mut c_host = make_host(1, RESETS, 14);
    let mut d_host = make_host(1, RESETS, 15);
    establish_pair(&mut c_host, &mut d_host, 0, 16001, 80, 10);
    c_host.rows[0].close().expect("c close");
    settle(&mut c_host, &mut d_host, 10);
    d_host.rows[0].close().expect("d close");
    let (len, net) = d_host.pull(&mut out, FAR - 100).expect("d fin");
    let _ = c_host.take(&net, &out[..len], Syns::Taken, FAR - 100);
    // Drain the FIN-ACK so only TIME-WAIT remains.
    let _ = c_host.pull(&mut out, FAR - 100);
    assert_eq!(c_host.rows[0].state, State::TimeWait);
    assert!(
        c_host.earliest() < FAR,
        "TIME-WAIT near u64::MAX reported wake == FAR (falsifying w = U64.max -> Finished)"
    );
}

/// A10 (p1 #6): A pre-SYN `SynSent` row (`send.max == send.iss`) must NOT match
/// arriving segments before its initial `<SYN>` has been sent (avoiding
/// processing with dummy `iss = CYCLE + 0` and aligning with `HostForm.stateOf`).
#[test]
fn reg_pre_syn_syn_sent_does_not_accept_before_syn_sent() {
    let mut h = make_host(1, RESETS, 16);
    let _ = h.host_call(
        10,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(A_IP),
            local_port: 17000,
            remote_address: Address::v4(B_IP),
            remote_port: 80,
        },
        &[],
        &mut [],
    );
    assert_eq!(h.rows[0].state, State::SynSent);
    assert_eq!(h.rows[0].send.max, h.rows[0].send.iss);

    // Before prepare/emit sends <SYN>, an incoming <SYN> arrives for that 4-tuple.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let incoming_syn = build_seg(&peer_net, 80, 17000, 5000, 0, SYN, 1024, &[]);
    let arrived = h.take(&peer_net, &incoming_syn, Syns::Taken, 15);
    assert_eq!(
        arrived,
        fictionet_layer_tcp::Arrived::Closed,
        "pre-SYN SynSent row matched arriving SYN before initial SYN was sent"
    );
    assert_eq!(h.rows[0].state, State::SynSent);
    assert_eq!(h.rows[0].send.iss, CYCLE);
    // Silence unused imports if any feature toggles.
    let _ = (FIN, Timestamps { value: 0, echo: 0 });
}

/// F1 (difftest, RFC 9293 §3.7.1 MUST-16): When a segment carries SACK blocks,
/// `plan` / `sendable_unsent` MUST subtract the SACK option bytes from the
/// per-segment text cap so `header_len + text <= IP payload max` (`1480` v4 /
/// `1460` v6, i.e. `tx_max_len`).
#[test]
fn reg_f1_sack_options_subtracted_from_segment_mss() {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes: 8192,
        runs: 8,
        resets: RESETS,
    };
    let make_big = |seed: u32| -> Host {
        let need = layout(&config);
        let rows_vec = (0..need.rows)
            .map(|_| {
                Conn::closed(
                    vec![0; need.receive_bytes],
                    vec![0; need.send_bytes],
                    vec![Run::EMPTY; need.runs],
                    vec![Run::EMPTY; need.runs],
                )
            })
            .collect();
        let mut key = [0u8; 32];
        key[..4].copy_from_slice(&seed.to_le_bytes());
        Tcp::new(
            &config,
            Arenas {
                rows: rows_vec,
                owed: vec![NO_RESET; need.owed],
            },
            key,
        )
        .expect("arenas fit")
    };

    let mut a = make_big(21);
    let mut b = make_big(22);
    establish_pair(&mut a, &mut b, 0, 18000, 80, 100);
    assert_eq!(a.rows[0].state, State::Established);
    assert_eq!(a.rows[0].agreed.send_mss, 1460); // v4 without TS

    // Deliver an out-of-order segment from B to A so A holds a SACK block.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ooo_seq = wire(a.rows[0].recv.next + 100);
    let ooo_ack = wire(a.rows[0].send.una);
    let ooo_seg = build_seg(
        &peer_net,
        80,
        18000,
        ooo_seq,
        ooo_ack,
        ACK,
        8192,
        &[0xAB; 50],
    );
    let _ = a.take(&peer_net, &ooo_seg, Syns::Taken, 110);
    assert_eq!(a.rows[0].recv.early.len, 1);

    // Queue a full MSS+ of outbound data on A so A piggybacks data + SACK block.
    let data = vec![0x55u8; 3000];
    a.rows[0].send(&data).expect("send");

    // Prepare the outgoing segment; total wire length must fit IPv4 MTU (1480).
    let hd = a.prepare(115).expect("prepared data+SACK segment");
    assert!(
        hd.len <= 1480,
        "F1: data segment with SACK block exceeded IPv4 MTU payload (got {} > 1480)",
        hd.len
    );
    assert!(
        hd.len <= a.rows[0].tx_max_len,
        "F1: data segment with SACK block exceeded tx_max_len ({} > {})",
        hd.len,
        a.rows[0].tx_max_len
    );

    // Also test with Timestamps enabled (header 32 + 8*1 SACK = 40, send_mss 1448).
    let mut a2 = make_big(23);
    let mut b2 = make_big(24);
    b2.listen(0, 80, Bound::Any).expect("listen");
    a2.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 18001,
            remote_port: 80,
        },
        200,
    )
    .expect("connect");
    a2.rows[0].set_timestamps(true);
    b2.rows[0].set_timestamps(true);
    settle(&mut a2, &mut b2, 200);
    assert_eq!(a2.rows[0].state, State::Established);
    assert_eq!(a2.rows[0].agreed.send_mss, 1448); // v4 1460 - 12 TS
    let ooo_seq2 = wire(a2.rows[0].recv.next + 100);
    let ooo_ack2 = wire(a2.rows[0].send.una);
    let ooo_out2 = Outgoing {
        source_port: 80,
        destination_port: 18001,
        sequence: ooo_seq2,
        acknowledgment: ooo_ack2,
        flags: ACK,
        window: 8192,
        urgent: 0,
        options: Summary {
            timestamps: Some(Timestamps {
                value: 205,
                echo: 200,
            }),
            ..Summary::absent()
        },
    };
    let hlen2 = segment::header_len(&peer_net, &ooo_out2, 0, 50).expect("hdr");
    let mut ooo_buf2 = vec![0u8; hlen2 + 50];
    ooo_buf2[hlen2..].fill(0xCD);
    assert!(segment::write(
        &peer_net,
        &ooo_out2,
        &[],
        hlen2,
        &mut ooo_buf2
    ));
    let _ = a2.take(&peer_net, &ooo_buf2, Syns::Taken, 210);
    assert_eq!(a2.rows[0].recv.early.len, 1);
    a2.rows[0].send(&data).expect("send");
    let hd2 = a2.prepare(215).expect("prepared TS+SACK data segment");
    assert!(
        hd2.len <= 1480,
        "F1 (TS): data segment with SACK block exceeded IPv4 MTU payload (got {} > 1480)",
        hd2.len
    );
}

/// P2 (#86): `congestion::duplicate_ack`, `cubic_duplicate_ack`, `open_ack`,
/// and `recovery_ack` must saturate rather than panic on `u64::MAX` overflow.
#[test]
fn reg_congestion_u64_max_no_overflow() {
    use fictionet_layer_tcp::{Algorithm, Recovery, Repair};
    let mut a = make_host(1, RESETS, 31);
    let mut b = make_host(1, RESETS, 32);
    establish_pair(&mut a, &mut b, 0, 19000, 80, 100);
    a.rows[0].send(&[0x42; 500]).expect("send");
    let mut out = vec![0u8; 1600];
    let _ = a.pull(&mut out, 105).expect("data sent");
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // 1. Reno duplicate_acks == u64::MAX receiving another duplicate ACK.
    a.rows[0].congestion.duplicate_acks = u64::MAX;
    let dup = build_seg(
        &peer_net,
        80,
        19000,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        1024,
        &[],
    );
    let _ = a.take(&peer_net, &dup, Syns::Taken, 110);
    assert_eq!(a.rows[0].congestion.duplicate_acks, u64::MAX);

    // 2. CUBIC duplicate_acks == u64::MAX receiving another duplicate ACK.
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    a.rows[0].congestion.duplicate_acks = u64::MAX;
    let _ = a.take(&peer_net, &dup, Syns::Taken, 112);
    assert_eq!(a.rows[0].congestion.duplicate_acks, u64::MAX);

    // 3. Reno Fast recovery cwnd near u64::MAX receiving a duplicate ACK.
    a.rows[0].set_congestion_control(Algorithm::Reno);
    a.rows[0].congestion.recovery = Recovery::Fast;
    a.rows[0].congestion.repair = Repair::Partial;
    a.rows[0].congestion.cwnd = u64::MAX - 10;
    a.rows[0].congestion.recover = a.rows[0].send.max;
    let _ = a.take(&peer_net, &dup, Syns::Taken, 114);
    assert_eq!(a.rows[0].congestion.cwnd, u64::MAX);

    // 3b. Reno SACK fast recovery with ssthresh near u64::MAX (sack_window).
    a.rows[0].congestion.repair = Repair::Sack;
    a.rows[0].congestion.ssthresh = u64::MAX - 10;
    let _ = a.take(&peer_net, &dup, Syns::Taken, 115);
    assert!(a.rows[0].congestion.cwnd >= u64::MAX - 10);

    // 4. Reno open_ack cwnd near u64::MAX receiving a new ACK.
    a.rows[0].congestion.recovery = Recovery::None;
    a.rows[0].congestion.cwnd = u64::MAX - 10;
    a.rows[0].congestion.ssthresh = u64::MAX;
    let ack_new = build_seg(
        &peer_net,
        80,
        19000,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una + 100),
        ACK,
        1024,
        &[],
    );
    let _ = a.take(&peer_net, &ack_new, Syns::Taken, 116);
    assert_eq!(a.rows[0].congestion.cwnd, u64::MAX);
}

/// #91 item 2: `Tcp::report` MUST ignore ICMP errors whose `protocol != 6`,
/// whose outer IP version disagrees with the quoted header's IP version, or
/// whose ICMP bytes are shorter than 2 octets.
#[test]
fn reg_icmp_report_guards() {
    use fictionet_interface_datagrams::{Errored, Specific};

    let mut a = make_host(1, RESETS, 31);
    let mut b = make_host(1, RESETS, 32);
    establish_pair(&mut a, &mut b, 0, 20000, 80, 100);
    a.rows[0].send(b"hello").expect("send");
    let mut out = vec![0u8; 1600];
    let _ = a.pull(&mut out, 105).expect("data sent");
    let seq_sent = wire(a.rows[0].send.una);

    // Helper: build an ICMP error packet with outer IPv4 (20B) or IPv6 (40B),
    // 8B ICMP header (type=3, code=1 = Host Unreachable), 20B quoted IPv4 header
    // (A_IP -> B_IP), and 8B quoted TCP header (20000 -> 80, seq = seq_sent).
    let make_pkt = |outer_v6: bool| -> (Vec<u8>, u32, u32, u32) {
        let mut p = Vec::new();
        let start = if outer_v6 {
            let mut h = vec![0u8; 40];
            h[0] = 0x60; // IPv6 version
            p.extend_from_slice(&h);
            40u32
        } else {
            let mut h = vec![0u8; 20];
            h[0] = 0x45; // IPv4 version
            h[12..16].copy_from_slice(&B_IP.to_be_bytes());
            h[16..20].copy_from_slice(&A_IP.to_be_bytes());
            p.extend_from_slice(&h);
            20u32
        };
        // 8B ICMPv4 Dest Unreachable (type=3, code=1)
        p.extend_from_slice(&[3, 1, 0, 0, 0, 0, 0, 0]);
        // 20B quoted IPv4 header (src=A_IP, dst=B_IP, proto=6)
        let mut qip = vec![0u8; 20];
        qip[0] = 0x45;
        qip[9] = 6;
        qip[12..16].copy_from_slice(&A_IP.to_be_bytes());
        qip[16..20].copy_from_slice(&B_IP.to_be_bytes());
        p.extend_from_slice(&qip);
        let upper = start + 8 + 20;
        // 8B quoted TCP header: src_port=20000, dst_port=80, seq=seq_sent
        p.extend_from_slice(&20000u16.to_be_bytes());
        p.extend_from_slice(&80u16.to_be_bytes());
        p.extend_from_slice(&seq_sent.to_be_bytes());
        let end = p.len() as u32;
        (p, start, upper, end)
    };

    // 1. Wrong protocol (UDP = 17): MUST be ignored.
    let (p1, s1, u1, e1) = make_pkt(false);
    a.report(Errored {
        packet: &p1[..],
        start: s1,
        upper: u1,
        end: e1,
        protocol: 17,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    assert!(
        !a.reports_owed && !a.rows[0].reports.pending,
        "non-TCP ICMP (protocol=17) recorded a report on a TCP connection"
    );

    // 2. Outer IPv6 with quoted IPv4 header: MUST be ignored.
    let (p2, s2, u2, e2) = make_pkt(true);
    a.report(Errored {
        packet: &p2[..],
        start: s2,
        upper: u2,
        end: e2,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    assert!(
        !a.reports_owed && !a.rows[0].reports.pending,
        "outer-IPv6 / quoted-IPv4 ICMP recorded a report on an IPv4 TCP connection"
    );

    // 3. Valid TCP IPv4 ICMP error: MUST be accepted and mark report pending.
    a.report(Errored {
        packet: &p1[..],
        start: s1,
        upper: u1,
        end: e1,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    assert!(
        a.reports_owed && a.rows[0].reports.pending,
        "valid TCP IPv4 ICMP error did not record a pending report"
    );
}

/// v2.1 item 2a: Reusing a closed slot via `open_active` or `open_passive`
/// MUST reset all per-connection settings to `Conn::closed` defaults, while
/// `accept_syn` MUST inherit listener settings into `SynReceived`.
#[test]
fn reg_slot_reuse_resets_settings_and_accept_syn_inherits() {
    use fictionet_layer_tcp::{
        Algorithm, ChallengeLimit, Ecn, Idle, Nagle, ReportSwitch, RetransLimits,
    };

    let mut a = make_host(1, RESETS, 41);
    let mut b = make_host(1, RESETS, 42);
    establish_pair(&mut a, &mut b, 0, 21000, 80, 100);

    // Mutate every per-connection setting away from its Conn::closed default.
    {
        let r = &mut a.rows[0];
        r.set_nagle(false);
        r.set_reports(false);
        r.set_tos(0x28);
        assert!(r.set_hop_limit(Some(42)));
        r.set_keep_alive(5_000);
        r.set_user_timeout(10_000);
        r.set_r1(1_234);
        r.set_r2(9_876);
        r.ack_delay_ms = 75;
        r.set_challenge_ack_limit(7);
        r.challenge.count = 3;
        r.set_timestamps(true);
        r.set_ecn(true);
        r.set_congestion_control(Algorithm::Cubic);
    }

    // Abort and flush the abort reset so slot 0 is closed and reusable.
    a.rows[0].abort().expect("abort");
    let mut out = vec![0u8; 1600];
    let _ = a.pull(&mut out, 110);
    assert_eq!(a.rows[0].state, State::Closed);

    // 1. Reuse slot 0 via open_active: every setting must reset to defaults.
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 21001,
            remote_port: 80,
        },
        120,
    )
    .expect("re-open active");
    let r = &a.rows[0];
    assert_eq!(r.nagle, Nagle::On, "nagle leaked across open_active");
    assert_eq!(
        r.reports.enabled,
        ReportSwitch::On,
        "reports.enabled leaked across open_active"
    );
    assert_eq!(r.tos, 0, "tos leaked across open_active");
    assert_eq!(r.hop_limit, None, "hop_limit leaked across open_active");
    assert_eq!(
        r.keep_alive_ms, FAR,
        "keep_alive_ms leaked across open_active"
    );
    assert_eq!(
        r.user_timeout_ms, FAR,
        "user_timeout_ms leaked across open_active"
    );
    assert_eq!(r.idle, Idle::Off, "idle leaked across open_active");
    assert_eq!(
        r.keep_alive_at, FAR,
        "keep_alive_at leaked across open_active"
    );
    assert_eq!(
        r.user_timeout_at, FAR,
        "user_timeout_at leaked across open_active"
    );
    assert_eq!(
        r.retrans.r1_ms,
        RetransLimits::DEFAULT.r1_ms,
        "r1_ms leaked across open_active"
    );
    assert_eq!(
        r.retrans.r2_ms,
        RetransLimits::DEFAULT.r2_ms,
        "r2_ms leaked across open_active"
    );
    assert_eq!(r.ack_delay_ms, 0, "ack_delay_ms leaked across open_active");
    assert_eq!(
        r.challenge,
        ChallengeLimit::DEFAULT,
        "challenge leaked across open_active"
    );
    assert!(
        !r.offer_timestamps,
        "offer_timestamps leaked across open_active"
    );
    assert_eq!(r.ecn.enabled, Ecn::Off, "ecn leaked across open_active");
    assert_eq!(
        r.cc.algorithm,
        Algorithm::Reno,
        "cc.algorithm leaked across open_active"
    );
    assert_eq!(r.cold_mask, 0, "cold_mask leaked across open_active");

    // Mutate settings again, abort, then reuse slot 0 via open_passive.
    a.rows[0].set_tos(0x40);
    a.rows[0].set_nagle(false);
    a.rows[0].set_keep_alive(4_000);
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    a.rows[0].abort().expect("abort 2");
    let _ = a.pull(&mut out, 130);

    a.listen(0, 8080, Bound::Any).expect("re-open passive");
    let r = &a.rows[0];
    assert_eq!(r.nagle, Nagle::On, "nagle leaked across open_passive");
    assert_eq!(r.tos, 0, "tos leaked across open_passive");
    assert_eq!(
        r.keep_alive_ms, FAR,
        "keep_alive_ms leaked across open_passive"
    );
    assert_eq!(r.idle, Idle::Off, "idle leaked across open_passive");
    assert!(
        !r.offer_timestamps,
        "offer_timestamps leaked across open_passive"
    );
    assert_eq!(r.ecn.enabled, Ecn::Off, "ecn leaked across open_passive");
    assert_eq!(
        r.cc.algorithm,
        Algorithm::Reno,
        "cc.algorithm leaked across open_passive"
    );
    assert_eq!(r.cold_mask, 0, "cold_mask leaked across open_passive");

    // 2. Listener settings MUST inherit through accept_syn into SynReceived.
    a.rows[0].set_tos(0x18);
    a.rows[0].set_nagle(false);
    a.rows[0].set_keep_alive(7_000);
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&peer_net, 22000, 8080, 1234, 0, SYN, 1024, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, 140),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].state, State::SynReceived);
    assert_eq!(a.rows[0].tos, 0x18, "accept_syn lost listener tos");
    assert_eq!(
        a.rows[0].nagle,
        Nagle::Off,
        "accept_syn lost listener nagle"
    );
    assert_eq!(
        a.rows[0].keep_alive_ms, 7_000,
        "accept_syn lost listener keep_alive_ms"
    );
    assert!(
        a.rows[0].offer_timestamps,
        "accept_syn lost listener offer_timestamps"
    );
    assert_eq!(
        a.rows[0].ecn.enabled,
        Ecn::On,
        "accept_syn lost listener ecn"
    );
    assert_eq!(
        a.rows[0].cc.algorithm,
        Algorithm::Cubic,
        "accept_syn lost listener cc.algorithm"
    );
}

/// v2.1 item 2b: Reusing a closed slot via `open_active` MUST reset
/// `recv.irs = CYCLE` so `recv.irs <= recv.next` holds when the previous
/// incarnation had `recv.irs > CYCLE`.
#[test]
fn reg_slot_reuse_open_active_resets_recv_irs_to_cycle() {
    let mut a = make_host(1, RESETS, 43);
    let mut b = make_host(1, RESETS, 44);
    establish_pair(&mut a, &mut b, 0, 21100, 80, 100);
    // Peer's ISN is non-zero (seeded), or force recv.irs strictly above CYCLE.
    if a.rows[0].recv.irs == CYCLE {
        a.rows[0].recv.irs = CYCLE + 5000;
    }
    assert!(a.rows[0].recv.irs > CYCLE);

    a.rows[0].abort().expect("abort");
    let mut out = vec![0u8; 1600];
    let _ = a.pull(&mut out, 110);
    assert_eq!(a.rows[0].state, State::Closed);

    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 21101,
            remote_port: 80,
        },
        120,
    )
    .expect("re-open active");
    assert_eq!(
        a.rows[0].recv.irs, CYCLE,
        "open_active left stale recv.irs={} > recv.next={} (CYCLE)",
        a.rows[0].recv.irs, a.rows[0].recv.next
    );
    assert!(a.rows[0].recv.irs <= a.rows[0].recv.next);
}

/// v2.1 item 6: `update_window_scaled` MUST use RFC 9293 §3.10.7.4 32-bit
/// serial comparisons (`lt32`/`le32`) rather than lifted 64-bit `<`/`<=`,
/// matching `TcpProtoSpec.sndStep` even across > 2 GiB gaps.
#[test]
fn reg_update_window_scaled_32bit_wrap_matches_rfc() {
    let mut a = make_host(1, RESETS, 45);
    let mut b = make_host(1, RESETS, 46);
    establish_pair(&mut a, &mut b, 0, 21200, 80, 100);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // Case 1: wl1 and recv.next are > 2^31 apart (HALF + 1000).
    // 64-bit `wl1 < position` was true, whereas 32-bit `lt32(wire(wl1), wire(pos))`
    // is false (`(pos - wl1) mod 2^32 = 0x8000_03e8 >= 0x8000_0000`).
    a.rows[0].send.wl1 = CYCLE + 100;
    a.rows[0].send.window = 2000;
    a.rows[0].recv.next = CYCLE + (1u64 << 31) + 1100;
    a.rows[0].recv.edge = a.rows[0].recv.next + 1024;
    let seg1 = build_seg(
        &peer_net,
        80,
        21200,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        4096,
        b"z",
    );
    assert_eq!(
        a.take(&peer_net, &seg1, Syns::Taken, 110),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(
        a.rows[0].send.window, 2000,
        "update_window_scaled used 64-bit < instead of 32-bit lt32 across > 2 GiB gap"
    );

    // Case 2: wl1 == position (mod 2^32) with wl2 and ack > 2^31 apart.
    // 64-bit `wl2 <= ack` was true, whereas 32-bit `le32(wire(wl2), wire(ack))` is false.
    a.rows[0].send.wl1 = a.rows[0].recv.next;
    a.rows[0].send.wl2 = CYCLE + 100;
    a.rows[0].send.una = CYCLE + (1u64 << 31) + 1100;
    a.rows[0].send.next = a.rows[0].send.una;
    a.rows[0].send.max = a.rows[0].send.una;
    a.rows[0].send.window = 3000;
    let seg2 = build_seg(
        &peer_net,
        80,
        21200,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        5120,
        b"w",
    );
    assert_eq!(
        a.take(&peer_net, &seg2, Syns::Taken, 120),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(
        a.rows[0].send.window, 3000,
        "update_window_scaled used 64-bit <= instead of 32-bit le32 on wl2 tie-break"
    );
}

/// RFC 9293 §3.10.4 + §3.10.7.4 Fifth Check (SYN-RECEIVED):
/// Calling `CLOSE` in `SynReceived` with no pending text queues the FIN,
/// stays in `SynReceived` until the FIN is actually emitted on the wire
/// (so an unacceptable ACK arriving before emission still triggers `<RST>`),
/// and then emits `<FIN,ACK>` and transitions atomically to `FinWait1`.
#[test]
fn reg_syn_received_close_stays_until_fin_sent_and_rsts_bad_ack() {
    let mut a = make_host(2, 4, 1);
    let local_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // 1. Passive OPEN -> accept SYN -> emit SYN,ACK.
    a.listen(0, 8080, Bound::Any).unwrap();
    let syn = build_seg(&peer_net, 22222, 8080, 5000, 0, SYN, 4096, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, 110),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    let mut buf = [0u8; 256];
    let (_n, out_net) = a.pull(&mut buf, 110).expect("must emit SYN,ACK");
    assert_eq!(out_net, local_net);
    assert_eq!(a.rows[0].state, State::SynReceived);
    let iss = wire(a.rows[0].send.iss);

    // 2. Application calls CLOSE in SynReceived with no pending text.
    a.rows[0]
        .close()
        .expect("close in SynReceived must succeed");
    assert_eq!(
        a.rows[0].state,
        State::SynReceived,
        "must stay in SynReceived until FIN is emitted on the wire"
    );

    // 3. Before FIN is emitted, an unacceptable ACK (ACK = ISS, not advancing SND.UNA)
    //    MUST trigger <RST> per RFC 9293 §3.10.7.4 Fifth Check SYN-RECEIVED.
    let bad_ack = build_seg(&peer_net, 22222, 8080, 5001, iss, ACK, 4096, &[]);
    assert_eq!(
        a.take(&peer_net, &bad_ack, Syns::Taken, 125),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert!(
        a.owed_len > 0,
        "bad ACK in SynReceived after queued CLOSE must queue a <RST>"
    );
    let (rst_len, _) = a.pull(&mut buf, 125).expect("must emit owed <RST>");
    let rst_dec = segment::decode(&local_net, &buf[..rst_len]).expect("malformed RST");
    assert_ne!(
        rst_dec.fields.flags & fictionet_layer_tcp::RST,
        0,
        "expected <RST> reply"
    );
    assert_eq!(rst_dec.fields.sequence, iss, "RST seq must equal SEG.ACK");

    // 4. Next pull emits <FIN,ACK> and transitions atomically to FinWait1.
    let (fin_len, _) = a.pull(&mut buf, 130).expect("must emit queued <FIN,ACK>");
    let fin_dec = segment::decode(&local_net, &buf[..fin_len]).expect("malformed FIN");
    assert_ne!(fin_dec.fields.flags & FIN, 0, "expected <FIN> bit set");
    assert_eq!(
        a.rows[0].state,
        State::FinWait1,
        "must transition to FinWait1 once FIN is emitted"
    );
}

/// RFC 9293 §3.6.1 MAY-2: TIME-WAIT reopen MUST reject `SYN|FIN` segments
/// (accepting only pure initial `<SYN>` without `ACK`, `RST`, or `FIN`).
#[test]
fn reg_time_wait_reopen_rejects_syn_fin() {
    let mut a = make_host(2, 4, 1);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    a.listen(0, 8080, Bound::Any).unwrap();
    let syn = build_seg(&peer_net, 22223, 8080, 5000, 0, SYN, 4096, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, 100),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 100).unwrap();
    a.rows[0].state = State::TimeWait;
    a.rows[0].timers.time_wait = 100 + 2 * MSL_MS;
    a.rows[0].timers.settle();

    // A SYN|FIN with strictly greater seq MUST NOT reopen TIME-WAIT.
    let syn_fin = build_seg(&peer_net, 22223, 8080, 6000, 0, SYN | FIN, 4096, &[]);
    let _ = a.take(&peer_net, &syn_fin, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].state,
        State::TimeWait,
        "SYN|FIN must not reopen a TIME-WAIT connection"
    );
}

/// RFC 9293 §3.10.5 (`ABORT` in `SYN-RECEIVED` before `<SYN,ACK>` is sent):
/// if `prepare` seated an ISN (`send.iss == send.max > CYCLE`) but `<SYN,ACK>`
/// was not yet emitted, `ABORT` must queue `<SEQ=0><CTL=RST>` (matching
/// `sndState.nxt = 0` when `ourSyns = []`), not `<SEQ=iss><CTL=RST>`.
#[test]
fn reg_syn_received_abort_before_syn_ack_sends_seq_zero() {
    let mut a = make_host(2, 4, 1);
    let local_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    a.listen(0, 8080, Bound::Any).unwrap();
    let syn = build_seg(&peer_net, 22224, 8080, 5000, 0, SYN, 4096, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, 100),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].state, State::SynReceived);

    // Prepare seats a non-zero ISN in send.iss/send.max without emitting <SYN,ACK>.
    assert!(a.prepare(105).is_some());
    assert_eq!(a.rows[0].send.max, a.rows[0].send.iss);
    assert_ne!(wire(a.rows[0].send.iss), 0, "expected non-zero seated ISN");

    // ABORT before <SYN,ACK> is emitted must queue <SEQ=0><CTL=RST>.
    a.rows[0].abort().unwrap();
    let mut buf = [0u8; 256];
    let (rst_len, _) = a.pull(&mut buf, 106).expect("must emit abort <RST>");
    let rst_dec = segment::decode(&local_net, &buf[..rst_len]).expect("malformed RST");
    assert_ne!(
        rst_dec.fields.flags & fictionet_layer_tcp::RST,
        0,
        "expected <RST> flag"
    );
    assert_eq!(
        rst_dec.fields.sequence, 0,
        "ABORT before <SYN,ACK> emitted must send <SEQ=0><CTL=RST>"
    );
}

/// Closing an Established connection with keep-alive enabled and no user
/// timeout must disarm `timers.idle` (`FAR`), since `FinWait1` is not eligible
/// for keep-alive probes (`NotBeforeInv.idle_positive_and_eligible`).
#[test]
fn reg_established_close_disarms_keepalive_idle_timer() {
    let mut a = make_host(1, RESETS, 20);
    let mut b = make_host(1, RESETS, 21);
    establish_pair(&mut a, &mut b, 0, 18000, 80, 100);

    a.rows[0].set_keep_alive(5_000);
    assert_eq!(a.rows[0].state, State::Established);
    assert_ne!(a.rows[0].keep_alive_at, FAR);
    assert_ne!(a.rows[0].timers.idle, FAR);

    a.rows[0].close().expect("established close");
    assert_eq!(a.rows[0].state, State::FinWait1);
    assert_eq!(
        a.rows[0].keep_alive_at, FAR,
        "keep_alive_at must be disarmed in FinWait1"
    );
    assert_eq!(
        a.rows[0].timers.idle, FAR,
        "timers.idle must be disarmed in FinWait1 when no user timeout is set"
    );
}

/// `memory::buffers_fit` must reject rows whose receive buffer capacity has a
/// different RFC 7323 window-scale shift than `layout.receive_bytes` (so every
/// row agrees on the host-wide `rcvShiftWanted`).
#[test]
fn reg_buffers_fit_rejects_mismatched_window_scale_shift() {
    let cfg = Config {
        connections: 1,
        receive_bytes: 4096,
        send_bytes: 4096,
        runs: 4,
        resets: 4,
    };
    let lay = layout(&cfg);
    // 4096 has shift 0; 131072 has shift 1 -> Tcp::new must reject it.
    let row = Conn::closed(
        vec![0u8; 131_072],
        vec![0u8; lay.send_bytes],
        vec![Run::EMPTY; lay.runs],
        vec![Run::EMPTY; lay.runs],
    );
    let tcp: Option<Host> = Tcp::new(
        &cfg,
        Arenas {
            rows: vec![row],
            owed: vec![NO_RESET; lay.owed],
        },
        [0u8; 32],
    );
    assert!(
        tcp.is_none(),
        "Tcp::new / buffers_fit must reject rx_cap whose shift_for differs from layout.receive_bytes"
    );
}

/// Calling `TcpHostCall::Abort` on a `TIME-WAIT` row whose 2 MSL deadline has
/// already expired must close the row normally (`ClosedNormally` report) and
/// refuse `ABORT` with `ConnectionDoesNotExist`.
#[test]
fn reg_host_abort_expired_time_wait_closes_normally_and_refuses_abort() {
    let mut a = make_host(1, RESETS, 30);
    let mut b = make_host(1, RESETS, 31);
    establish_pair(&mut a, &mut b, 0, 19000, 80, 100);

    a.rows[0].close().expect("a close");
    settle(&mut a, &mut b, 100);
    b.rows[0].close().expect("b close");
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].state, State::TimeWait);
    let generation = a.rows[0].generation;

    // Call ABORT after 2 * MSL_MS without ticking first.
    let ans = a.host_call(
        100 + 2 * MSL_MS + 50,
        TcpHostCall::Abort {
            name: fictionet_interface_streams::tcp::TcpName { row: 0, generation },
        },
        &[],
        &mut [],
    );
    assert_eq!(
        ans,
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist),
        "expired TIME-WAIT must expire normally and refuse ABORT"
    );
    assert_eq!(a.rows[0].state, State::Closed);
    assert!(a.reports_owed, "ClosedNormally report must be owed");
}

/// Exact `twAnchor == FAR - 2 * MSL_MS` boundary: `timers.time_wait` saturates
/// to `FAR`, yet `now == FAR` must expire `TIME-WAIT` (both via `tick` and via
/// `host_abort`).
#[test]
fn reg_time_wait_exact_far_boundary_expires_at_u64_max() {
    let mut a = make_host(1, RESETS, 32);
    let mut b = make_host(1, RESETS, 33);
    establish_pair(&mut a, &mut b, 0, 19001, 80, 100);

    let anchor = FAR - 2 * MSL_MS;
    a.rows[0].enter_time_wait(anchor);
    assert_eq!(a.rows[0].timers.time_wait, FAR);
    assert!(a.rows[0].reopen.tw_at_far);
    assert!(!a.rows[0].time_wait_due(FAR - 1));
    assert!(a.rows[0].time_wait_due(FAR));

    a.tick(FAR);
    assert_eq!(
        a.rows[0].state,
        State::Closed,
        "TIME-WAIT entered at FAR - 2*MSL_MS must expire at now == FAR"
    );
}

/// When `CLOSE` queued our FIN (`State::FinWait1`, `send.fin = Fin::Queued`,
/// FIN not yet emitted on wire) and the peer's `<FIN>` arrives first, we must
/// enter `State::CloseWait` (so our subsequent FIN enters `LastAck`, not
/// `Closing` -> `TimeWait`).
#[test]
fn reg_fin_wait1_queued_fin_peer_fin_enters_close_wait() {
    let mut a = make_host(1, RESETS, 34);
    let mut b = make_host(1, RESETS, 35);
    establish_pair(&mut a, &mut b, 0, 19002, 80, 100);

    // Local side calls CLOSE (queues FIN, enters FinWait1, does NOT pull yet).
    a.rows[0].close().expect("a close");
    assert_eq!(a.rows[0].state, State::FinWait1);
    assert!(matches!(
        a.rows[0].send.fin,
        fictionet_layer_tcp::Fin::Queued
    ));

    // Peer closes and emits its <FIN> first.
    b.rows[0].close().expect("b close");
    let mut buf = [0u8; 256];
    let (len, net) = b.pull(&mut buf, 110).expect("b fin");
    let _ = a.take(&net, &buf[..len], Syns::Taken, 115);

    assert_eq!(
        a.rows[0].state,
        State::CloseWait,
        "peer FIN arriving before local queued FIN was sent must enter CloseWait"
    );
}

/// After a lower-layer deferral at `deferred_at = 100`, if the host clock
/// later advances (e.g. an arriving segment at `now = 1000` sets `clock = 1000`),
/// `earliest()` must return `0` (not `FAR - 1`) so the deferred row is woken
/// immediately instead of starving past the 500 ms ACK deadline.
#[test]
fn reg_earliest_deferred_returns_zero_when_clock_advances() {
    let mut a = make_host(1, RESETS, 36);
    let mut b = make_host(1, RESETS, 37);
    establish_pair(&mut a, &mut b, 0, 19003, 80, 100);

    // Queue data on a, prepare at t=100, and simulate lower-layer deferral.
    a.rows[0].send(b"hi").expect("send");
    assert!(a.prepare(100).is_some());
    a.deferred(100);
    assert!(a.earliest() > 100);

    // Peer sends data at t=1000 -> advances a's clock past deferred_at=100.
    b.rows[0].send(b"yo").expect("b send");
    let mut buf = [0u8; 256];
    let (len, net) = b.pull(&mut buf, 1000).expect("b data");
    let _ = a.take(&net, &buf[..len], Syns::Taken, 1000);

    assert_eq!(
        a.earliest(),
        0,
        "earliest_deferred must return 0 once host clock advances past deferred_at"
    );
}

/// `#166`: `listen_again` and `close_row` must clear `keep_alive_at` and
/// `user_timeout_at` to `FAR` so `row_would_owe_reset` never sees stale idle
/// deadlines on a LISTEN or CLOSED row.
#[test]
fn reg_listen_again_and_close_row_clear_idle_deadlines() {
    let mut a = make_host(1, RESETS, 38);
    let mut b = make_host(1, RESETS, 39);
    establish_pair(&mut a, &mut b, 0, 19004, 80, 100);

    a.rows[0].set_keep_alive(5_000);
    a.rows[0].set_user_timeout(10_000);
    assert_ne!(a.rows[0].keep_alive_at, FAR);
    a.rows[0].listen_again();
    assert_eq!(a.rows[0].keep_alive_at, FAR);
    assert_eq!(a.rows[0].user_timeout_at, FAR);

    let mut a2 = make_host(1, RESETS, 48);
    let mut b2 = make_host(1, RESETS, 49);
    establish_pair(&mut a2, &mut b2, 0, 19005, 80, 200);
    a2.rows[0].set_keep_alive(5_000);
    a2.rows[0].set_user_timeout(10_000);
    a2.rows[0].close_row();
    assert_eq!(a2.rows[0].keep_alive_at, FAR);
    assert_eq!(a2.rows[0].user_timeout_at, FAR);
}

/// `#165 #2`: User-timeout expiry in `idle_due` must queue
/// `TcpReport::UserTimeout` so `UserTimeoutOk` is satisfied.
#[test]
fn reg_user_timeout_emits_user_timeout_report() {
    use fictionet_core::layer::{Pulled, Takes};
    use fictionet_interface_streams::Notice;
    use fictionet_interface_streams::tcp::TcpReport;

    let mut a = make_host(1, RESETS, 40);
    let mut b = make_host(1, RESETS, 41);
    establish_pair(&mut a, &mut b, 0, 19006, 80, 100);

    a.rows[0].set_user_timeout(500);
    a.rows[0].send(b"unacked").expect("send");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 110).expect("segment sent");

    // Advance past user timeout (110 + 500 = 610) without ACK.
    a.tick(650);
    assert_eq!(a.rows[0].state, State::Closed);
    assert!(a.reports_owed);
    match Takes::pull(&mut a, 650) {
        Pulled::Up(Notice::Report(rr)) => {
            assert_eq!(rr.report, TcpReport::UserTimeout);
        }
        _ => panic!("expected Pulled::Up(Notice::Report(TcpReport::UserTimeout))"),
    }
}

/// `#165 #3`: After at least one unanswered keep-alive probe, both the next
/// keep-alive probe and the keep-alive user-timeout close must wait at least
/// `rto_ms()` past `keep_alive_from` (RFC 9293 §3.8.4 MUST-29).
#[test]
fn reg_keep_alive_repeat_and_timeout_floor_by_rto() {
    let mut a = make_host(1, RESETS, 42);
    let mut b = make_host(1, RESETS, 43);
    establish_pair(&mut a, &mut b, 0, 19007, 80, 100);

    // Very short keep-alive interval (10 ms) < RTO (1000 ms).
    a.rows[0].set_keep_alive(10);
    a.rows[0].set_user_timeout(50);
    let rto = a.rows[0].rto_ms();
    assert!(rto >= 1_000);

    // Trigger first keep-alive probe at t=120.
    a.tick(120);
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 120).expect("first keep-alive probe");
    assert_eq!(a.rows[0].probes_unanswered, 1);
    assert!(
        a.rows[0].keep_alive_at >= 120 + rto,
        "repeat keep-alive must wait at least RTO after previous probe"
    );

    // Trigger second keep-alive probe at t=120+rto.
    let t2 = 120 + rto;
    a.tick(t2);
    let _ = a.pull(&mut buf, t2).expect("second keep-alive probe");
    assert_eq!(a.rows[0].probes_unanswered, 2);
    assert!(
        a.rows[0].user_timeout_at >= t2 + rto,
        "keep-alive user-timeout close must wait at least RTO after last probe"
    );
}

/// `#169`: Reopening from TIME-WAIT must reset per-connection settings to
/// defaults and mark `Opened::Active`; if a RST then restores TIME-WAIT, the
/// original incarnation's settings must be restored cleanly.
#[test]
fn reg_reopen_from_time_wait_resets_and_restores_settings() {
    use fictionet_layer_tcp::{Nagle, Opened};

    let mut a = make_host(1, RESETS, 44);
    let mut b = make_host(1, RESETS, 45);
    establish_pair(&mut a, &mut b, 0, 19008, 80, 100);

    a.rows[0].set_tos(0x28);
    assert!(a.rows[0].set_hop_limit(Some(32)));
    a.rows[0].set_nagle(false);
    a.rows[0].enter_time_wait(200);

    // Peer sends a fresh SYN with sequence number strictly above a.rows[0].recv.next
    // to trigger TIME-WAIT reopen.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let next_seq = wire(a.rows[0].recv.next).wrapping_add(1000);
    let syn_bytes = build_seg(&peer_net, 80, 19008, next_seq, 0, SYN, 4096, &[]);

    let _ = a.take(&peer_net, &syn_bytes, Syns::Taken, 310);
    assert_eq!(a.rows[0].state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw);
    assert_eq!(a.rows[0].opened, Opened::Active);
    assert_eq!(a.rows[0].tos, 0);
    assert_eq!(a.rows[0].hop_limit, None);
    assert_eq!(a.rows[0].nagle, Nagle::On);

    // RST restores the saved TIME-WAIT incarnation and its original settings.
    a.rows[0].reset();
    assert_eq!(a.rows[0].state, State::TimeWait);
    assert_eq!(a.rows[0].tos, 0x28);
    assert_eq!(a.rows[0].hop_limit, Some(32));
    assert_eq!(a.rows[0].nagle, Nagle::Off);
}

/// `#170 Bug #7`: `retransmit_timeout` must not arm `timers.persist` in
/// `SynSent`/`SynReceived` or with `unsent() == 0`, and `Conn::tick` must
/// clear any stale reached `timers.persist` so `wake == now` cannot livelock.
#[test]
fn reg_persist_not_armed_on_syn_or_empty_unsent() {
    let mut a = make_host(1, RESETS, 46);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19009,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 100).expect("initial SYN");
    assert_eq!(a.rows[0].state, State::SynSent);
    assert_eq!(a.rows[0].send.window, 0);

    // Expire RTO in SynSent while send.window == 0 and unsent == 0.
    let rto_at = a.rows[0].timers.retransmit;
    assert!(rto_at < FAR);
    a.tick(rto_at);
    assert_eq!(
        a.rows[0].timers.persist, FAR,
        "SynSent RTO must not arm timers.persist"
    );
    let _ = a.pull(&mut buf, rto_at).expect("retransmitted SYN");
    assert!(
        a.rows[0].timers.wake > rto_at,
        "timers.wake must advance strictly past rto_at after SYN retransmit"
    );
}

/// `#174 Bug #8`: `offer_reset` must not clear `row.reset` and drop the abort
/// `<RST>` when the `owed` reset ring is already full.
#[test]
fn reg_offer_reset_does_not_drop_when_owed_full() {
    let mut a = make_host(1, 1, 47);
    let mut b = make_host(1, 1, 48);
    establish_pair(&mut a, &mut b, 0, 19010, 80, 100);

    // Fill the 1-slot owed ring via an unmatched segment to a closed port.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let unmatched = build_seg(&peer_net, 9999, 12345, 1, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &unmatched, Syns::Taken, 110);
    assert_eq!(a.owed_len, 1);

    // Abort slot 0: its RST stays on `row.reset` because `owed` is full.
    a.rows[0].abort().expect("abort");
    assert!(!matches!(a.rows[0].reset, Reset::None));

    // Defer the owed ring so `choose_rows_cold` visits slot 0 while `owed_len == cap`.
    let mut buf = [0u8; 256];
    let _ = a.prepare(115);
    a.deferred(115);
    // While owed ring is deferred and full, `prepare` must not drop `row.reset`.
    let _ = a.prepare(116);
    assert!(
        !matches!(a.rows[0].reset, Reset::None),
        "offer_reset must preserve row.reset while owed ring is full"
    );

    // Unblock and drain BOTH resets (the unmatched RST and the abort RST).
    a.unblocked();
    let _ = a.pull(&mut buf, 120).expect("first RST (unmatched)");
    let _ = a.pull(&mut buf, 121).expect("second RST (abort)");
    assert!(matches!(a.rows[0].reset, Reset::None));
}

/// `#173 Bugs A, B, C`:
/// - Bug A: out-of-order pure FIN must not advance `recv.next` or enter `CloseWait`.
/// - Bug B: FIN at `recv.edge` (outside `RCV.WND`) must not push `recv.next > recv.edge`.
/// - Bug C: in-order FIN with non-empty `recv.early` must clear `recv.early` and not
///   pull post-FIN early runs into `recv.buffer`.
#[test]
fn reg_arrive_fin_order_window_and_early_clear() {
    let mut a = make_host(1, RESETS, 49);
    let mut b = make_host(1, RESETS, 50);
    establish_pair(&mut a, &mut b, 0, 19011, 80, 100);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let rcv_nxt0 = a.rows[0].recv.next;
    let ack_num = wire(a.rows[0].send.max);

    // Bug A: out-of-order pure FIN (seq = RCV.NXT + 10, text = 0).
    let ooo_fin = build_seg(
        &peer_net,
        80,
        19011,
        wire(rcv_nxt0 + 10),
        ack_num,
        ACK | FIN,
        4096,
        &[],
    );
    let _ = a.take(&peer_net, &ooo_fin, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].state,
        State::Established,
        "Bug A: OOO pure FIN must not close"
    );
    assert!(!a.rows[0].recv.fin, "Bug A: recv.fin must stay false");
    assert_eq!(
        a.rows[0].recv.next, rcv_nxt0,
        "Bug A: recv.next must not advance"
    );
    assert!(a.rows[0].ack_owed, "Bug A: OOO pure FIN must owe an ACK");

    // Bug B: fill receive window completely with text + FIN so FIN lands at recv.edge.
    let wnd = (a.rows[0].recv.edge - a.rows[0].recv.next) as usize;
    let fill = vec![0x42u8; wnd];
    let fill_fin = build_seg(
        &peer_net,
        80,
        19011,
        wire(rcv_nxt0),
        ack_num,
        ACK | FIN,
        4096,
        &fill,
    );
    let _ = a.take(&peer_net, &fill_fin, Syns::Taken, 120);
    assert_eq!(
        a.rows[0].recv.next, a.rows[0].recv.edge,
        "Bug B: recv.next must stop at recv.edge"
    );
    assert!(
        !a.rows[0].recv.fin,
        "Bug B: FIN at recv.edge must not be taken"
    );
    assert_eq!(
        a.rows[0].state,
        State::Established,
        "Bug B: must stay Established"
    );

    // Drain receive buffer and advertise fresh window, then test Bug C.
    a.rows[0].receive_read(wnd).expect("receive_read");
    let mut tx_buf = [0u8; 256];
    let _ = a.pull(&mut tx_buf, 125);
    assert!(a.rows[0].recv.edge > a.rows[0].recv.next);

    // Queue an out-of-order run at RCV.NXT + 5 (post-FIN garbage), then send in-order 4 bytes + FIN.
    let base = a.rows[0].recv.next;
    let early_seg = build_seg(
        &peer_net,
        80,
        19011,
        wire(base + 5),
        ack_num,
        ACK,
        4096,
        b"XXXX",
    );
    let _ = a.take(&peer_net, &early_seg, Syns::Taken, 130);
    assert_eq!(a.rows[0].recv.early.len, 1);

    let data_fin = build_seg(
        &peer_net,
        80,
        19011,
        wire(base),
        ack_num,
        ACK | FIN,
        4096,
        b"abcd",
    );
    let _ = a.take(&peer_net, &data_fin, Syns::Taken, 135);
    assert!(a.rows[0].recv.fin, "Bug C: in-order FIN must be taken");
    assert_eq!(a.rows[0].state, State::CloseWait);
    assert_eq!(
        a.rows[0].recv.next,
        base + 5,
        "Bug C: recv.next must be base + 4 + 1 (not include post-FIN early run)"
    );
    assert_eq!(
        a.rows[0].recv.early.len, 0,
        "Bug C: recv.early must be cleared on FIN"
    );
    assert_eq!(
        a.rows[0].recv.buffer.len, 4,
        "Bug C: only 4 pre-FIN bytes buffered"
    );
}

/// `#165 #5` (Rust half): fast retransmit must check R1/R2 against
/// `una_since` so it never retransmits past R2 and always advises R1 first.
#[test]
fn reg_fast_retransmit_respects_r1_and_r2() {
    let mut a = make_host(1, RESETS, 51);
    let mut b = make_host(1, RESETS, 52);
    establish_pair(&mut a, &mut b, 0, 19012, 80, 100);

    // Exchange 1 byte first so SND.UNA advances past initial `recover = ISS`.
    let _ = a.rows[0].send(b"x").expect("warmup send");
    settle(&mut a, &mut b, 105);

    // Set R1 = 100 ms and R2 = 300 ms (< default RTO = 1000 ms).
    a.rows[0].set_r1(100);
    a.rows[0].set_r2(300);
    let _ = a.rows[0].send(b"hello world").expect("send");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 110).expect("data segment");

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw = (a.rows[0].send.window >> a.rows[0].agreed.send_shift) as u16;
    let dup_ack = build_seg(
        &peer_net,
        80,
        19012,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        wnd_raw,
        &[],
    );
    // 3 dup ACKs at t = 250 (elapsed 140 ms >= R1 = 100 ms, < R2 = 300 ms):
    // prepare(250) must advise R1 before emitting the fast retransmit.
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 240);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 245);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 250);
    assert!(
        a.prepare(250).is_some(),
        "fast retransmit should be prepared below R2"
    );
    assert!(
        a.rows[0].retrans.r1_advised,
        "R1 must be advised before fast retransmit"
    );
    assert!(a.rows[0].retrans.negative_advice_owed);
    assert!(a.rows[0].reports.r1);
    assert!(a.reports_owed);

    // Cancel prepared segment via deferred/unblocked, then advance now past R2
    // (elapsed = 350 >= 300): fast retransmit must be suppressed!
    a.deferred(250);
    a.unblocked();
    let pulled = a.pull(&mut buf, 460);
    assert!(
        pulled.is_none(),
        "fast retransmit must be suppressed once elapsed >= R2"
    );
}

/// `#181`: taking the last deferred reset off the owed queue must clear
/// `deferred_at` back to `FAR` when `deferred_mask` reaches 0.
#[test]
fn reg_take_owed_clears_deferred_at() {
    let mut a = make_host(1, RESETS, 61);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let stray = build_seg(&peer_net, 4444, 80, 100, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &stray, Syns::Taken, 100);
    assert!(a.prepare(100).is_some(), "reset should be prepared");
    a.deferred(100);
    assert_eq!(a.deferred_at, 100);
    a.unblocked();
    let mut out = [0u8; 64];
    assert!(a.pull(&mut out, 105).is_some(), "reset should be emitted");
    assert_eq!(a.deferred_mask, 0);
    assert_eq!(
        a.deferred_at, FAR,
        "deferred_at must reset to FAR once deferred_mask clears"
    );
}

/// `#179`: `window_offered` must never open `recv.edge` to `LIMIT - 1` or above,
/// keeping `recv.edge < LIMIT - 1` invariant even near the lifted sequence ceiling.
#[test]
fn reg_window_offered_caps_below_limit() {
    let mut a = make_host(1, RESETS, 62);
    let mut b = make_host(1, RESETS, 63);
    establish_pair(&mut a, &mut b, 0, 19013, 80, 100);

    // Move recv.next right near LIMIT - 1 with a small kept window, while room is 1024.
    let limit = 1u64 << 62;
    a.rows[0].recv.next = limit - 64;
    a.rows[0].recv.edge = limit - 32;
    let offered = a.rows[0].window_offered();
    assert_eq!(
        offered, 32,
        "window_offered must keep current window instead of crossing LIMIT - 1"
    );
}

/// `#183`: `enter_time_wait` must clear `keep_alive_at` and `user_timeout_at`
/// to `FAR` so no stale idle deadlines survive into `TIME-WAIT`.
#[test]
fn reg_enter_time_wait_clears_idle_deadlines() {
    let mut a = make_host(1, RESETS, 64);
    let mut b = make_host(1, RESETS, 65);
    establish_pair(&mut a, &mut b, 0, 19014, 80, 100);

    a.rows[0].set_keep_alive(1000);
    a.rows[0].set_user_timeout(2000);
    let _ = a.rows[0].send(b"hi").expect("send");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 110);
    assert_ne!(a.rows[0].user_timeout_at, FAR);

    a.rows[0].enter_time_wait(120);
    assert_eq!(a.rows[0].state, State::TimeWait);
    assert_eq!(
        a.rows[0].keep_alive_at, FAR,
        "enter_time_wait must clear keep_alive_at"
    );
    assert_eq!(
        a.rows[0].user_timeout_at, FAR,
        "enter_time_wait must clear user_timeout_at"
    );
}

/// `#185`: `set_tos`, `tx_tos`, and `abort` must clear the low 2 ECN bits so a
/// user-supplied TOS value never leaks ECT(0)/ECT(1) onto non-ECN or `<RST>`
/// segments (RFC 3168 section 6.1.1).
#[test]
fn reg_tos_masks_ecn_bits() {
    let mut a = make_host(1, RESETS, 66);
    let mut b = make_host(1, RESETS, 67);
    establish_pair(&mut a, &mut b, 0, 19015, 80, 100);

    a.rows[0].set_tos(0x2a); // DSCP 10 (0x28) + ECT(0) (0x02)
    assert_eq!(a.rows[0].tos, 0x28, "set_tos must mask low 2 ECN bits");
    assert_eq!(
        a.rows[0].tx_tos(a.rows[0].send.next, 0, ACK),
        0x28,
        "tx_tos on non-ECN ACK must have zero ECN bits"
    );

    // Even if `tos` had low bits set, `abort()` must mask them on the queued RST.
    a.rows[0].tos = 0x2b;
    a.rows[0].abort().expect("abort");
    match a.rows[0].reset {
        Reset::Owed { tos, .. } => assert_eq!(tos, 0x28, "abort RST must mask low 2 ECN bits"),
        other => panic!("expected Reset::Owed, got {other:?}"),
    }
}

/// `#188` Bug #9: `check_fast_retrans_r1_r2` setting `r1_advised = true` must
/// refresh `cold_mask` (`COLD_RX`) so the fast ACK path clears `r1_advised`.
#[test]
fn reg_fast_retrans_r1_refreshes_cold_mask() {
    let mut a = make_host(1, RESETS, 68);
    let mut b = make_host(1, RESETS, 69);
    establish_pair(&mut a, &mut b, 0, 19016, 80, 100);
    let _ = a.rows[0].send(b"x").expect("warmup");
    settle(&mut a, &mut b, 105);

    a.rows[0].set_r1(100);
    a.rows[0].set_r2(5000);
    let _ = a.rows[0].send(b"hello world").expect("send");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 110).expect("data");

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw = (a.rows[0].send.window >> a.rows[0].agreed.send_shift) as u16;
    let dup_ack = build_seg(
        &peer_net,
        80,
        19016,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        wnd_raw,
        &[],
    );
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 240);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 245);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 250);
    assert!(a.prepare(250).is_some());
    assert!(a.rows[0].retrans.r1_advised);
    assert_ne!(
        a.rows[0].cold_mask & 0x02,
        0,
        "Bug #9: COLD_RX must be set when r1_advised becomes true"
    );
}

/// `#188` Bug #10: `retransmit_timeout` must not advise R1 while zero-window
/// probes are being answered (`zwp_answered`, RFC 9293 §3.8.6.1 MUST-37).
#[test]
fn reg_retransmit_timeout_skips_r1_when_zwp_answered() {
    let mut a = make_host(1, RESETS, 70);
    let mut b = make_host(1, RESETS, 71);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    a.rows[0].set_r1(500);
    let _ = a.rows[0].send(b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = a.pull(&mut buf, 110).expect("data");

    // Simulate zero-window with peer answering ZWP probes.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let zw_ack = build_seg(
        &peer_net,
        80,
        19017,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        0,
        &[],
    );
    a.rows[0].set_user_timeout(60_000);
    let _ = a.take(&peer_net, &zw_ack, Syns::Taken, 120);
    assert_eq!(a.rows[0].send.window, 0);

    // Fire RTO at t = 1500 (elapsed = 1390 >= r1 = 500) with zwp_answered = true.
    let _ = a.prepare(1500);
    assert!(
        !a.rows[0].retrans.r1_advised,
        "Bug #10: must not advise R1 while ZWP probes are answered"
    );
    assert!(!a.rows[0].reports.r1);
}

/// `#188` Bug #11: keep-alive timeout with nothing outstanding (`send.max == send.una`)
/// must report `CloseReport::Aborted`, not `CloseReport::UserTimeout`.
#[test]
fn reg_keepalive_timeout_with_nothing_outstanding_reports_aborted() {
    let mut a = make_host(1, RESETS, 72);
    let mut b = make_host(1, RESETS, 73);
    establish_pair(&mut a, &mut b, 0, 19018, 80, 100);
    a.rows[0].set_keep_alive(1000);
    a.rows[0].set_user_timeout(2500);
    assert_eq!(a.rows[0].send.max, a.rows[0].send.una);

    // Drive two unanswered keep-alive probes, then let user_timeout expire.
    let mut buf = [0u8; 256];
    assert!(a.pull(&mut buf, 1100).is_some(), "first keep-alive probe");
    assert!(a.pull(&mut buf, 2100).is_some(), "second keep-alive probe");
    let _ = a.prepare(3500);
    assert_eq!(a.rows[0].state, State::Closed);
    let mut got_aborted = false;
    while let fictionet_core::layer::Pulled::Up(notice) =
        fictionet_core::layer::Takes::pull(&mut a, 3500)
    {
        if let fictionet_interface_streams::Notice::Report(rr) = notice {
            assert!(
                !matches!(
                    rr.report,
                    fictionet_interface_streams::tcp::TcpReport::UserTimeout
                ),
                "Bug #11: must not emit UserTimeout when nothing is outstanding"
            );
            if matches!(
                rr.report,
                fictionet_interface_streams::tcp::TcpReport::Aborted
            ) {
                got_aborted = true;
            }
        }
    }
    assert!(got_aborted, "Bug #11: expected TcpReport::Aborted");
}

/// `#197` Bug #13: PAWS must invalidate `TS.Recent` after 24 days idle
/// (`TS_IDLE_LIMIT_MS = 2_073_600_000` ms, RFC 7323 §5.5).
#[test]
fn reg_paws_invalidates_ts_recent_after_24_days() {
    let mut a = make_host(1, RESETS, 74);
    let mut b = make_host(1, RESETS, 75);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19019,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].state, State::Established);
    assert_eq!(a.rows[0].recv_cold.ts_recent_at, 100);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let old_ts = a.rows[0].ts_recent.wrapping_sub(5);
    let out = Outgoing {
        source_port: 80,
        destination_port: 19019,
        sequence: wire(a.rows[0].recv.next),
        acknowledgment: wire(a.rows[0].send.una),
        flags: ACK,
        window: 4096,
        urgent: 0,
        options: Summary {
            timestamps: Some(Timestamps {
                value: old_ts,
                echo: 100,
            }),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(&peer_net, &out, 0, 4).expect("header fits");
    let mut pkt = vec![0u8; hlen + 4];
    pkt[hlen..].copy_from_slice(b"data");
    assert!(segment::write(&peer_net, &out, &[], hlen, &mut pkt));

    // Within 24 days: PAWS rejects old TSval, data not buffered.
    let _ = a.take(&peer_net, &pkt, Syns::Taken, 100 + 1_000);
    assert_eq!(a.rows[0].recv.buffer.len, 0, "PAWS must reject within 24d");

    // Past 24 days: PAWS invalidates TS.Recent, segment accepted and ts_recent updated.
    let after_24d = 100 + 2_073_600_000 + 1;
    let _ = a.take(&peer_net, &pkt, Syns::Taken, after_24d);
    assert_eq!(
        a.rows[0].recv.buffer.len, 4,
        "Bug #13: segment past 24d idle must bypass PAWS"
    );
    assert_eq!(a.rows[0].ts_recent, old_ts);
    assert_eq!(a.rows[0].recv_cold.ts_recent_at, after_24d);
}

/// `#197` Bug #14 & #15 + `#199` Bug #16:
/// - Rule R3 updates `ts_recent` on in-window non-RST segment even before SYN/ACK checks;
/// - CWR on a bad-ACK segment must NOT clear `ecn.ece_owed`;
/// - Check 5 bad-ACK must owe an unthrottled ACK even when challenge-ACK limit is 0.
#[test]
fn reg_arrive_open_ts_rule_r3_cwr_bad_ack_and_unthrottled_check5() {
    let mut a = make_host(1, RESETS, 76);
    let mut b = make_host(1, RESETS, 77);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19020,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    b.rows[0].set_ecn(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].state, State::Established);

    a.rows[0].ecn.ece_owed = true;
    a.rows[0].set_challenge_ack_limit(0);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let new_ts = a.rows[0].ts_recent.wrapping_add(77);
    // Bad ACK (past SND.MAX) carrying CWR=1 and a newer TSval at SEG.SEQ <= Last.ACK.sent.
    let out = Outgoing {
        source_port: 80,
        destination_port: 19020,
        sequence: wire(a.rows[0].recv.next),
        acknowledgment: wire(a.rows[0].send.max + 500),
        flags: ACK | 0x80, // ACK | CWR
        window: 4096,
        urgent: 0,
        options: Summary {
            timestamps: Some(Timestamps {
                value: new_ts,
                echo: 100,
            }),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(&peer_net, &out, 0, 0).expect("header fits");
    let mut pkt = vec![0u8; hlen];
    assert!(segment::write(&peer_net, &out, &[], hlen, &mut pkt));

    let _ = a.take(&peer_net, &pkt, Syns::Taken, 200);
    assert_eq!(
        a.rows[0].ts_recent, new_ts,
        "Bug #14: Rule R3 must record TSval even when check 5 drops bad ACK"
    );
    assert!(
        a.rows[0].ecn.ece_owed,
        "Bug #15: CWR on a dropped bad-ACK must NOT clear ece_owed"
    );
    assert!(
        a.rows[0].ack_owed && a.rows[0].owes,
        "Bug #16: check 5 bad-ACK must owe an unthrottled ACK even with challenge limit 0"
    );
}

/// `#201` Bug #17: when an arriving SYN hits an expired TCB (e.g. 2MSL TIME-WAIT)
/// and another slot is LISTENing on that port, `take_general` must re-dispatch to
/// the LISTEN slot instead of answering with a CLOSED-port RST.
#[test]
fn reg_expired_tcb_redispatches_to_listen_slot() {
    let mut a = make_host(2, RESETS, 78);
    let mut b = make_host(1, RESETS, 79);
    // Establish on slot 0 (server A on port 80, client B on port 19021),
    // then put A's slot 0 in TIME-WAIT at t=200.
    a.listen(0, 80, Bound::Any).expect("listen");
    b.connect(
        0,
        Ends {
            network: Network::V4 {
                source: B_IP,
                destination: A_IP,
            },
            local_port: 19021,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].state, State::Established);
    a.rows[0].enter_time_wait(200);
    // Slot 1 is a listener on port 80.
    a.rows[1]
        .open_passive(80, Bound::Any)
        .expect("open_passive");

    // After 2MSL expires, a fresh SYN from the same peer 4-tuple arrives.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&peer_net, 19021, 80, 9999, 0, SYN, 4096, &[]);
    let after_2msl = 200 + 2 * MSL_MS + 10;
    let _ = a.take(&peer_net, &syn, Syns::Taken, after_2msl);

    assert_eq!(a.rows[0].state, State::Closed, "slot 0 expired to Closed");
    assert_eq!(
        a.rows[1].state,
        State::SynReceived,
        "Bug #17: SYN must re-dispatch to Listen slot 1 instead of sending RST"
    );
    assert_eq!(a.owed_len, 0, "Bug #17: must not queue a CLOSED-port RST");
}

/// `#211`/`#220` Bug #18: `can_reopen_time_wait` must check `lt32(peerFinSeq, seg.seq)`
/// where `peerFinSeq = wire(recv.next).wrapping_sub(1)`, even when `Stamps::On` and
/// `TSval > ts_recent` (under `timestampsForNew = false`, RFC 6191 §2), and must
/// reject the exact `peerFinSeq + 2^31` wrap boundary.
#[test]
fn reg_can_reopen_time_wait_checks_peer_fin_seq_and_ts() {
    use fictionet_layer_tcp::Stamps;
    let mut a = make_host(1, RESETS, 80);
    let mut b = make_host(1, RESETS, 81);
    a.listen(0, 80, Bound::Any).expect("listen");
    b.connect(
        0,
        Ends {
            network: Network::V4 {
                source: B_IP,
                destination: A_IP,
            },
            local_port: 19022,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    settle(&mut a, &mut b, 100);
    a.rows[0].enter_time_wait(200);
    let peer_fin_seq = wire(a.rows[0].recv.next).wrapping_sub(1);

    let make_syn = |seq: u32, stamps: Option<(u32, u32)>| fictionet_layer_tcp::Seg {
        seq,
        ack: 0,
        flags: SYN,
        window: 4096,
        urgent: 0,
        at: 0,
        text: 0,
        stamps,
    };

    // Counterexample 1: Stamps::On with TSval > ts_recent but old SEG.SEQ <= peerFinSeq.
    a.rows[0].agreed.stamps = Stamps::On;
    a.rows[0].ts_recent = 500;
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq, Some((600, 0)))),
        "Bug #18: old SEG.SEQ == peerFinSeq must not reopen even if TSval > ts_recent"
    );
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_sub(10), Some((600, 0)))),
        "Bug #18: old SEG.SEQ < peerFinSeq must not reopen even if TSval > ts_recent"
    );

    // Counterexample 2: exact 2^31 wrap boundary (SEG.SEQ = peerFinSeq + 2^31).
    let half = peer_fin_seq.wrapping_add(1u32 << 31);
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(half, Some((600, 0)))),
        "Bug #18: SEG.SEQ == peerFinSeq + 2^31 must not reopen (Stamps::On)"
    );
    a.rows[0].agreed.stamps = Stamps::Off;
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(half, None)),
        "Bug #18: SEG.SEQ == peerFinSeq + 2^31 must not reopen (Stamps::Off)"
    );

    // Positive check: SEG.SEQ = peerFinSeq + 1 (= wire(recv.next)) MUST reopen.
    assert!(
        a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_add(1), None)),
        "Bug #18: SEG.SEQ == peerFinSeq + 1 must reopen (Stamps::Off)"
    );
    a.rows[0].agreed.stamps = Stamps::On;
    assert!(
        a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_add(1), Some((600, 0)))),
        "Bug #18: SEG.SEQ == peerFinSeq + 1 with fresh TSval must reopen (Stamps::On)"
    );
}

/// `#223` & `#224`:
/// - `sent_idle_restart` must set `ecn.cwr_owed = true` when `Ecn::On` and idle
///   restart lowers `cwnd` (RFC 3168 §6.1.2).
/// - `row_would_owe_reset` must NOT refuse a segment with `Untaken` solely
///   because `keep_alive_at` is due when `user_timeout_at` is `FAR` (keep-alive
///   expiry itself never closes the row).
#[test]
fn reg_idle_restart_sets_cwr_and_keep_alive_at_does_not_block_take() {
    use fictionet_layer_tcp::Ecn;
    let mut a = make_host(1, 1, 82);
    let mut b = make_host(1, 1, 83);
    establish_pair(&mut a, &mut b, 0, 19023, 80, 10);

    // Part 1: sent_idle_restart with Ecn::On lowers cwnd -> sets ecn.cwr_owed.
    a.rows[0].agreed.ecn = Ecn::On;
    a.rows[0].ecn.cwr_owed = false;
    a.rows[0].congestion.cwnd = 10 * a.rows[0].congestion.mss;
    let prev_cwnd = a.rows[0].congestion.cwnd;
    a.rows[0].send(b"after idle").expect("send");
    let after_idle = 10 + 10_000;
    let mut out = [0u8; 1500];
    let emitted = a.pull(&mut out, after_idle);
    assert!(emitted.is_some(), "should emit segment after idle");
    assert!(
        a.rows[0].congestion.cwnd < prev_cwnd,
        "idle restart should lower cwnd"
    );
    assert!(
        a.rows[0].ecn.cwr_owed,
        "#223: idle restart lowering cwnd with Ecn::On must set ecn.cwr_owed"
    );

    // Part 2: keep_alive_at due with owed-reset ring full must NOT cause Untaken.
    let mut c = make_host(1, 1, 84);
    let mut d = make_host(1, 1, 85);
    establish_pair(&mut c, &mut d, 0, 19024, 80, 10);
    let other_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let stray = build_seg(&other_net, 9991, 9992, 1, 0, SYN, 1024, &[]);
    assert_eq!(
        c.take(&other_net, &stray, Syns::Taken, 20),
        fictionet_layer_tcp::Arrived::Closed
    );
    assert_eq!(c.owed_len, 1);
    c.rows[0].set_keep_alive(1_000);
    let ka_due = c.rows[0].keep_alive_at;
    assert_ne!(ka_due, FAR);
    assert_eq!(c.rows[0].user_timeout_at, FAR);
    let data_seg = build_seg(
        &other_net,
        80,
        19024,
        wire(c.rows[0].recv.next),
        wire(c.rows[0].send.una),
        ACK,
        1024,
        b"hi",
    );
    assert_eq!(
        c.take(&other_net, &data_seg, Syns::Taken, ka_due + 1),
        fictionet_layer_tcp::Arrived::Row(0),
        "#224: keep_alive_at due must not cause Untaken when user_timeout_at is FAR"
    );
}

/// `#222` Bugs #19-#23, `#225` `TcpSetting::R1Ms`, and `#227` Bug #25:
/// - Bug #19: advancing ECE=1 ACK must clear `duplicate_acks` and exit/deflate
///   `Recovery::Fast` when `ack > recover`.
/// - Bug #20: `handle_ece` must never increase `ssthresh` or `cwnd` (Reno & CUBIC).
/// - Bug #21: `ecn.timer_hold` must survive `ack >= send.max` and arm even when
///   `una < reduced_until` if `cwnd <= mss`.
/// - Bug #22: FIN-ACKs are never duplicate ACKs, and `duplicate` matches the raw
///   16-bit window of the last incoming ACK segment.
/// - Bug #23: Reno `duplicate_ack` leaves `ssthresh`/`cwnd` unchanged when
///   `!covers(una, recover)`.
/// - `#225`: `Call::Set(TcpSetting::R1Ms(..))` preserves `DEFAULT_R1_MS` (3000 ms).
/// - Bug #25: 3rd dup ACK in a successive loss window caps `cwnd`/`ssthresh`
///   below prior values per RFC 5681 §4.3.
#[test]
fn reg_micro_bundle_2f_ece_dup_ack_r1_and_successive_loss() {
    use fictionet_interface_streams::tcp::TcpSetting;
    use fictionet_layer_tcp::{Algorithm, Ecn, Recovery};
    const ECE: u8 = 0x40;

    // 1. #225: TcpSetting::R1Ms via apply_setting keeps DEFAULT_R1_MS = 3000.
    let mut a = make_host(1, RESETS, 86);
    let mut b = make_host(1, RESETS, 87);
    establish_pair(&mut a, &mut b, 0, 19030, 80, 100);
    let orig_r1 = a.rows[0].retrans.r1_ms;
    a.rows[0].apply_setting(TcpSetting::R1Ms(123));
    assert_eq!(a.rows[0].retrans.r1_ms, orig_r1);

    // 2. Bug #23: Reno duplicate_ack when !covers(una, recover) leaves cwnd/ssthresh intact.
    let _ = a.rows[0].send(b"hello world").expect("send");
    let mut out = [0u8; 1500];
    let _ = a.pull(&mut out, 110).expect("data");
    // Right after handshake una == iss + 1, recover == iss, so !covers(una, recover).
    let prev_ssthresh = a.rows[0].congestion.ssthresh;
    let prev_cwnd = a.rows[0].congestion.cwnd;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd = a.rows[0].last_rx_ack_window;
    let dup = build_seg(
        &peer_net,
        80,
        19030,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK,
        wnd,
        &[],
    );
    for t in [120, 121, 122] {
        let _ = a.take(&peer_net, &dup, Syns::Taken, t);
    }
    assert_eq!(a.rows[0].congestion.recovery, Recovery::None);
    assert_eq!(a.rows[0].congestion.ssthresh, prev_ssthresh);
    assert_eq!(a.rows[0].congestion.cwnd, prev_cwnd);

    // 3. Bug #22: FIN-ACK must NOT increment duplicate_acks.
    a.rows[0].congestion.duplicate_acks = 0;
    let fin_ack = build_seg(
        &peer_net,
        80,
        19030,
        wire(a.rows[0].recv.next),
        wire(a.rows[0].send.una),
        ACK | FIN,
        wnd,
        &[],
    );
    let _ = a.take(&peer_net, &fin_ack, Syns::Taken, 125);
    assert_eq!(
        a.rows[0].congestion.duplicate_acks, 0,
        "Bug #22: FIN-ACK must not count as duplicate ACK"
    );

    // 4. Bugs #19, #20, #21: ECN ECE handling on advancing ACK, monotonicity, and timer_hold.
    let mut c = make_host(1, RESETS, 88);
    let mut d = make_host(1, RESETS, 89);
    establish_pair(&mut c, &mut d, 0, 19031, 80, 100);
    c.rows[0].agreed.ecn = Ecn::On;
    c.rows[0].cc.algorithm = Algorithm::Reno;
    c.rows[0].refresh_cold_mask();
    let _ = c.rows[0].send(b"ecn payload").expect("send");
    let _ = c.pull(&mut out, 110).expect("data");
    // Put c in Fast recovery with small ssthresh and cwnd > ssthresh, then send advancing ECE=1 ACK.
    let mss = c.rows[0].congestion.mss;
    c.rows[0].congestion.recovery = Recovery::Fast;
    c.rows[0].congestion.duplicate_acks = 3;
    c.rows[0].congestion.recover = c.rows[0].send.una;
    c.rows[0].congestion.ssthresh = 2 * mss;
    c.rows[0].congestion.cwnd = 5 * mss;
    c.rows[0].ecn.reduced_until = c.rows[0].send.max; // already reduced this window
    let ece_adv = build_seg(
        &peer_net,
        80,
        19031,
        wire(c.rows[0].recv.next),
        wire(c.rows[0].send.max),
        ACK | ECE,
        c.rows[0].last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_adv, Syns::Taken, 130);
    assert_eq!(c.rows[0].congestion.duplicate_acks, 0, "Bug #19");
    assert_eq!(c.rows[0].congestion.recovery, Recovery::None, "Bug #19");
    assert!(
        c.rows[0].congestion.cwnd <= c.rows[0].congestion.ssthresh,
        "Bug #19: cwnd must deflate <= ssthresh on recovery exit with ECE=1"
    );

    // Bug #21: cwnd <= mss with ECE=1 arms timer_hold even if una < reduced_until,
    // and timer_hold is NOT cleared by ack >= send.max.
    let _ = c.rows[0].send(b"more").expect("send");
    let _ = c.pull(&mut out, 140).expect("data");
    c.rows[0].congestion.cwnd = mss;
    c.rows[0].ecn.reduced_until = c.rows[0].send.max + 10;
    let ece_hold = build_seg(
        &peer_net,
        80,
        19031,
        wire(c.rows[0].recv.next),
        wire(c.rows[0].send.max),
        ACK | ECE,
        c.rows[0].last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_hold, Syns::Taken, 150);
    assert!(c.rows[0].ecn.timer_hold, "Bug #21b: timer_hold must arm");
    assert_ne!(
        c.rows[0].timers.retransmit, FAR,
        "Bug #21a: ack >= send.max must not cancel retransmit timer while timer_hold is true"
    );

    // 5. Bug #25: successive loss window caps cwnd < prev_cwnd and ssthresh < prev_ssthresh.
    let mut e = make_host(1, RESETS, 90);
    let mut f = make_host(1, RESETS, 91);
    establish_pair(&mut e, &mut f, 0, 19032, 80, 100);
    let _ = e.rows[0].send(b"warmup").expect("warmup");
    settle(&mut e, &mut f, 105);
    let _ = e.rows[0].send(&[b'A'; 4000]).expect("send");
    let _ = e.pull(&mut out, 110);
    let _ = e.pull(&mut out, 110);
    let emss = e.rows[0].congestion.mss;
    e.rows[0].congestion.cwnd = 4 * emss;
    e.rows[0].congestion.ssthresh = 6 * emss;
    e.rows[0].send_cold.prev_loss_start = e.rows[0].send.una;
    e.rows[0].send_cold.prev_loss_end = e.rows[0].send.max + 1000;
    e.rows[0].refresh_cold_mask();
    let e_wnd = e.rows[0].last_rx_ack_window;
    let dup_e = build_seg(
        &peer_net,
        80,
        19032,
        wire(e.rows[0].recv.next),
        wire(e.rows[0].send.una),
        ACK,
        e_wnd,
        &[],
    );
    for t in [120, 121, 122] {
        let _ = e.take(&peer_net, &dup_e, Syns::Taken, t);
    }
    assert_eq!(e.rows[0].congestion.recovery, Recovery::Fast);
    assert!(
        e.rows[0].owes,
        "Bug #25: 3rd dup ACK should trigger fast retransmit"
    );
    assert!(
        e.rows[0].congestion.cwnd < 4 * emss
            && e.rows[0].congestion.cwnd <= e.rows[0].congestion.ssthresh,
        "Bug #25: successive-window loss must lower cwnd <= ssthresh and < prev_cwnd"
    );
    assert!(
        e.rows[0].congestion.ssthresh < 6 * emss,
        "Bug #25: successive-window loss must lower ssthresh < prev_ssthresh"
    );
}
