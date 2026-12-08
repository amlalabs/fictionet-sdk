//! Regression tests for fixes on TCP's cold paths.
//! Every test in this file fails before its corresponding fix and passes after.
#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::nursery,
    clippy::too_many_arguments
)]

use crate::common::FireTimers;
use crate::common::SendData;
use crate::common::row_receive;
use crate::common::row_set;

use crate::common::Opens;
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::{
    ACK, Arenas, Bound, CYCLE, Config, Conn, Ends, FAR, FIN, KeepAlive, MSL_MS, Memory, NO_RESET,
    Owed, RESETS, Reset, Run, SYN, State, Syns, Tcp, layout, wire,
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
        early_runs: 8,
        resets,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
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
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&w.1, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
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

#[test]
fn crossing_syn_ack_leaves_timestamps_off_after_bare_syn() {
    let mut host = make_host(1, RESETS, 195);
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let local_port = 19026;
    let peer_port = 80;
    let peer_isn = 7000;
    host.connect(
        0,
        Ends {
            network,
            local_port,
            remote_port: peer_port,
        },
        100,
    )
    .expect("open active connection");
    host.rows[0].set_timestamps(true);

    let mut buffer = [0; 256];
    let (len, net) = crate::common::pull(&mut host, &mut buffer, 100).expect("send initial SYN");
    let local_syn = segment::decode(&net, &buffer[..len]).expect("decode local SYN");
    assert_eq!(local_syn.fields.flags & (SYN | ACK), SYN);
    let initial_ts = local_syn
        .options
        .timestamps
        .expect("initial timestamp offer");
    let peer_syn = build_seg(
        &peer_network,
        peer_port,
        local_port,
        peer_isn,
        0,
        SYN,
        4096,
        &[],
    );
    let _ = host.take(&peer_network, &peer_syn, Syns::Taken, 110);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        host.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::Off
    );

    let (len, net) =
        crate::common::pull(&mut host, &mut buffer, 110).expect("send crossing SYN,ACK");
    let local_syn_ack = segment::decode(&net, &buffer[..len]).expect("decode local SYN,ACK");
    assert_eq!(local_syn_ack.fields.flags & (SYN | ACK), SYN | ACK);
    assert_eq!(local_syn_ack.fields.sequence, local_syn.fields.sequence);
    assert_eq!(local_syn_ack.fields.acknowledgment, peer_isn + 1);
    assert!(local_syn_ack.options.timestamps.is_none());

    let peer_timestamp = 20;
    let peer_syn_ack = Outgoing {
        source_port: peer_port,
        destination_port: local_port,
        sequence: peer_isn,
        acknowledgment: local_syn.fields.sequence.wrapping_add(1),
        flags: SYN | ACK,
        window: 4096,
        urgent: 0,
        options: Summary {
            timestamps: Some(Timestamps {
                value: peer_timestamp,
                echo: initial_ts.value,
            }),
            ..Summary::absent()
        },
    };
    let len = segment::header_len(&peer_network, &peer_syn_ack, 0, 0).expect("header fits");
    let future_ack = Outgoing {
        acknowledgment: peer_syn_ack.acknowledgment.wrapping_add(1),
        ..peer_syn_ack
    };
    assert!(segment::write(
        &peer_network,
        &future_ack,
        &[],
        len,
        &mut buffer[..len]
    ));
    let unacknowledged = host.rows[0].incarnation.send.una;
    let _ = host.take(&peer_network, &buffer[..len], Syns::Taken, 115);
    assert_eq!(
        host.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::Off
    );

    assert!(segment::write(
        &peer_network,
        &peer_syn_ack,
        &[],
        len,
        &mut buffer[..len]
    ));
    let _ = host.take(&peer_network, &buffer[..len], Syns::Taken, 120);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(host.rows[0].incarnation.send.una, unacknowledged);
    assert_eq!(
        host.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::Off
    );
    assert_eq!(host.rows[0].incarnation.ts_recent, 0);
    let (len, net) = crate::common::pull(&mut host, &mut buffer, 120)
        .expect("send duplicate SYN acknowledgment");
    let reply = segment::decode(&net, &buffer[..len]).expect("decode peer acknowledgment");
    assert_eq!(reply.fields.flags & (SYN | ACK), ACK);
    assert!(reply.options.timestamps.is_none());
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
    assert_eq!(a.rows[row].incarnation.state, State::Established);
    assert_eq!(b.rows[row].incarnation.state, State::Established);
}

#[test]
fn abort_reset_uses_zero_timestamp_echo_without_ack() {
    let mut a = make_host(1, RESETS, 3);
    let mut b = make_host(1, RESETS, 4);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 12000,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    assert_ne!(a.rows[0].incarnation.ts_recent, 0);

    a.rows[0].abort().expect("abort established connection");
    let mut buffer = [0; 256];
    let (len, net) = crate::common::pull(&mut a, &mut buffer, 110).expect("send reset");
    let reset = segment::decode(&net, &buffer[..len]).expect("decode reset");
    let rst = fictionet_layer_tcp::RST;
    assert_eq!(reset.fields.flags & (rst | ACK), rst);
    assert_eq!(
        reset
            .options
            .timestamps
            .expect("negotiated timestamps")
            .echo,
        0
    );
}

#[test]
fn returning_to_listen_clears_challenge_count_and_preserves_configuration() {
    let mut a = make_host(1, RESETS, 3);
    let mut b = make_host(1, RESETS, 4);
    establish_pair(&mut a, &mut b, 0, 12000, 80, 100);
    let row = &mut b.rows[0];
    row.set_challenge_ack_limit(7);
    row.settings.challenge_interval_ms = 500;
    row.incarnation.challenge.count = 3;

    row.listen_again();

    assert_eq!(row.incarnation.state, State::Listen);
    assert_eq!(row.incarnation.challenge.count, 0);
    assert_eq!(row.settings.challenge_limit, 7);
    assert_eq!(row.settings.challenge_interval_ms, 500);
}

#[test]
fn accepting_syn_starts_fresh_challenge_and_handoff_state() {
    use fictionet_layer_tcp::{ChallengeLimit, FirstHandoff};

    let mut host = make_host(1, RESETS, 3);
    host.listen(0, 80, Bound::Any).expect("listen");
    let row = &mut host.rows[0];
    row.set_challenge_ack_limit(7);
    row.settings.challenge_interval_ms = 500;
    row.incarnation.challenge = ChallengeLimit {
        window_ms: 50,
        count: 3,
    };
    row.incarnation.retrans.first_handoff = FirstHandoff::Deferred;

    let net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let syn = build_seg(&net, 12000, 80, 1234, 0, SYN, 1024, &[]);
    assert_eq!(
        host.take(&net, &syn, Syns::Taken, 100),
        fictionet_layer_tcp::Arrived::Row(0)
    );

    let row = &host.rows[0];
    assert_eq!(row.incarnation.state, State::SynReceived);
    assert_eq!(
        (
            row.incarnation.challenge,
            row.incarnation.retrans.first_handoff
        ),
        (ChallengeLimit::DEFAULT, FirstHandoff::None)
    );
    assert_eq!(row.settings.challenge_limit, 7);
    assert_eq!(row.settings.challenge_interval_ms, 500);
}

/// Host-wide monotonic clock prevents cross-row
/// TIME-WAIT early expiry and stale-timestamp prepare misses.
#[test]
fn reg_host_monotonic_clock_time_wait_and_prepare() {
    let mut a = make_host(2, RESETS, 1);
    let mut b = make_host(2, RESETS, 2);
    establish_pair(&mut a, &mut b, 0, 10000, 80, 10);

    // Row 0 on A closes and reaches FIN-WAIT-2 at t = 10.
    a.rows[0].close().expect("close");
    settle(&mut a, &mut b, 10);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait2);

    // Unrelated activity on host A advances host clock to t = 1000.
    let _ = a.host_call(
        1000,
        TcpHostCall::OpenPassive {
            row: 1,
            local_port: 8080,
            bound: TcpBound::Any,
        },
    );

    // Now B's FIN arrives at A with a backward caller timestamp now = 500.
    // The spec stamps it at max(latest=1000, 500) = 1000, so 2 MSL MUST NOT
    // expire before 1000 + 2 * MSL_MS.
    b.rows[0].close().expect("b close");
    let mut out = vec![0u8; 1600];
    let (len, net) = crate::common::pull(&mut b, &mut out, 500).expect("b fin");
    let _ = a.take(&net, &out[..len], Syns::Taken, 500);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(
        a.rows[0].incarnation.timers.time_wait >= 1000 + 2 * MSL_MS,
        "TIME-WAIT deadline {} expired early (expected >= {})",
        a.rows[0].incarnation.timers.time_wait,
        1000 + 2 * MSL_MS
    );
    // Ticking at 500 + 2 * MSL_MS must NOT close row 0 early.
    a.fire_timers(500 + 2 * MSL_MS);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
}

/// `open_active` initializes `congestion.recover == send.iss` (`CYCLE`),
/// not `0` (while keeping `seat_iss` compatible with RFC 6582 / `tcp_tests_transfer` fast retransmit).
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
    c.open_active(ends, 100, 1).expect("open_active");
    assert_eq!(
        c.incarnation.congestion.recover, CYCLE,
        "open_active left congestion.recover={} != CYCLE",
        c.incarnation.congestion.recover
    );
}

/// `host_open_active` refuses a `State::Listen` row with
/// `InsufficientResources` instead of orphaning the live passive record.
#[test]
fn reg_host_open_active_refuses_listen_row() {
    let mut h = make_host(1, RESETS, 3);
    let TcpHostAnswer::Named(ln) = h.host_call(
        10,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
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
    );
    assert_eq!(ans, TcpHostAnswer::Refused(TcpError::InsufficientResources));
    assert_eq!(h.rows[0].incarnation.state, State::Listen);
    assert_eq!(h.rows[0].generation, ln.generation);
}

/// `owes` on `Closed` rows strictly equals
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
    c.open_passive(80, Bound::Any, 1).expect("listen");
    c.close().expect("close listen");
    assert_eq!(c.incarnation.state, State::Closed);
    assert!(!c.owes, "close on Listen left Closed row with owes=true");

    // Aborting an Established row sets Reset::Owed and owes = true;
    // prepare flushing the abort reset clears owes = false on the Closed row.
    let mut a = make_host(1, RESETS, 4);
    let mut b = make_host(1, RESETS, 5);
    establish_pair(&mut a, &mut b, 0, 12000, 80, 10);
    a.rows[0].abort().expect("abort established");
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert!(matches!(a.rows[0].reset, Reset::Owed { .. }));
    assert!(a.rows[0].owes);
    let _ = a.prepare(20);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(a.rows[0].reset, Reset::None);
    assert!(
        !a.rows[0].owes,
        "offer_reset left Closed row with owes=true"
    );

    // Fast-path Tcp::take hitting seq::LIMIT must set reports_owed=true and owes=false.
    let mut a2 = make_host(1, RESETS, 6);
    let mut b2 = make_host(1, RESETS, 7);
    establish_pair(&mut a2, &mut b2, 0, 13000, 80, 10);
    a2.rows[0].incarnation.recv.next = 4_611_686_018_427_387_904 - 2;
    a2.rows[0].incarnation.recv.edge = a2.rows[0].incarnation.recv.next + 100;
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
        wire(a2.rows[0].incarnation.recv.next),
        wire(a2.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"abcd",
    );
    let _ = a2.take(&peer_net, &seg, Syns::Taken, 20);
    assert_eq!(a2.rows[0].incarnation.state, State::Closed);
    assert!(
        a2.reports_owed,
        "fast-path seq::LIMIT did not set reports_owed"
    );
    assert!(
        !a2.rows[0].owes,
        "fast-path seq::LIMIT left Closed row with owes=true"
    );
}

/// `row_would_owe_reset` must NOT drop arriving segments on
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
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );

    // Send a valid data segment to A at t = 60 (past timers.ack = 50).
    // Fast path is skipped because reached(timers.wake, 60) is true, so it hits
    // take_general -> row_would_owe_reset. It MUST be taken (Arrived::Row(0)),
    // NOT dropped as Arrived::Untaken!
    let data_seg = build_seg(
        &other_net,
        80,
        14000,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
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
    assert_eq!(a.rows[0].recv_buffer.len, 5);
}

/// `set_challenge_ack_limit` clamps `challenge.count <= limit`.
#[test]
fn reg_set_challenge_ack_limit_clamps_count() {
    let mut c = Conn::closed(
        vec![0; 1024],
        vec![0; 1024],
        vec![Run::EMPTY; 8],
        vec![Run::EMPTY; 8],
    );
    c.incarnation.challenge.count = 50;
    c.set_challenge_ack_limit(10);
    assert_eq!(c.settings.challenge_limit, 10);
    assert!(
        c.incarnation.challenge.count <= c.settings.challenge_limit,
        "challenge.count {} > limit {}",
        c.incarnation.challenge.count,
        c.settings.challenge_limit
    );
}

/// `assemble::reached` pops ALL covered out-of-order runs on a
/// coalesced arrival, and `take_text`/`hold_early` preserve first-received octets.
#[test]
fn reg_assemble_reached_multi_run_and_preserve_first_octets() {
    let mut a = make_host(1, RESETS, 10);
    let mut b = make_host(1, RESETS, 11);
    establish_pair(&mut a, &mut b, 0, 15000, 80, 10);

    let base = a.rows[0].incarnation.recv.next;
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
        wire(a.rows[0].incarnation.send.una),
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
        wire(a.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"CCCCCCCCCC",
    );
    let _ = a.take(&peer_net, &seg2, Syns::Taken, 20);
    assert_eq!(a.rows[0].early.len, 2);

    // Coalesced segment [base, base + 35) spanning BOTH runs, with different
    // payload bytes in the overlap [10..20) and [30..35).
    let seg3 = build_seg(
        &peer_net,
        80,
        15000,
        wire(base),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"0123456789BBBBBBBBBBddddddddddEEEEE",
    );
    let _ = a.take(&peer_net, &seg3, Syns::Taken, 30);

    // Both early runs MUST be popped, recv.next MUST reach base + 40, and
    // first-received octets in [10..20) ("A"s) and [30..40) ("C"s) MUST be preserved.
    assert_eq!(a.rows[0].early.len, 0, "second early run left behind");
    assert_eq!(a.rows[0].incarnation.recv.next, base + 40);
    let got = crate::common::received(&a);
    assert_eq!(&got, b"0123456789AAAAAAAAAAddddddddddCCCCCCCCCC");
}

/// Timer arming near `u64::MAX` must never
/// silently disarm `timers.ack` by aliasing `FAR` or report `wake == FAR` on
/// unfinished `TIME-WAIT`.
#[test]
fn reg_u64_max_timer_saturation_no_far_alias() {
    let mut a = make_host(1, RESETS, 12);
    let mut b = make_host(1, RESETS, 13);
    establish_pair(&mut a, &mut b, 0, 16000, 80, 10);

    a.rows[0].settings.ack_delay_ms = 200;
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
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"x",
    );
    let _ = a.take(&peer_net, &seg1, Syns::Taken, FAR - 10);
    assert!(
        a.rows[0].incarnation.ack_owed || a.rows[0].incarnation.timers.ack < FAR,
        "timers.ack aliased FAR at now = FAR - 10"
    );
    assert!(
        a.earliest() < FAR,
        "earliest() returned FAR with pending delayed ACK"
    );

    // Drain that ACK, then test Case 2: arrival at now = FAR - 1.
    let mut out = vec![0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut out, FAR - 1);
    let seg2 = build_seg(
        &peer_net,
        80,
        16000,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"y",
    );
    let _ = a.take(&peer_net, &seg2, Syns::Taken, FAR - 1);
    assert!(
        a.rows[0].incarnation.ack_owed,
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
    let (len, net) = crate::common::pull(&mut d_host, &mut out, FAR - 100).expect("d fin");
    let _ = c_host.take(&net, &out[..len], Syns::Taken, FAR - 100);
    // Drain the FIN-ACK so only TIME-WAIT remains.
    let _ = crate::common::pull(&mut c_host, &mut out, FAR - 100);
    assert_eq!(c_host.rows[0].incarnation.state, State::TimeWait);
    assert!(
        c_host.earliest() < FAR,
        "TIME-WAIT near u64::MAX reported wake == FAR (falsifying w = U64.max -> Finished)"
    );
}

/// RFC 9293 §3.10.7.3: a
/// `SynSent` row whose initial `<SYN>` has not gone (`send.max == send.iss`)
/// takes an arriving segment at once. An incoming SYN before our SYN is
/// pulled is a simultaneous open: the real ISS is seated, the row enters
/// `SynReceived` and answers `<SYN,ACK>` at ISS; no `<SYN>` alone goes.
#[test]
fn reg_pre_syn_syn_sent_takes_a_syn_into_syn_received() {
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
    );
    assert_eq!(h.rows[0].incarnation.state, State::SynSent);
    assert_eq!(
        h.rows[0].incarnation.send.max,
        h.rows[0].incarnation.send.iss
    );

    // Before prepare/emit sends <SYN>, an incoming <SYN> arrives for that 4-tuple.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let incoming_syn = build_seg(&peer_net, 80, 17000, 5000, 0, SYN, 1024, &[]);
    let arrived = h.take(&peer_net, &incoming_syn, Syns::Taken, 15);
    assert_eq!(arrived, fictionet_layer_tcp::Arrived::Row(0));
    assert_eq!(h.rows[0].incarnation.state, State::SynReceived);
    assert!(
        !h.rows[0].syn_unsent(),
        "the ISS is seated on the simultaneous open before the SYN,ACK"
    );
    let selected = &h.rows[0].incarnation;
    let iss = selected.send.iss;
    assert_eq!(selected.isn_chosen_at, 15);

    let mut buf = [0u8; 256];
    let (len, net) = crate::common::pull(&mut h, &mut buf, 40).expect("must emit SYN,ACK");
    let dec = segment::decode(&net, &buf[..len]).expect("decodes");
    assert_eq!(dec.fields.flags & (SYN | ACK), SYN | ACK);
    assert_eq!(dec.fields.sequence, iss as u32);
    assert_eq!(dec.fields.acknowledgment, 5001);
    assert_eq!(h.rows[0].incarnation.isn_chosen_at, 15);
    let _ = (FIN, Timestamps { value: 0, echo: 0 });
}

/// RFC 9293 §3.7.1 MUST-16: When a segment carries SACK blocks,
/// `plan` / `sendable_unsent` MUST subtract the SACK option bytes from the
/// per-segment text cap so `header_len + text <= IP payload max` (`1480` v4 /
/// `1460` v6, i.e. `tx_max_len`).
#[test]
fn reg_sack_options_subtracted_from_segment_mss() {
    let config = Config {
        connections: 1,
        receive_bytes: 8192,
        send_bytes: 8192,
        runs: 8,
        early_runs: 8,
        resets: RESETS,
    };
    let make_big = |seed: u32| -> Host {
        let need = layout(&config);
        let rows_vec = (0..need.rows)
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
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.send_mss, 1460); // v4 without TS

    // Deliver an out-of-order segment from B to A so A holds a SACK block.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ooo_seq = wire(a.rows[0].incarnation.recv.next + 100);
    let ooo_ack = wire(a.rows[0].incarnation.send.una);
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
    assert_eq!(a.rows[0].early.len, 1);

    // Queue a full MSS+ of outbound data on A so A piggybacks data + SACK block.
    let data = vec![0x55u8; 3000];
    crate::common::row_send(&mut a, 0, &data).expect("send");

    // Prepare the outgoing segment; total wire length must fit IPv4 MTU (1480).
    let hd = a.prepare(115).expect("prepared data+SACK segment");
    assert!(
        hd.len <= 1480,
        "data segment with SACK block exceeded IPv4 MTU payload (got {} > 1480)",
        hd.len
    );
    assert!(
        hd.len <= a.rows[0].incarnation.tx_max_len,
        "data segment with SACK block exceeded tx_max_len ({} > {})",
        hd.len,
        a.rows[0].incarnation.tx_max_len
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
    assert_eq!(a2.rows[0].incarnation.state, State::Established);
    assert_eq!(a2.rows[0].incarnation.agreed.send_mss, 1448); // v4 1460 - 12 TS
    let ooo_seq2 = wire(a2.rows[0].incarnation.recv.next + 100);
    let ooo_ack2 = wire(a2.rows[0].incarnation.send.una);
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
                value: a2.rows[0].incarnation.ts_recent.wrapping_add(5),
                echo: a2.rows[0].tx_tsval(),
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
    assert_eq!(a2.rows[0].early.len, 1);
    crate::common::row_send(&mut a2, 0, &data).expect("send");
    let hd2 = a2.prepare(215).expect("prepared TS+SACK data segment");
    assert!(
        hd2.len <= 1480,
        "TS: data segment with SACK block exceeded IPv4 MTU payload (got {} > 1480)",
        hd2.len
    );
}

/// Congestion arithmetic must avoid overflow, and window growth must stop
/// at the largest advertised window even with a large starting value.
#[test]
fn reg_congestion_u64_max_no_overflow() {
    use fictionet_layer_tcp::{Algorithm, Recovery, Repair};
    const LARGEST_WINDOW: u64 = 65_535 << 14;

    let mut a = make_host(1, RESETS, 31);
    let mut b = make_host(1, RESETS, 32);
    establish_pair(&mut a, &mut b, 0, 19000, 80, 100);
    crate::common::row_send(&mut a, 0, &[0x42; 500]).expect("send");
    let mut out = vec![0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut out, 105).expect("data sent");
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // 1. Reno duplicate_acks == u64::MAX receiving another duplicate ACK.
    a.rows[0].incarnation.congestion.duplicate_acks = u64::MAX;
    let dup = build_seg(
        &peer_net,
        80,
        19000,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        1024,
        &[],
    );
    let _ = a.take(&peer_net, &dup, Syns::Taken, 110);
    assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, u64::MAX);

    // 2. CUBIC duplicate_acks == u64::MAX receiving another duplicate ACK.
    #[cfg(feature = "cubic")]
    {
        a.rows[0].set_congestion_control(Algorithm::Cubic);
        a.rows[0].incarnation.congestion.duplicate_acks = u64::MAX;
        let _ = a.take(&peer_net, &dup, Syns::Taken, 112);
        assert_eq!(a.rows[0].incarnation.congestion.duplicate_acks, u64::MAX);
    }

    // 3. Reno Fast recovery cwnd near u64::MAX receiving a duplicate ACK.
    a.rows[0].set_congestion_control(Algorithm::Reno);
    a.rows[0].incarnation.congestion.recovery = Recovery::Fast;
    a.rows[0].incarnation.congestion.repair = Repair::Partial;
    a.rows[0].incarnation.congestion.cwnd = u64::MAX - 10;
    a.rows[0].incarnation.congestion.recover = a.rows[0].incarnation.send.max;
    let _ = a.take(&peer_net, &dup, Syns::Taken, 114);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, LARGEST_WINDOW);

    // 3b. Reno SACK fast recovery with ssthresh near u64::MAX (sack_window).
    a.rows[0].incarnation.congestion.repair = Repair::Sack;
    a.rows[0].incarnation.congestion.ssthresh = u64::MAX - 10;
    let _ = a.take(&peer_net, &dup, Syns::Taken, 115);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, LARGEST_WINDOW);

    // 4. Reno open_ack cwnd near u64::MAX receiving a new ACK.
    a.rows[0].incarnation.congestion.recovery = Recovery::None;
    a.rows[0].incarnation.congestion.cwnd = u64::MAX - 10;
    a.rows[0].incarnation.congestion.ssthresh = u64::MAX;
    let ack_new = build_seg(
        &peer_net,
        80,
        19000,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una + 100),
        ACK,
        1024,
        &[],
    );
    let _ = a.take(&peer_net, &ack_new, Syns::Taken, 116);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, LARGEST_WINDOW);
}

/// `Tcp::report` MUST ignore ICMP errors whose `protocol != 6`,
/// whose outer IP version disagrees with the quoted header's IP version, or
/// whose ICMP bytes are shorter than 2 octets.
#[test]
fn reg_icmp_report_guards() {
    use fictionet_interface_datagrams::{Errored, Specific};

    let mut a = make_host(1, RESETS, 31);
    let mut b = make_host(1, RESETS, 32);
    establish_pair(&mut a, &mut b, 0, 20000, 80, 100);
    crate::common::row_send(&mut a, 0, b"hello").expect("send");
    let mut out = vec![0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut out, 105).expect("data sent");
    let seq_sent = wire(a.rows[0].incarnation.send.una);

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

/// Reusing a closed slot via `open_active` or `open_passive`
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
        r.set_r2(9_876);
        r.settings.ack_delay_ms = 75;
        r.set_challenge_ack_limit(7);
        r.incarnation.challenge.count = 3;
        r.set_timestamps(true);
        r.set_ecn(true);
        #[cfg(feature = "cubic")]
        r.set_congestion_control(Algorithm::Cubic);
    }

    // Retransmit lost text twice so the R1 count is not its default.
    let mut out = vec![0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, b"x").expect("send");
    assert!(
        crate::common::pull(&mut a, &mut out, 105).is_some(),
        "the first transmission"
    );
    let mut now = 105;
    while a.rows[0].incarnation.retrans.retransmissions < 2 {
        now = a.rows[0].incarnation.timers.retransmit;
        a.fire_timers(now);
        while crate::common::pull(&mut a, &mut out, now).is_some() {}
    }
    assert_ne!(
        a.rows[0].incarnation.retrans.retransmissions,
        RetransLimits::DEFAULT.retransmissions
    );

    // Abort and flush the abort reset so slot 0 is closed and reusable.
    a.rows[0].abort().expect("abort");
    let _ = crate::common::pull(&mut a, &mut out, now + 5);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);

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
        now + 15,
    )
    .expect("re-open active");
    let r = &a.rows[0];
    assert_eq!(
        r.settings.nagle,
        Nagle::On,
        "nagle leaked across open_active"
    );
    assert_eq!(
        r.settings.reports,
        ReportSwitch::On,
        "reports.enabled leaked across open_active"
    );
    assert_eq!(r.settings.tos, 0, "tos leaked across open_active");
    assert_eq!(
        r.settings.hop_limit, None,
        "hop_limit leaked across open_active"
    );
    assert_eq!(
        r.settings.keep_alive_ms, FAR,
        "keep_alive_ms leaked across open_active"
    );
    assert_eq!(
        r.settings.user_timeout_ms, FAR,
        "user_timeout_ms leaked across open_active"
    );
    assert_eq!(
        r.incarnation.idle,
        Idle::Off,
        "idle leaked across open_active"
    );
    assert_eq!(
        r.incarnation.keep_alive_at, FAR,
        "keep_alive_at leaked across open_active"
    );
    assert_eq!(
        r.incarnation.user_timeout_at, FAR,
        "user_timeout_at leaked across open_active"
    );
    assert_eq!(
        r.incarnation.retrans.retransmissions,
        RetransLimits::DEFAULT.retransmissions,
        "the R1 retransmission count leaked across open_active"
    );
    assert_eq!(
        r.settings.r2_ms,
        fictionet_layer_tcp::Settings::DEFAULT.r2_ms,
        "r2_ms leaked across open_active"
    );
    assert_eq!(
        r.settings.ack_delay_ms, 0,
        "ack_delay_ms leaked across open_active"
    );
    assert_eq!(
        r.incarnation.challenge,
        ChallengeLimit::DEFAULT,
        "challenge leaked across open_active"
    );
    assert!(
        !r.settings.offer_timestamps,
        "offer_timestamps leaked across open_active"
    );
    assert_eq!(
        r.incarnation.ecn.enabled,
        Ecn::Off,
        "ecn leaked across open_active"
    );
    assert_eq!(
        r.settings.algorithm,
        Algorithm::Reno,
        "cc.algorithm leaked across open_active"
    );
    assert_eq!(
        r.incarnation.cold_mask, 0,
        "cold_mask leaked across open_active"
    );

    // Mutate settings again, abort, then reuse slot 0 via open_passive.
    a.rows[0].set_tos(0x40);
    a.rows[0].set_nagle(false);
    a.rows[0].set_keep_alive(4_000);
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    #[cfg(feature = "cubic")]
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    a.rows[0].abort().expect("abort 2");
    let _ = crate::common::pull(&mut a, &mut out, now + 25);

    a.listen(0, 8080, Bound::Any).expect("re-open passive");
    let r = &a.rows[0];
    assert_eq!(
        r.settings.nagle,
        Nagle::On,
        "nagle leaked across open_passive"
    );
    assert_eq!(r.settings.tos, 0, "tos leaked across open_passive");
    assert_eq!(
        r.settings.keep_alive_ms, FAR,
        "keep_alive_ms leaked across open_passive"
    );
    assert_eq!(
        r.incarnation.idle,
        Idle::Off,
        "idle leaked across open_passive"
    );
    assert!(
        !r.settings.offer_timestamps,
        "offer_timestamps leaked across open_passive"
    );
    assert_eq!(
        r.incarnation.ecn.enabled,
        Ecn::Off,
        "ecn leaked across open_passive"
    );
    assert_eq!(
        r.settings.algorithm,
        Algorithm::Reno,
        "cc.algorithm leaked across open_passive"
    );
    assert_eq!(
        r.incarnation.cold_mask, 0,
        "cold_mask leaked across open_passive"
    );

    // 2. Listener settings MUST inherit through accept_syn into SynReceived.
    a.rows[0].set_tos(0x18);
    a.rows[0].set_nagle(false);
    a.rows[0].set_keep_alive(7_000);
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    #[cfg(feature = "cubic")]
    a.rows[0].set_congestion_control(Algorithm::Cubic);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&peer_net, 22000, 8080, 1234, 0, SYN, 1024, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, now + 35),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(a.rows[0].settings.tos, 0x18, "accept_syn lost listener tos");
    assert_eq!(
        a.rows[0].settings.nagle,
        Nagle::Off,
        "accept_syn lost listener nagle"
    );
    assert_eq!(
        a.rows[0].settings.keep_alive_ms, 7_000,
        "accept_syn lost listener keep_alive_ms"
    );
    assert!(
        a.rows[0].settings.offer_timestamps,
        "accept_syn lost listener offer_timestamps"
    );
    assert_eq!(
        a.rows[0].incarnation.ecn.enabled,
        Ecn::On,
        "accept_syn lost listener ecn"
    );
    #[cfg(feature = "cubic")]
    assert_eq!(
        a.rows[0].settings.algorithm,
        Algorithm::Cubic,
        "accept_syn lost listener cc.algorithm"
    );
}

/// Reusing a closed slot via `open_active` MUST reset
/// `recv.irs = CYCLE` so `recv.irs <= recv.next` holds when the previous
/// incarnation had `recv.irs > CYCLE`.
#[test]
fn reg_slot_reuse_open_active_resets_recv_irs_to_cycle() {
    let mut a = make_host(1, RESETS, 43);
    let mut b = make_host(1, RESETS, 44);
    establish_pair(&mut a, &mut b, 0, 21100, 80, 100);
    // Peer's ISN is non-zero (seeded), or force recv.irs strictly above CYCLE.
    if a.rows[0].incarnation.recv.irs == CYCLE {
        a.rows[0].incarnation.recv.irs = CYCLE + 5000;
    }
    assert!(a.rows[0].incarnation.recv.irs > CYCLE);

    a.rows[0].abort().expect("abort");
    let mut out = vec![0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut out, 110);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);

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
        a.rows[0].incarnation.recv.irs, CYCLE,
        "open_active left stale recv.irs={} > recv.next={} (CYCLE)",
        a.rows[0].incarnation.recv.irs, a.rows[0].incarnation.recv.next
    );
    assert!(a.rows[0].incarnation.recv.irs <= a.rows[0].incarnation.recv.next);
}

/// `update_window_scaled` MUST use RFC 9293 §3.10.7.4 32-bit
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
    a.rows[0].incarnation.send.wl1 = CYCLE + 100;
    a.rows[0].incarnation.send.window = 2000;
    a.rows[0].incarnation.recv.next = CYCLE + (1u64 << 31) + 1100;
    a.rows[0].incarnation.recv.edge = a.rows[0].incarnation.recv.next + 1024;
    let seg1 = build_seg(
        &peer_net,
        80,
        21200,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        4096,
        b"z",
    );
    assert_eq!(
        a.take(&peer_net, &seg1, Syns::Taken, 110),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(
        a.rows[0].incarnation.send.window, 2000,
        "update_window_scaled used 64-bit < instead of 32-bit lt32 across > 2 GiB gap"
    );

    // Case 2: wl1 == position (mod 2^32) with wl2 and ack > 2^31 apart.
    // 64-bit `wl2 <= ack` was true, whereas 32-bit `le32(wire(wl2), wire(ack))` is false.
    a.rows[0].incarnation.send.wl1 = a.rows[0].incarnation.recv.next;
    a.rows[0].incarnation.send.wl2 = CYCLE + 100;
    a.rows[0].incarnation.send.una = CYCLE + (1u64 << 31) + 1100;
    a.rows[0].incarnation.send.next = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.send.max = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.send.window = 3000;
    let seg2 = build_seg(
        &peer_net,
        80,
        21200,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        5120,
        b"w",
    );
    assert_eq!(
        a.take(&peer_net, &seg2, Syns::Taken, 120),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(
        a.rows[0].incarnation.send.window, 3000,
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
    let (_n, out_net) = crate::common::pull(&mut a, &mut buf, 110).expect("must emit SYN,ACK");
    assert_eq!(out_net, local_net);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let iss = wire(a.rows[0].incarnation.send.iss);

    // 2. Application calls CLOSE in SynReceived with no pending text.
    a.rows[0]
        .close()
        .expect("close in SynReceived must succeed");
    assert_eq!(
        a.rows[0].incarnation.state,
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
    let (rst_len, _) = crate::common::pull(&mut a, &mut buf, 125).expect("must emit owed <RST>");
    let rst_dec = segment::decode(&local_net, &buf[..rst_len]).expect("malformed RST");
    assert_ne!(
        rst_dec.fields.flags & fictionet_layer_tcp::RST,
        0,
        "expected <RST> reply"
    );
    assert_eq!(rst_dec.fields.sequence, iss, "RST seq must equal SEG.ACK");

    // 4. Next pull emits <FIN,ACK> and transitions atomically to FinWait1.
    let (fin_len, _) =
        crate::common::pull(&mut a, &mut buf, 130).expect("must emit queued <FIN,ACK>");
    let fin_dec = segment::decode(&local_net, &buf[..fin_len]).expect("malformed FIN");
    assert_ne!(fin_dec.fields.flags & FIN, 0, "expected <FIN> bit set");
    assert_eq!(
        a.rows[0].incarnation.state,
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
    let _ = crate::common::pull(&mut a, &mut buf, 100).unwrap();
    a.rows[0].incarnation.state = State::TimeWait;
    a.rows[0].incarnation.timers.time_wait = 100 + 2 * MSL_MS;
    a.rows[0].incarnation.timers.settle();

    // A SYN|FIN with strictly greater seq MUST NOT reopen TIME-WAIT.
    let syn_fin = build_seg(&peer_net, 22223, 8080, 6000, 0, SYN | FIN, 4096, &[]);
    let _ = a.take(&peer_net, &syn_fin, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].incarnation.state,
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
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);

    // Prepare seats a non-zero ISN in send.iss/send.max without emitting <SYN,ACK>.
    assert!(a.prepare(105).is_some());
    assert_eq!(
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.send.iss
    );
    assert_ne!(
        wire(a.rows[0].incarnation.send.iss),
        0,
        "expected non-zero seated ISN"
    );

    // ABORT before <SYN,ACK> is emitted must queue <SEQ=0><CTL=RST>.
    a.rows[0].abort().unwrap();
    let mut buf = [0u8; 256];
    let (rst_len, _) = crate::common::pull(&mut a, &mut buf, 106).expect("must emit abort <RST>");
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
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_ne!(a.rows[0].incarnation.keep_alive_at, FAR);
    assert_ne!(a.rows[0].incarnation.timers.idle, FAR);

    a.rows[0].close().expect("established close");
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        a.rows[0].incarnation.keep_alive_at, FAR,
        "keep_alive_at must be disarmed in FinWait1"
    );
    assert_eq!(
        a.rows[0].incarnation.timers.idle, FAR,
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
        early_runs: 4,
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
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let generation = a.rows[0].generation;

    // Call ABORT after 2 * MSL_MS without ticking first.
    let ans = a.host_call(
        100 + 2 * MSL_MS + 50,
        TcpHostCall::Abort {
            name: fictionet_interface_streams::tcp::TcpName { row: 0, generation },
        },
    );
    assert_eq!(
        ans,
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist),
        "expired TIME-WAIT must expire normally and refuse ABORT"
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert!(a.reports_owed, "ClosedNormally report must be owed");
}

/// Exact `twAnchor == FAR - 2 * MSL_MS` boundary: `timers.time_wait` saturates
/// to `FAR`, and the row itself reads `now == FAR` as due. The host never
/// runs at `FAR`: the network side's `prepare` at `now == FAR` runs at
/// `FAR - 1` (`seq::clock_at`), before the deadline, so `TIME-WAIT` holds and
/// nothing is owed.
#[test]
fn reg_time_wait_exact_far_boundary_holds_at_u64_max() {
    let mut a = make_host(1, RESETS, 32);
    let mut b = make_host(1, RESETS, 33);
    establish_pair(&mut a, &mut b, 0, 19001, 80, 100);

    let anchor = FAR - 2 * MSL_MS;
    a.rows[0].enter_time_wait(anchor);
    assert_eq!(a.rows[0].incarnation.timers.time_wait, FAR);
    assert!(a.rows[0].incarnation.tw_at_far);
    assert!(!a.rows[0].time_wait_due(FAR - 1));
    assert!(a.rows[0].time_wait_due(FAR));

    assert!(crate::common::prepare(&mut a, FAR).is_none());
    assert_eq!(
        a.rows[0].incarnation.state,
        State::TimeWait,
        "a prepare at FAR runs at FAR - 1, before the deadline"
    );
}

/// When `CLOSE` queued our FIN (`State::FinWait1`, `send.fin = Fin::Queued`,
/// FIN not yet emitted on wire) and the peer's `<FIN>` arrives first, we are
/// the active closer (RFC 9293 §3.10.4, §3.10.7.4, C4) and must enter
/// `State::Closing` (leading to `TIME-WAIT`).
#[test]
fn reg_fin_wait1_queued_fin_peer_fin_enters_closing() {
    let mut a = make_host(1, RESETS, 34);
    let mut b = make_host(1, RESETS, 35);
    establish_pair(&mut a, &mut b, 0, 19002, 80, 100);

    // Local side calls CLOSE (queues FIN, enters FinWait1, does NOT pull yet).
    a.rows[0].close().expect("a close");
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert!(matches!(
        a.rows[0].incarnation.send.fin,
        fictionet_layer_tcp::Fin::Queued
    ));

    // Peer closes and emits its <FIN> first.
    b.rows[0].close().expect("b close");
    let mut buf = [0u8; 256];
    let (len, net) = crate::common::pull(&mut b, &mut buf, 110).expect("b fin");
    let _ = a.take(&net, &buf[..len], Syns::Taken, 115);

    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closing,
        "peer FIN arriving in FinWait1 with queued FIN must enter Closing"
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
    crate::common::row_send(&mut a, 0, b"hi").expect("send");
    assert!(a.prepare(100).is_some());
    a.deferred(100);
    assert!(a.earliest() > 100);

    // Peer sends data at t=1000 -> advances a's clock past deferred_at=100.
    crate::common::row_send(&mut b, 0, b"yo").expect("b send");
    let mut buf = [0u8; 256];
    let (len, net) = crate::common::pull(&mut b, &mut buf, 1000).expect("b data");
    let _ = a.take(&net, &buf[..len], Syns::Taken, 1000);

    assert_eq!(
        a.earliest(),
        0,
        "earliest_deferred must return 0 once host clock advances past deferred_at"
    );
}

/// `listen_again` and `close_row` must clear `keep_alive_at` and
/// `user_timeout_at` to `FAR` so `row_would_owe_reset` never sees stale idle
/// deadlines on a LISTEN or CLOSED row.
#[test]
fn reg_listen_again_and_close_row_clear_idle_deadlines() {
    let mut a = make_host(1, RESETS, 38);
    let mut b = make_host(1, RESETS, 39);
    establish_pair(&mut a, &mut b, 0, 19004, 80, 100);

    a.rows[0].set_keep_alive(5_000);
    a.rows[0].set_user_timeout(10_000);
    assert_ne!(a.rows[0].incarnation.keep_alive_at, FAR);
    a.rows[0].listen_again();
    assert_eq!(a.rows[0].incarnation.keep_alive_at, FAR);
    assert_eq!(a.rows[0].incarnation.user_timeout_at, FAR);

    let mut a2 = make_host(1, RESETS, 48);
    let mut b2 = make_host(1, RESETS, 49);
    establish_pair(&mut a2, &mut b2, 0, 19005, 80, 200);
    a2.rows[0].set_keep_alive(5_000);
    a2.rows[0].set_user_timeout(10_000);
    a2.rows[0].close_row();
    assert_eq!(a2.rows[0].incarnation.keep_alive_at, FAR);
    assert_eq!(a2.rows[0].incarnation.user_timeout_at, FAR);
}

/// User-timeout expiry in `idle_due` must queue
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
    crate::common::row_send(&mut a, 0, b"unacked").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("segment sent");

    // Advance past user timeout (110 + 500 = 610) without ACK.
    a.fire_timers(650);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert!(a.reports_owed);
    match Takes::pull(&mut a, 650) {
        Pulled::Up(Notice::Report(rr)) => {
            assert_eq!(rr.report, TcpReport::UserTimeout);
        }
        _ => panic!("expected Pulled::Up(Notice::Report(TcpReport::UserTimeout))"),
    }
}

/// After at least one unanswered keep-alive probe, both the next
/// keep-alive probe and the keep-alive user-timeout close must wait at least
/// `rto_ms()` past `keep_alive_from` (RFC 9293 §3.8.4 MUST-29).
#[test]
fn reg_keep_alive_repeat_and_timeout_floor_by_rto() {
    let mut a = make_host(1, RESETS, 42);
    let mut b = make_host(1, RESETS, 43);
    establish_pair(&mut a, &mut b, 0, 19007, 80, 100);

    // Very short keep-alive interval (10 ms) < RTO (1000 ms).
    a.rows[0].set_keep_alive(10);
    a.rows[0].set_keep_alive_intvl(10);
    a.rows[0].set_user_timeout(50);
    let rto = a.rows[0].rto_ms();
    assert!(rto >= 1_000);

    // Trigger first keep-alive probe at t=120.
    a.fire_timers(120);
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 120).expect("first keep-alive probe");
    assert_eq!(a.rows[0].incarnation.probes_unanswered, 1);
    assert!(
        a.rows[0].incarnation.keep_alive_at >= 120 + rto,
        "repeat keep-alive must wait at least RTO after previous probe"
    );

    // Trigger second keep-alive probe at t=120+rto.
    let t2 = 120 + rto;
    a.fire_timers(t2);
    let _ = crate::common::pull(&mut a, &mut buf, t2).expect("second keep-alive probe");
    assert_eq!(a.rows[0].incarnation.probes_unanswered, 2);
    assert!(
        a.rows[0].incarnation.user_timeout_at >= t2 + rto,
        "keep-alive user-timeout close must wait at least RTO after last probe"
    );
}

#[test]
fn disabling_keep_alive_clears_probe_state() {
    let mut local = make_host(1, RESETS, 44);
    let mut peer = make_host(1, RESETS, 45);
    let local_port = 19007;
    let peer_port = 80;
    establish_pair(&mut local, &mut peer, 0, local_port, peer_port, 100);
    local.rows[0].set_keep_alive(10);
    local.fire_timers(120);
    let mut buffer = [0; 256];
    let (len, network) =
        crate::common::pull(&mut local, &mut buffer, 120).expect("send keep-alive probe");
    let _ = peer.take(&network, &buffer[..len], Syns::Taken, 120);
    assert_eq!(local.rows[0].incarnation.probes_unanswered, 1);

    local.rows[0].set_keep_alive(FAR);
    let row = &local.rows[0];
    assert!(!row.idle_on());
    let disabled = (
        row.incarnation.probes_unanswered,
        row.incarnation.keep_alive_owed,
    );
    let idle_fields = (
        row.incarnation.last_heard,
        row.incarnation.keep_alive_from,
        row.incarnation.keep_alive_at,
        row.incarnation.user_timeout_at,
    );
    let network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ack = build_seg(
        &network,
        peer_port,
        local_port,
        wire(row.incarnation.recv.next),
        wire(row.incarnation.send.una),
        ACK,
        0,
        &[],
    );
    let _ = local.take(&network, &ack, Syns::Taken, 130);
    let row = &local.rows[0];
    assert_eq!(row.incarnation.send.window, 0);
    assert_eq!(disabled, (0, KeepAlive::No));
    assert_eq!(
        (
            row.incarnation.probes_unanswered,
            row.incarnation.keep_alive_owed
        ),
        disabled
    );
    assert_eq!(
        (
            row.incarnation.last_heard,
            row.incarnation.keep_alive_from,
            row.incarnation.keep_alive_at,
            row.incarnation.user_timeout_at,
        ),
        idle_fields
    );
}

/// A tentative TIME-WAIT reopen starts an active incarnation with the same
/// application configuration. A peer reset restores the prior incarnation.
#[test]
fn reg_reopen_from_time_wait_retains_settings_through_restoration() {
    use fictionet_layer_tcp::{Nagle, Opened};

    let mut a = make_host(1, RESETS, 44);
    let mut b = make_host(1, RESETS, 45);
    establish_pair(&mut a, &mut b, 0, 19008, 80, 100);

    a.rows[0].set_tos(0x28);
    assert!(a.rows[0].set_hop_limit(Some(32)));
    a.rows[0].set_nagle(false);
    a.rows[0].set_challenge_ack_limit(7);
    a.rows[0].set_challenge_ack_interval(5000);
    a.rows[0].enter_time_wait(200);
    let deadline = a.rows[0].incarnation.timers.time_wait;
    let recv_next = a.rows[0].incarnation.recv.next;

    // Peer sends a fresh SYN with sequence number strictly above a.rows[0].incarnation.recv.next
    // to trigger TIME-WAIT reopen.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let next_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(1000);
    let syn_bytes = build_seg(&peer_net, 80, 19008, next_seq, 0, SYN, 4096, &[]);

    let _ = a.take(&peer_net, &syn_bytes, Syns::Taken, 310);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw);
    assert_eq!(a.rows[0].incarnation.opened, Opened::Active);
    assert_eq!(a.rows[0].settings.tos, 0x28);
    assert_eq!(a.rows[0].settings.hop_limit, Some(32));
    assert_eq!(a.rows[0].settings.nagle, Nagle::Off);
    assert_eq!(a.rows[0].settings.challenge_limit, 7);
    assert_eq!(a.rows[0].settings.challenge_interval_ms, 5000);

    a.rows[0].reset();
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].incarnation.timers.time_wait, deadline);
    assert_eq!(a.rows[0].incarnation.recv.next, recv_next);
    assert_eq!(a.rows[0].settings.tos, 0x28);
    assert_eq!(a.rows[0].settings.hop_limit, Some(32));
    assert_eq!(a.rows[0].settings.nagle, Nagle::Off);
    assert_eq!(a.rows[0].settings.challenge_limit, 7);
    assert_eq!(a.rows[0].settings.challenge_interval_ms, 5000);
}

/// `retransmit_timeout` must not arm `timers.persist` in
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
    let _ = crate::common::pull(&mut a, &mut buf, 100).expect("initial SYN");
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    assert_eq!(a.rows[0].incarnation.send.window, 0);

    // Expire RTO in SynSent while send.window == 0 and unsent == 0.
    let rto_at = a.rows[0].incarnation.timers.retransmit;
    assert!(rto_at < FAR);
    a.fire_timers(rto_at);
    assert_eq!(
        a.rows[0].incarnation.timers.persist, FAR,
        "SynSent RTO must not arm timers.persist"
    );
    let _ = crate::common::pull(&mut a, &mut buf, rto_at).expect("retransmitted SYN");
    assert!(
        a.rows[0].incarnation.timers.wake > rto_at,
        "timers.wake must advance strictly past rto_at after SYN retransmit"
    );
}

/// `offer_reset` must not clear `row.reset` and drop the abort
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
    let _ = crate::common::pull(&mut a, &mut buf, 120).expect("first RST (unmatched)");
    let _ = crate::common::pull(&mut a, &mut buf, 121).expect("second RST (abort)");
    assert!(matches!(a.rows[0].reset, Reset::None));
}

/// FIN placement:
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
    let rcv_nxt0 = a.rows[0].incarnation.recv.next;
    let ack_num = wire(a.rows[0].incarnation.send.max);

    // A: out-of-order pure FIN (seq = RCV.NXT + 10, text = 0).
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
        a.rows[0].incarnation.state,
        State::Established,
        "A: OOO pure FIN must not close"
    );
    assert!(
        !a.rows[0].incarnation.recv.fin,
        "A: recv.fin must stay false"
    );
    assert_eq!(
        a.rows[0].incarnation.recv.next, rcv_nxt0,
        "A: recv.next must not advance"
    );
    assert!(
        a.rows[0].incarnation.ack_owed,
        "A: OOO pure FIN must owe an ACK"
    );

    // B: fill receive window completely with text + FIN so FIN lands at recv.edge.
    let wnd = (a.rows[0].incarnation.recv.edge - a.rows[0].incarnation.recv.next) as usize;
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
        a.rows[0].incarnation.recv.next, a.rows[0].incarnation.recv.edge,
        "B: recv.next must stop at recv.edge"
    );
    assert!(
        !a.rows[0].incarnation.recv.fin,
        "B: FIN at recv.edge must not be taken"
    );
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Established,
        "B: must stay Established"
    );

    // Drain receive buffer and advertise fresh window, then test C.
    row_receive(&mut a, 0, wnd).expect("receive_read");
    let mut tx_buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut tx_buf, 125);
    assert!(a.rows[0].incarnation.recv.edge > a.rows[0].incarnation.recv.next);

    // Queue an out-of-order run at RCV.NXT + 5 (post-FIN garbage), then send in-order 4 bytes + FIN.
    let base = a.rows[0].incarnation.recv.next;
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
    assert_eq!(a.rows[0].early.len, 1);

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
    assert!(
        a.rows[0].incarnation.recv.fin,
        "C: in-order FIN must be taken"
    );
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    assert_eq!(
        a.rows[0].incarnation.recv.next,
        base + 5,
        "C: recv.next must be base + 4 + 1 (not include post-FIN early run)"
    );
    assert_eq!(
        a.rows[0].early.len, 0,
        "C: recv.early must be cleared on FIN"
    );
    assert_eq!(
        a.rows[0].recv_buffer.len, 4,
        "C: only 4 pre-FIN bytes buffered"
    );
}

/// A fast retransmit counts when it is emitted. R2 suppresses another
/// retransmission only once the same stall has had a timeout after the one
/// that reached R1 (R2 greater than R1).
#[test]
fn reg_fast_retransmit_respects_r1_and_r2() {
    let mut a = make_host(1, RESETS, 51);
    let mut b = make_host(1, RESETS, 52);
    establish_pair(&mut a, &mut b, 0, 19012, 80, 100);

    // Exchange 1 byte first so SND.UNA advances past initial `recover = ISS`.
    let _ = crate::common::row_send(&mut a, 0, b"x").expect("warmup send");
    settle(&mut a, &mut b, 105);

    // Set R2 = 300 ms (< default RTO = 1000 ms).
    a.rows[0].set_r2(300);
    let _ = crate::common::row_send(&mut a, 0, b"hello world").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data segment");

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw =
        (a.rows[0].incarnation.send.window >> a.rows[0].incarnation.agreed.send_shift) as u16;
    let dup_ack = build_seg(
        &peer_net,
        80,
        19012,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        wnd_raw,
        &[],
    );
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 240);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 245);
    let _ = a.take(&peer_net, &dup_ack, Syns::Taken, 250);
    a.prepare(250).expect("fast retransmit below R2");
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 0);

    a.deferred(250);
    a.unblocked();
    crate::common::pull(&mut a, &mut buf, 460).expect("R2 elapsed but R1 still outstanding");
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 0);
    assert!(!a.rows[0].incarnation.retrans.r1_advised);
    assert!(!crate::common::take_advice(&mut a));

    a.rows[0].set_r2(FAR);
    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        crate::common::pull(&mut a, &mut buf, at).expect("retransmit the unacknowledged data");
    }
    a.rows[0].set_r2(300);
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS
    );
    assert!(a.rows[0].incarnation.retrans.r1_advised);
    a.rows[0].incarnation.send.next = a.rows[0].incarnation.send.una;
    a.rows[0].owes = true;
    let now = a.rows[0].now;
    crate::common::pull(&mut a, &mut buf, now)
        .expect("R2 time passed at R1, but R2 needs one more timeout");

    a.rows[0].set_r2(FAR);
    let at = a.rows[0].incarnation.timers.retransmit;
    crate::common::pull(&mut a, &mut buf, at).expect("the timeout after R1");
    a.rows[0].set_r2(300);
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS + 1
    );
    a.rows[0].incarnation.send.next = a.rows[0].incarnation.send.una;
    a.rows[0].owes = true;
    assert!(
        a.prepare(a.rows[0].now).is_none(),
        "both limits suppress the retry"
    );
}

/// Taking the last deferred reset off the owed queue must clear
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
    assert!(
        crate::common::pull(&mut a, &mut out, 105).is_some(),
        "reset should be emitted"
    );
    assert_eq!(a.deferred_mask, 0);
    assert_eq!(
        a.deferred_at, FAR,
        "deferred_at must reset to FAR once deferred_mask clears"
    );
}

/// `window_offered` must never open `recv.edge` to `LIMIT - 1` or above,
/// keeping `recv.edge < LIMIT - 1` invariant even near the lifted sequence ceiling.
#[test]
fn reg_window_offered_caps_below_limit() {
    let mut a = make_host(1, RESETS, 62);
    let mut b = make_host(1, RESETS, 63);
    establish_pair(&mut a, &mut b, 0, 19013, 80, 100);

    // Move recv.next right near LIMIT - 1 with a small kept window, while room is 1024.
    let limit = 1u64 << 62;
    a.rows[0].incarnation.recv.next = limit - 64;
    a.rows[0].incarnation.recv.edge = limit - 32;
    let offered = a.rows[0].window_offered();
    assert_eq!(
        offered, 62,
        "window_offered must open only to LIMIT - 2, not cross LIMIT - 1"
    );
    assert!(limit - 64 + offered < limit - 1);
}

/// `enter_time_wait` must clear `keep_alive_at` and `user_timeout_at`
/// to `FAR` so no stale idle deadlines survive into `TIME-WAIT`.
#[test]
fn reg_enter_time_wait_clears_idle_deadlines() {
    let mut a = make_host(1, RESETS, 64);
    let mut b = make_host(1, RESETS, 65);
    establish_pair(&mut a, &mut b, 0, 19014, 80, 100);

    a.rows[0].set_keep_alive(1000);
    a.rows[0].set_user_timeout(2000);
    let _ = crate::common::row_send(&mut a, 0, b"hi").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110);
    assert_ne!(a.rows[0].incarnation.user_timeout_at, FAR);

    a.rows[0].enter_time_wait(120);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(
        a.rows[0].incarnation.keep_alive_at, FAR,
        "enter_time_wait must clear keep_alive_at"
    );
    assert_eq!(
        a.rows[0].incarnation.user_timeout_at, FAR,
        "enter_time_wait must clear user_timeout_at"
    );
}

/// `set_tos`, `tx_tos`, and `abort` must clear the low 2 ECN bits so a
/// user-supplied TOS value never leaks ECT(0)/ECT(1) onto non-ECN or `<RST>`
/// segments (RFC 3168 section 6.1.1).
#[test]
fn reg_tos_masks_ecn_bits() {
    let mut a = make_host(1, RESETS, 66);
    let mut b = make_host(1, RESETS, 67);
    establish_pair(&mut a, &mut b, 0, 19015, 80, 100);

    a.rows[0].set_tos(0x2a); // DSCP 10 (0x28) + ECT(0) (0x02)
    assert_eq!(
        a.rows[0].settings.tos, 0x28,
        "set_tos must mask low 2 ECN bits"
    );
    assert_eq!(
        a.rows[0].tx_tos(a.rows[0].incarnation.send.next, 0, ACK),
        0x28,
        "tx_tos on non-ECN ACK must have zero ECN bits"
    );

    // Even if `tos` had low bits set, `abort()` must mask them on the queued RST.
    a.rows[0].settings.tos = 0x2b;
    a.rows[0].abort().expect("abort");
    match a.rows[0].reset {
        Reset::Owed { tos, .. } => assert_eq!(tos, 0x28, "abort RST must mask low 2 ECN bits"),
        other => panic!("expected Reset::Owed, got {other:?}"),
    }
}

/// `check_fast_retrans_r1_r2` setting `r1_advised = true` must
/// refresh `cold_mask` (`COLD_RX`) so the fast ACK path clears `r1_advised`.
#[test]
fn reg_fast_retrans_r1_refreshes_cold_mask() {
    let mut a = make_host(1, RESETS, 68);
    let mut b = make_host(1, RESETS, 69);
    establish_pair(&mut a, &mut b, 0, 19016, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"x").expect("warmup");
    settle(&mut a, &mut b, 105);

    let _ = crate::common::row_send(&mut a, 0, b"hello world").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");

    // Every transmission is lost: the timer retransmits the same data until
    // the retransmission check reaches R1 (`R1_RETRANSMISSIONS`).
    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        assert!(!a.rows[0].incarnation.retrans.r1_advised);
        let now = a.rows[0].incarnation.timers.retransmit;
        a.fire_timers(now);
        assert!(
            crate::common::pull(&mut a, &mut buf, now).is_some(),
            "the retransmission"
        );
    }
    assert!(a.rows[0].incarnation.retrans.r1_advised);
    assert_ne!(
        a.rows[0].incarnation.cold_mask & 0x02,
        0,
        "COLD_RX must be set when r1_advised becomes true"
    );
}

/// `retransmit_timeout` must not advise R1 while zero-window
/// probes are being answered (`zwp_answered`, RFC 9293 §3.8.6.1 MUST-37).
#[test]
fn reg_retransmit_timeout_skips_r1_when_zwp_answered() {
    let mut a = make_host(1, RESETS, 70);
    let mut b = make_host(1, RESETS, 71);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");

    // Simulate zero-window with peer answering ZWP probes.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let zw_ack = build_seg(
        &peer_net,
        80,
        19017,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        0,
        &[],
    );
    a.rows[0].set_user_timeout(60_000);
    let _ = a.take(&peer_net, &zw_ack, Syns::Taken, 120);
    assert_eq!(a.rows[0].incarnation.send.window, 0);

    // Fire the timer past R1_RETRANSMISSIONS probes, each answered.
    let mut probes = 0;
    let mut t = 500;
    while t <= 40_000 {
        a.fire_timers(t);
        while crate::common::pull(&mut a, &mut buf, t).is_some() {
            probes += 1;
            let zw_ack = build_seg(
                &peer_net,
                80,
                19017,
                wire(a.rows[0].incarnation.recv.next),
                wire(a.rows[0].incarnation.send.una),
                ACK,
                0,
                &[],
            );
            let _ = a.take(&peer_net, &zw_ack, Syns::Taken, t + 10);
        }
        assert!(
            !a.rows[0].incarnation.retrans.r1_advised,
            "must not advise R1 while ZWP probes are answered"
        );
        assert!(!a.rows[0].reports.r1);
        t += 500;
    }
    assert!(
        probes > usize::from(fictionet_layer_tcp::R1_RETRANSMISSIONS),
        "{probes} probes"
    );
}

/// Keep-alive timeout with nothing outstanding (`send.max == send.una`)
/// must report `CloseReport::Aborted`, not `CloseReport::UserTimeout`.
#[test]
fn reg_keepalive_timeout_with_nothing_outstanding_reports_aborted() {
    let mut a = make_host(1, RESETS, 72);
    let mut b = make_host(1, RESETS, 73);
    establish_pair(&mut a, &mut b, 0, 19018, 80, 100);
    a.rows[0].set_keep_alive(1000);
    a.rows[0].set_keep_alive_intvl(1000);
    a.rows[0].set_user_timeout(2500);
    assert_eq!(
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.send.una
    );

    // Drive two unanswered keep-alive probes, then let user_timeout expire.
    let mut buf = [0u8; 256];
    assert!(
        crate::common::pull(&mut a, &mut buf, 1100).is_some(),
        "first keep-alive probe"
    );
    assert!(
        crate::common::pull(&mut a, &mut buf, 2100).is_some(),
        "second keep-alive probe"
    );
    let _ = a.prepare(3500);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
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
                "must not emit UserTimeout when nothing is outstanding"
            );
            if matches!(
                rr.report,
                fictionet_interface_streams::tcp::TcpReport::Aborted
            ) {
                got_aborted = true;
            }
        }
    }
    assert!(got_aborted, "expected TcpReport::Aborted");
}

/// PAWS must invalidate `TS.Recent` after 24 days idle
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
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.recv_cold.ts_recent_at, 100);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let old_ts = a.rows[0].incarnation.ts_recent.wrapping_sub(5);
    let out = Outgoing {
        source_port: 80,
        destination_port: 19019,
        sequence: wire(a.rows[0].incarnation.recv.next),
        acknowledgment: wire(a.rows[0].incarnation.send.una),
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
    assert_eq!(a.rows[0].recv_buffer.len, 0, "PAWS must reject within 24d");

    // Past 24 days: PAWS invalidates TS.Recent, segment accepted and ts_recent updated.
    let after_24d = 100 + 2_073_600_000 + 1;
    let _ = a.take(&peer_net, &pkt, Syns::Taken, after_24d);
    assert_eq!(
        a.rows[0].recv_buffer.len, 4,
        "segment past 24d idle must bypass PAWS"
    );
    assert_eq!(a.rows[0].incarnation.ts_recent, old_ts);
    assert_eq!(a.rows[0].incarnation.recv_cold.ts_recent_at, after_24d);
}

/// Segments dropped by the ACK checks:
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
    assert_eq!(a.rows[0].incarnation.state, State::Established);

    a.rows[0].incarnation.ecn.ece_owed = true;
    a.rows[0].set_challenge_ack_limit(0);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let new_ts = a.rows[0].incarnation.ts_recent.wrapping_add(77);
    // Bad ACK (past SND.MAX) carrying CWR=1 and a newer TSval at SEG.SEQ <= Last.ACK.sent.
    let out = Outgoing {
        source_port: 80,
        destination_port: 19020,
        sequence: wire(a.rows[0].incarnation.recv.next),
        acknowledgment: wire(a.rows[0].incarnation.send.max + 500),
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

    let old_ts = a.rows[0].incarnation.ts_recent;
    let _ = a.take(&peer_net, &pkt, Syns::Taken, 200);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, old_ts,
        "RFC 5961 §5.2: check 5 bad-ACK drop must NOT move TS.Recent"
    );
    assert!(
        a.rows[0].incarnation.ecn.ece_owed,
        "CWR on a dropped bad-ACK must NOT clear ece_owed"
    );
    assert!(
        a.rows[0].incarnation.ack_owed && a.rows[0].owes,
        "check 5 bad-ACK must owe an unthrottled ACK even with challenge limit 0"
    );
}

/// When an arriving SYN hits an expired TCB (e.g. 2MSL TIME-WAIT)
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
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    a.rows[0].enter_time_wait(200);
    // Slot 1 is a listener on port 80.
    a.rows[1]
        .open_passive(80, Bound::Any, 1)
        .expect("open_passive");

    // After 2MSL expires, a fresh SYN from the same peer 4-tuple arrives.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&peer_net, 19021, 80, 9999, 0, SYN, 4096, &[]);
    let after_2msl = 200 + 2 * MSL_MS + 10;
    let _ = a.take(&peer_net, &syn, Syns::Taken, after_2msl);

    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "slot 0 expired to Closed"
    );
    assert_eq!(
        a.rows[1].incarnation.state,
        State::SynReceived,
        "SYN must re-dispatch to Listen slot 1 instead of sending RST"
    );
    assert_eq!(a.owed_len, 0, "must not queue a CLOSED-port RST");
}

/// `can_reopen_time_wait` must check `lt32(peerFinSeq, seg.seq)`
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
    let peer_fin_seq = wire(a.rows[0].incarnation.recv.next).wrapping_sub(1);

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
    a.rows[0].incarnation.agreed.stamps = Stamps::On;
    a.rows[0].incarnation.ts_recent = 500;
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq, Some((600, 0)))),
        "old SEG.SEQ == peerFinSeq must not reopen even if TSval > ts_recent"
    );
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_sub(10), Some((600, 0)))),
        "old SEG.SEQ < peerFinSeq must not reopen even if TSval > ts_recent"
    );

    // Counterexample 2: exact 2^31 wrap boundary (SEG.SEQ = peerFinSeq + 2^31).
    let half = peer_fin_seq.wrapping_add(1u32 << 31);
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(half, Some((600, 0)))),
        "SEG.SEQ == peerFinSeq + 2^31 must not reopen (Stamps::On)"
    );
    a.rows[0].incarnation.agreed.stamps = Stamps::Off;
    assert!(
        !a.rows[0].can_reopen_time_wait(&make_syn(half, None)),
        "SEG.SEQ == peerFinSeq + 2^31 must not reopen (Stamps::Off)"
    );

    // Positive check: SEG.SEQ = peerFinSeq + 1 (= wire(recv.next)) MUST reopen.
    assert!(
        a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_add(1), None)),
        "SEG.SEQ == peerFinSeq + 1 must reopen (Stamps::Off)"
    );
    a.rows[0].incarnation.agreed.stamps = Stamps::On;
    assert!(
        a.rows[0].can_reopen_time_wait(&make_syn(peer_fin_seq.wrapping_add(1), Some((600, 0)))),
        "SEG.SEQ == peerFinSeq + 1 with fresh TSval must reopen (Stamps::On)"
    );
}

/// - An idle restart that lowers `cwnd` with `Ecn::On` owes no CWR: CWR
///   answers an ECN-Echo, and an idle restart is not one (RFC 3168 §6.1.2).
/// - `row_would_owe_reset` must NOT refuse a segment with `Untaken` solely
///   because `keep_alive_at` is due when `user_timeout_at` is `FAR` (keep-alive
///   expiry itself never closes the row).
#[test]
fn reg_idle_restart_owes_no_cwr_and_keep_alive_at_does_not_block_take() {
    use fictionet_layer_tcp::Ecn;
    let mut a = make_host(1, 1, 82);
    let mut b = make_host(1, 1, 83);
    establish_pair(&mut a, &mut b, 0, 19023, 80, 10);

    // Part 1: an idle restart with Ecn::On lowers cwnd and owes no CWR.
    a.rows[0].incarnation.agreed.ecn = Ecn::On;
    a.rows[0].incarnation.ecn.cwr_owed = false;
    a.rows[0].incarnation.congestion.cwnd = 10 * a.rows[0].incarnation.congestion.mss;
    let prev_cwnd = a.rows[0].incarnation.congestion.cwnd;
    crate::common::row_send(&mut a, 0, b"after idle").expect("send");
    let after_idle = 10 + 10_000;
    let mut out = [0u8; 1500];
    let emitted = crate::common::pull(&mut a, &mut out, after_idle);
    assert!(emitted.is_some(), "should emit segment after idle");
    assert!(
        a.rows[0].incarnation.congestion.cwnd < prev_cwnd,
        "idle restart should lower cwnd"
    );
    assert!(
        !a.rows[0].incarnation.ecn.cwr_owed,
        "idle restart lowering cwnd with Ecn::On owes no CWR"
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
    let ka_due = c.rows[0].incarnation.keep_alive_at;
    assert_ne!(ka_due, FAR);
    assert_eq!(c.rows[0].incarnation.user_timeout_at, FAR);
    let data_seg = build_seg(
        &other_net,
        80,
        19024,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.una),
        ACK,
        1024,
        b"hi",
    );
    assert_eq!(
        c.take(&other_net, &data_seg, Syns::Taken, ka_due + 1),
        fictionet_layer_tcp::Arrived::Row(0),
        "keep_alive_at due must not cause Untaken when user_timeout_at is FAR"
    );
}

/// ECN and duplicate-ACK accounting, and `TcpSetting::R1Ms`:
/// - Advancing ECE=1 ACK must clear `duplicate_acks` and exit/deflate
///   `Recovery::Fast` when `ack > recover`.
/// - `handle_ece` must never increase `ssthresh` or `cwnd` (Reno & CUBIC).
/// - `ecn.timer_hold` must survive `ack >= send.max` and arm even when
///   `una < reduced_until` if `cwnd <= mss`.
/// - FIN-ACKs are never duplicate ACKs, and `duplicate` matches the raw
///   16-bit window of the last incoming ACK segment.
/// - Reno `duplicate_ack` leaves `ssthresh`/`cwnd` unchanged when
///   `!covers(una, recover)`.
/// - `Call::Set(TcpSetting::R1Ms(..))` leaves R1 at `R1_RETRANSMISSIONS`.
/// - 3rd dup ACK in a successive loss window caps `cwnd`/`ssthresh`
///   below prior values per RFC 5681 §4.3.
#[test]
fn reg_micro_bundle_2f_ece_dup_ack_r1_and_successive_loss() {
    use fictionet_interface_streams::tcp::TcpSetting;
    use fictionet_layer_tcp::{Algorithm, Ecn, Recovery};
    const ECE: u8 = 0x40;

    // 1. TcpSetting::R1Ms via apply_setting leaves R1 a fixed count.
    let mut a = make_host(1, RESETS, 86);
    let mut b = make_host(1, RESETS, 87);
    establish_pair(&mut a, &mut b, 0, 19030, 80, 100);
    let orig_retrans = a.rows[0].incarnation.retrans;
    a.rows[0].apply_setting(TcpSetting::R1Ms(123));
    assert_eq!(a.rows[0].incarnation.retrans, orig_retrans);
    assert_eq!(fictionet_layer_tcp::R1_RETRANSMISSIONS, 3);

    // 2. Reno duplicate_ack when !covers(una, recover) leaves cwnd/ssthresh intact.
    let _ = crate::common::row_send(&mut a, 0, b"hello world").expect("send");
    let mut out = [0u8; 1500];
    let _ = crate::common::pull(&mut a, &mut out, 110).expect("data");
    // Right after handshake una == iss + 1, recover == iss, so !covers(una, recover).
    let prev_ssthresh = a.rows[0].incarnation.congestion.ssthresh;
    let prev_cwnd = a.rows[0].incarnation.congestion.cwnd;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd = a.rows[0].incarnation.last_rx_ack_window;
    let dup = build_seg(
        &peer_net,
        80,
        19030,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        wnd,
        &[],
    );
    for t in [120, 121, 122] {
        let _ = a.take(&peer_net, &dup, Syns::Taken, t);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert_eq!(a.rows[0].incarnation.congestion.ssthresh, prev_ssthresh);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, prev_cwnd);

    // 3. FIN-ACK must NOT increment duplicate_acks.
    a.rows[0].incarnation.congestion.duplicate_acks = 0;
    let fin_ack = build_seg(
        &peer_net,
        80,
        19030,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK | FIN,
        wnd,
        &[],
    );
    let _ = a.take(&peer_net, &fin_ack, Syns::Taken, 125);
    assert_eq!(
        a.rows[0].incarnation.congestion.duplicate_acks, 0,
        "FIN-ACK must not count as duplicate ACK"
    );

    // 4. ECN ECE handling on advancing ACK, monotonicity, and timer_hold.
    let mut c = make_host(1, RESETS, 88);
    let mut d = make_host(1, RESETS, 89);
    establish_pair(&mut c, &mut d, 0, 19031, 80, 100);
    c.rows[0].incarnation.agreed.ecn = Ecn::On;
    c.rows[0].settings.algorithm = Algorithm::Reno;
    c.rows[0].refresh_cold_mask();
    let _ = crate::common::row_send(&mut c, 0, b"ecn payload").expect("send");
    let _ = crate::common::pull(&mut c, &mut out, 110).expect("data");
    // Put c in Fast recovery with small ssthresh and cwnd > ssthresh, then send advancing ECE=1 ACK.
    let mss = c.rows[0].incarnation.congestion.mss;
    c.rows[0].incarnation.congestion.recovery = Recovery::Fast;
    c.rows[0].incarnation.congestion.duplicate_acks = 3;
    c.rows[0].incarnation.congestion.recover = c.rows[0].incarnation.send.una;
    c.rows[0].incarnation.congestion.ssthresh = 2 * mss;
    c.rows[0].incarnation.congestion.cwnd = 5 * mss;
    c.rows[0].incarnation.ecn.reduced_until = c.rows[0].incarnation.send.max; // already reduced this window
    let ece_adv = build_seg(
        &peer_net,
        80,
        19031,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.max),
        ACK | ECE,
        c.rows[0].incarnation.last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_adv, Syns::Taken, 130);
    assert_eq!(
        c.rows[0].incarnation.congestion.duplicate_acks, 0,
        "an advancing ECE=1 ACK must clear duplicate_acks"
    );
    assert_eq!(
        c.rows[0].incarnation.congestion.recovery,
        Recovery::None,
        "an advancing ECE=1 ACK past recover must leave fast recovery"
    );
    assert!(
        c.rows[0].incarnation.congestion.cwnd <= c.rows[0].incarnation.congestion.ssthresh,
        "cwnd must deflate <= ssthresh on recovery exit with ECE=1"
    );

    // RFC 3168 §6.1.2: cwnd <= mss with ECE=1 suppresses timer_hold when
    // una < reduced_until (already reduced this window), and arms timer_hold on
    // a fresh window (una >= reduced_until && max > reduced_until) without
    // cancelling retransmit when ack >= send.max.
    let _ = crate::common::row_send(&mut c, 0, b"more").expect("send");
    let _ = crate::common::pull(&mut c, &mut out, 140).expect("data");
    c.rows[0].incarnation.congestion.cwnd = mss;
    c.rows[0].incarnation.ecn.reduced_until = c.rows[0].incarnation.send.max + 10;
    let ece_hold_old = build_seg(
        &peer_net,
        80,
        19031,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.una),
        ACK | ECE,
        c.rows[0].incarnation.last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_hold_old, Syns::Taken, 145);
    assert!(
        !c.rows[0].incarnation.ecn.timer_hold,
        "repeated ECE inside reduced window must NOT arm timer_hold"
    );
    c.rows[0].incarnation.ecn.reduced_until = c.rows[0].incarnation.send.una;
    let ece_hold = build_seg(
        &peer_net,
        80,
        19031,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.max),
        ACK | ECE,
        c.rows[0].incarnation.last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_hold, Syns::Taken, 150);
    assert!(
        c.rows[0].incarnation.ecn.timer_hold,
        "fresh-window ECE at cwnd<=mss must arm timer_hold"
    );
    assert_ne!(
        c.rows[0].incarnation.timers.retransmit, FAR,
        "ack >= send.max must not cancel retransmit timer while timer_hold is true"
    );

    // 5. Successive loss window caps cwnd < prev_cwnd and ssthresh < prev_ssthresh.
    let mut e = make_host(1, RESETS, 90);
    let mut f = make_host(1, RESETS, 91);
    establish_pair(&mut e, &mut f, 0, 19032, 80, 100);
    let _ = crate::common::row_send(&mut e, 0, b"warmup").expect("warmup");
    settle(&mut e, &mut f, 105);
    let _ = crate::common::row_send(&mut e, 0, &[b'A'; 4000]).expect("send");
    let _ = crate::common::pull(&mut e, &mut out, 110);
    let _ = crate::common::pull(&mut e, &mut out, 110);
    let emss = e.rows[0].incarnation.congestion.mss;
    e.rows[0].incarnation.congestion.cwnd = 4 * emss;
    e.rows[0].incarnation.congestion.ssthresh = 6 * emss;
    e.rows[0].incarnation.send_cold.prev_loss_start = e.rows[0].incarnation.send.una;
    e.rows[0].incarnation.send_cold.prev_loss_end = e.rows[0].incarnation.send.max + 1000;
    e.rows[0].refresh_cold_mask();
    let e_wnd = e.rows[0].incarnation.last_rx_ack_window;
    let dup_e = build_seg(
        &peer_net,
        80,
        19032,
        wire(e.rows[0].incarnation.recv.next),
        wire(e.rows[0].incarnation.send.una),
        ACK,
        e_wnd,
        &[],
    );
    for t in [120, 121, 122] {
        let _ = e.take(&peer_net, &dup_e, Syns::Taken, t);
    }
    assert_eq!(e.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert!(e.rows[0].owes, "3rd dup ACK should trigger fast retransmit");
    assert!(
        e.rows[0].incarnation.congestion.cwnd < 4 * emss
            && e.rows[0].incarnation.congestion.cwnd <= e.rows[0].incarnation.congestion.ssthresh,
        "successive-window loss must lower cwnd <= ssthresh and < prev_cwnd"
    );
    assert!(
        e.rows[0].incarnation.congestion.ssthresh < 6 * emss,
        "successive-window loss must lower ssthresh < prev_ssthresh"
    );
}

fn make_large_host(rows: usize, buf_bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: buf_bytes,
        send_bytes: buf_bytes,
        runs: 16,
        early_runs: 16,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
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
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit layout")
}

/// Zero-window probing with default settings (keep-alive and user
/// timeout off) keeps the connection open as long as the peer answers probes
/// (RFC 9293 §3.8.6.1 MUST-37).
#[test]
fn reg_zwp_answered_default_settings_stays_open() {
    use fictionet_layer_tcp::Answered;
    let mut a = make_host(1, RESETS, 70);
    let mut b = make_host(1, RESETS, 71);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    let zw = build_seg(
        &peer_net,
        80,
        19017,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.max),
        ACK,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &zw, Syns::Taken, 120);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    let _ = crate::common::row_send(&mut a, 0, b"more").expect("send");
    let mut probes = 0u32;
    let mut t = 121u64;
    while t < 600_000 {
        while crate::common::pull(&mut a, &mut buf, t).is_some() {
            probes += 1;
            let ack = build_seg(
                &peer_net,
                80,
                19017,
                wire(a.rows[0].incarnation.recv.next),
                wire(a.rows[0].incarnation.send.una),
                ACK,
                0,
                &[],
            );
            let _ = a.take(&peer_net, &ack, Syns::Taken, t + 1);
            assert_eq!(a.rows[0].incarnation.probe_answered, Answered::Yes);
        }
        assert_ne!(
            a.rows[0].incarnation.state,
            State::Closed,
            "closed at t={t} after {probes} answered probes"
        );
        t += 50;
    }
    assert!(probes >= 8, "expected multiple probes over 600s");
}

#[test]
fn zero_window_timeout_advances_the_recovery_point() {
    let mut a = make_host(1, RESETS, 72);
    let mut b = make_host(1, RESETS, 73);
    establish_pair(&mut a, &mut b, 0, 19018, 80, 100);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut frame = [0u8; 256];
    crate::common::pull(&mut a, &mut frame, 110).expect("data");
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ack = a.rows[0].incarnation.send.una + 1;
    let window_close = build_seg(
        &peer,
        80,
        19018,
        wire(a.rows[0].incarnation.recv.next),
        wire(ack),
        ACK,
        0,
        &[],
    );
    let _ = a.take(&peer, &window_close, Syns::Taken, 120);
    let before = &a.rows[0];
    assert_eq!(before.incarnation.send.window, 0);
    assert_eq!(before.incarnation.send.una, ack);
    assert!(before.incarnation.send.una < before.incarnation.send.max);
    assert!(before.incarnation.congestion.recover < before.incarnation.send.una);
    let highest_sent = before.incarnation.send.max - 1;
    let flight = before.incarnation.send.max - before.incarnation.send.una;
    let deadline = before.incarnation.timers.retransmit;
    assert!(deadline < FAR);
    let _ = crate::common::pull(&mut a, &mut frame, deadline);
    let after = &a.rows[0];
    assert_eq!(after.incarnation.congestion.recover, highest_sent);
    // RFC 5681 section 3.1: ordinary text outstanding in a closed window makes
    // this a loss timeout: cwnd falls to SMSS and ssthresh follows equation (4).
    let mss = after.incarnation.congestion.mss;
    assert_eq!(after.incarnation.congestion.cwnd, mss);
    assert_eq!(
        after.incarnation.congestion.ssthresh,
        (flight / 2).max(2 * mss)
    );
}

/// Under a zero window, R1/R2 count from `probe_since` (the first
/// unanswered probe after the last zero-window ACK), NOT from `una_since`.
#[test]
fn reg_zwp_probe_since_counts_from_first_unanswered_probe() {
    let mut a = make_host(1, RESETS, 72);
    let mut b = make_host(1, RESETS, 73);
    establish_pair(&mut a, &mut b, 0, 19018, 80, 100);
    a.rows[0].set_r2(20_000);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    let zw = build_seg(
        &peer_net,
        80,
        19018,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.max),
        ACK,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &zw, Syns::Taken, 120);
    let _ = crate::common::row_send(&mut a, 0, b"more").expect("send");

    // Answer probes for 30s (> R2 = 20s).
    let mut t = 121u64;
    while t < 30_000 {
        while crate::common::pull(&mut a, &mut buf, t).is_some() {
            let ack = build_seg(
                &peer_net,
                80,
                19018,
                wire(a.rows[0].incarnation.recv.next),
                wire(a.rows[0].incarnation.send.una),
                ACK,
                0,
                &[],
            );
            let _ = a.take(&peer_net, &ack, Syns::Taken, t + 1);
            assert_eq!(a.rows[0].incarnation.retrans.probe_since, FAR);
        }
        assert_ne!(a.rows[0].incarnation.state, State::Closed);
        t += 50;
    }

    // Now peer goes silent. First unanswered probe sets `probe_since`; the
    // connection must stay open until at least `first_unanswered + 20_000`
    // (not abort on the first expiry after silence).
    let mut first_unanswered = None;
    while t < 300_000 && a.rows[0].incarnation.state != State::Closed {
        if crate::common::pull(&mut a, &mut buf, t).is_some() && first_unanswered.is_none() {
            first_unanswered = Some(t);
            assert_eq!(a.rows[0].incarnation.retrans.probe_since, t);
        }
        t += 50;
    }
    let start = first_unanswered.expect("expected an unanswered probe");
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "should close after R2"
    );
    assert!(
        t >= start + 20_000,
        "closed too early at t={t} < first_unanswered({start}) + R2(20_000)"
    );
}

/// A deferred resend still counts once at its timeout. R2 is greater than R1:
/// once the R2 deadline has elapsed after R1 is reached, the held resend still
/// goes, and the next timeout closes under both limits.
#[test]
fn reg_deferred_retransmission_enforces_r1_r2() {
    let mut a = make_host(1, RESETS, 90);
    let mut b = make_host(1, RESETS, 91);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let w = crate::common::pull(&mut a, &mut buf, 100).expect("syn");
    let _ = b.take(&w.1, &buf[..w.0], Syns::Taken, 100);
    let w = crate::common::pull(&mut b, &mut buf, 100).expect("syn-ack");
    let _ = a.take(&w.1, &buf[..w.0], Syns::Taken, 500);
    while let Some(w) = crate::common::pull(&mut a, &mut buf, 500) {
        let _ = b.take(&w.1, &buf[..w.0], Syns::Taken, 500);
    }
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let _ = crate::common::pull(&mut a, &mut buf, 600).expect("data at 600");
    let una_since = a.rows[0].incarnation.retrans.una_since;

    // The timer retransmits the data, lost, until one short of R1.
    for _ in 1..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        let _ = crate::common::pull(&mut a, &mut buf, at).expect("retransmission");
    }
    assert!(!a.rows[0].incarnation.retrans.r1_advised);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    // R2 falls 200 ms after the RTO that reaches R1.
    let r2 = expiry - una_since + 200;
    a.rows[0].set_r2(r2);

    // The third due timeout reaches R1 even though its resend is deferred.
    a.prepare(expiry).expect("retransmission prepared");
    assert!(a.rows[0].incarnation.retrans.r1_advised);
    assert!(a.rows[0].reports.r1);
    assert!(a.reports_owed);
    assert!(a.advice_owed);
    a.deferred(expiry);
    assert!(crate::common::take_advice(&mut a));
    let next_expiry = a.rows[0].incarnation.timers.retransmit;

    let before_r2 = expiry + 100;
    assert!(before_r2 < next_expiry);
    a.unblocked();
    a.prepare(before_r2).expect("retransmission prepared again");
    a.deferred(before_r2);
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS
    );
    assert!(!crate::common::take_advice(&mut a));

    let after_r2 = una_since + r2 + 50;
    assert!(after_r2 < next_expiry);
    a.unblocked();
    crate::common::pull(&mut a, &mut buf, after_r2)
        .expect("R2 needs a timeout after R1: the held resend goes");
    assert_eq!(
        a.rows[0].incarnation.retrans.retransmissions,
        fictionet_layer_tcp::R1_RETRANSMISSIONS
    );
    assert!(!crate::common::take_advice(&mut a));
    assert_eq!(a.rows[0].incarnation.state, State::Established);

    let rearmed_expiry = after_r2.saturating_add(a.rows[0].rto_ms());
    assert_eq!(a.rows[0].incarnation.timers.retransmit, rearmed_expiry);
    assert!(rearmed_expiry > next_expiry);
    assert!(crate::common::pull(&mut a, &mut buf, next_expiry).is_none());
    assert_eq!(a.rows[0].incarnation.state, State::Established);

    assert!(crate::common::pull(&mut a, &mut buf, rearmed_expiry).is_none());
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// A retransmission held behind failed address resolution still accrues its
/// timeouts (RFC 9293 section 3.8.3 counts retransmissions of the same
/// segment, and RFC 6298 section 5.5 backs the timer off at each): R1 is
/// reached at the third, with negative advice, and a short R2 closes at the
/// fourth, R2 being greater than R1.
#[test]
fn held_retransmission_accrues_timeouts_to_r1_and_r2() {
    let mut a = make_host(1, RESETS, 134);
    let mut b = make_host(1, RESETS, 135);
    establish_pair(&mut a, &mut b, 0, 19018, 80, 100);
    a.rows[0].set_r2(500);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut out = [0u8; 256];
    crate::common::pull(&mut a, &mut out, 110).expect("original data");
    for k in 1..=fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        a.prepare(at).expect("retransmission offered");
        a.deferred(at);
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, k);
        assert_eq!(a.rows[0].incarnation.state, State::Established);
        assert_eq!(
            crate::common::take_advice(&mut a),
            k == fictionet_layer_tcp::R1_RETRANSMISSIONS,
            "advice at R1, timeout {k}"
        );
    }
    let at = a.rows[0].incarnation.timers.retransmit;
    assert!(a.prepare(at).is_none());
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// Repeated attempts to offer the same blocked retransmission never reach R1.
#[test]
fn repeated_deferral_leaves_the_retransmission_count_unchanged() {
    let mut a = make_host(1, RESETS, 132);
    let mut b = make_host(1, RESETS, 133);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut out = [0u8; 256];
    crate::common::pull(&mut a, &mut out, 110).expect("original data");
    let deadline = a.rows[0].incarnation.timers.retransmit;

    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        a.prepare(deadline).expect("retransmission offered");
        a.deferred(deadline);
        a.unblocked();
        assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 1);
    }
    assert!(!a.rows[0].reports.r1);
    assert!(!crate::common::take_advice(&mut a));

    crate::common::pull(&mut a, &mut out, deadline).expect("actual retransmission");
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 1);
    assert!(!a.rows[0].reports.r1);
}

/// Deferring the first send starts the link retry without aging the wire stall.
#[test]
fn deferred_first_send_starts_the_wire_stall_at_transmission() {
    let mut a = make_host(1, RESETS, 134);
    let mut b = make_host(1, RESETS, 135);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    let una = a.rows[0].incarnation.send.una;
    let prior_wire_origin = a.rows[0].incarnation.retrans.una_since;
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    a.prepare(110).expect("data offered");
    a.deferred(110);
    assert_eq!(a.rows[0].incarnation.send.max, una);
    assert_eq!(a.rows[0].incarnation.retrans.una_since, prior_wire_origin);
    assert_eq!(a.rows[0].incarnation.retrans.retry_since, 110);
    assert!(a.rows[0].incarnation.timers.retransmit > 500);
    a.unblocked();
    crate::common::pull(&mut a, &mut [0; 256], 500).expect("first wire send");
    assert_eq!(a.rows[0].incarnation.send.max, una + 4);
    assert_eq!(a.rows[0].incarnation.retrans.una_since, 500);
    assert_eq!(a.rows[0].incarnation.retrans.retry_since, 110);

    a.rows[0].set_user_timeout(3000);
    assert_eq!(a.rows[0].incarnation.outstanding_since, 500);
    assert_eq!(a.rows[0].incarnation.user_timeout_at, 3500);
}

/// The eventual first send keeps timeouts accumulated while waiting for the link.
#[test]
fn first_send_preserves_timeouts_while_waiting_for_the_link() {
    let mut a = make_host(1, RESETS, 134);
    let mut b = make_host(1, RESETS, 135);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    a.prepare(110).expect("original data offered");
    a.deferred(110);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una);
    assert_eq!(a.rows[0].incarnation.retrans.retry_since, 110);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    a.prepare(expiry).expect("original data offered again");
    a.deferred(expiry);
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 1);
    assert_eq!(a.rows[0].incarnation.send.max, una);
    a.unblocked();
    let mut out = [0u8; 256];
    crate::common::pull(&mut a, &mut out, expiry).expect("original data sent");
    assert_eq!(a.rows[0].incarnation.send.max, una + 4);
    assert_eq!(a.rows[0].incarnation.retrans.una_since, expiry);
    assert_eq!(a.rows[0].incarnation.retrans.retransmissions, 1);
    assert_eq!(a.rows[0].incarnation.retrans.retry_since, 110);
}

/// A deferred first segment backs off the RTO used to space keep-alive probes.
#[test]
fn pending_first_timeout_updates_the_keep_alive_deadline() {
    let mut a = make_host(1, RESETS, 134);
    let mut b = make_host(1, RESETS, 135);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);

    let old_rto = u64::try_from(a.rows[0].incarnation.rtt.rto()).expect("RTO fits u64");
    let interval = old_rto + old_rto / 2;
    a.rows[0].set_keep_alive(interval);
    a.rows[0].set_keep_alive_intvl(interval);
    let probe = a.rows[0].incarnation.keep_alive_at;
    let mut out = [0u8; 256];
    crate::common::pull(&mut a, &mut out, probe).expect("first keep-alive sent");
    assert_eq!(a.rows[0].incarnation.probes_unanswered, 1);
    assert_eq!(a.rows[0].incarnation.keep_alive_at, probe + interval);

    let first_offer = probe + 1;
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    a.prepare(first_offer).expect("first data offered");
    a.deferred(first_offer);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    assert_eq!(expiry, first_offer + old_rto);
    assert!(expiry < probe + interval);

    a.prepare(expiry).expect("data offered after the timeout");
    let row = &a.rows[0].incarnation;
    assert_eq!(row.retrans.retransmissions, 1);
    assert_eq!(row.send.una, row.send.max);
    let new_rto = u64::try_from(row.rtt.rto()).expect("RTO fits u64");
    assert!(new_rto > interval);
    assert_eq!(row.keep_alive_at, probe + new_rto);
}

/// Backoff also extends the user deadline based on unanswered keep-alives.
#[test]
fn pending_first_timeout_preserves_user_timeout_and_retry_timing() {
    let mut a = make_host(1, RESETS, 134);
    let mut b = make_host(1, RESETS, 135);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);

    let old_rto = u64::try_from(a.rows[0].incarnation.rtt.rto()).expect("RTO fits u64");
    let interval = old_rto + old_rto / 2;
    a.rows[0].set_keep_alive(interval);
    a.rows[0].set_keep_alive_intvl(interval);
    let mut out = [0u8; 256];
    let first_probe = a.rows[0].incarnation.keep_alive_at;
    crate::common::pull(&mut a, &mut out, first_probe).expect("first keep-alive sent");
    let second_probe = a.rows[0].incarnation.keep_alive_at;
    crate::common::pull(&mut a, &mut out, second_probe).expect("second keep-alive sent");
    assert_eq!(a.rows[0].incarnation.probes_unanswered, 2);
    let old_deadline = second_probe + interval;
    a.rows[0].set_user_timeout(interval);
    assert_eq!(a.rows[0].incarnation.user_timeout_at, old_deadline);

    let first_offer = second_probe + 1;
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    a.prepare(first_offer).expect("first data offered");
    a.deferred(first_offer);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    assert_eq!(expiry, first_offer + old_rto);
    assert!(expiry < old_deadline);

    a.prepare(expiry).expect("data offered after the timeout");
    let row = &a.rows[0].incarnation;
    let new_rto = u64::try_from(row.rtt.rto()).expect("RTO fits u64");
    assert!(new_rto > interval);
    assert_eq!(row.retrans.retransmissions, 1);
    assert_eq!(row.retrans.retry_since, first_offer);
    assert_eq!(row.send.una, row.send.max);
    assert_eq!(row.timers.retransmit, expiry + new_rto);
    assert_eq!(row.user_timeout_at, second_probe + new_rto);
    assert_eq!(row.keep_alive_at, second_probe + new_rto);
    assert_eq!(row.timers.idle, second_probe + new_rto);
    assert_eq!(row.timers.wake, second_probe + new_rto);

    a.deferred(expiry);
    a.fire_timers(old_deadline);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
}

/// An ACK can finish the flight after its retransmission was prepared.
#[test]
fn deferred_already_acknowledged_bytes_do_not_restart_timer() {
    let mut a = make_host(1, RESETS, 136);
    let mut b = make_host(1, RESETS, 137);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut out = [0u8; 256];
    let (len, network) = crate::common::pull(&mut a, &mut out, 110).expect("send original data");
    let _ = b.take(&network, &out[..len], Syns::Taken, 110);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    a.prepare(expiry).expect("retransmission prepared");
    let (len, network) = crate::common::pull(&mut b, &mut out, expiry).expect("peer ACK");
    let _ = a.take(&network, &out[..len], Syns::Taken, expiry);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max
    );
    assert_eq!(a.rows[0].incarnation.timers.retransmit, FAR);
    a.deferred(expiry);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, FAR);
}

/// A deferred callback for a cancelled opening keeps its timer stopped.
#[test]
fn deferred_cancelled_open_does_not_restart_timer() {
    let mut a = make_host(1, RESETS, 138);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.prepare(100).expect("SYN prepared");
    a.rows[0].abort().expect("abort opening");
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, FAR);
    a.deferred(100);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, FAR);
}

/// Every retransmission timeout at or past R1 queues fresh negative advice
/// (taken as IP takes it, `common::take_advice`), while `reports.r1` fires once
/// per stall (RFC 9293 §3.8.3 (b)/(e)).
#[test]
fn reg_advice_per_retrans_report_once_and_take_advice() {
    let mut a = make_host(1, RESETS, 130);
    let mut b = make_host(1, RESETS, 131);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"data").expect("send");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    let mut sent_original = false;
    let mut retransmissions = 0u8;
    let mut past_r1_retrans = 0u32;
    let mut past_r1_advices = 0u32;
    let mut r1_reports = 0u32;
    let mut t = 111u64;
    while t < 200_000 && a.rows[0].incarnation.state != State::Closed {
        while crate::common::pull(&mut a, &mut buf, t).is_some() {
            if !sent_original {
                sent_original = true;
                assert!(!crate::common::take_advice(&mut a));
                continue;
            }
            retransmissions = retransmissions.saturating_add(1);
            let got_advice = crate::common::take_advice(&mut a);
            if retransmissions >= fictionet_layer_tcp::R1_RETRANSMISSIONS {
                past_r1_retrans += 1;
                assert!(
                    got_advice,
                    "missing negative advice on retransmission {retransmissions} at {t}"
                );
                past_r1_advices += 1;
            }
            if let fictionet_core::layer::Pulled::Up(_) = a.pull_report() {
                r1_reports += 1;
            }
        }
        t += 10;
    }
    assert!(
        past_r1_retrans >= 4,
        "expected >=4 retransmissions past R1, got {past_r1_retrans}"
    );
    assert_eq!(past_r1_advices, past_r1_retrans);
    assert_eq!(
        r1_reports, 1,
        "R1 report must fire once per stall, got {r1_reports}"
    );
}

#[test]
fn the_first_two_duplicate_acks_release_only_one_fresh_segment_each() {
    use fictionet_layer_tcp::{Repair, Sack};

    let mut a = make_large_host(1, 32_768, 150);
    let mut b = make_large_host(1, 32_768, 151);
    establish_pair(&mut a, &mut b, 0, 19020, 80, 100);
    crate::common::row_send(&mut a, 0, b"warm").expect("warm up");
    settle(&mut a, &mut b, 105);
    let row = &mut a.rows[0];
    row.set_nagle(false);
    row.incarnation.agreed.sack = Sack::Off;
    row.incarnation.congestion.repair = Repair::Partial;
    let mss = row.incarnation.agreed.send_mss;
    let cwnd = 4 * mss;
    row.incarnation.congestion.cwnd = cwnd;
    crate::common::row_send(&mut a, 0, &vec![0x61; (6 * mss) as usize]).expect("queue data");

    let mut buf = [0; 1600];
    for _ in 0..4 {
        crate::common::pull(&mut a, &mut buf, 110).expect("fill the congestion window");
    }
    assert!(crate::common::pull(&mut a, &mut buf, 110).is_none());
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let row = &a.rows[0];
    let ack = build_seg(
        &peer_net,
        80,
        19020,
        wire(row.incarnation.recv.next),
        wire(row.incarnation.send.una),
        ACK,
        row.incarnation.last_rx_ack_window,
        &[],
    );
    let first_new = a.rows[0].incarnation.send.max;
    for (now, fresh_end) in [(120, first_new + mss), (121, first_new + 2 * mss)] {
        let _ = a.take(&peer_net, &ack, Syns::Taken, now);
        crate::common::pull(&mut a, &mut buf, now).expect("one new segment for the duplicate ACK");
        assert_eq!(a.rows[0].incarnation.send.max, fresh_end);
        assert_eq!(a.rows[0].incarnation.congestion.cwnd, cwnd);
        assert!(crate::common::pull(&mut a, &mut buf, now).is_none());
    }
}

#[test]
fn limited_transmit_with_sack_requires_new_information() {
    use fictionet_layer_tcp::Sack;
    use fictionet_proto_tcp::segment::SackBlock;

    let mut a = make_large_host(1, 32_768, 152);
    let mut b = make_large_host(1, 32_768, 153);
    establish_pair(&mut a, &mut b, 0, 19022, 80, 100);
    crate::common::row_send(&mut a, 0, b"warm").expect("warm up");
    settle(&mut a, &mut b, 105);
    let row = &mut a.rows[0];
    assert_eq!(row.incarnation.agreed.sack, Sack::On);
    row.set_nagle(false);
    let mss = row.incarnation.agreed.send_mss;
    row.incarnation.congestion.cwnd = 4 * mss;
    crate::common::row_send(&mut a, 0, &vec![0x62; (6 * mss) as usize]).expect("queue data");

    let mut buf = [0; 1600];
    for _ in 0..4 {
        crate::common::pull(&mut a, &mut buf, 110).expect("fill the congestion window");
    }
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let row = &a.rows[0];
    let una = row.incarnation.send.una;
    let mut options = Summary::absent();
    options.sack[0] = SackBlock {
        left: wire(una + mss),
        right: wire(una + 2 * mss),
    };
    options.sack_len = 1;
    let out = Outgoing {
        source_port: 80,
        destination_port: 19022,
        sequence: wire(row.incarnation.recv.next),
        acknowledgment: wire(una),
        flags: ACK,
        window: row.incarnation.last_rx_ack_window,
        urgent: 0,
        options,
    };
    let hlen = segment::header_len(&peer, &out, 0, 0).expect("ACK header");
    let mut ack = vec![0; hlen];
    assert!(segment::write(&peer, &out, &[], hlen, &mut ack));
    let previous_end = row.incarnation.send.max;
    let _ = a.take(&peer, &ack, Syns::Taken, 120);
    crate::common::pull(&mut a, &mut buf, 120).expect("new SACK information releases one segment");
    assert_eq!(a.rows[0].incarnation.send.max, previous_end + mss);
    let _ = a.take(&peer, &ack, Syns::Taken, 121);
    assert!(
        crate::common::pull(&mut a, &mut buf, 121).is_none(),
        "repeated SACK cannot release another segment"
    );
    assert_eq!(a.rows[0].incarnation.send.max, previous_end + mss);
}

/// With Nagle off and 10 full segments outstanding (`e.segments = 10`),
/// small writes during loss recovery are capped at `e.segments / 2 = 5`
/// segments per RTT (RFC 5681 §4.3 `LossRecoveryOk` clause 2).
#[test]
fn reg_loss_recovery_segment_budget_nagle_off() {
    use fictionet_layer_tcp::{Recovery, Repair};
    let mut a = make_large_host(1, 32_768, 150);
    let mut b = make_large_host(1, 32_768, 151);
    establish_pair(&mut a, &mut b, 0, 19020, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"w").expect("warmup");
    settle(&mut a, &mut b, 105);
    a.rows[0].set_nagle(false);
    a.rows[0].incarnation.congestion.repair = Repair::Partial;
    let mss = a.rows[0].incarnation.agreed.send_mss as usize;
    assert!(mss >= 1000);
    // Open cwnd to >= 12 * mss.
    a.rows[0].incarnation.congestion.cwnd = (12 * mss) as u64;
    // Send 10 full segments.
    let mut buf = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &vec![b'x'; 10 * mss]).expect("send 10 mss");
    let mut sent_init = 0usize;
    while crate::common::pull(&mut a, &mut buf, 110).is_some() {
        sent_init += 1;
    }
    assert_eq!(sent_init, 10);

    // 9 duplicate ACKs -> fast recovery with budget = 10 / 2 = 5 segments/RTT.
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw = a.rows[0].incarnation.last_rx_ack_window;
    let dup = build_seg(
        &peer_net,
        80,
        19020,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        wnd_raw,
        &[],
    );
    for i in 0..9u64 {
        let _ = a.take(&peer_net, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_budget, 5);

    // Pull fast retransmit (1st segment), then write 20 small 100-byte chunks.
    let mut rec_segs = 0u64;
    if crate::common::pull(&mut a, &mut buf, 130).is_some() {
        rec_segs += 1;
    }
    for i in 0..20u64 {
        let _ = crate::common::row_send(&mut a, 0, &[b's'; 100]).expect("small send");
        while crate::common::pull(&mut a, &mut buf, 131 + i).is_some() {
            rec_segs += 1;
        }
    }
    assert_eq!(
        rec_segs, 5,
        "recovery RTT must send at most e.segments / 2 = 5 segments, got {rec_segs}"
    );
}

/// SACK retransmissions track pipe in `send_cold.sack_resent` without
/// mutating `congestion.cwnd` (so ECN does not falsely require a CWR).
#[test]
fn reg_sack_resent_keeps_cwnd_separate_for_ecn() {
    use fictionet_layer_tcp::{Ecn, Recovery, Sack};
    use fictionet_proto_tcp::segment::SackBlock;
    let mut a = make_large_host(1, 32_768, 160);
    let mut b = make_large_host(1, 32_768, 161);
    b.listen(0, 80, Bound::Any).expect("listen");
    b.rows[0].set_ecn(true);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19021,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_ecn(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::On);
    let _ = crate::common::row_send(&mut a, 0, b"w").expect("warmup");
    settle(&mut a, &mut b, 105);

    let mss = a.rows[0].incarnation.agreed.send_mss as usize;
    a.rows[0].incarnation.congestion.cwnd = (10 * mss) as u64;
    let mut buf = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &vec![b'z'; 8 * mss]).expect("send 8 mss");
    while crate::common::pull(&mut a, &mut buf, 110).is_some() {}

    // 3 dupACKs with SACK for segs 3..8.
    let una = a.rows[0].incarnation.send.una;
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw = a.rows[0].incarnation.last_rx_ack_window;
    let mut opts = Summary::absent();
    opts.sack[0] = SackBlock {
        left: wire(una + 3 * mss as u64),
        right: wire(una + 8 * mss as u64),
    };
    opts.sack_len = 1;
    let out = Outgoing {
        source_port: 80,
        destination_port: 19021,
        sequence: wire(a.rows[0].incarnation.recv.next),
        acknowledgment: wire(una),
        flags: ACK,
        window: wnd_raw,
        urgent: 0,
        options: opts,
    };
    let hlen = segment::header_len(&peer_net, &out, 0, 0).expect("hdr");
    let mut dup = vec![0u8; hlen];
    assert!(segment::write(&peer_net, &out, &[], hlen, &mut dup));
    for i in 0..3u64 {
        let _ = a.take(&peer_net, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let cwnd_after_dup = a.rows[0].incarnation.congestion.cwnd;
    // Fast retransmit (Resend::First) goes out: must NOT lower congestion.cwnd!
    let _ = crate::common::pull(&mut a, &mut buf, 125).expect("fast retransmit");
    assert_eq!(
        a.rows[0].incarnation.congestion.cwnd, cwnd_after_dup,
        "SACK retransmission must not lower congestion.cwnd"
    );
    assert!(
        a.rows[0].incarnation.send_cold.sack_resent > 0,
        "SACK retransmission must be tracked in send_cold.sack_resent"
    );
}

/// After an RTO, a straddling segment carrying both old and new octets
/// carries CWR and clears `cwr_owed`, while leaving IP ECT=0 (RFC 3168 §6.1.5).
#[test]
fn reg_cwr_on_straddling_segment_after_rto() {
    use fictionet_layer_tcp::{CWR, Ecn};
    let mut a = make_host(1, RESETS, 120);
    let mut b = make_host(1, RESETS, 121);
    b.listen(0, 80, Bound::Any).expect("listen");
    b.rows[0].set_ecn(true);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_ecn(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);

    let _ = crate::common::row_send(&mut a, 0, &[1u8; 100]).expect("send");
    let mut buf = [0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("first");
    let _ = crate::common::row_send(&mut a, 0, &[2u8; 500]).expect("send more");
    assert!(
        crate::common::pull(&mut a, &mut buf, 111).is_none(),
        "held by Nagle"
    );

    let expiry = a.rows[0].incarnation.timers.retransmit;
    let _ = a.prepare(expiry).expect("rto prepared");
    let plan = a.built.plan;
    let tos = a.rows[0].tx_tos(plan.seq, plan.text, plan.flags);
    assert_eq!(
        tos & 3,
        0,
        "straddling retransmission must NOT set IP ECT (RFC 3168 §6.1.5)"
    );
    let len = a.built.length();
    a.write_chosen(expiry, &mut buf[..len]);
    let flags = buf[13];
    assert_ne!(flags & CWR, 0, "straddling RTO segment must carry CWR");
    assert!(
        !a.rows[0].incarnation.ecn.cwr_owed,
        "cwr_owed must be cleared after straddling segment"
    );
}

/// Zero-window probes must NOT carry an IP ECT codepoint (RFC 3168 MUST).
#[test]
fn reg_no_ect_on_zero_window_probe() {
    let mut a = make_host(1, RESETS, 140);
    let mut b = make_host(1, RESETS, 141);
    b.listen(0, 80, Bound::Any).expect("listen");
    b.rows[0].set_ecn(true);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_ecn(true);
    settle(&mut a, &mut b, 100);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 100]).expect("send");
    let mut buf = [0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("first");
    let zw = build_seg(
        &peer_net,
        80,
        19017,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.max),
        ACK,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &zw, Syns::Taken, 120);
    let _ = crate::common::row_send(&mut a, 0, &[2u8; 100]).expect("send more");
    assert!(crate::common::pull(&mut a, &mut buf, 121).is_none());
    let persist = a.rows[0].incarnation.timers.persist;
    let _ = a.prepare(persist).expect("probe prepared");
    let p = a.built.plan;
    let tos = a.rows[0].tx_tos(p.seq, p.text, p.flags);
    assert_eq!(tos & 3, 0, "zero-window probe must have ECN bits = 00");
}

/// SEND with URGENT before the SYN is acknowledged sets `urgent = ISS + 1 + len`
/// (RFC 9293 §3.8.5 MUST-62).
#[test]
fn reg_urgent_send_before_syn_acked() {
    use fictionet_layer_tcp::URG;
    let mut a = make_host(1, RESETS, 100);
    let mut b = make_host(1, RESETS, 101);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let w = crate::common::pull(&mut a, &mut buf, 100).expect("syn");
    let _ = b.take(&w.1, &buf[..w.0], Syns::Taken, 100);
    assert_eq!(a.rows[0].incarnation.state, State::SynSent);
    a.rows[0].send_data(b"abc", true).expect("send urgent");
    let iss = a.rows[0].incarnation.send.iss;
    assert_eq!(a.rows[0].incarnation.send_cold.urgent, iss + 1 + 3);
    let w = crate::common::pull(&mut b, &mut buf, 100).expect("syn-ack");
    let _ = a.take(&w.1, &buf[..w.0], Syns::Taken, 100);
    let w = crate::common::pull(&mut a, &mut buf, 100).expect("data");
    let seg = &buf[..w.0];
    let flags = seg[13];
    let ptr = u16::from_be_bytes([seg[18], seg[19]]);
    assert_ne!(flags & URG, 0, "URG bit must be set");
    assert_eq!(ptr, 3, "urgent pointer must be 3 (octet after 'abc')");
}

/// FIN-WAIT-1 entered from SYN-RECEIVED with SYN,ACK unacknowledged
/// uses SYN R2 (180s) rather than the user's data R2 (RFC 9293 §3.8.3 MUST-23).
#[test]
fn reg_fin_wait1_syn_unacked_uses_syn_r2() {
    let mut a = make_host(1, RESETS, 80);
    let mut b = make_host(1, RESETS, 81);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let w = crate::common::pull(&mut a, &mut buf, 100).expect("syn");
    let _ = b.take(&w.1, &buf[..w.0], Syns::Taken, 100);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let _ = crate::common::pull(&mut b, &mut buf, 100).expect("syn-ack");
    b.rows[0].close().expect("close");
    b.rows[0].set_r2(5_000);
    let _ = crate::common::pull(&mut b, &mut buf, 100).expect("fin");
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let mut t = 100u64;
    while t < 180_000 {
        while crate::common::pull(&mut b, &mut buf, t).is_some() {}
        assert_ne!(
            b.rows[0].incarnation.state,
            State::Closed,
            "FIN-WAIT-1 with unacked SYN closed early at t={t}"
        );
        t += 100;
    }
}

/// RTO retransmission is exempt from sender SWS avoidance (RFC 6298 (5.4)).
#[test]
fn reg_rto_retransmission_exempt_from_sws() {
    let mut a = make_host(1, RESETS, 110);
    let mut b = make_host(1, RESETS, 111);
    establish_pair(&mut a, &mut b, 0, 19017, 80, 100);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let _ = crate::common::row_send(&mut a, 0, &[7u8; 1000]).expect("send");
    let mut buf = [0u8; 1600];
    let w = crate::common::pull(&mut a, &mut buf, 110).expect("data");
    assert_eq!(w.0, 1020);
    let wu = build_seg(
        &peer_net,
        80,
        19017,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        300,
        &[],
    );
    let _ = a.take(&peer_net, &wu, Syns::Taken, 120);
    let expiry = a.rows[0].incarnation.timers.retransmit;
    let got = crate::common::pull(&mut a, &mut buf, expiry);
    assert_eq!(
        got.map(|w| w.0),
        Some(320),
        "RTO retransmission must go immediately at expiry despite shrunken window"
    );
}

/// After SYN times out twice without timestamps (`rto = 4000`,
/// `short_syn_timeout = true`), entering ESTABLISHED re-initializes RTO to
/// exactly 3000 ms (RFC 6298 §5.7).
#[test]
fn reg_begin_data_reinitializes_rto_to_3000() {
    let mut a = make_host(1, RESETS, 170);
    let mut b = make_host(1, RESETS, 171);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19022,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].settings.offer_timestamps = false;
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 100).expect("syn 1");
    let rto1 = a.rows[0].incarnation.timers.retransmit;
    let _ = crate::common::pull(&mut a, &mut buf, rto1).expect("syn 2");
    let rto2 = a.rows[0].incarnation.timers.retransmit;
    let w = crate::common::pull(&mut a, &mut buf, rto2).expect("syn 3");
    assert_eq!(a.rows[0].rto_ms(), 4_000);
    let _ = b.take(&w.1, &buf[..w.0], Syns::Taken, rto2);
    let syn_ack = crate::common::pull(&mut b, &mut buf, rto2).expect("syn-ack");
    let _ = a.take(&syn_ack.1, &buf[..syn_ack.0], Syns::Taken, rto2 + 50);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].rto_ms(),
        3_000,
        "RFC 6298 §5.7 must re-initialize RTO to 3000 ms on establishment"
    );
}

/// `close_row` and `listen_again` must clear `self.reopen` to
/// `ReopenState::NONE`.
#[test]
fn reg_reopen_cleared_on_close_and_listen_again() {
    use fictionet_layer_tcp::ReopenState;
    let mut a = make_host(1, RESETS, 180);
    let mut b = make_host(1, RESETS, 181);
    establish_pair(&mut a, &mut b, 0, 19023, 80, 100);
    a.rows[0].reopen.from_tw = true;
    a.rows[0].reopen.prev_max = 12345;
    a.rows[0].close_row();
    assert_eq!(a.rows[0].reopen.from_tw, ReopenState::NONE.from_tw);
    assert_eq!(a.rows[0].reopen.prev_max, ReopenState::NONE.prev_max);
    assert_eq!(
        a.rows[0].reopen.saved.is_some(),
        ReopenState::NONE.saved.is_some()
    );

    b.rows[0].reopen.from_tw = true;
    b.rows[0].reopen.prev_max = 67890;
    b.rows[0].listen_again();
    assert_eq!(b.rows[0].reopen.from_tw, ReopenState::NONE.from_tw);
    assert_eq!(b.rows[0].reopen.prev_max, ReopenState::NONE.prev_max);
    assert_eq!(
        b.rows[0].reopen.saved.is_some(),
        ReopenState::NONE.saved.is_some()
    );
}

/// A deferred row with unsent data that receives a `window == 0`
/// ACK before retry must never return `earliest() == FAR` (permanent hang).
#[test]
fn reg_deferred_then_zero_window_ack_never_hangs() {
    let mut a = make_host(1, RESETS, 190);
    let mut b = make_host(1, RESETS, 191);
    establish_pair(&mut a, &mut b, 0, 19024, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"hello").expect("send");
    assert_eq!(a.rows[0].incarnation.timers.wake, FAR);
    assert!(a.prepare(200).is_some());
    a.deferred(200);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let zw = build_seg(
        &peer_net,
        80,
        19024,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &zw, Syns::Taken, 200);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    let w = a.earliest();
    assert!(
        w > 200 && w < FAR,
        "earliest() must be strictly in (200, FAR), got {w}"
    );
}

/// Changing options after a transmitted SYN keeps the wire offer stable.
#[test]
fn syn_retransmit_keeps_its_original_timestamp_and_ecn_options() {
    use fictionet_layer_tcp::Ecn;
    let mut a = make_host(1, RESETS, 192);
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    assert!(a.rows[0].settings.offer_timestamps);
    assert_eq!(a.rows[0].incarnation.ecn.enabled, Ecn::On);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19025,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    // Before SYN is emitted (`send.max == send.iss`), toggles are still allowed.
    a.rows[0].set_timestamps(false);
    a.rows[0].set_ecn(false);
    assert!(!a.rows[0].settings.offer_timestamps);
    assert_eq!(a.rows[0].incarnation.ecn.enabled, Ecn::Off);
    // Emit SYN (`send.max > send.iss`).
    let first = drain_2h(&mut a, 100);
    assert_eq!(first.len(), 1);
    assert_eq!(first[0].2, SYN);
    assert_eq!(first[0].4, None);
    assert!(a.rows[0].incarnation.send.max > a.rows[0].incarnation.send.iss);
    // Only the future Timestamp offer changes.
    a.rows[0].set_timestamps(true);
    a.rows[0].set_ecn(true);
    assert!(a.rows[0].settings.offer_timestamps);
    let at = a.rows[0].incarnation.timers.retransmit;
    let retry = drain_2h(&mut a, at);
    assert_eq!(retry, first);
    assert_eq!(
        a.rows[0].incarnation.ecn.enabled,
        Ecn::Off,
        "the ECN setting remains fixed after emitting SYN"
    );
}

/// Both simultaneous and passive open record the unscaled peer SYN window.
/// The final ACK cannot shrink the largest advertised window.
#[test]
fn reg_handshake_windows_and_edge() {
    // 1. Simultaneous open (`SynSent` + peer `<SYN>` with WindowScale option):
    let mut a = make_host(1, RESETS, 193);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19026,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 100).expect("syn");
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let peer_syn_out = Outgoing {
        source_port: 80,
        destination_port: 19026,
        sequence: 7000,
        acknowledgment: 42,
        flags: SYN,
        window: 4096,
        urgent: 0,
        options: Summary {
            window_scale: Some(4),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(&peer_net, &peer_syn_out, 0, 0).expect("header fits");
    let mut peer_syn = vec![0u8; hlen];
    assert!(segment::write(
        &peer_net,
        &peer_syn_out,
        &[],
        hlen,
        &mut peer_syn
    ));
    let _ = a.take(&peer_net, &peer_syn, Syns::Taken, 110);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        a.rows[0].incarnation.send.window, 4096,
        "simultaneous-open send.window must be unscaled"
    );
    assert_eq!(
        a.rows[0].incarnation.send.max_window, 4096,
        "simultaneous-open send.max_window must be unscaled"
    );
    assert_eq!(
        a.rows[0].incarnation.send.wl2,
        CYCLE + 42,
        "simultaneous-open must set send.wl2"
    );
    assert_eq!(
        a.rows[0].incarnation.recv.edge, a.rows[0].incarnation.recv.next,
        "simultaneous-open must set recv.edge = recv.next"
    );
    // Completing handshake with smaller scaled ACK window (e.g. 100 << 4 = 1600 < 4096)
    // must keep max_window = 4096 (monotonic).
    let ack = build_seg(
        &peer_net,
        80,
        19026,
        7001,
        wire(a.rows[0].incarnation.send.max),
        ACK,
        100,
        &[],
    );
    let _ = a.take(&peer_net, &ack, Syns::Taken, 120);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(
        a.rows[0].incarnation.send.max_window, 4096,
        "SynReceived ACK must not shrink send.max_window"
    );

    // Passive open records the SYN window before sending its first SYN,ACK.
    let mut b = make_host(1, RESETS, 194);
    b.listen(0, 80, Bound::Any).expect("listen");
    let client_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let client_syn = build_seg(&client_net, 19027, 80, 9000, 0, SYN, 8192, &[]);
    let _ = b.take(&client_net, &client_syn, Syns::Taken, 110);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        b.rows[0].incarnation.send.max_window, 8192,
        "passive open records the SYN window"
    );
    let _ = crate::common::pull(&mut b, &mut buf, 110).expect("SYN,ACK");
    assert_eq!(b.rows[0].incarnation.send.max_window, 8192);
    let ack = build_seg(
        &client_net,
        19027,
        80,
        9001,
        wire(b.rows[0].incarnation.send.max),
        ACK,
        512,
        &[],
    );
    let _ = b.take(&client_net, &ack, Syns::Taken, 120);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.send.window, 512);
    assert_eq!(b.rows[0].incarnation.send.max_window, 8192);
}

/// In-window `<SYN>` in a TIME-WAIT-reopened
/// `SynReceived` row (`reopen.from_tw && reopen.saved.active`, `Opened::Active`)
/// must restore TIME-WAIT instead of sending a challenge ACK.
#[test]
fn reg_tw_reopen_in_window_syn_restores_time_wait() {
    let mut a = make_host(1, RESETS, 195);
    let mut b = make_host(1, RESETS, 196);
    establish_pair(&mut a, &mut b, 0, 19028, 80, 100);
    // Drive `a` into TimeWait (active close).
    a.rows[0].close().expect("a close");
    b.rows[0].close().expect("b close");
    settle(&mut a, &mut b, 150);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let saved_tw_at = a.rows[0].incarnation.timers.time_wait;
    // Reopen `a` from TimeWait with a valid peer SYN (seq > rcv.nxt).
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let reopen_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(100);
    let syn1 = build_seg(&peer_net, 80, 19028, reopen_seq, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &syn1, Syns::Taken, 200);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw && a.rows[0].reopen.saved.is_some());
    // Now deliver an in-window `<SYN>` (seq == recv.next).
    let in_win_syn = build_seg(
        &peer_net,
        80,
        19028,
        wire(a.rows[0].incarnation.recv.next),
        0,
        SYN,
        4096,
        &[],
    );
    let _ = a.take(&peer_net, &in_win_syn, Syns::Taken, 210);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::TimeWait,
        "in-window SYN in TW-reopened SynReceived must restore TimeWait"
    );
    assert_eq!(a.rows[0].incarnation.timers.time_wait, saved_tw_at);
}

/// A SYN-RECEIVED row reopened from TIME-WAIT (RFC 9293 section 3.6.1
/// MAY-2) was opened by the peer's new SYN, not by a passive OPEN. A hard
/// ICMP error quoting its SYN,ACK ends it (RFC 1122 section 4.2.3.9): it is
/// CLOSED, not returned to LISTEN or to TIME-WAIT.
#[test]
fn hard_icmp_in_syn_received_reopened_from_time_wait_closes() {
    use fictionet_interface_datagrams::{Errored, Specific};

    let mut a = make_host(1, RESETS, 195);
    let mut b = make_host(1, RESETS, 196);
    establish_pair(&mut a, &mut b, 0, 19028, 80, 100);
    a.rows[0].close().expect("a close");
    b.rows[0].close().expect("b close");
    settle(&mut a, &mut b, 150);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let reopen_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(100);
    let syn = build_seg(&peer_net, 80, 19028, reopen_seq, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &syn, Syns::Taken, 200);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw && a.rows[0].reopen.saved.is_some());
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 200).expect("send SYN and ACK");
    let syn_ack_seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]);
    let mut packet = vec![0u8; 20];
    packet[0] = 0x45;
    packet[12..16].copy_from_slice(&B_IP.to_be_bytes());
    packet[16..20].copy_from_slice(&A_IP.to_be_bytes());
    packet.extend_from_slice(&[3, 3, 0, 0, 0, 0, 0, 0]);
    let mut quoted = vec![0u8; 20];
    quoted[0] = 0x45;
    quoted[2..4].copy_from_slice(&(20 + n as u16).to_be_bytes());
    quoted[9] = 6;
    quoted[12..16].copy_from_slice(&A_IP.to_be_bytes());
    quoted[16..20].copy_from_slice(&B_IP.to_be_bytes());
    packet.extend_from_slice(&quoted);
    packet.extend_from_slice(&19028u16.to_be_bytes());
    packet.extend_from_slice(&80u16.to_be_bytes());
    packet.extend_from_slice(&syn_ack_seq.to_be_bytes());
    a.report(Errored {
        packet: &packet,
        start: 20,
        upper: 48,
        end: 56,
        protocol: 6,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    });
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// RFC 7323 §4.3 R3: At the exact 32-bit antipode
/// `SEG.TSval == TS.Recent.wrapping_add(0x8000_0000)` while `TS.Recent` is
/// still valid (within 24 days), PAWS accepts (`lt32 = false`), but `le32` is
/// ALSO false, so `TS.Recent` MUST NOT be updated on either the fast path or
/// `note_timestamp`. Once `TS.Recent` has expired past 24 days, it DOES update.
#[test]
fn reg_ts_recent_antipode_guard() {
    use fictionet_layer_tcp::{PSH, Stamps};

    let mut a = make_host(1, RESETS, 197);
    let mut b = make_host(1, RESETS, 198);
    b.listen(0, 80, Bound::Any).expect("listen");
    b.rows[0].set_timestamps(true);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19029,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 100);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.stamps, Stamps::On);

    let initial_ts = 1000u32;
    a.rows[0].incarnation.ts_recent = initial_ts;
    a.rows[0].incarnation.recv_cold.ts_recent_at = 100;
    a.rows[0].incarnation.last_ack_sent = a.rows[0].incarnation.recv.next;

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let build_ts_seg = |seq: u32, ack: u32, flags: u8, tsval: u32, payload: &[u8]| {
        let out = Outgoing {
            source_port: 80,
            destination_port: 19029,
            sequence: seq,
            acknowledgment: ack,
            flags,
            window: 4096,
            urgent: 0,
            options: Summary {
                timestamps: Some(Timestamps {
                    value: tsval,
                    echo: 0,
                }),
                ..Summary::absent()
            },
        };
        let hlen = segment::header_len(&peer_net, &out, 0, payload.len()).expect("header fits");
        let mut buf = vec![0u8; hlen + payload.len()];
        buf[hlen..].copy_from_slice(payload);
        assert!(segment::write(&peer_net, &out, &[], hlen, &mut buf));
        buf
    };

    // 1. Fast path (in-order data): exact antipode while TS.Recent is fresh -> MUST NOT update.
    let antipode = initial_ts.wrapping_add(0x8000_0000);
    let seg1 = build_ts_seg(
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        antipode,
        b"hi",
    );
    let _ = a.take(&peer_net, &seg1, Syns::Taken, 200);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, initial_ts,
        "fast path: exact 32-bit antipode must not overwrite fresh ts_recent"
    );
    assert_eq!(a.rows[0].incarnation.recv_cold.ts_recent_at, 100);

    // 2. General path (`note_timestamp`, via PSH flag): exact antipode while fresh -> MUST NOT update.
    a.rows[0].incarnation.last_ack_sent = a.rows[0].incarnation.recv.next;
    let seg2 = build_ts_seg(
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK | PSH,
        antipode,
        b"ok",
    );
    let _ = a.take(&peer_net, &seg2, Syns::Taken, 300);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, initial_ts,
        "general path: exact 32-bit antipode must not overwrite fresh ts_recent"
    );
    assert_eq!(a.rows[0].incarnation.recv_cold.ts_recent_at, 100);

    // 3. After >24 days idle, `ts_recent` has expired -> antipode DOES update `ts_recent`.
    let after_24d = 100 + 24 * 24 * 60 * 60 * 1000 + 1;
    a.rows[0].incarnation.last_ack_sent = a.rows[0].incarnation.recv.next;
    let seg3 = build_ts_seg(
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK | PSH,
        antipode,
        b"ex",
    );
    let _ = a.take(&peer_net, &seg3, Syns::Taken, after_24d);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, antipode,
        "expired ts_recent (>24d idle) must update even at antipode"
    );
    assert_eq!(a.rows[0].incarnation.recv_cold.ts_recent_at, after_24d);
}

/// RFC 5961 §3.2 + RFC 9293 §3.4 MUST-66:
/// (a) Exact `<RST>` (`seq == RCV.NXT`) at zero window with `segLen > 0`
/// (e.g. `<RST,FIN>` or `<RST>` with payload) MUST still reset the connection.
/// (b) Non-exact `<RST>` starting before `RCV.NXT` whose tail overlaps the
/// window MUST be silently dropped (no challenge ACK).
#[test]
fn reg_rst_zero_window_and_overlapping_tail() {
    use fictionet_layer_tcp::RST;

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // 34b: Non-exact RST starting at RCV.NXT - 1 with 2 bytes payload (overlaps window).
    let mut a = make_host(1, RESETS, 199);
    let mut b = make_host(1, RESETS, 200);
    establish_pair(&mut a, &mut b, 0, 19030, 80, 100);
    a.rows[0].incarnation.ack_owed = false;
    a.rows[0].owes = false;
    let before_seq = wire(a.rows[0].incarnation.recv.next).wrapping_sub(1);
    let rst_overlap = build_seg(&peer_net, 80, 19030, before_seq, 0, RST, 4096, b"ab");
    let _ = a.take(&peer_net, &rst_overlap, Syns::Taken, 150);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(
        !a.rows[0].incarnation.ack_owed,
        "overlapping-tail RST starting before RCV.NXT must be silently dropped"
    );

    // 34a: Exact RST at zero receive window with payload (`segLen > 0`) MUST reset.
    a.rows[0].incarnation.recv.edge = a.rows[0].incarnation.recv.next;
    assert_eq!(a.rows[0].receive_window(), 0);
    let exact_seq = wire(a.rows[0].incarnation.recv.next);
    let rst_zw = build_seg(&peer_net, 80, 19030, exact_seq, 0, RST | FIN, 4096, b"xy");
    let _ = a.take(&peer_net, &rst_zw, Syns::Taken, 160);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "exact RST at zero window with segLen > 0 must reset"
    );
}

/// RFC 9293 §3.4 MUST-66 & §3.10.7.4:
/// At zero receive window, a non-SYN segment with `URG` and `SEG.SEQ == RCV.NXT`
/// and `segLen > 0` MUST be processed (updating ACK + urgent pointer in
/// Established, restarting 2MSL on `<ACK,FIN,URG>` in TimeWait, and owing ACK).
#[test]
fn reg_zero_window_urg_allowance() {
    use fictionet_layer_tcp::URG;

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let build_urg_seg = |dst_port: u16, seq: u32, ack: u32, flags: u8, urg: u16, payload: &[u8]| {
        let out = Outgoing {
            source_port: 80,
            destination_port: dst_port,
            sequence: seq,
            acknowledgment: ack,
            flags,
            window: 4096,
            urgent: urg,
            options: Summary::absent(),
        };
        let hlen = segment::header_len(&peer_net, &out, 0, payload.len()).expect("header fits");
        let mut buf = vec![0u8; hlen + payload.len()];
        buf[hlen..].copy_from_slice(payload);
        assert!(segment::write(&peer_net, &out, &[], hlen, &mut buf));
        buf
    };

    // 1. Established at RCV.WND == 0: `<ACK,URG>` + data processes ACK & URG and owes ACK.
    let mut a = make_host(1, RESETS, 201);
    let mut b = make_host(1, RESETS, 202);
    establish_pair(&mut a, &mut b, 0, 19031, 80, 100);
    assert_eq!(crate::common::row_send(&mut a, 0, b"hello"), Ok(5));
    let mut buf = [0u8; 256];
    let _ = crate::common::pull(&mut a, &mut buf, 110).expect("send hello");
    assert_eq!(
        a.rows[0].incarnation.send.max - a.rows[0].incarnation.send.una,
        5
    );
    // Close local receive window to 0.
    a.rows[0].incarnation.recv.edge = a.rows[0].incarnation.recv.next;
    a.rows[0].incarnation.ack_owed = false;
    a.rows[0].owes = false;
    let ack_num = wire(a.rows[0].incarnation.send.max);
    let seg_est = build_urg_seg(
        19031,
        wire(a.rows[0].incarnation.recv.next),
        ack_num,
        ACK | URG,
        3,
        b"abc",
    );
    let _ = a.take(&peer_net, &seg_est, Syns::Taken, 120);
    assert_eq!(
        a.rows[0].incarnation.send.una, a.rows[0].incarnation.send.max,
        "Established zero-window <ACK,URG>+data must process ACK"
    );
    assert_eq!(
        a.rows[0].incarnation.recv.urgent,
        a.rows[0].incarnation.recv.next + 3,
        "Established zero-window <ACK,URG>+data must update RCV.UP"
    );
    assert!(
        a.rows[0].incarnation.ack_owed && a.rows[0].owes,
        "zero-window <ACK,URG> must owe ACK"
    );

    // 2. TimeWait at RCV.WND == 0: `<ACK,FIN,URG>` at RCV.NXT restarts 2MSL timer.
    let mut c = make_host(1, RESETS, 203);
    let mut d = make_host(1, RESETS, 204);
    establish_pair(&mut c, &mut d, 0, 19032, 80, 100);
    c.rows[0].close().expect("c close");
    d.rows[0].close().expect("d close");
    settle(&mut c, &mut d, 150);
    assert_eq!(c.rows[0].incarnation.state, State::TimeWait);
    let old_tw = c.rows[0].incarnation.timers.time_wait;
    c.rows[0].incarnation.recv.edge = c.rows[0].incarnation.recv.next;
    let seg_tw = build_urg_seg(
        19032,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.max),
        ACK | FIN | URG,
        0,
        &[],
    );
    let _ = c.take(&peer_net, &seg_tw, Syns::Taken, 500);
    assert!(
        c.rows[0].incarnation.timers.time_wait > old_tw,
        "TimeWait zero-window <ACK,FIN,URG> at RCV.NXT must restart 2MSL"
    );
    assert!(c.rows[0].incarnation.ack_owed && c.rows[0].owes);
}

/// ECE and the congestion window:
/// - `handle_ece` Reno branch and `advance_una_cold` `ece_block` repair exit
///   must clamp `ssthresh <= cwnd` and set `round_end = send.max` so post-repair Reno
///   stays in congestion avoidance (never dropping into slow start, `LossRecoveryOk` Clause 5).
/// - `ECE = 1` combined with a duplicate ACK (including dup ACK #3/#4 in fast
///   recovery) must not inflate `cwnd` or `ssthresh` above the post-`handle_ece` reduced
///   values (`EcnResponseOk` / `CongestionStepOk`).
/// - `handle_ece` when `cwnd <= mss` and `una >= reduced_until` must also lower
///   `ssthresh <= min(prev_ssthresh, loss_threshold)` and set `round_end = send.max`
///   (`EcnResponseOk`).
#[test]
fn reg_ecn_ca_and_dup_ack() {
    use fictionet_layer_tcp::{Algorithm, Ecn, Recovery};
    const ECE: u8 = 0x40;

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let mut out = [0u8; 1600];

    // 1. Handle_ece Reno with cwnd = 3*mss, ssthresh = 3*mss, flight = 3*mss
    //    must keep ssthresh <= new_cwnd (= 1.5*mss) and set round_end = send.max so
    //    the next ACK in the same RTT does not enter slow-start.
    let mut a = make_host(1, RESETS, 211);
    let mut b = make_host(1, RESETS, 212);
    establish_pair(&mut a, &mut b, 0, 19041, 80, 100);
    a.rows[0].incarnation.agreed.ecn = Ecn::On;
    a.rows[0].settings.algorithm = Algorithm::Reno;
    let mss = a.rows[0].incarnation.congestion.mss;
    let _ = crate::common::row_send(&mut a, 0, &vec![b'X'; (3 * mss) as usize]).expect("send");
    for _ in 0..3 {
        let _ = crate::common::pull(&mut a, &mut out, 110);
    }
    a.rows[0].incarnation.congestion.cwnd = 3 * mss;
    a.rows[0].incarnation.congestion.ssthresh = 3 * mss;
    a.rows[0].incarnation.congestion.round_end = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.ecn.reduced_until = a.rows[0].incarnation.send.una;
    a.rows[0].refresh_cold_mask();
    let wnd_a = a.rows[0].incarnation.last_rx_ack_window;
    let ece_ack = build_seg(
        &peer_net,
        80,
        19041,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una + 100),
        ACK | ECE,
        wnd_a,
        &[],
    );
    let _ = a.take(&peer_net, &ece_ack, Syns::Taken, 120);
    assert!(
        a.rows[0].incarnation.congestion.ssthresh <= a.rows[0].incarnation.congestion.cwnd,
        "Reno handle_ece must keep ssthresh ({}) <= cwnd ({})",
        a.rows[0].incarnation.congestion.ssthresh,
        a.rows[0].incarnation.congestion.cwnd
    );
    assert_eq!(
        a.rows[0].incarnation.congestion.round_end, a.rows[0].incarnation.send.max,
        "Reno handle_ece must set round_end = send.max"
    );

    // 2. Advance_una_cold ece_block repair exit must set ssthresh == cwnd == capped
    //    and round_end = send.max (even if cwnd had been deflated < ssthresh on partial ACK).
    a.rows[0].incarnation.congestion.recovery = Recovery::Fast;
    a.rows[0].incarnation.congestion.recover = a.rows[0].incarnation.send.una + 100;
    a.rows[0].incarnation.congestion.cwnd = mss;
    a.rows[0].incarnation.congestion.ssthresh = 2 * mss;
    a.rows[0].incarnation.congestion.round_end = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.ecn.reduced_until = a.rows[0].incarnation.send.max; // already reduced
    a.rows[0].refresh_cold_mask();
    let repair_ece = build_seg(
        &peer_net,
        80,
        19041,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una + 200),
        ACK | ECE,
        wnd_a,
        &[],
    );
    let _ = a.take(&peer_net, &repair_ece, Syns::Taken, 130);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::None);
    assert!(
        a.rows[0].incarnation.congestion.ssthresh <= a.rows[0].incarnation.congestion.cwnd,
        "ece_block repair exit must keep ssthresh <= cwnd"
    );
    assert_eq!(
        a.rows[0].incarnation.congestion.round_end, a.rows[0].incarnation.send.max,
        "ece_block repair exit must set round_end = send.max"
    );

    // 3. ECE = 1 + dup ACK #4 in Recovery::Fast must NOT inflate cwnd above
    //    the reduced value from handle_ece.
    let mut c = make_host(1, RESETS, 213);
    let mut d = make_host(1, RESETS, 214);
    establish_pair(&mut c, &mut d, 0, 19042, 80, 100);
    c.rows[0].incarnation.agreed.ecn = Ecn::On;
    c.rows[0].settings.algorithm = Algorithm::Reno;
    let cmss = c.rows[0].incarnation.congestion.mss;
    let _ = crate::common::row_send(&mut c, 0, &vec![b'Y'; (4 * cmss) as usize]).expect("send");
    for _ in 0..4 {
        let _ = crate::common::pull(&mut c, &mut out, 110);
    }
    c.rows[0].incarnation.congestion.recovery = Recovery::Fast;
    c.rows[0].incarnation.congestion.duplicate_acks = 3;
    c.rows[0].incarnation.congestion.recover = c.rows[0].incarnation.send.max - 1;
    c.rows[0].incarnation.congestion.cwnd = 4 * cmss;
    c.rows[0].incarnation.congestion.ssthresh = 4 * cmss;
    c.rows[0].incarnation.ecn.reduced_until = c.rows[0].incarnation.send.una;
    c.rows[0].refresh_cold_mask();
    let ece_dup4 = build_seg(
        &peer_net,
        80,
        19042,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.una),
        ACK | ECE,
        c.rows[0].incarnation.last_rx_ack_window,
        &[],
    );
    let _ = c.take(&peer_net, &ece_dup4, Syns::Taken, 120);
    assert!(
        c.rows[0].incarnation.congestion.cwnd <= 2 * cmss,
        "ECE=1 + dup ACK #4 must not inflate cwnd above halved value (got {})",
        c.rows[0].incarnation.congestion.cwnd
    );

    // 4. Handle_ece when cwnd <= mss and una >= reduced_until must lower
    //    ssthresh <= min(prev_ssthresh, loss_threshold) and set round_end = send.max.
    let mut e = make_host(1, RESETS, 215);
    let mut f = make_host(1, RESETS, 216);
    establish_pair(&mut e, &mut f, 0, 19043, 80, 100);
    e.rows[0].incarnation.agreed.ecn = Ecn::On;
    e.rows[0].settings.algorithm = Algorithm::Reno;
    let emss = e.rows[0].incarnation.congestion.mss;
    let _ = crate::common::row_send(&mut e, 0, b"tiny").expect("send");
    let _ = crate::common::pull(&mut e, &mut out, 110);
    e.rows[0].incarnation.congestion.cwnd = emss;
    e.rows[0].incarnation.congestion.ssthresh = 10 * emss;
    e.rows[0].incarnation.congestion.round_end = e.rows[0].incarnation.send.una;
    e.rows[0].incarnation.ecn.reduced_until = e.rows[0].incarnation.send.una;
    e.rows[0].refresh_cold_mask();
    let ece_low = build_seg(
        &peer_net,
        80,
        19043,
        wire(e.rows[0].incarnation.recv.next),
        wire(e.rows[0].incarnation.send.una),
        ACK | ECE,
        e.rows[0].incarnation.last_rx_ack_window,
        &[],
    );
    let _ = e.take(&peer_net, &ece_low, Syns::Taken, 120);
    assert!(e.rows[0].incarnation.ecn.timer_hold, "timer_hold must arm");
    assert!(
        e.rows[0].incarnation.congestion.ssthresh <= emss,
        "handle_ece at cwnd <= mss must lower ssthresh <= cwnd (got {})",
        e.rows[0].incarnation.congestion.ssthresh
    );
    assert_eq!(
        e.rows[0].incarnation.congestion.round_end, e.rows[0].incarnation.send.max,
        "handle_ece at cwnd <= mss must set round_end = send.max"
    );
}

/// RFC 5681 §4.3 recovery per-RTT segment budget floor `max(e.segments / 2, 1)`:
/// - At `est_segs = 1`: budget is `1` (allows the 1 fast retransmit, caps any 2nd segment).
/// - At `est_segs = 4`: budget is `2` (allows 2 segments in the RTT, caps the 3rd).
#[test]
fn reg_recovery_budget_floor_1_and_4() {
    use fictionet_layer_tcp::{Recovery, Repair};

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let mut buf = [0u8; 1600];

    // Case 1: 1 outstanding segment -> budget = max(1 / 2, 1) = 1.
    let mut a = make_large_host(1, 32_768, 221);
    let mut b = make_large_host(1, 32_768, 222);
    establish_pair(&mut a, &mut b, 0, 19051, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"warmup").expect("warmup");
    settle(&mut a, &mut b, 105);
    a.rows[0].set_nagle(false);
    a.rows[0].incarnation.congestion.repair = Repair::Partial;
    let mss = a.rows[0].incarnation.congestion.mss as usize;
    let _ = crate::common::row_send(&mut a, 0, &vec![b'A'; mss]).expect("1 seg");
    assert!(
        crate::common::pull(&mut a, &mut buf, 110).is_some(),
        "emit 1st seg"
    );
    let wnd = a.rows[0].incarnation.last_rx_ack_window;
    let dup = build_seg(
        &peer_net,
        80,
        19051,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        wnd,
        &[],
    );
    for i in 0..4u64 {
        let _ = a.take(&peer_net, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_budget, 1);
    let mut sent_1 = 0u64;
    if crate::common::pull(&mut a, &mut buf, 130).is_some() {
        sent_1 += 1;
    }
    for i in 0..5u64 {
        let _ = crate::common::row_send(&mut a, 0, &vec![b'b'; mss]).expect("extra");
        while crate::common::pull(&mut a, &mut buf, 131 + i).is_some() {
            sent_1 += 1;
        }
    }
    assert_eq!(
        sent_1, 1,
        "Item 29: est_segs=1 must allow 1 fast retransmit and cap 2nd, got {sent_1}"
    );

    // Case 2: 4 outstanding segments -> budget = max(4 / 2, 1) = 2.
    let mut c = make_large_host(1, 32_768, 223);
    let mut d = make_large_host(1, 32_768, 224);
    establish_pair(&mut c, &mut d, 0, 19052, 80, 100);
    let _ = crate::common::row_send(&mut c, 0, b"warmup").expect("warmup");
    settle(&mut c, &mut d, 105);
    c.rows[0].set_nagle(false);
    c.rows[0].incarnation.congestion.repair = Repair::Partial;
    let cmss = c.rows[0].incarnation.congestion.mss as usize;
    c.rows[0].incarnation.congestion.cwnd = 8 * (cmss as u64);
    let _ = crate::common::row_send(&mut c, 0, &vec![b'C'; 4 * cmss]).expect("4 segs");
    for _ in 0..4 {
        assert!(
            crate::common::pull(&mut c, &mut buf, 110).is_some(),
            "emit 4 segs"
        );
    }
    let cwnd_raw = c.rows[0].incarnation.last_rx_ack_window;
    let dup_c = build_seg(
        &peer_net,
        80,
        19052,
        wire(c.rows[0].incarnation.recv.next),
        wire(c.rows[0].incarnation.send.una),
        ACK,
        cwnd_raw,
        &[],
    );
    for i in 0..6u64 {
        let _ = c.take(&peer_net, &dup_c, Syns::Taken, 120 + i);
    }
    assert_eq!(c.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(c.rows[0].incarnation.send_cold.ep_seg_budget, 2);
    let mut sent_4 = 0u64;
    if crate::common::pull(&mut c, &mut buf, 130).is_some() {
        sent_4 += 1;
    }
    for i in 0..5u64 {
        let _ = crate::common::row_send(&mut c, 0, &vec![b'd'; cmss]).expect("extra");
        while crate::common::pull(&mut c, &mut buf, 131 + i).is_some() {
            sent_4 += 1;
        }
    }
    assert_eq!(
        sent_4, 2,
        "Item 29: est_segs=4 must allow 2 segments in 1 RTT and cap 3rd, got {sent_4}"
    );
}

// ============================================================================
// Handshake, options, recovery and timestamp-clock regressions
// ============================================================================

/// Helper: build a TCP segment with explicit options and payload.
fn build_seg_2h(
    net: &Network,
    sp: u16,
    dp: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    options: Summary,
    payload: &[u8],
) -> Vec<u8> {
    let out = Outgoing {
        source_port: sp,
        destination_port: dp,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    };
    let hlen = segment::header_len(net, &out, 0, payload.len()).expect("header fits");
    let mut buf = vec![0u8; hlen + payload.len()];
    buf[hlen..].copy_from_slice(payload);
    assert!(segment::write(net, &out, &[], hlen, &mut buf));
    buf
}

fn drain_2h(a: &mut Host, now: u64) -> Vec<(u32, u32, u8, usize, Option<u32>)> {
    let mut out = vec![0u8; 2000];
    let mut got = Vec::new();
    while let Some((len, net)) = crate::common::pull(a, &mut out, now) {
        let d = segment::decode(&net, &out[..len]).expect("decodes");
        let at = 4 * d.fields.data_offset as usize;
        got.push((
            d.fields.sequence,
            d.fields.acknowledgment,
            d.fields.flags,
            len - at,
            d.options.timestamps.map(|t| t.value),
        ));
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// RFC 9293 §3.10.7.4 / RFC 5961 §5.2: In SYN-RECEIVED, an ACK past
/// SND.NXT is outside `[SND.UNA - MAX.SND.WND, SND.NXT]` and gets a bare ACK
/// (no RST), while an ACK equal to `SND.UNA` (`ISS`) gets a RST.
#[test]
fn reg_syn_received_ack_past_nxt_gets_bare_ack_not_rst() {
    let mut a = make_host(1, RESETS, 8);
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.listen(0, 80, Bound::Any).expect("listen");
    let syn = build_seg_2h(&peer, 5000, 80, 7000, 0, SYN, 8192, Summary::absent(), &[]);
    let _ = a.take(&peer, &syn, Syns::Taken, 100);
    let sa = drain_2h(&mut a, 100);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let iss = sa[0].0;

    // ACK past SND.NXT -> bare ACK at ISS+1, NO RST!
    let bad_hi = build_seg_2h(
        &peer,
        5000,
        80,
        7001,
        iss.wrapping_add(100),
        ACK,
        8192,
        Summary::absent(),
        &[],
    );
    let _ = a.take(&peer, &bad_hi, Syns::Taken, 110);
    let out = drain_2h(&mut a, 110);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(out.len(), 1, "expected exactly one bare ACK");
    assert_eq!(
        out[0].2 & fictionet_layer_tcp::RST,
        0,
        "must NOT send RST for ACK past SND.NXT"
    );
    assert_eq!(out[0].2 & ACK, ACK);
    assert_eq!(out[0].0, iss.wrapping_add(1));

    // ACK == ISS (in RFC 5961 range, <= SND.UNA) -> RST at ISS!
    let bad_eq = build_seg_2h(
        &peer,
        5000,
        80,
        7001,
        iss,
        ACK,
        8192,
        Summary::absent(),
        &[],
    );
    let _ = a.take(&peer, &bad_eq, Syns::Taken, 120);
    let out2 = drain_2h(&mut a, 120);
    assert_eq!(out2.len(), 1);
    assert_ne!(
        out2[0].2 & fictionet_layer_tcp::RST,
        0,
        "ACK == ISS must still send RST"
    );
    assert_eq!(out2[0].0, iss);
}

/// RFC 9293 §3.10.7.3: A SYN,ACK carrying text and FIN in SYN-SENT
/// must deliver the text (up to the offered window) and process the FIN.
#[test]
fn reg_syn_sent_takes_syn_ack_text_and_fin() {
    let mut a = make_host(1, RESETS, 8);
    let a_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.connect(
        0,
        Ends {
            network: a_net,
            local_port: 4000,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let syn = drain_2h(&mut a, 100);
    let iss = syn[0].0;
    let sa = build_seg_2h(
        &peer,
        80,
        4000,
        5000,
        iss.wrapping_add(1),
        SYN | ACK | FIN,
        8192,
        Summary::absent(),
        b"hello",
    );
    let _ = a.take(&peer, &sa, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::CloseWait,
        "FIN on SYN,ACK must enter CloseWait"
    );
    assert!(a.rows[0].incarnation.recv.fin, "recv.fin must be true");
    assert_eq!(
        a.rows[0].incarnation.recv.next - (CYCLE + 5000),
        7,
        "RCV.NXT must advance by SYN(1)+text(5)+FIN(1)=7"
    );
    let (x, y) = a.rows[0].readable();
    let mut data = Vec::new();
    data.extend_from_slice(x);
    data.extend_from_slice(y);
    assert_eq!(&data, b"hello", "payload on SYN,ACK must be readable");
    let after = drain_2h(&mut a, 110);
    assert_eq!(after[0].1, 5007, "ACK must cover SYN+text+FIN");
}

/// RFC 9293 §3.10.7.4 fourth check, SYN-RECEIVED (the text
/// "If the connection was initiated with a passive OPEN, then return this
/// connection to the LISTEN state", with no sequence condition: a
/// retransmitted SYN+data whose text reaches RCV.NXT passes the earlier checks
/// and returns the passive SYN-RECEIVED row to LISTEN.
#[test]
fn reg_passive_syn_received_old_syn_with_text_returns_to_listen() {
    let mut a = make_host(1, RESETS, 8);
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.listen(0, 80, Bound::Any).expect("listen");
    let syn = build_seg_2h(&peer, 5000, 80, 7000, 0, SYN, 8192, Summary::absent(), &[]);
    let _ = a.take(&peer, &syn, Syns::Taken, 100);
    let _ = drain_2h(&mut a, 100);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);

    // Retransmitted SYN at IRS=7000 carrying 3 octets: SYN is before RCV.NXT=7001!
    let again = build_seg_2h(
        &peer,
        5000,
        80,
        7000,
        0,
        SYN,
        8192,
        Summary::absent(),
        b"abc",
    );
    let _ = a.take(&peer, &again, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Listen,
        "a SYN reaching the fourth check returns passive SYN-RECEIVED to LISTEN"
    );
}

/// RFC 9293 §3.10.1: When a LISTEN row on port 80 and a pre-SYN active
/// OPEN from local port 80 both exist, an arriving SYN for the active OPEN's
/// 4-tuple goes to the active row (simultaneous open), not the listener,
/// whether or not the active OPEN's SYN has gone yet.
#[test]
fn reg_listener_and_unsent_syn_never_duplicate_pair() {
    let mut a = make_host(2, RESETS, 8);
    let a_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        1,
        Ends {
            network: a_net,
            local_port: 80,
            remote_port: 5000,
        },
        100,
    )
    .expect("connect");
    let syn = build_seg_2h(&peer, 5000, 80, 7000, 0, SYN, 8192, Summary::absent(), &[]);
    let arrived = a.take(&peer, &syn, Syns::Taken, 100);
    assert_eq!(
        arrived,
        fictionet_layer_tcp::Arrived::Row(1),
        "arriving SYN must match active SynSent row 1, not Listen row 0"
    );
    assert_eq!(a.rows[0].incarnation.state, State::Listen);
    assert_eq!(a.rows[1].incarnation.state, State::SynReceived);
    let out = drain_2h(&mut a, 100);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].2 & (SYN | ACK), SYN | ACK);
}

/// RFC 1191 / RFC 7323: A path MTU learned via ICMP Fragmentation
/// Needed during SYN-SENT must survive `agree()` on the arriving SYN,ACK.
#[test]
fn reg_pmtu_in_syn_sent_survives_agree() {
    let mut a = make_host(1, RESETS, 8);
    let a_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.connect(
        0,
        Ends {
            network: a_net,
            local_port: 4000,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(true);
    let syn = drain_2h(&mut a, 100);
    let iss = syn[0].0;
    // The SYN's own TSval, sent at 100: the SYN,ACK echoes it.
    let syn_tsval = a.rows[0].tx_tsval();
    let m = fictionet_interface_datagrams::IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, 0x02, 0x40], // MTU 576
    };
    let _ = crate::common::icmp_error(&mut a, 0, m, iss);
    let mut o = Summary::absent();
    o.mss = Some(1460);
    o.timestamps = Some(Timestamps {
        value: 9,
        echo: syn_tsval,
    });
    let sa = build_seg_2h(
        &peer,
        80,
        4000,
        5000,
        iss.wrapping_add(1),
        SYN | ACK,
        8192,
        o,
        &[],
    );
    let _ = a.take(&peer, &sa, Syns::Taken, 110);
    assert_eq!(
        a.rows[0].incarnation.agreed.send_mss, 524,
        "Eff.snd.MSS must honor MTU 576 - 20 - 20 - 12(TS) = 524"
    );
}

/// RFC 9293 §3.7.1 MUST-16: With peer MSS 0 (`Eff.snd.MSS == 0`), the
/// connection could never send: the SYN,ACK is answered with a reset, the
/// user told, and no text is ever transmitted.
#[test]
fn reg_peer_mss_zero_persist_never_sends_text() {
    let mut a = make_host(1, RESETS, 8);
    let a_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.connect(
        0,
        Ends {
            network: a_net,
            local_port: 4000,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let syn = drain_2h(&mut a, 100);
    let iss = syn[0].0;
    let mut o = Summary::absent();
    o.mss = Some(0);
    let sa = build_seg_2h(
        &peer,
        80,
        4000,
        5000,
        iss.wrapping_add(1),
        SYN | ACK,
        8192,
        o,
        &[],
    );
    let _ = a.take(&peer, &sa, Syns::Taken, 110);
    let segs = drain_2h(&mut a, 110);
    assert_eq!(segs.len(), 1);
    assert_eq!(
        segs[0].2 & (fictionet_layer_tcp::RST | SYN),
        fictionet_layer_tcp::RST
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    assert_eq!(
        a.rows[0].take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
    assert!(crate::common::row_send(&mut a, 0, b"data").is_err());
    for t in [120u64, 400, 1200, 3000, 7000] {
        let segs = drain_2h(&mut a, t);
        assert!(
            segs.iter().all(|s| s.3 == 0),
            "Eff.snd.MSS == 0 must never transmit text at t={t}: {segs:?}"
        );
    }
}

fn open_conn_with(a: &mut Host, ts: bool, sack: bool, ecn: bool) -> (Network, u32) {
    let a_net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.connect(
        0,
        Ends {
            network: a_net,
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    a.rows[0].set_timestamps(ts);
    a.rows[0].set_ecn(ecn);
    let syn = drain_2h(a, 100);
    let iss = syn[0].0;
    let mut o = Summary::absent();
    o.mss = Some(1460);
    if ts {
        o.timestamps = Some(Timestamps {
            value: 1000,
            echo: syn[0].4.unwrap_or(0),
        });
    }
    if sack {
        o.sack_permitted = segment::Permitted::Yes;
    }
    let mut flags = SYN | ACK;
    if ecn {
        flags |= fictionet_layer_tcp::ECE;
    }
    let irs = 7_000_000u32;
    let sa = build_seg_2h(
        &peer,
        80,
        19017,
        irs,
        iss.wrapping_add(1),
        flags,
        65535,
        o,
        &[],
    );
    let _ = a.take(&peer, &sa, Syns::Taken, 101);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let _ = drain_2h(a, 101);
    (peer, irs.wrapping_add(1))
}

fn make_large_host_2h() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 65536,
        send_bytes: 262_144,
        runs: 8,
        early_runs: 8,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows_vec = (0..need.rows)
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
            rows: rows_vec,
            owed: vec![NO_RESET; need.owed],
        },
        [42u8; 32],
    )
    .expect("arenas fit layout")
}

/// Accepting a non-RST segment without TSopt after Timestamps were negotiated
/// processes the segment normally without updating TS.Recent or its recording
/// time, while PAWS continues to check segments carrying timestamps.
#[test]
fn reg_missing_tsopt_accepted_without_updating_ts_recent() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, true, false, false);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 1000]).unwrap();
    let segs = drain_2h(&mut a, 300);
    let d = segs[0];
    let una_before = a.rows[0].incarnation.send.una;
    let ts_recent_before = a.rows[0].incarnation.ts_recent;
    let ts_recent_at_before = a.rows[0].incarnation.recv_cold.ts_recent_at;

    // ACK without TSopt -> accepted, SND.UNA advances, TS.Recent unchanged.
    let ack_no_ts = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        d.0.wrapping_add(d.3 as u32),
        ACK,
        65535,
        Summary::absent(),
        &[],
    );
    let _ = a.take(&peer, &ack_no_ts, Syns::Taken, 340);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        una_before + d.3 as u64,
        "ACK without TSopt must be accepted and advance SND.UNA"
    );
    assert_eq!(
        a.rows[0].incarnation.ts_recent, ts_recent_before,
        "segment without TSopt must not update TS.Recent"
    );
    assert_eq!(
        a.rows[0].incarnation.recv_cold.ts_recent_at, ts_recent_at_before,
        "segment without TSopt must not update TS.Recent recording time"
    );

    // PAWS still rejects a subsequent segment with a stale TSval.
    let mut stale_opts = Summary::absent();
    stale_opts.timestamps = Some(Timestamps {
        value: ts_recent_before.wrapping_sub(1),
        echo: 0,
    });
    let stale_data = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        d.0.wrapping_add(d.3 as u32),
        ACK,
        65535,
        stale_opts,
        b"stale",
    );
    let rcv_before = a.rows[0].incarnation.recv.next;
    let _ = a.take(&peer, &stale_data, Syns::Taken, 350);
    assert_eq!(
        a.rows[0].incarnation.recv.next, rcv_before,
        "PAWS must still reject a stale TSval"
    );
    assert!(
        !drain_2h(&mut a, 350).is_empty(),
        "PAWS rejection must still owe an ACK"
    );
}

/// In FIN-WAIT-1 with Timestamps negotiated, a peer segment missing TSopt is
/// accepted and advances SND.UNA (including acknowledging our FIN to enter
/// FIN-WAIT-2) without updating TS.Recent.
#[test]
fn reg_fin_wait_1_accepts_ack_without_tsopt() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, true, false, false);
    let _ = crate::common::row_send(&mut a, 0, &[2u8; 500]).unwrap();
    a.rows[0].close().expect("close enters FIN-WAIT-1");
    let segs = drain_2h(&mut a, 300);
    assert!(!segs.is_empty(), "data and FIN should be sent");
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    let ts_recent_before = a.rows[0].incarnation.ts_recent;
    let ts_recent_at_before = a.rows[0].incarnation.recv_cold.ts_recent_at;

    // Peer sends a data + ACK segment carrying no TSopt acknowledging all data + FIN.
    let ack_num = a.rows[0].incarnation.send.max as u32;
    let peer_seg = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        ack_num,
        ACK,
        65535,
        Summary::absent(),
        b"peer-payload",
    );
    let _ = a.take(&peer, &peer_seg, Syns::Taken, 340);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::FinWait2,
        "FIN-WAIT-1 must take the ACK without TSopt and transition to FIN-WAIT-2"
    );
    assert_eq!(
        a.rows[0].incarnation.send.una, a.rows[0].incarnation.send.max,
        "SND.UNA must advance past our FIN"
    );
    assert_eq!(
        a.rows[0].incarnation.ts_recent, ts_recent_before,
        "TS.Recent must not change on a segment missing TSopt"
    );
    assert_eq!(
        a.rows[0].incarnation.recv_cold.ts_recent_at, ts_recent_at_before,
        "TS.Recent timestamp must not change on a segment missing TSopt"
    );
}

/// RFC 6298 §5: A partial ACK ending inside the fast-retransmitted
/// segment (`SND.UNA < send_cold.rxt`) must NOT immediately retransmit again.
#[test]
fn reg_partial_ack_inside_retransmission_waits_for_rto() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, false, false, false);
    a.rows[0].set_nagle(false);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 200_000]).unwrap();
    let mut t = 200u64;
    for _ in 0..2 {
        let segs = drain_2h(&mut a, t);
        t += 50;
        for s in &segs {
            if s.3 > 0 {
                let ack = build_seg_2h(
                    &peer,
                    80,
                    19017,
                    peer_snd,
                    s.0.wrapping_add(s.3 as u32),
                    ACK,
                    65535,
                    Summary::absent(),
                    &[],
                );
                let _ = a.take(&peer, &ack, Syns::Taken, t);
            }
        }
    }
    let data: Vec<_> = drain_2h(&mut a, t)
        .into_iter()
        .filter(|s| s.3 > 0)
        .collect();
    let una = data[0].0;
    t += 50;
    for _ in 0..3 {
        let dup = build_seg_2h(
            &peer,
            80,
            19017,
            peer_snd,
            una,
            ACK,
            65535,
            Summary::absent(),
            &[],
        );
        let _ = a.take(&peer, &dup, Syns::Taken, t);
    }
    let fr: Vec<_> = drain_2h(&mut a, t)
        .into_iter()
        .filter(|s| s.0 == una && s.3 > 0)
        .collect();
    assert_eq!(fr.len(), 1);

    // Partial ACK covering only 100 bytes of the 1460-byte fast retransmission.
    t += 1;
    let part = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        una.wrapping_add(100),
        ACK,
        65535,
        Summary::absent(),
        &[],
    );
    let _ = a.take(&peer, &part, Syns::Taken, t);
    let again: Vec<_> = drain_2h(&mut a, t)
        .into_iter()
        .filter(|s| s.3 > 0 && s.0 == una.wrapping_add(100))
        .collect();
    assert!(
        again.is_empty(),
        "partial ACK inside fast retransmit must not immediately resend: {again:?}"
    );
}

/// RFC 7323 §4.1: Timestamp RTT sampling must use 32-bit wrapping
/// subtraction so RTT samples succeed across the 2^32 ms clock wrap.
#[test]
fn reg_ts_rtt_sample_across_32bit_clock_wrap() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, true, false, false);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 100]).unwrap();
    let t = (1u64 << 32) - 10;
    let d = drain_2h(&mut a, t)[0];
    let srtt_before = a.rows[0].incarnation.rtt.smoothed_rtt();
    let mut o = Summary::absent();
    o.timestamps = Some(Timestamps {
        value: 5000,
        echo: d.4.unwrap(),
    });
    let ack = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        d.0.wrapping_add(100),
        ACK,
        65535,
        o,
        &[],
    );
    let _ = a.take(&peer, &ack, Syns::Taken, t + 30);
    assert_eq!(wire(a.rows[0].incarnation.send.una), d.0.wrapping_add(100));
    assert_ne!(
        a.rows[0].incarnation.rtt.smoothed_rtt(),
        srtt_before,
        "RTT sample must be taken across 2^32 ms clock wrap"
    );
}

/// RFC 9293 §3.10.7.4 / RFC 7323 §5.3: SACK blocks on a PAWS-rejected
/// (or otherwise unprocessed) segment must NOT enter the SACK scoreboard.
#[test]
fn reg_sack_from_unprocessed_segment_ignored() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, true, true, false);
    a.rows[0].set_nagle(false);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 200_000]).unwrap();
    let mut t = 200u64;
    for _ in 0..2 {
        let segs = drain_2h(&mut a, t);
        t += 50;
        for s in &segs {
            if s.3 > 0 {
                let mut o = Summary::absent();
                o.timestamps = Some(Timestamps {
                    value: 1000 + t as u32,
                    echo: s.4.unwrap_or(0),
                });
                let ack = build_seg_2h(
                    &peer,
                    80,
                    19017,
                    peer_snd,
                    s.0.wrapping_add(s.3 as u32),
                    ACK,
                    65535,
                    o,
                    &[],
                );
                let _ = a.take(&peer, &ack, Syns::Taken, t);
            }
        }
    }
    let data: Vec<_> = drain_2h(&mut a, t)
        .into_iter()
        .filter(|s| s.3 > 0)
        .collect();
    assert!(data.len() >= 6);
    let last_end = data[data.len() - 1]
        .0
        .wrapping_add(data[data.len() - 1].3 as u32);
    t += 50;

    // PAWS-rejected segment (TSval = 5 << TS.Recent) carrying a SACK block.
    let mut o = Summary::absent();
    o.timestamps = Some(Timestamps { value: 5, echo: 0 });
    o.sack[0] = segment::SackBlock {
        left: data[2].0,
        right: last_end,
    };
    o.sack_len = 1;
    let bad = build_seg_2h(&peer, 80, 19017, peer_snd, data[0].0, ACK, 65535, o, &[]);
    let _ = a.take(&peer, &bad, Syns::Taken, t);
    assert_eq!(
        a.rows[0].sacked.len, 0,
        "PAWS-rejected segment must not pollute SACK scoreboard"
    );
}

/// RFC 5681 §4.3: A FIN-only segment sent in fast recovery counts
/// against `ep_seg_sent` and updates `ep_round_end`.
#[test]
fn reg_fin_only_counted_in_recovery_budget() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, false, false, false);
    a.rows[0].set_nagle(false);
    // Warm up 1 segment so una > recover and cwnd >= 4 * MSS.
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 1460]).unwrap();
    let w = drain_2h(&mut a, 150)[0];
    let wack = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        w.0.wrapping_add(w.3 as u32),
        ACK,
        65535,
        Summary::absent(),
        &[],
    );
    let _ = a.take(&peer, &wack, Syns::Taken, 160);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 4 * 1460]).unwrap();
    let data: Vec<_> = drain_2h(&mut a, 200)
        .into_iter()
        .filter(|s| s.3 > 0)
        .collect();
    assert_eq!(data.len(), 4);
    let una = data[0].0;
    for _ in 0..3 {
        let dup = build_seg_2h(
            &peer,
            80,
            19017,
            peer_snd,
            una,
            ACK,
            65535,
            Summary::absent(),
            &[],
        );
        let _ = a.take(&peer, &dup, Syns::Taken, 250);
    }
    let _ = drain_2h(&mut a, 250); // fast retransmit (ep_seg_sent = 1, budget = 2)
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_sent, 1);
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_budget, 2);
    // Queue FIN while in fast recovery -> emits FIN-only segment -> ep_seg_sent = 2!
    let _ = a.rows[0].close();
    let fin_segs = drain_2h(&mut a, 251);
    assert!(
        fin_segs.iter().any(|s| s.2 & FIN != 0 && s.3 == 0),
        "expected FIN-only segment in fast recovery"
    );
    assert_eq!(
        a.rows[0].incarnation.send_cold.ep_seg_sent, 2,
        "FIN-only segment must increment ep_seg_sent"
    );
}

/// RFC 7323 §3.2: Fast path must ignore TSopt when Timestamps were not
/// negotiated (`agreed.stamps == Stamps::Off`).
#[test]
fn reg_fast_path_ignores_unnegotiated_tsopt() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, false, false, false);
    let mut o = Summary::absent();
    o.timestamps = Some(Timestamps {
        value: 0x1234_5678,
        echo: 0,
    });
    let before = a.rows[0].incarnation.ts_recent;
    let seg = build_seg_2h(
        &peer,
        80,
        19017,
        peer_snd,
        wire(a.rows[0].incarnation.send.una),
        ACK,
        65535,
        o,
        &[3u8; 10],
    );
    let _ = a.take(&peer, &seg, Syns::Taken, 300);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, before,
        "fast path must ignore TSopt when Timestamps are Off"
    );
}

/// `CwndReducedOk`: In SACK fast recovery with ECN enabled, a
/// retransmission followed by another non-`acksNew` dupACK must not lower
/// `congestion.cwnd` below `prev_cwnd` without setting `cwr_owed`.
#[test]
fn reg_residual_sack_ecn_dupack_never_drops_cwnd() {
    let mut a = make_large_host_2h();
    let (peer, peer_snd) = open_conn_with(&mut a, false, true, true);
    a.rows[0].set_nagle(false);
    let _ = crate::common::row_send(&mut a, 0, &[1u8; 200_000]).unwrap();
    let mut t = 200u64;
    for _ in 0..3 {
        let segs = drain_2h(&mut a, t);
        t += 50;
        for s in &segs {
            if s.3 > 0 {
                let ack = build_seg_2h(
                    &peer,
                    80,
                    19017,
                    peer_snd,
                    s.0.wrapping_add(s.3 as u32),
                    ACK,
                    65535,
                    Summary::absent(),
                    &[],
                );
                let _ = a.take(&peer, &ack, Syns::Taken, t);
            }
        }
    }
    let data: Vec<_> = drain_2h(&mut a, t)
        .into_iter()
        .filter(|s| s.3 > 0)
        .collect();
    assert!(data.len() >= 10);
    let una = data[0].0;
    let end_i = |i: usize| data[i].0.wrapping_add(data[i].3 as u32);
    t += 50;

    // 3 dupACKs SACKing segments 1, 3, 5 -> enters SACK fast recovery.
    let mut blocks = Vec::new();
    for &idx in &[1usize, 3, 5] {
        blocks.push(segment::SackBlock {
            left: data[idx].0,
            right: end_i(idx),
        });
        let mut o = Summary::absent();
        for (k, b) in blocks.iter().enumerate() {
            o.sack[k] = *b;
        }
        o.sack_len = blocks.len() as u8;
        let dup = build_seg_2h(&peer, 80, 19017, peer_snd, una, ACK, 65535, o, &[]);
        let _ = a.take(&peer, &dup, Syns::Taken, t);
    }
    // Pull fast retransmit + any SACK retransmissions (advancing rxt & pipe!).
    let _ = drain_2h(&mut a, t);
    // Clear CWR as if a new data segment already carried it, then send another dupACK
    // with the same SACK blocks (pipe increased by the retransmission!).
    a.rows[0].incarnation.ecn.cwr_owed = false;
    let cwnd_before = a.rows[0].incarnation.congestion.cwnd;
    let mut o = Summary::absent();
    for (k, b) in blocks.iter().enumerate() {
        o.sack[k] = *b;
    }
    o.sack_len = blocks.len() as u8;
    let dup4 = build_seg_2h(&peer, 80, 19017, peer_snd, una, ACK, 65535, o, &[]);
    let _ = a.take(&peer, &dup4, Syns::Taken, t + 1);
    assert!(
        a.rows[0].incarnation.congestion.cwnd >= cwnd_before || a.rows[0].incarnation.ecn.cwr_owed,
        "M5 residual: dupACK in SACK recovery lowered cwnd ({cwnd_before} -> {}) without CWR",
        a.rows[0].incarnation.congestion.cwnd
    );
}

/// RFC 7323 §5.4 `TsClockOk`: When Timestamps are agreed, payload
/// bytes sent in a single millisecond are capped strictly below `2^31`, holding
/// further data sends until `now + 1` and resuming cleanly on `now + 1`.
#[test]
fn reg_ts_clock_per_ms_byte_cap() {
    let mut a = make_large_host_2h();
    let _ = open_conn_with(&mut a, true, false, false);
    a.rows[0].set_nagle(false);
    // Simulate having already transmitted 2^31 - 100 bytes at t = 500.
    a.rows[0].incarnation.send_cold.ts_bytes_at = 500;
    a.rows[0].incarnation.send_cold.ts_bytes = 0x8000_0000 - 100;
    let _ = crate::common::row_send(&mut a, 0, &[7u8; 500]).unwrap();

    // At t = 500, at most 99 bytes may go (total <= 2^31 - 1 < 2^31)!
    let segs_500 = drain_2h(&mut a, 500);
    let bytes_500: usize = segs_500.iter().map(|s| s.3).sum();
    assert!(
        bytes_500 <= 99,
        "sent {bytes_500} bytes at t=500, exceeding 2^31-1 cap"
    );
    assert!(
        u64::from(a.rows[0].incarnation.send_cold.ts_bytes) < 0x8000_0000,
        "ts_bytes must remain strictly < 2^31"
    );
    // Wake timer must be armed for t = 501 so remaining data resumes next ms!
    assert_eq!(
        a.rows[0].incarnation.timers.wake, 501,
        "must wake at now + 1"
    );

    // At t = 501, budget resets and remaining bytes transmit immediately.
    let segs_501 = drain_2h(&mut a, 501);
    let bytes_501: usize = segs_501.iter().map(|s| s.3).sum();
    assert_eq!(
        bytes_500 + bytes_501,
        500,
        "all 500 bytes must finish at t=501"
    );
}

/// RFC 9293 §3.6.1 MAY-2 condition (2): Restoring TIME-WAIT after a
/// reopened SYN-RECEIVED receives a RST must restore the entire TIME-WAIT
/// incarnation (`send.fin`, `send.iss`, `send.max_window`, `send.window/wl1/wl2`,
/// `recv.irs`, `recv.edge`, `recv.urgent`, `last_ack_sent`, `has_rx_ack_window`,
/// `last_rx_ack_window`, `congestion`, `ecn`, `send_cold`, `probe_answered`, `rtt`).
#[test]
fn reg_restore_time_wait_preserves_full_incarnation() {
    let mut a = make_host(1, RESETS, 231);
    let mut b = make_host(1, RESETS, 232);
    establish_pair(&mut a, &mut b, 0, 19061, 80, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 30);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);

    let tw_fin = a.rows[0].incarnation.send.fin;
    let tw_iss = a.rows[0].incarnation.send.iss;
    let tw_maxw = a.rows[0].incarnation.send.max_window;
    let tw_wnd = a.rows[0].incarnation.send.window;
    let tw_wl1 = a.rows[0].incarnation.send.wl1;
    let tw_wl2 = a.rows[0].incarnation.send.wl2;
    let tw_max = a.rows[0].incarnation.send.max;
    let tw_rn = a.rows[0].incarnation.recv.next;
    let tw_irs = a.rows[0].incarnation.recv.irs;
    let tw_edge = a.rows[0].incarnation.recv.edge;
    let tw_urg = a.rows[0].incarnation.recv.urgent;
    let tw_las = a.rows[0].incarnation.last_ack_sent;
    let tw_has_rx = a.rows[0].incarnation.has_rx_ack_window;
    let tw_last_rx = a.rows[0].incarnation.last_rx_ack_window;
    let tw_cwnd = a.rows[0].incarnation.congestion.cwnd;
    let tw_rto = a.rows[0].rto_ms();

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(
        &peer_net,
        80,
        19061,
        wire(tw_rn).wrapping_add(5000),
        0,
        SYN,
        4096,
        &[],
    );
    let _ = a.take(&peer_net, &syn, Syns::Taken, 40);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let mut out = vec![0u8; 1600];
    let _ = crate::common::pull(&mut a, &mut out, 40);

    let new_rn = a.rows[0].incarnation.recv.next;
    let rst = build_seg(
        &peer_net,
        80,
        19061,
        wire(new_rn),
        0,
        fictionet_layer_tcp::RST,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &rst, Syns::Taken, 50);

    let r = &a.rows[0];
    assert_eq!(r.incarnation.state, State::TimeWait);
    assert_eq!(r.incarnation.send.fin, tw_fin, "send.fin must be restored");
    assert_eq!(r.incarnation.send.iss, tw_iss, "send.iss must be restored");
    assert_eq!(r.incarnation.send.max, tw_max, "send.max must be restored");
    assert_eq!(
        r.incarnation.send.max_window, tw_maxw,
        "send.max_window must be restored"
    );
    assert_eq!(
        r.incarnation.send.window, tw_wnd,
        "send.window must be restored"
    );
    assert_eq!(r.incarnation.send.wl1, tw_wl1, "send.wl1 must be restored");
    assert_eq!(r.incarnation.send.wl2, tw_wl2, "send.wl2 must be restored");
    assert_eq!(r.incarnation.recv.next, tw_rn, "recv.next must be restored");
    assert_eq!(r.incarnation.recv.irs, tw_irs, "recv.irs must be restored");
    assert_eq!(
        r.incarnation.recv.edge, tw_edge,
        "recv.edge must be restored"
    );
    assert_eq!(
        r.incarnation.recv.urgent, tw_urg,
        "recv.urgent must be restored"
    );
    assert_eq!(
        r.incarnation.last_ack_sent, tw_las,
        "last_ack_sent must be restored"
    );
    assert_eq!(
        r.incarnation.has_rx_ack_window, tw_has_rx,
        "has_rx_ack_window must be restored"
    );
    assert_eq!(
        r.incarnation.last_rx_ack_window, tw_last_rx,
        "last_rx_ack_window must be restored"
    );
    assert_eq!(
        r.incarnation.congestion.cwnd, tw_cwnd,
        "congestion.cwnd must be restored"
    );
    assert_eq!(r.rto_ms(), tw_rto, "rtt.rto must be restored");
}

/// RFC 6298 §5.7: CLOSE in SYN-RECEIVED moves the connection to
/// FIN-WAIT-1 while SND.UNA == ISS; if the SYN,ACK times out once before the
/// peer acknowledges the SYN, acknowledging the SYN in FIN-WAIT-1 MUST still
/// re-initialize RTO to 3000 ms (RFC 6298 §5.7).
#[test]
fn reg_syn_received_close_runs_rfc6298_5_7() {
    let mut a = make_host(1, RESETS, 233);
    a.listen(0, 8080, Bound::Any).unwrap();
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&peer_net, 22222, 8080, 5000, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &syn, Syns::Taken, 100);
    let mut out = vec![0u8; 1600];
    while crate::common::pull(&mut a, &mut out, 100).is_some() {}
    a.rows[0].close().unwrap();
    while crate::common::pull(&mut a, &mut out, 100).is_some() {}
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.iss
    );

    let iss = wire(a.rows[0].incarnation.send.iss);
    let t1 = a.rows[0].incarnation.timers.retransmit;
    a.fire_timers(t1);
    assert_eq!(a.rows[0].rto_ms(), 2000);
    while crate::common::pull(&mut a, &mut out, t1).is_some() {}

    // Peer acknowledges the SYN (not yet the FIN) in FIN-WAIT-1.
    let t2 = t1 + 100;
    let ack = build_seg(
        &peer_net,
        22222,
        8080,
        5001,
        iss.wrapping_add(1),
        ACK,
        4096,
        &[],
    );
    let _ = a.take(&peer_net, &ack, Syns::Taken, t2);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        a.rows[0].rto_ms(),
        3000,
        "SYN ACKed in FIN-WAIT-1 after short SYN timeout must re-init RTO to 3000 ms"
    );
    assert_eq!(
        a.rows[0].incarnation.timers.retransmit,
        t2 + 3000,
        "FIN retransmit timer must use the 3000 ms RTO"
    );
}

/// RFC 9293 §3.10.4, §3.10.7.4, MUST-13: CLOSE in ESTABLISHED enters
/// FIN-WAIT-1 even while our FIN is still queued; if the peer's FIN arrives
/// before our FIN is emitted, the active closer MUST transition FIN-WAIT-1 ->
/// CLOSING -> TIME-WAIT (not CloseWait -> LastAck -> Closed).
#[test]
fn reg_fin_wait1_queued_fin_then_peer_fin_enters_closing_and_time_wait() {
    let mut a = make_host(1, RESETS, 234);
    let mut b = make_host(1, RESETS, 235);
    establish_pair(&mut a, &mut b, 0, 19062, 80, 10);

    a.rows[0].close().unwrap();
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert!(matches!(
        a.rows[0].incarnation.send.fin,
        fictionet_layer_tcp::Fin::Queued
    ));

    b.rows[0].close().unwrap();
    let mut out = vec![0u8; 1600];
    let (len, net) = crate::common::pull(&mut b, &mut out, 20).expect("b FIN");
    let _ = a.take(&net, &out[..len], Syns::Taken, 20);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closing,
        "FIN-WAIT-1 with queued FIN taking peer FIN must enter CLOSING"
    );

    settle(&mut a, &mut b, 30);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::TimeWait,
        "active closer must linger in TIME-WAIT after simultaneous close"
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
}

/// RFC 9293 §3.10.3, §3.10.4: In CLOSE-WAIT, after the application
/// calls CLOSE while unsent data keeps our FIN queued (so state remains
/// CLOSE-WAIT until the FIN is sent), `host_call(Receive)` MUST still deliver
/// unread data already on hand rather than refusing with `ConnectionClosing`.
#[test]
fn reg_close_wait_receive_after_close_returns_unread_data() {
    use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

    let mut a = make_host(1, RESETS, 236);
    let mut b = make_host(1, RESETS, 237);
    establish_pair(&mut a, &mut b, 0, 19063, 80, 10);

    // B sends data + closes (FIN) -> A receives data + FIN and enters CLOSE-WAIT.
    let _ = crate::common::row_send(&mut b, 0, b"unread").unwrap();
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    assert_eq!(a.rows[0].recv_buffer.len, 6);

    // A queues outgoing data and calls CLOSE; FIN is still Fin::Queued, state stays CloseWait.
    let _ = crate::common::row_send(&mut a, 0, b"reply").unwrap();
    a.rows[0].close().unwrap();
    assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
    assert!(matches!(
        a.rows[0].incarnation.send.fin,
        fictionet_layer_tcp::Fin::Queued
    ));

    let name = TcpName {
        row: 0,
        generation: a.rows[0].generation,
    };
    let (first, second) = a.readable(name);
    assert_eq!([first, second].concat(), b"unread");
    let ans = a.host_call(25, TcpHostCall::ReceiveRead { name, count: 16 });
    assert_eq!(
        ans,
        TcpHostAnswer::Received(6),
        "RECEIVE in CLOSE-WAIT with queued FIN must return unread data"
    );

    // Once buffer is drained, RECEIVE returns ConnectionClosing.
    let ans2 = a.host_call(26, TcpHostCall::ReceiveRead { name, count: 16 });
    assert_eq!(
        ans2,
        TcpHostAnswer::Refused(TcpError::ConnectionClosing),
        "drained CLOSE-WAIT RECEIVE must return ConnectionClosing"
    );
}

/// RFC 9293 §3.10.7.4: A pure ACK sent when the peer's advertised
/// window is zero after a probe advanced `send.max` past `send.una` MUST carry
/// `SEG.SEQ = SND.NXT` (`send.max`), not `send.una`.
#[test]
fn reg_zero_window_pure_ack_uses_snd_nxt() {
    let mut a = make_host(1, RESETS, 240);
    let mut b = make_host(1, RESETS, 241);
    establish_pair(&mut a, &mut b, 0, 19070, 80, 10);

    // Send 10 bytes from A so send.max > send.una, then peer advertises window 0
    // with an out-of-window segment triggering an owed pure ACK on A.
    let _ = crate::common::row_send(&mut a, 0, b"0123456789").unwrap();
    let mut out = [0u8; 1500];
    assert!(crate::common::pull(&mut a, &mut out, 20).is_some());
    assert!(a.rows[0].incarnation.send.max > a.rows[0].incarnation.send.una);

    // Force peer window to zero while data is unacked and owe a pure ACK.
    a.rows[0].incarnation.send.window = 0;
    a.rows[0].incarnation.ack_owed = true;
    a.rows[0].owes = true;
    let expected_nxt = wire(a.rows[0].incarnation.send.max);
    let emitted = crate::common::pull(&mut a, &mut out, 25).expect("pure ACK should be emitted");
    let net_ab = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let dec = segment::decode(&net_ab, &out[..emitted.0]).unwrap();
    assert_eq!(dec.fields.flags & (SYN | FIN | 0x04), 0);
    assert_ne!(dec.fields.flags & ACK, 0);
    assert_eq!(
        dec.fields.sequence, expected_nxt,
        "zero-window pure ACK must use SND.NXT (send.max), not send.una"
    );
}

/// RFC 9293 §3.10.7.4: A pure ACK sent after an RTO pulled
/// `send.next` back below `send.max` (when no retransmission is being sent)
/// MUST carry `SEG.SEQ = SND.NXT` (`send.max`), not `send.next`.
#[test]
fn reg_after_rto_pure_ack_uses_snd_nxt() {
    let mut a = make_host(1, RESETS, 242);
    let mut b = make_host(1, RESETS, 243);
    establish_pair(&mut a, &mut b, 0, 19071, 80, 10);

    // Send 10 bytes so send.max = una + 10.
    let _ = crate::common::row_send(&mut a, 0, b"abcdefghij").unwrap();
    let mut out = [0u8; 1500];
    assert!(crate::common::pull(&mut a, &mut out, 20).is_some());
    let expected_nxt = wire(a.rows[0].incarnation.send.max);

    // Simulate post-RTO state where send.next < send.max, cwnd/window blocks
    // data retransmission (window == 0 and persist not due), and a pure ACK is owed.
    a.rows[0].incarnation.send.next = a.rows[0].incarnation.send.una;
    a.rows[0].incarnation.send.window = 0;
    a.rows[0].incarnation.timers.persist = FAR;
    a.rows[0].incarnation.ack_owed = true;
    a.rows[0].owes = true;

    let emitted = crate::common::pull(&mut a, &mut out, 25).expect("pure ACK should be emitted");
    let net_ab = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let dec = segment::decode(&net_ab, &out[..emitted.0]).unwrap();
    assert_eq!(dec.fields.flags & (SYN | FIN | 0x04), 0);
    assert_ne!(dec.fields.flags & ACK, 0);
    assert_eq!(
        dec.fields.sequence, expected_nxt,
        "after-RTO pure ACK must use SND.NXT (send.max), not send.next"
    );
}

/// An in-window ACK completing
/// `CLOSING -> TIME-WAIT` with a newer `TSval` MUST update `ts_recent` via
/// `note_timestamp` (because `after_ack` returns `Step::Go` in `State::Closing`).
#[test]
fn reg_closing_after_ack_updates_ts_recent() {
    use fictionet_proto_tcp::segment::{Outgoing, Summary, Timestamps};

    let mut a = make_host(1, RESETS, 244);
    let mut b = make_host(1, RESETS, 245);
    establish_pair(&mut a, &mut b, 0, 19072, 80, 10);
    a.rows[0].incarnation.agreed.stamps = fictionet_layer_tcp::Stamps::On;
    a.rows[0].incarnation.ts_recent = b.rows[0].incarnation.send_cold.ts_offset;
    a.rows[0].incarnation.recv_cold.ts_recent_at = 10;
    a.rows[0].refresh_cold_mask();
    b.rows[0].incarnation.agreed.stamps = fictionet_layer_tcp::Stamps::On;
    b.rows[0].incarnation.ts_recent = a.rows[0].incarnation.send_cold.ts_offset;
    b.rows[0].incarnation.recv_cold.ts_recent_at = 10;
    b.rows[0].refresh_cold_mask();

    // Simultaneous close -> A enters State::Closing.
    a.rows[0].close().unwrap();
    b.rows[0].close().unwrap();
    let mut out_a = [0u8; 1500];
    let mut out_b = [0u8; 1500];
    let ea = crate::common::pull(&mut a, &mut out_a, 20).expect("A FIN");
    let eb = crate::common::pull(&mut b, &mut out_b, 20).expect("B FIN");
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let net_ab = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    assert_eq!(
        a.take(&net_ba, &out_b[..eb.0], Syns::Taken, 25),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(
        b.take(&net_ab, &out_a[..ea.0], Syns::Taken, 25),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closing);
    // Let A emit its ACK for B's FIN so A's last_ack_sent == recv.next
    // (RFC 7323 §4.3 requires SEG.SEQ <= Last.ACK.sent to update TS.Recent).
    assert!(crate::common::pull(&mut a, &mut out_a, 26).is_some());
    assert_eq!(
        a.rows[0].incarnation.last_ack_sent,
        a.rows[0].incarnation.recv.next
    );

    let old_ts = a.rows[0].incarnation.ts_recent;
    let new_ts = old_ts.wrapping_add(500);
    let ack_out = Outgoing {
        source_port: 80,
        destination_port: 19072,
        sequence: wire(a.rows[0].incarnation.recv.next),
        acknowledgment: wire(a.rows[0].incarnation.send.max),
        flags: ACK,
        window: 4096,
        urgent: 0,
        options: Summary {
            timestamps: Some(Timestamps {
                value: new_ts,
                echo: 0,
            }),
            ..Summary::absent()
        },
    };
    let mut ack_buf = [0u8; 64];
    let ack_len = segment::header_len(&net_ba, &ack_out, 0, 0).expect("header_len");
    assert!(segment::write(
        &net_ba,
        &ack_out,
        &[],
        ack_len,
        &mut ack_buf[..ack_len]
    ));
    assert_eq!(
        a.take(&net_ba, &ack_buf[..ack_len], Syns::Taken, 30),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(
        a.rows[0].incarnation.ts_recent, new_ts,
        "CLOSING -> TIME-WAIT ACK must still run note_timestamp and advance ts_recent"
    );
}

/// The idle restart runs before a text segment is
/// built, against the live `rto_ms()` (RFC 5681 §4.1 / RFC 9438 §5.8), never against a
/// hardcoded 1s floor and never during `plan_row` on pure ACKs.
#[test]
fn reg_idle_restart_uses_real_rto_not_hardcoded_1s() {
    let mut a = make_host(1, RESETS, 246);
    let mut b = make_host(1, RESETS, 247);
    establish_pair(&mut a, &mut b, 0, 19073, 80, 10);

    // Measure a real 1.5s RTT via a data segment + ACK so RTO > 1_000ms (~4500ms).
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut out = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, b"rtt-sample").unwrap();
    let (slen, _) = crate::common::pull(&mut a, &mut out, 10).expect("sample segment");
    let net_ab = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let _ = b.take(&net_ab, &out[..slen], Syns::Taken, 10);
    let mut ack_buf = [0u8; 1600];
    let (alen, _) = crate::common::pull(&mut b, &mut ack_buf, 10 + 500).expect("delayed ack");
    let _ = a.take(&net_ba, &ack_buf[..alen], Syns::Taken, 10 + 1_500);

    a.rows[0].incarnation.congestion.cwnd = 10 * mss;
    let rto = u64::try_from(a.rows[0].incarnation.rtt.rto()).expect("rto fits u64");
    assert!(rto > 1_500, "real RTO should exceed 1500ms, got {rto}");
    a.rows[0].incarnation.last_send = 1_510;

    // At idle = 1_500ms (> 1_000ms, <= rto), sending data must NOT trigger idle restart.
    let _ = crate::common::row_send(&mut a, 0, b"within-rto").unwrap();
    assert!(crate::common::pull(&mut a, &mut out, 1_510 + 1_500).is_some());
    assert_eq!(
        a.rows[0].incarnation.congestion.cwnd,
        10 * mss,
        "idle <= rto_ms() must NOT collapse cwnd"
    );

    // At idle > rto, sending data MUST trigger idle restart and lower cwnd.
    let _ = crate::common::row_send(&mut a, 0, b"past-rto").unwrap();
    assert!(crate::common::pull(&mut a, &mut out, 1_510 + 1_500 + rto + 1).is_some());
    assert!(
        a.rows[0].incarnation.congestion.cwnd < 10 * mss,
        "idle > rto_ms() must lower cwnd"
    );
}

/// `Conn::arm_persist` must advance an already-reached
/// `timers.persist <= now` so `prepare(now) == None` never leaves `wake <= now`
/// (livelock when `agreed.send_mss == 0` or `ts_byte_room() == 0` with unsent text).
#[test]
fn reg_arm_persist_advances_reached_deadline() {
    let mut a = make_host(1, RESETS, 248);
    let mut b = make_host(1, RESETS, 249);
    establish_pair(&mut a, &mut b, 0, 19074, 80, 10);

    // Case 1: peer advertised tiny MSS with Timestamps -> `agreed.send_mss == 0`.
    let _ = crate::common::row_send(&mut a, 0, b"held-text").unwrap();
    a.rows[0].incarnation.agreed.send_mss = 0;
    a.rows[0].incarnation.timers.persist = 100;
    a.rows[0].incarnation.timers.settle();
    assert!(a.prepare(100).is_none());
    assert!(
        a.rows[0].incarnation.timers.persist > 100,
        "persist must advance past now=100, got {}",
        a.rows[0].incarnation.timers.persist
    );
    assert!(
        a.rows[0].incarnation.timers.wake > 100,
        "wake must advance past now=100, got {}",
        a.rows[0].incarnation.timers.wake
    );

    // Case 2: RFC 7323 §5.4 per-ms timestamp byte cap exhausted at now=200
    // while `timers.persist <= 200` -> `hold(200)` must advance `persist` to `201`.
    let mut c = make_host(1, RESETS, 250);
    let mut d = make_host(1, RESETS, 251);
    d.listen(0, 80, Bound::Any).expect("listen");
    d.rows[0].set_timestamps(true);
    c.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19075,
            remote_port: 80,
        },
        10,
    )
    .expect("connect");
    c.rows[0].set_timestamps(true);
    settle(&mut c, &mut d, 10);
    assert_eq!(
        c.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    let _ = crate::common::row_send(&mut c, 0, b"held-ts").unwrap();
    c.rows[0].incarnation.send_cold.ts_bytes_at = 200;
    c.rows[0].incarnation.send_cold.ts_bytes = 0x7fff_ffff;
    c.rows[0].incarnation.timers.persist = 200;
    c.rows[0].incarnation.timers.settle();
    assert!(c.prepare(200).is_none());
    assert_eq!(
        c.rows[0].incarnation.timers.persist, 201,
        "ts_byte_room()==0 at reached persist must advance persist to now+1"
    );
    assert!(
        c.rows[0].incarnation.timers.wake > 200,
        "wake must advance past now=200, got {}",
        c.rows[0].incarnation.timers.wake
    );
}

/// Both `Listen -> SynReceived` (`accept_syn`) and simultaneous
/// open `SynSent -> SynReceived` (`arrive_syn_sent`) must call
/// `refresh_cold_mask()` AFTER updating `send.window` and `state` so an
/// incoming `<SYN>` with `window == 0` sets `COLD_TX`.
#[test]
fn reg_syn_window_zero_refreshes_cold_mask() {
    use fictionet_layer_tcp::{Algorithm, COLD_TX};
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // Case 1: `Listen -> SynReceived` (`accept_syn`) with `SYN, window == 0`.
    let mut srv = make_host(1, RESETS, 252);
    srv.listen(0, 80, Bound::Any).expect("listen");
    srv.rows[0].set_congestion_control(Algorithm::Reno);
    srv.rows[0].set_timestamps(false);
    srv.rows[0].set_ecn(false);
    let syn_zero = build_seg(&net_ba, 19076, 80, 5000, 0, SYN, 0, &[]);
    assert_eq!(
        srv.take(&net_ba, &syn_zero, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(srv.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(srv.rows[0].incarnation.send.window, 0);
    assert_ne!(
        srv.rows[0].incarnation.cold_mask & COLD_TX,
        0,
        "accept_syn with window==0 must set COLD_TX"
    );

    // Case 2: simultaneous open `SynSent -> SynReceived` (`arrive_syn_sent`) with `SYN, window == 0`.
    let mut cli = make_host(1, RESETS, 253);
    cli.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19077,
            remote_port: 80,
        },
        10,
    )
    .expect("connect");
    cli.rows[0].set_congestion_control(Algorithm::Reno);
    cli.rows[0].set_timestamps(false);
    cli.rows[0].set_ecn(false);
    let mut out = [0u8; 1600];
    assert!(
        crate::common::pull(&mut cli, &mut out, 10).is_some(),
        "send initial SYN"
    );
    assert_eq!(cli.rows[0].incarnation.state, State::SynSent);
    assert_eq!(
        cli.rows[0].incarnation.cold_mask & COLD_TX,
        0,
        "SynSent baseline COLD_TX=0"
    );
    let sim_syn_zero = build_seg(&net_ba, 80, 19077, 7000, 0, SYN, 0, &[]);
    assert_eq!(
        cli.take(&net_ba, &sim_syn_zero, Syns::Taken, 12),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(cli.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(cli.rows[0].incarnation.send.window, 0);
    assert_ne!(
        cli.rows[0].incarnation.cold_mask & COLD_TX,
        0,
        "simultaneous open SynSent->SynReceived with window==0 must set COLD_TX"
    );
}

/// RFC 1191 section 6.4 applies the reduced path limit even after duplicate
/// ACKs. The new segment size leaves the recovery state and ACK count intact.
#[test]
fn path_mtu_reduces_smss_with_three_duplicate_acks_outside_fast_recovery() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_layer_tcp::Recovery;
    let mut a = make_host(1, RESETS, 254);
    let mut b = make_host(1, RESETS, 255);
    establish_pair(&mut a, &mut b, 0, 19078, 80, 10);

    let mut out = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &[b'p'; 1000]).unwrap();
    let _ = crate::common::pull(&mut a, &mut out, 20).expect("data");
    let seq_in_flight = wire(a.rows[0].incarnation.send.una);
    let orig_cong_mss = a.rows[0].incarnation.congestion.mss;

    a.rows[0].incarnation.congestion.recovery = Recovery::None;
    a.rows[0].incarnation.congestion.duplicate_acks = 3;
    let ptu = IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, 0x02, 0x40], // MTU 576
    };
    let old = a.rows[0].incarnation.congestion;
    let effect = crate::common::icmp_error(&mut a, 0, ptu, seq_in_flight);
    assert_eq!(effect, fictionet_layer_tcp::Effect::Kept);
    assert!(
        a.rows[0].incarnation.agreed.send_mss < orig_cong_mss,
        "agreed.send_mss must still be lowered by path_mtu"
    );
    let row = &a.rows[0];
    assert_eq!(row.incarnation.agreed.send_mss, 536);
    assert_eq!(
        row.incarnation.congestion.mss,
        row.incarnation.agreed.send_mss
    );
    assert_eq!(row.incarnation.congestion.recovery, old.recovery);
    assert_eq!(row.incarnation.congestion.recover, old.recover);
    assert_eq!(
        row.incarnation.congestion.duplicate_acks,
        old.duplicate_acks
    );
    assert_eq!(row.incarnation.congestion.ssthresh, old.ssthresh);
}

#[test]
fn path_mtu_reduces_smss_after_timeout_and_duplicate_acks() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_layer_tcp::Recovery;

    let mut local = make_large_host(1, 32_768, 252);
    let mut peer = make_large_host(1, 32_768, 253);
    establish_pair(&mut local, &mut peer, 0, 19079, 80, 10);
    crate::common::row_send(&mut local, 0, b"warmup").expect("queue a window sample");
    settle(&mut local, &mut peer, 15);
    local.rows[0].set_nagle(false);
    crate::common::row_send(&mut local, 0, &[7; 1000]).expect("queue one segment");

    let mut output = [0; 1600];
    crate::common::pull(&mut local, &mut output, 20).expect("send outstanding data");
    let deadline = local.rows[0].incarnation.timers.retransmit;
    assert!(deadline < FAR);
    crate::common::pull(&mut local, &mut output, deadline).expect("retransmit on timeout");

    let network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let row = &local.rows[0];
    assert_eq!(row.incarnation.congestion.recovery, Recovery::Timeout);
    let duplicate = build_seg(
        &network,
        80,
        19079,
        wire(row.incarnation.recv.next),
        wire(row.incarnation.send.una),
        ACK,
        row.incarnation.last_rx_ack_window,
        &[],
    );
    for now in deadline + 1..=deadline + 3 {
        assert_eq!(
            local.take(&network, &duplicate, Syns::Taken, now),
            fictionet_layer_tcp::Arrived::Row(0)
        );
    }
    let row = &mut local.rows[0];
    assert_eq!(row.incarnation.congestion.recovery, Recovery::Timeout);
    assert_eq!(row.incarnation.congestion.duplicate_acks, 3);
    assert!(row.incarnation.send.una <= row.incarnation.congestion.recover);
    let old = row.incarnation.congestion;
    let una = wire(row.incarnation.send.una);
    let _ = crate::common::icmp_error(
        &mut local,
        0,
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 0x02, 0x40],
        },
        una,
    );
    let row = &local.rows[0];

    assert_eq!(row.incarnation.agreed.send_mss, 536);
    assert_eq!(
        row.incarnation.congestion.mss,
        row.incarnation.agreed.send_mss
    );
    assert_eq!(row.incarnation.congestion.recovery, old.recovery);
    assert_eq!(row.incarnation.congestion.recover, old.recover);
    assert_eq!(
        row.incarnation.congestion.duplicate_acks,
        old.duplicate_acks
    );
    assert_eq!(row.incarnation.congestion.cwnd, old.cwnd);
    assert_eq!(row.incarnation.congestion.ssthresh, old.ssthresh);
}

/// `accept_syn` must recompute `shift_for(recv.buffer.capacity())`
/// instead of reading `agreed.receive_shift`, so a listener that previously saw
/// a no-Window-Scale peer still offers the full receive shift on the next SYN.
#[test]
fn reg_accept_syn_recomputes_receive_shift_after_no_ws() {
    use fictionet_layer_tcp::{RST, Scaling};
    let mut srv = make_large_host(1, 131_072, 256);
    srv.listen(0, 80, Bound::Any).expect("listen");
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };

    // 1. Peer SYN WITHOUT Window Scale -> agreed.receive_shift becomes 0.
    let syn_no_ws = build_seg(&net_ba, 19079, 80, 1000, 0, SYN, 4096, &[]);
    assert_eq!(
        srv.take(&net_ba, &syn_no_ws, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(srv.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(srv.rows[0].incarnation.agreed.scaling, Scaling::Off);
    assert_eq!(srv.rows[0].incarnation.agreed.receive_shift, 0);

    // 2. Return slot to LISTEN (via RST / listen_again).
    let rst = build_seg(&net_ba, 19079, 80, 1001, 0, RST, 0, &[]);
    assert_eq!(
        srv.take(&net_ba, &rst, Syns::Taken, 20),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(srv.rows[0].incarnation.state, State::Listen);

    // 3. Next peer SYN WITH Window Scale -> must offer shift_for(131_072) > 0!
    let mut opts = Summary::absent();
    opts.window_scale = Some(3);
    let out = Outgoing {
        source_port: 19080,
        destination_port: 80,
        sequence: 2000,
        acknowledgment: 0,
        flags: SYN,
        window: 4096,
        urgent: 0,
        options: opts,
    };
    let hlen = segment::header_len(&net_ba, &out, 0, 0).expect("hdr");
    let mut syn_ws = vec![0u8; hlen];
    assert!(segment::write(&net_ba, &out, &[], hlen, &mut syn_ws));
    assert_eq!(
        srv.take(&net_ba, &syn_ws, Syns::Taken, 30),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(srv.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(srv.rows[0].incarnation.agreed.scaling, Scaling::On);
    assert!(
        srv.rows[0].incarnation.agreed.receive_shift > 0,
        "accept_syn must recompute receive_shift from buffer capacity, got 0"
    );
}

/// When R2 fires on a TIME-WAIT-reopened
/// `SynReceived` row and `saved.time_wait_at <= now`, `retransmit_timeout` must
/// immediately close the expired TIME-WAIT row so `wake > now` (`FAR`); when
/// `saved.time_wait_at > now`, `restore_time_wait` clears `karn` and keeps `wake > now`.
#[test]
fn reg_retransmit_timeout_restore_time_wait_closes_if_expired() {
    use fictionet_layer_tcp::CloseReport;
    let mut a = make_host(1, RESETS, 257);
    let mut b = make_host(1, RESETS, 258);
    establish_pair(&mut a, &mut b, 0, 19081, 80, 10);

    // Move `a` into TIME-WAIT at t = 1_000 (2MSL expiry = 241_000).
    a.rows[0].close().unwrap();
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 1_000);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let tw_at = a.rows[0].incarnation.timers.time_wait;
    assert_eq!(tw_at, 1_000 + 240_000);

    // Reopen TIME-WAIT via incoming SYN at t = 200_000.
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let reopen_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(10);
    let syn = build_seg(&net_ba, 80, 19081, reopen_seq, 0, SYN, 4096, &[]);
    assert_eq!(
        a.take(&net_ba, &syn, Syns::Taken, 200_000),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    let mut buf = [0u8; 1600];
    assert!(
        crate::common::pull(&mut a, &mut buf, 200_000).is_some(),
        "send SYN,ACK"
    );
    assert!(a.rows[0].incarnation.karn.active, "SYN,ACK arms karn");

    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        crate::common::pull(&mut a, &mut buf, at).expect("retransmit the SYN,ACK");
    }
    // Advance past BOTH R2 (180_000ms -> 380_000) and saved time_wait_at (241_000).
    assert!(a.prepare(400_000).is_none());
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "expired restored TIME-WAIT must close immediately"
    );
    assert_eq!(a.rows[0].reports.close, CloseReport::Normal);
    assert!(
        a.rows[0].incarnation.timers.wake > 400_000,
        "wake must be > now after closing expired restored TIME-WAIT"
    );
    assert!(
        !a.rows[0].incarnation.karn.active,
        "restore_time_wait must clear karn"
    );
}

/// RFC 9293 §3.10.7.4 `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`: in
/// FIN-WAIT-1 entered from SYN-RECEIVED, the SYN,ACK and FIN are outstanding
/// and no text is held. Three duplicate ACKs of the ISS do not cover recover,
/// which is the ISS (RFC 6582 section 3.2 steps 1 and 2), so no fast
/// retransmit is owed; whatever goes must not be a bare ACK whose SEG.SEQ is
/// below SND.NXT.
#[test]
fn reg_fin_wait1_from_syn_received_dup_acks_no_bare_ack_below_snd_nxt() {
    use fictionet_layer_tcp::Recovery;
    let mut srv = make_host(1, RESETS, 260);
    srv.listen(0, 80, Bound::Any).expect("listen");
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&net_ba, 19100, 80, 5000, 0, SYN, 4096, &[]);
    assert_eq!(
        srv.take(&net_ba, &syn, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    let mut out = [0u8; 1600];
    assert!(
        crate::common::pull(&mut srv, &mut out, 10).is_some(),
        "SYN,ACK"
    );
    srv.rows[0].close().expect("close");
    while crate::common::pull(&mut srv, &mut out, 11).is_some() {}
    assert_eq!(srv.rows[0].incarnation.state, State::FinWait1);
    let iss = srv.rows[0].incarnation.send.iss;
    assert_eq!(srv.rows[0].incarnation.send.una, iss);
    assert!(
        srv.rows[0].incarnation.send.max > iss + 1,
        "SYN and FIN outstanding"
    );
    let dup = build_seg(&net_ba, 19100, 80, 5001, wire(iss), ACK, 4096, &[]);
    for i in 0..4u64 {
        let _ = srv.take(&net_ba, &dup, Syns::Taken, 20 + i);
    }
    assert_eq!(srv.rows[0].incarnation.congestion.recover, iss);
    assert_eq!(srv.rows[0].incarnation.congestion.recovery, Recovery::None);
    let max = srv.rows[0].incarnation.send.max;
    if srv.prepare(30).is_some() {
        let p = srv.built.plan;
        if (p.text == 0) && ((p.flags & (SYN | FIN)) == 0) {
            assert_eq!(
                p.seq, max,
                "a bare ACK must carry SEG.SEQ = SND.NXT, got {} (SND.NXT {max})",
                p.seq
            );
        }
    }
}

/// RFC 9293 §3.8.6.2.1: a fast retransmit owed when the peer then
/// shrinks its window must not send octets past SND.UNA + SND.WND.
#[test]
fn reg_fast_retransmit_after_window_shrink_stays_in_window() {
    use fictionet_layer_tcp::Recovery;
    let mut a = make_large_host(1, 32_768, 262);
    let mut b = make_large_host(1, 32_768, 263);
    establish_pair(&mut a, &mut b, 0, 19101, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"w").expect("warmup");
    settle(&mut a, &mut b, 105);
    let mss = a.rows[0].incarnation.agreed.send_mss as usize;
    a.rows[0].incarnation.congestion.cwnd = (10 * mss) as u64;
    let mut buf = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &vec![b'x'; 6 * mss]).expect("send 6 mss");
    while crate::common::pull(&mut a, &mut buf, 110).is_some() {}
    let una = a.rows[0].incarnation.send.una;
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd = a.rows[0].incarnation.last_rx_ack_window;
    let rcv = wire(a.rows[0].incarnation.recv.next);
    let dup = build_seg(&peer, 80, 19101, rcv, wire(una), ACK, wnd, &[]);
    for i in 0..3u64 {
        let _ = a.take(&peer, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let shrink = build_seg(&peer, 80, 19101, rcv, wire(una), ACK, 100, &[]);
    let _ = a.take(&peer, &shrink, Syns::Taken, 124);
    assert_eq!(a.rows[0].incarnation.send.window, 100);
    assert!(
        a.prepare(125).is_some(),
        "fast retransmit must still emit inside shrunk positive window"
    );
    let p = a.built.plan;
    assert_eq!(p.seq, una);
    assert_eq!(
        p.text, 100,
        "fast retransmit must be capped at shrunk window 100, got {}",
        p.text
    );

    // Zero-window shrink: `plan_first` returns None (no segment past SND.UNA + 0).
    let mut a0 = make_large_host(1, 32_768, 262);
    let mut b0 = make_large_host(1, 32_768, 263);
    establish_pair(&mut a0, &mut b0, 0, 19101, 80, 100);
    let _ = crate::common::row_send(&mut a0, 0, b"w").expect("warmup");
    settle(&mut a0, &mut b0, 105);
    a0.rows[0].incarnation.congestion.cwnd = (10 * mss) as u64;
    let _ = crate::common::row_send(&mut a0, 0, &vec![b'x'; 6 * mss]).expect("send 6 mss");
    while crate::common::pull(&mut a0, &mut buf, 110).is_some() {}
    let una0 = a0.rows[0].incarnation.send.una;
    let wnd0 = a0.rows[0].incarnation.last_rx_ack_window;
    let rcv0 = wire(a0.rows[0].incarnation.recv.next);
    let dup0 = build_seg(&peer, 80, 19101, rcv0, wire(una0), ACK, wnd0, &[]);
    for i in 0..3u64 {
        let _ = a0.take(&peer, &dup0, Syns::Taken, 120 + i);
    }
    let zero = build_seg(&peer, 80, 19101, rcv0, wire(una0), ACK, 0, &[]);
    let _ = a0.take(&peer, &zero, Syns::Taken, 124);
    assert_eq!(a0.rows[0].incarnation.send.window, 0);
    assert!(
        a0.prepare(125).is_none(),
        "fast retransmit into zero window must be suppressed (no bare ACK below SND.NXT)"
    );
}

/// RFC 9293 §3.8.6.2.1, RFC 6675 §4 `NextSeg`: a lost segment owed
/// in SACK recovery after a partial ACK that shrinks the window must not send
/// octets past SND.UNA + SND.WND.
#[test]
fn reg_sack_lost_after_window_shrink_stays_in_window() {
    use fictionet_layer_tcp::{Recovery, Sack};
    use fictionet_proto_tcp::segment::SackBlock;
    let mut a = make_large_host(1, 32_768, 264);
    let mut b = make_large_host(1, 32_768, 265);
    establish_pair(&mut a, &mut b, 0, 19102, 80, 100);
    assert_eq!(a.rows[0].incarnation.agreed.sack, Sack::On);
    let _ = crate::common::row_send(&mut a, 0, b"w").expect("warmup");
    settle(&mut a, &mut b, 105);
    let mss = a.rows[0].incarnation.agreed.send_mss as u64;
    a.rows[0].incarnation.congestion.cwnd = 10 * mss;
    let mut buf = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &vec![b'z'; 8 * mss as usize]).expect("send 8 mss");
    while crate::common::pull(&mut a, &mut buf, 110).is_some() {}
    let una = a.rows[0].incarnation.send.una;
    let peer = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let rcv = wire(a.rows[0].incarnation.recv.next);
    let sacked = |ack: u64, window: u16| {
        let mut opts = Summary::absent();
        opts.sack[0] = SackBlock {
            left: wire(una + 3 * mss),
            right: wire(una + 8 * mss),
        };
        opts.sack_len = 1;
        let out = Outgoing {
            source_port: 80,
            destination_port: 19102,
            sequence: rcv,
            acknowledgment: wire(ack),
            flags: ACK,
            window,
            urgent: 0,
            options: opts,
        };
        let hlen = segment::header_len(&peer, &out, 0, 0).expect("hdr");
        let mut seg = vec![0u8; hlen];
        assert!(segment::write(&peer, &out, &[], hlen, &mut seg));
        seg
    };
    let wnd = a.rows[0].incarnation.last_rx_ack_window;
    let dup = sacked(una, wnd);
    for i in 0..3u64 {
        let _ = a.take(&peer, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let _ = crate::common::pull(&mut a, &mut buf, 125).expect("fast retransmit");
    // Partial ACK of the first segment, the window shrunk to 100 octets.
    let partial = sacked(una + mss, 100);
    let _ = a.take(&peer, &partial, Syns::Taken, 126);
    let una2 = a.rows[0].incarnation.send.una;
    assert_eq!(una2, una + mss);
    assert_eq!(a.rows[0].incarnation.send.window, 100);
    assert!(
        a.prepare(127).is_some(),
        "SACK lost segment must still emit inside shrunk positive window"
    );
    let p = a.built.plan;
    assert_eq!(p.seq, una2);
    assert_eq!(
        p.text, 100,
        "SACK lost segment must be capped at shrunk window 100, got {}",
        p.text
    );

    // Zero-window partial ACK: `plan_lost` returns None (no segment past SND.UNA + 0).
    let zero_partial = sacked(una + mss, 0);
    let _ = a.take(&peer, &zero_partial, Syns::Taken, 128);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert!(
        a.prepare(129).is_none(),
        "SACK lost segment into zero window must be suppressed"
    );
}

/// `consume` reads `agreed.receive_shift` only in a synchronized
/// state. A LISTEN row's agreed values are not the connection's (no SYN has
/// set them), so `Tcp::host_receive`'s `consume(0)` on it must not shift by
/// them.
#[test]
fn reg_consume_on_listen_row_does_not_shift_by_unsynchronized_receive_shift() {
    let mut srv = make_host(1, RESETS, 266);
    srv.listen(0, 80, Bound::Any).expect("listen");
    srv.rows[0].incarnation.agreed.receive_shift = 64;
    srv.rows[0].consume(0);
    assert!(!srv.rows[0].incarnation.ack_owed);
    assert_eq!(srv.rows[0].incarnation.state, State::Listen);
}

/// A passive SYN-RECEIVED on row 0 of `srv` (listening on port 80), its
/// SYN,ACK sent, with row 1 then listening on port 80 too (MUST-42 allows
/// it: row 0 no longer listens).
fn syn_received_with_second_listener(seed: u32, second: bool) -> (Host, Network) {
    let mut srv = make_host(2, RESETS, seed);
    srv.listen(0, 80, Bound::Any).expect("listen");
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn = build_seg(&net_ba, 19103, 80, 7000, 0, SYN, 4096, &[]);
    assert_eq!(
        srv.take(&net_ba, &syn, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    let mut out = [0u8; 1600];
    assert!(
        crate::common::pull(&mut srv, &mut out, 10).is_some(),
        "SYN,ACK"
    );
    assert_eq!(srv.rows[0].incarnation.state, State::SynReceived);
    if second {
        srv.listen(1, 80, Bound::Any)
            .expect("second listener while row 0 is in SYN-RECEIVED");
        assert_eq!(srv.rows[1].incarnation.state, State::Listen);
    }
    (srv, net_ba)
}

#[test]
fn timestamp_setting_during_passive_handshake_applies_after_return_to_listen() {
    use fictionet_interface_streams::tcp::{TcpName, TcpSetting};
    use fictionet_layer_tcp::{Arrived, RST};

    let net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let mut options = Summary::absent();
    options.timestamps = Some(Timestamps { value: 9, echo: 0 });

    for initial_offer in [false, true] {
        let mut host = make_host(1, RESETS, 275);
        let name = host.listen(0, 80, Bound::Any).expect("listen");
        let setting = |value| TcpHostCall::Set {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
            setting: TcpSetting::Timestamps(value),
        };
        assert_eq!(
            host.host_call(1, setting(initial_offer)),
            TcpHostAnswer::Taken,
        );

        let syn = build_seg_2h(&net, 19103, 80, 7000, 0, SYN, 4096, options, &[]);
        assert_eq!(host.take(&net, &syn, Syns::Taken, 10), Arrived::Row(0));
        assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
        let first = drain_2h(&mut host, 10);
        assert_eq!(first.len(), 1);
        assert_eq!(first[0].2, SYN | ACK);
        assert_eq!(first[0].4.is_some(), initial_offer);

        let next_offer = !initial_offer;
        assert_eq!(
            host.host_call(11, setting(next_offer)),
            TcpHostAnswer::Taken,
        );

        let retry_at = host.rows[0].incarnation.timers.retransmit;
        let retry = drain_2h(&mut host, retry_at);
        assert_eq!(retry.len(), 1);
        assert_eq!(retry[0].2, SYN | ACK);
        assert_eq!(retry[0].0, first[0].0);
        assert_eq!(retry[0].4.is_some(), initial_offer);

        let rst = build_seg(&net, 19103, 80, 7001, 0, RST, 0, &[]);
        assert_eq!(
            host.take(&net, &rst, Syns::Taken, retry_at + 1),
            Arrived::Row(0)
        );
        assert_eq!(host.rows[0].incarnation.state, State::Listen);

        let syn = build_seg_2h(&net, 19104, 80, 8000, 0, SYN, 4096, options, &[]);
        assert_eq!(
            host.take(&net, &syn, Syns::Taken, retry_at + 2),
            Arrived::Row(0)
        );
        let next = drain_2h(&mut host, retry_at + 2);
        assert_eq!(next.len(), 1);
        assert_eq!(next[0].2, SYN | ACK);
        assert_eq!(next[0].4.is_some(), next_offer);
    }
}

fn listeners_on(srv: &Host, port: u16) -> usize {
    srv.rows
        .iter()
        .filter(|r| {
            (r.incarnation.state == State::Listen) && (r.incarnation.ends.local_port == port)
        })
        .count()
}

/// Several listeners on one port: a passive SYN-RECEIVED reset back
/// to LISTEN (RFC 9293 §3.10.7.4) returns to LISTEN beside another row that
/// listens on the same port, as it does alone.
#[test]
fn reset_in_syn_received_returns_to_listen_beside_another_listener() {
    let (mut srv, net_ba) = syn_received_with_second_listener(267, true);
    let rst = build_seg(
        &net_ba,
        19103,
        80,
        wire(srv.rows[0].incarnation.recv.next),
        0,
        fictionet_layer_tcp::RST,
        0,
        &[],
    );
    let _ = srv.take(&net_ba, &rst, Syns::Taken, 20);
    assert_eq!(srv.rows[0].incarnation.state, State::Listen);
    assert!(!srv.rows[0].reports.pending, "no report");
    assert_eq!(srv.rows[1].incarnation.state, State::Listen);
    assert_eq!(listeners_on(&srv, 80), 2);

    let (mut alone, net_ba) = syn_received_with_second_listener(268, false);
    let rst = build_seg(
        &net_ba,
        19103,
        80,
        wire(alone.rows[0].incarnation.recv.next),
        0,
        fictionet_layer_tcp::RST,
        0,
        &[],
    );
    let _ = alone.take(&net_ba, &rst, Syns::Taken, 20);
    assert_eq!(alone.rows[0].incarnation.state, State::Listen);
}

/// The same when R2 for the SYN,ACK expires, through `Tcp::tick` and
/// through a pull.
#[test]
fn r2_expiry_in_syn_received_returns_to_listen_beside_another_listener() {
    let mut out = [0u8; 1600];
    let (mut ticked, _) = syn_received_with_second_listener(269, true);
    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = ticked.rows[0].incarnation.timers.retransmit;
        crate::common::pull(&mut ticked, &mut out, at).expect("retransmit the SYN,ACK");
    }
    ticked.fire_timers(10 + 200_000);
    assert_eq!(ticked.rows[0].incarnation.state, State::Listen);
    assert_eq!(listeners_on(&ticked, 80), 2);

    let (mut pulled, _) = syn_received_with_second_listener(270, true);
    let mut t = 10;
    while t <= 10 + 200_000 {
        t += 1_000;
        while crate::common::pull(&mut pulled, &mut out, t).is_some() {}
    }
    assert_eq!(pulled.rows[0].incarnation.state, State::Listen);
    assert_eq!(listeners_on(&pulled, 80), 2);
}

/// Several listeners on one port: each SYN goes to the lowest row
/// that listens, so two SYNs from two peers between two polls are both
/// taken, one by each listener; with one listener the second gets a reset.
#[test]
fn two_listeners_on_one_port_take_two_handshakes() {
    let mut srv = make_host(2, RESETS, 271);
    srv.listen(0, 80, Bound::Any).expect("first listener");
    srv.listen(1, 80, Bound::Any)
        .expect("second listener on the same port");
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let first = build_seg(&net_ba, 19103, 80, 7000, 0, SYN, 4096, &[]);
    assert_eq!(
        srv.take(&net_ba, &first, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    let second = build_seg(&net_ba, 19104, 80, 9000, 0, SYN, 4096, &[]);
    assert_eq!(
        srv.take(&net_ba, &second, Syns::Taken, 10),
        fictionet_layer_tcp::Arrived::Row(1)
    );
    assert_eq!(srv.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(srv.rows[1].incarnation.state, State::SynReceived);
}

/// A in TIME-WAIT with B (both closed at t = 1_000), and the reopening SYN's
/// sequence number.
fn time_wait_pair(seed: u32, port: u16) -> (Host, Host, Network, u32) {
    let mut a = make_host(1, RESETS, seed);
    let mut b = make_host(1, RESETS, seed + 1);
    establish_pair(&mut a, &mut b, 0, port, 80, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 500);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 1_000);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let net_ba = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let reopen_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(10);
    (a, b, net_ba, reopen_seq)
}

#[test]
fn fin_sent_after_time_wait_reopen_discards_saved_incarnation() {
    let (mut a, _b, net_ba, reopen_seq) = time_wait_pair(287, 19117);
    let syn = build_seg(&net_ba, 80, 19117, reopen_seq, 0, SYN, 4096, &[]);
    let _ = a.take(&net_ba, &syn, Syns::Taken, 200_000);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw && a.rows[0].reopen.saved.is_some());

    let mut out = [0; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 200_000).is_some());
    assert_eq!(out[13] & (SYN | ACK), SYN | ACK);
    a.rows[0].close().unwrap();
    assert!(crate::common::pull(&mut a, &mut out, 200_001).is_some());
    assert_ne!(out[13] & FIN, 0);
    assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
    assert!(!a.rows[0].reopen.from_tw);
    assert!(!a.rows[0].reopen.saved.is_some());
}

/// `restore_time_wait`: the TIME-WAIT row
/// restored when the reopening SYN turns out to be an old duplicate keeps
/// nothing of the SYN-RECEIVED incarnation in the fields TIME-WAIT reads:
/// no SACK runs, no keep-alive owed, no unacknowledged count, no unanswered
/// probes, and its idle clocks restarted at now.
#[test]
fn reg_restore_time_wait_clears_syn_received_fields() {
    use fictionet_layer_tcp::KeepAlive;
    let (mut a, _b, net_ba, reopen_seq) = time_wait_pair(271, 19104);
    let syn = build_seg(&net_ba, 80, 19104, reopen_seq, 0, SYN, 4096, &[]);
    let _ = a.take(&net_ba, &syn, Syns::Taken, 200_000);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw);
    // What the SYN-RECEIVED incarnation may hold when it goes back.
    let iss = a.rows[0].incarnation.send.iss;
    let _ = a.rows[0].sacked.add(iss, iss + 1);
    a.rows[0].incarnation.keep_alive_owed = KeepAlive::Owed;
    a.rows[0].incarnation.recv.unacknowledged = 2;
    a.rows[0].incarnation.probes_unanswered = 3;
    a.rows[0].incarnation.last_heard = 0;
    a.rows[0].incarnation.keep_alive_from = 0;
    let rst = build_seg(
        &net_ba,
        80,
        19104,
        wire(a.rows[0].incarnation.recv.next),
        0,
        fictionet_layer_tcp::RST,
        0,
        &[],
    );
    let _ = a.take(&net_ba, &rst, Syns::Taken, 200_001);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].sacked.len, 0, "R2 sacked cleared");
    assert_eq!(a.rows[0].incarnation.keep_alive_owed, KeepAlive::No, "R3");
    assert_eq!(a.rows[0].incarnation.recv.unacknowledged, 0, "R4");
    assert_eq!(a.rows[0].incarnation.probes_unanswered, 0, "R5");
    assert_eq!(
        a.rows[0].incarnation.last_heard, a.rows[0].now,
        "R5 last_heard"
    );
    assert_eq!(
        a.rows[0].incarnation.keep_alive_from, a.rows[0].now,
        "R5 keep_alive_from"
    );
}

/// RFC 1122 §4.2.2.13: reopening from TIME-WAIT is a MAY: a
/// TIME-WAIT row that owes the ACK of a retransmitted FIN does not reopen on
/// a SYN in the same burst; it stays in TIME-WAIT with the ACK still owed.
#[test]
fn reg_time_wait_owing_ack_does_not_reopen() {
    let (mut a, _b, net_ba, reopen_seq) = time_wait_pair(273, 19105);
    // B's FIN again: TIME-WAIT acknowledges it (RFC 9293 §3.10.7.4).
    let fin_seq = wire(a.rows[0].incarnation.recv.next).wrapping_sub(1);
    let fin = build_seg(
        &net_ba,
        80,
        19105,
        fin_seq,
        wire(a.rows[0].incarnation.send.max),
        FIN | ACK,
        4096,
        &[],
    );
    let _ = a.take(&net_ba, &fin, Syns::Taken, 2_000);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(
        a.rows[0].incarnation.ack_owed || (a.rows[0].incarnation.timers.ack != FAR),
        "the retransmitted FIN is owed an ACK"
    );
    let syn = build_seg(&net_ba, 80, 19105, reopen_seq, 0, SYN, 4096, &[]);
    let _ = a.take(&net_ba, &syn, Syns::Taken, 2_000);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::TimeWait,
        "no reopen while an ACK is owed"
    );
}

/// RFC 9293 section 3.10.7.4, SYN-RECEIVED: the ACK that acknowledges our SYN
/// sets SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK. A CLOSE in
/// SYN-RECEIVED moves the row to FIN-WAIT-1 before that ACK (section 3.10.4),
/// and the window must still be taken from it, even when an earlier ACK of
/// nothing carried a later sequence number.
#[test]
fn reg_fin_wait1_ack_of_syn_takes_window() {
    let mut b = make_host(2, RESETS, 2);
    b.listen(0, 80, Bound::Any).expect("listen");
    let net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let irs: u32 = 1000;
    let syn = build_seg(&net, 10000, 80, irs, 0, SYN, 4000, &[]);
    let _ = b.take(&net, &syn, Syns::Taken, 10);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    b.rows[0].close().expect("close");
    let mut out = vec![0u8; 1600];
    while crate::common::pull(&mut b, &mut out, 10).is_some() {}
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let iss = wire(b.rows[0].incarnation.send.iss);
    // An ACK of nothing new (SEG.ACK = SND.UNA = ISS) with SEG.SEQ = IRS + 6.
    let a1 = build_seg(&net, 10000, 80, irs + 6, iss, ACK, 3000, &[]);
    let _ = b.take(&net, &a1, Syns::Taken, 11);
    assert_eq!(b.rows[0].incarnation.send.window, 3000);
    // The ACK of our SYN, with the older SEG.SEQ = IRS + 1 and window 500.
    let a2 = build_seg(&net, 10000, 80, irs + 1, iss.wrapping_add(1), ACK, 500, &[]);
    let _ = b.take(&net, &a2, Syns::Taken, 12);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 1
    );
    assert_eq!(b.rows[0].incarnation.send.wl1, CYCLE + u64::from(irs) + 1);
    assert_eq!(
        b.rows[0].incarnation.send.wl2,
        b.rows[0].incarnation.send.iss + 1
    );
    assert_eq!(b.rows[0].incarnation.send.window, 500);
}

#[test]
fn peer_fin_before_ack_of_our_syn_can_enter_closing() {
    let mut host = make_host(2, RESETS, 2);
    host.listen(0, 80, Bound::Any).expect("listen");
    let net = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_seq = 1000;
    let syn = build_seg(&net, 10000, 80, peer_seq, 0, SYN, 4000, &[]);
    let _ = host.take(&net, &syn, Syns::Taken, 10);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    host.rows[0].close().expect("close");

    let mut out = [0; 1600];
    assert!(crate::common::pull(&mut host, &mut out, 10).is_some());
    assert_eq!(out[13] & (SYN | ACK), SYN | ACK);
    assert!(crate::common::pull(&mut host, &mut out, 10).is_some());
    assert_eq!(out[13] & (FIN | ACK), FIN | ACK);
    assert_eq!(host.rows[0].incarnation.state, State::FinWait1);
    let iss = host.rows[0].incarnation.send.iss;
    assert_eq!(host.rows[0].incarnation.send.una, iss);

    let fin = build_seg(
        &net,
        10000,
        80,
        peer_seq + 1,
        wire(iss),
        FIN | ACK,
        3000,
        &[],
    );
    let _ = host.take(&net, &fin, Syns::Taken, 11);
    assert_eq!(host.rows[0].incarnation.state, State::Closing);
    assert_eq!(host.rows[0].incarnation.send.una, iss);

    let at = host.rows[0].incarnation.timers.retransmit;
    assert!(crate::common::pull(&mut host, &mut out, at).is_some());
    assert_eq!(out[13] & (SYN | FIN | ACK), SYN | ACK);
    assert_eq!(out[4..8], wire(iss).to_be_bytes());
    assert_eq!(out[8..12], (peer_seq + 2).to_be_bytes());

    let ack = build_seg(&net, 10000, 80, peer_seq + 2, wire(iss + 2), ACK, 3000, &[]);
    let _ = host.take(&net, &ack, Syns::Taken, at + 1);
    assert_eq!(host.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(host.rows[0].incarnation.send.una, iss + 2);
}

#[test]
fn peer_fin_before_local_close_requires_a_syn_acknowledgment() {
    let (mut host, net) = syn_received_with_second_listener(289, false);
    let iss = host.rows[0].incarnation.send.iss;
    let seq = wire(host.rows[0].incarnation.recv.next);
    let duplicate = build_seg(&net, 19103, 80, seq, wire(iss), FIN | ACK, 3000, &[]);
    let _ = host.take(&net, &duplicate, Syns::Taken, 11);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(host.rows[0].incarnation.send.una, iss);
    assert!(!host.rows[0].incarnation.recv.fin);
    let mut out = [0; 1600];
    assert!(crate::common::pull(&mut host, &mut out, 11).is_some());
    assert_ne!(out[13] & fictionet_layer_tcp::RST, 0);

    let advancing = build_seg(&net, 19103, 80, seq, wire(iss + 1), FIN | ACK, 3000, &[]);
    let _ = host.take(&net, &advancing, Syns::Taken, 12);
    assert_eq!(host.rows[0].incarnation.state, State::CloseWait);
    host.rows[0].close().expect("close");
    assert!(crate::common::pull(&mut host, &mut out, 12).is_some());
    assert_ne!(out[13] & FIN, 0);
    assert_eq!(host.rows[0].incarnation.state, State::LastAck);
    assert_eq!(host.rows[0].incarnation.send.una, iss + 1);
}

#[test]
fn denied_retransmission_still_acknowledges_received_data() {
    let mut a = make_host(1, RESETS, 90);
    let mut b = make_host(1, RESETS, 91);
    b.listen(0, 80, Bound::Any).expect("listen");
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19017,
            remote_port: 80,
        },
        100,
    )
    .expect("connect");
    let mut buf = [0u8; 256];
    let sent = crate::common::pull(&mut a, &mut buf, 100).expect("SYN");
    let _ = b.take(&sent.1, &buf[..sent.0], Syns::Taken, 100);
    let sent = crate::common::pull(&mut b, &mut buf, 100).expect("SYN ACK");
    let _ = a.take(&sent.1, &buf[..sent.0], Syns::Taken, 500);
    while let Some(sent) = crate::common::pull(&mut a, &mut buf, 500) {
        let _ = b.take(&sent.1, &buf[..sent.0], Syns::Taken, 500);
    }
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    crate::common::row_send(&mut a, 0, b"data").expect("send");
    crate::common::pull(&mut a, &mut buf, 600).expect("data");
    let since = a.rows[0].incarnation.retrans.una_since;
    // The timer retransmits the data, lost, until R1 is reached.
    for _ in 0..fictionet_layer_tcp::R1_RETRANSMISSIONS {
        let at = a.rows[0].incarnation.timers.retransmit;
        crate::common::pull(&mut a, &mut buf, at).expect("retransmission");
    }
    assert!(a.rows[0].incarnation.retrans.r1_advised && a.rows[0].reports.r1);
    assert!(crate::common::take_advice(&mut a));
    let expiry = a.rows[0].incarnation.timers.retransmit;
    // R2 falls 50 ms after the RTO that follows R1.
    let r2 = expiry - since + 50;
    a.rows[0].set_r2(r2);
    crate::common::pull(&mut a, &mut buf, expiry).expect("fourth physical retransmission");
    let next_expiry = a.rows[0].incarnation.timers.retransmit;
    assert!(a.reports_owed && a.advice_owed);
    assert!(crate::common::take_advice(&mut a));

    let now = since + r2 + 1;
    assert!(now < next_expiry);
    a.rows[0].incarnation.send.next = a.rows[0].incarnation.send.una;
    a.rows[0].owes = true;
    let una = a.rows[0].incarnation.send.una;
    let maximum = a.rows[0].incarnation.send.max;
    crate::common::row_send(&mut b, 0, b"peer").expect("peer SEND");
    let sent = crate::common::pull(&mut b, &mut buf, now).expect("peer data");
    let _ = a.take(&sent.1, &buf[..sent.0], Syns::Taken, now);
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, next_expiry);
    assert!(a.rows[0].incarnation.ack_owed && a.rows[0].owes);
    let sent =
        crate::common::pull(&mut a, &mut buf, now).expect("pure ACK despite denied retransmission");
    assert_eq!(sent.0, usize::from(buf[12] >> 4) * 4);
    assert_eq!(buf[13], ACK);
    assert_eq!(
        u32::from_be_bytes(buf[4..8].try_into().unwrap()),
        wire(maximum)
    );
    assert_eq!(
        u32::from_be_bytes(buf[8..12].try_into().unwrap()),
        wire(b.rows[0].incarnation.send.max)
    );
    let _ = b.take(&sent.1, &buf[..sent.0], Syns::Taken, now);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.max
    );
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(a.rows[0].incarnation.send.max, maximum);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, next_expiry);
    assert!(!a.rows[0].incarnation.ack_owed);
    assert!(a.rows[0].reports.r1 && a.reports_owed);
    assert!(
        crate::common::pull(&mut a, &mut buf, now).is_none(),
        "denied data stays unsent"
    );
    let _ = crate::common::pull(&mut a, &mut buf, next_expiry);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
}

/// With timestamps on and the RFC 7323 section 5.4 per-millisecond byte
/// budget spent, a fast retransmit is held until the next millisecond. An
/// acknowledgment owed at the same moment goes now, as a pure ACK, and the
/// held retransmit, its cursor and its budgets stay as they were. Every
/// field comes from real traffic: none is seeded.
#[test]
fn timestamp_held_resend_sends_the_owed_ack_first() {
    check_timestamp_held_ack(200);
}

#[test]
fn timestamp_held_resend_survives_an_ack_at_the_next_clock() {
    check_timestamp_held_ack(201);
}

fn check_timestamp_held_ack(ack_at: u64) {
    let mut a = make_host(1, RESETS, 250);
    let mut b = make_host(1, RESETS, 251);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(true);
    a.connect(
        0,
        Ends {
            network: Network::V4 {
                source: A_IP,
                destination: B_IP,
            },
            local_port: 19075,
            remote_port: 80,
        },
        10,
    )
    .unwrap();
    a.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 10);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    assert_eq!(
        a.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    );
    assert_eq!(b.rows[0].settings.ack_delay_ms, 0);
    // Fill the per-millisecond budget at clock 200 with acknowledged text,
    // leaving room for exactly four eight-octet segments.
    let goal: u64 = 0x7fff_ffff - 32;
    let data = [0x61; 1024];
    let mut forward = [0u8; 1600];
    let mut backward = [0u8; 1600];
    let mut sent = 0u64;
    while sent < goal {
        let count = ((goal - sent).min(1024)) as usize;
        crate::common::row_send(&mut a, 0, &data[..count]).unwrap();
        let (length, network) =
            crate::common::pull(&mut a, &mut forward, 200).expect("next segment");
        let _ = b.take(&network, &forward[..length], Syns::Taken, 200);
        row_receive(&mut b, 0, count).unwrap();
        let (length, network) =
            crate::common::pull(&mut b, &mut backward, 200).expect("immediate ACK");
        let _ = a.take(&network, &backward[..length], Syns::Taken, 200);
        assert_eq!(
            a.rows[0].incarnation.send.una,
            a.rows[0].incarnation.send.next
        );
        sent += count as u64;
    }
    assert_eq!(u64::from(a.rows[0].incarnation.send_cold.ts_bytes), sent);
    // Four eight-octet segments spend the rest; the first is lost.
    let mut flight = Vec::new();
    for _ in 0..4 {
        crate::common::row_send(&mut a, 0, b"inflight").unwrap();
        let (length, network) =
            crate::common::pull(&mut a, &mut forward, 200).expect("occupying segment");
        flight.push((forward[..length].to_vec(), network));
    }
    assert_eq!(a.rows[0].incarnation.send_cold.ts_bytes, 0x7fff_ffff);
    for (data, network) in &flight[1..] {
        let _ = b.take(network, data, Syns::Taken, 200);
        let (length, network) =
            crate::common::pull(&mut b, &mut backward, 200).expect("duplicate ACK");
        let _ = a.take(&network, &backward[..length], Syns::Taken, 200);
    }
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        fictionet_layer_tcp::Recovery::Fast
    );
    assert_eq!(format!("{:?}", a.rows[0].incarnation.resend), "First");
    // Peer text makes an immediate acknowledgment owed.
    crate::common::row_send(&mut b, 0, b"peer").unwrap();
    let (length, network) =
        crate::common::pull(&mut b, &mut backward, 200).expect("reverse payload");
    let _ = a.take(&network, &backward[..length], Syns::Taken, 200);
    assert!(a.rows[0].incarnation.ack_owed);
    assert!(a.rows[0].owes);
    assert_eq!(a.rows[0].incarnation.timers.ack, FAR);
    assert_eq!(a.rows[0].now, 200);
    assert!(a.rows[0].incarnation.timers.wake > ack_at);

    let una = a.rows[0].incarnation.send.una;
    let max = a.rows[0].incarnation.send.max;
    let rxt = a.rows[0].incarnation.send_cold.rxt;
    let room = a.rows[0].incarnation.send_cold.room;
    let sack_resent = a.rows[0].incarnation.send_cold.sack_resent;
    let ep_sent = a.rows[0].incarnation.send_cold.ep_seg_sent;
    let ep_budget = a.rows[0].incarnation.send_cold.ep_seg_budget;
    let cwnd = a.rows[0].incarnation.congestion.cwnd;
    let retransmit = a.rows[0].incarnation.timers.retransmit;

    // The owed ACK has no text, SEG.SEQ = SND.MAX, and SEG.ACK = RCV.NXT.
    let (length, network) =
        crate::common::pull(&mut a, &mut forward, ack_at).expect("the owed ACK goes now");
    assert_eq!(forward[13], ACK);
    assert_eq!(length, usize::from(forward[12] >> 4) * 4, "no text");
    assert_eq!(
        u32::from_be_bytes(forward[4..8].try_into().unwrap()),
        wire(max)
    );
    assert_eq!(
        u32::from_be_bytes(forward[8..12].try_into().unwrap()),
        wire(a.rows[0].incarnation.recv.next)
    );
    assert!(!a.rows[0].incarnation.ack_owed);
    let _ = b.take(&network, &forward[..length], Syns::Taken, ack_at);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.max
    );

    // The held retransmit is kept with its cursor and budgets.
    assert_eq!(format!("{:?}", a.rows[0].incarnation.resend), "First");
    assert_eq!(a.rows[0].incarnation.send.una, una);
    assert_eq!(a.rows[0].incarnation.send.max, max);
    assert_eq!(a.rows[0].incarnation.send_cold.rxt, rxt);
    assert_eq!(a.rows[0].incarnation.send_cold.room, room);
    assert_eq!(a.rows[0].incarnation.send_cold.sack_resent, sack_resent);
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_sent, ep_sent);
    assert_eq!(a.rows[0].incarnation.send_cold.ep_seg_budget, ep_budget);
    assert_eq!(a.rows[0].incarnation.congestion.cwnd, cwnd);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, retransmit);
    assert_eq!(a.rows[0].incarnation.send_cold.ts_bytes, 0x7fff_ffff);

    if ack_at == 200 {
        // Nothing else goes at 200; the retransmit waits for 201.
        assert!(a.prepare(200).is_none());
        assert!(!a.rows[0].owes);
        assert_eq!(a.rows[0].incarnation.timers.persist, 201);
    }

    // At 201 the budget is new and the first segment goes again.
    let (length, _) =
        crate::common::pull(&mut a, &mut forward, 201).expect("the retransmit goes at 201");
    assert_eq!(
        u32::from_be_bytes(forward[4..8].try_into().unwrap()),
        wire(una)
    );
    assert_eq!(length - usize::from(forward[12] >> 4) * 4, 8);
    assert_eq!(
        &forward[length - 8..length],
        &flight[0].0[flight[0].0.len() - 8..]
    );
    assert_eq!(format!("{:?}", a.rows[0].incarnation.resend), "No");
}

/// Karn's rule (RFC 6298 section 3) covers retransmitted segments only. In
/// NewReno recovery without Timestamps, new data sent once during recovery
/// is timed; a partial ACK owes the hole again, but until the hole is
/// actually resent nothing is ambiguous. `before_a1` runs just before the
/// partial ACK. Answers the resend the partial ACK owes and the smoothed RTT
/// before and after the ACK of the timed segment, taken before any pull.
fn karn_partial_ack_then_ack_of_timed(
    seed: u32,
    before_a1: impl Fn(&mut Host),
) -> (String, Option<u64>, Option<u64>) {
    use fictionet_layer_tcp::{Recovery, Repair, Stamps};
    let mut a = make_large_host(1, 32_768, seed);
    let mut b = make_large_host(1, 32_768, seed + 1);
    establish_pair(&mut a, &mut b, 0, 19030, 80, 100);
    let _ = crate::common::row_send(&mut a, 0, b"w").expect("warmup");
    settle(&mut a, &mut b, 105);
    assert_eq!(a.rows[0].incarnation.agreed.stamps, Stamps::Off);
    a.rows[0].set_nagle(false);
    a.rows[0].incarnation.congestion.repair = Repair::Partial;
    let mss = a.rows[0].incarnation.agreed.send_mss as usize;
    a.rows[0].incarnation.congestion.cwnd = (12 * mss) as u64;
    let mut buf = [0u8; 1600];
    let _ = crate::common::row_send(&mut a, 0, &vec![b'x'; 4 * mss]).expect("send 4 mss");
    let mut sent = 0usize;
    while crate::common::pull(&mut a, &mut buf, 110).is_some() {
        sent += 1;
    }
    assert_eq!(sent, 4);
    let una0 = a.rows[0].incarnation.send.una;

    // Three duplicate ACKs: fast retransmit of the first segment (H0).
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let wnd_raw = a.rows[0].incarnation.last_rx_ack_window;
    let ack_of = |a: &Host, ack: u64| {
        build_seg(
            &peer_net,
            80,
            19030,
            wire(a.rows[0].incarnation.recv.next),
            wire(ack),
            ACK,
            wnd_raw,
            &[],
        )
    };
    for i in 0..3u64 {
        let dup = ack_of(&a, una0);
        let _ = a.take(&peer_net, &dup, Syns::Taken, 120 + i);
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let (n, _) = crate::common::pull(&mut a, &mut buf, 130).expect("fast retransmit");
    assert_eq!(
        u32::from_be_bytes(buf[4..8].try_into().unwrap()),
        wire(una0)
    );
    assert!(n > 20);

    // New data N1 during recovery, sent once at 140: the timed segment.
    let max_before = a.rows[0].incarnation.send.max;
    let _ = crate::common::row_send(&mut a, 0, &vec![b'n'; mss]).expect("send N1");
    let _ = crate::common::pull(&mut a, &mut buf, 140).expect("N1 goes during recovery");
    assert_eq!(
        u32::from_be_bytes(buf[4..8].try_into().unwrap()),
        wire(max_before)
    );
    let n1_end = a.rows[0].incarnation.send.max;
    assert!(n1_end > max_before);

    // Partial ACK A1 of H0 alone: the hole H1 is owed again, not yet resent.
    before_a1(&mut a);
    let a1 = ack_of(&a, una0 + mss as u64);
    let _ = a.take(&peer_net, &a1, Syns::Taken, 200);
    assert_eq!(a.rows[0].incarnation.send.una, una0 + mss as u64);
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let resend = format!("{:?}", a.rows[0].incarnation.resend);

    // A2 acknowledges H1, the rest and N1, each sent once: the full ACK.
    let before = a.rows[0].incarnation.rtt.smoothed_rtt();
    let a2 = ack_of(&a, n1_end);
    let _ = a.take(&peer_net, &a2, Syns::Taken, 300);
    assert_eq!(a.rows[0].incarnation.send.una, n1_end);
    (resend, before, a.rows[0].incarnation.rtt.smoothed_rtt())
}

/// The partial ACK owes the hole again (RFC 6582 section 3.2 step 3).
#[test]
fn karn_sample_after_partial_ack_before_the_hole_is_resent() {
    let (resend, before, after) = karn_partial_ack_then_ack_of_timed(170, |a| {
        a.rows[0].incarnation.send_cold.ep_seg_sent = 0;
    });
    assert_eq!(resend, "First");
    assert_ne!(
        after, before,
        "RFC 6298 section 3: N1 was sent once, so its ACK gives an RTT sample"
    );
}

/// The same with the recovery segment budget spent (RFC 5681 section 4.3):
/// the partial ACK still owes the hole (one retransmission per partial ACK,
/// RFC 6582 section 3.2 step 3, whatever the budget has counted).
#[test]
fn karn_sample_after_partial_ack_with_the_budget_spent() {
    let (resend, before, after) = karn_partial_ack_then_ack_of_timed(172, |a| {
        a.rows[0].incarnation.send_cold.ep_seg_sent = a.rows[0].incarnation.send_cold.ep_seg_budget;
    });
    assert_eq!(resend, "First");
    assert_ne!(
        after, before,
        "RFC 6298 section 3: N1 was sent once, so its ACK gives an RTT sample"
    );
}

/// RFC 9293 section 3.8.6.2.1: text held back by the sender's SWS
/// avoidance with a nonzero send window goes when the override timeout
/// runs out, "in the range 0.1 - 1.0 seconds"; at an RTO above a second the
/// deadline stays at one second. The zero-window persist timer is the RTO.
#[test]
fn sws_override_timeout_is_at_most_a_second() {
    let mut a = make_host(1, RESETS, 91);
    let mut b = make_host(1, RESETS, 92);
    establish_pair(&mut a, &mut b, 0, 19091, 80, 100);
    // An RTO of two seconds.
    a.rows[0].incarnation.rtt = fictionet_core::rtt::Tcp::expire(
        &a.rows[0].incarnation.rtt_config,
        a.rows[0].incarnation.rtt,
        false,
    );
    assert_eq!(a.rows[0].rto_ms(), 2_000);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    // The peer's window falls to 100 octets: less than one segment and
    // than half the largest window it offered.
    let wnd_raw = (100u64 >> a.rows[0].incarnation.agreed.send_shift) as u16;
    let small = build_seg(
        &peer_net,
        80,
        19091,
        wire(a.rows[0].incarnation.recv.next),
        wire(a.rows[0].incarnation.send.una),
        ACK,
        wnd_raw,
        &[],
    );
    let _ = a.take(&peer_net, &small, Syns::Taken, 200);
    assert!(a.rows[0].incarnation.send.window > 0);
    let _ = crate::common::row_send(&mut a, 0, &[7; 1000]).expect("send");
    let mut buf = [0u8; 1600];
    assert!(
        crate::common::pull(&mut a, &mut buf, 200).is_none(),
        "held back by SWS avoidance"
    );
    assert!(
        a.rows[0].incarnation.timers.persist <= 1_200,
        "override deadline {} is more than a second away",
        a.rows[0].incarnation.timers.persist
    );
    a.fire_timers(1_200);
    assert!(
        crate::common::pull(&mut a, &mut buf, 1_200).is_some(),
        "the override sends"
    );
}

#[test]
fn full_ack_with_a_larger_rto_extends_the_ecn_hold() {
    use fictionet_layer_tcp::{ECE, Ecn};

    let mut a = make_host(1, RESETS, 1);
    let mut b = make_host(1, RESETS, 2);
    let outbound = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let inbound = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(
        0,
        Ends {
            network: outbound,
            local_port: 19000,
            remote_port: 80,
        },
        10,
    )
    .unwrap();
    a.rows[0].set_ecn(true);
    b.rows[0].set_ecn(true);
    settle(&mut a, &mut b, 10);
    assert_eq!(a.rows[0].incarnation.agreed.ecn, Ecn::On);
    a.rows[0].incarnation.congestion.cwnd = a.rows[0].incarnation.congestion.mss;
    crate::common::row_send(&mut a, 0, b"unretransmitted text").unwrap();
    let mut out = [0; 1600];
    assert!(crate::common::pull(&mut a, &mut out, 100).is_some());
    assert!(a.rows[0].incarnation.karn.active);

    let seq = wire(a.rows[0].incarnation.recv.next);
    let una = wire(a.rows[0].incarnation.send.una);
    let max = wire(a.rows[0].incarnation.send.max);
    let window = a.rows[0].incarnation.last_rx_ack_window;
    let ece = build_seg(&inbound, 80, 19000, seq, una, ACK | ECE, window, &[]);
    let _ = a.take(&inbound, &ece, Syns::Taken, 150);
    assert!(a.rows[0].incarnation.ecn.timer_hold);
    let old_rto = a.rows[0].rto_ms();
    let old_deadline = a.rows[0].incarnation.timers.retransmit;
    let now = old_deadline - 1;
    let full = build_seg(&inbound, 80, 19000, seq, max, ACK, window, &[]);
    let _ = a.take(&inbound, &full, Syns::Taken, now);

    let row = &a.rows[0];
    assert_eq!(row.incarnation.send.una, row.incarnation.send.max);
    assert!(row.incarnation.ecn.timer_hold);
    assert!(
        row.rto_ms() > old_rto,
        "the full ACK took a larger RTT sample"
    );
    assert_eq!(
        row.incarnation.timers.retransmit,
        old_deadline.max(now + row.rto_ms())
    );
}

#[test]
fn zero_length_ack_outside_a_zero_window_owes_ack() {
    let mut a = make_host(1, RESETS, 1);
    let mut b = make_host(1, RESETS, 2);
    establish_pair(&mut a, &mut b, 0, 19000, 80, 10);
    let net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let next = a.rows[0].incarnation.recv.next;
    a.rows[0].incarnation.recv.edge = next;
    let una = a.rows[0].incarnation.send.una;
    let ack = |sequence| build_seg(&net, 80, 19000, sequence, wire(una), ACK, 1024, &[]);
    let mut out = [0; 1600];

    let _ = a.take(&net, &ack(wire(next)), Syns::Taken, 11);
    assert!(crate::common::pull(&mut a, &mut out, 11).is_none());

    let _ = a.take(&net, &ack(wire(next).wrapping_add(1)), Syns::Taken, 12);
    assert_eq!(a.rows[0].incarnation.send.una, una);
    let (len, send) =
        crate::common::pull(&mut a, &mut out, 12).expect("ACK for the outside-window segment");
    let decoded = segment::decode(&send, &out[..len]).expect("valid ACK");
    assert_eq!(decoded.fields.flags, ACK);
    assert_eq!(decoded.fields.acknowledgment, wire(next));
}

#[test]
fn fast_recovery_budget_uses_original_segments_after_path_mtu_shrinks() {
    use fictionet_interface_datagrams::IcmpMessage;
    use fictionet_layer_tcp::Recovery;

    let mut local = make_large_host(1, 32_768, 223);
    let mut peer = make_large_host(1, 32_768, 224);
    establish_pair(&mut local, &mut peer, 0, 19052, 80, 100);
    crate::common::row_send(&mut local, 0, b"warmup").expect("queue a window sample");
    settle(&mut local, &mut peer, 105);
    local.rows[0].set_nagle(false);
    let mss = local.rows[0].incarnation.congestion.mss as usize;
    crate::common::row_send(&mut local, 0, &vec![7; 2 * mss]).expect("queue two full segments");
    let mut output = [0; 1600];
    let mut emitted = 0;
    while crate::common::pull(&mut local, &mut output, 110).is_some() {
        emitted += 1;
    }
    assert_eq!(emitted, 2);
    let una = local.rows[0].incarnation.send.una;
    let flight = local.rows[0].incarnation.send.max - una;
    assert_eq!(flight, 2 * mss as u64);

    crate::common::icmp_error(
        &mut local,
        0,
        IcmpMessage {
            kind: 3,
            code: 4,
            rest: [0, 0, 0x02, 0x40],
        },
        wire(una),
    );
    let row = &local.rows[0];
    assert_eq!(row.incarnation.congestion.mss, 536);
    assert_eq!(row.incarnation.send.max - row.incarnation.send.una, flight);
    let network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let duplicate = build_seg(
        &network,
        80,
        19052,
        wire(row.incarnation.recv.next),
        wire(una),
        ACK,
        row.incarnation.last_rx_ack_window,
        &[],
    );
    for now in 120..123 {
        assert_eq!(
            local.take(&network, &duplicate, Syns::Taken, now),
            fictionet_layer_tcp::Arrived::Row(0)
        );
    }
    let row = &local.rows[0];
    assert_eq!(row.incarnation.congestion.recovery, Recovery::Fast);
    assert_eq!(row.incarnation.send_cold.ep_seg_budget, 1);
}

#[test]
fn empty_flight_ends_the_previous_loss_window() {
    let mut sender = make_host(1, RESETS, 95);
    let mut peer = make_host(1, RESETS, 96);
    establish_pair(&mut sender, &mut peer, 0, 19036, 80, 100);
    let _ = crate::common::row_send(&mut sender, 0, b"warmup").expect("warmup");
    settle(&mut sender, &mut peer, 105);

    let _ = crate::common::row_send(&mut sender, 0, b"last flight").expect("send");
    let mut out = [0; 1600];
    let _ = crate::common::pull(&mut sender, &mut out, 110).expect("data on the wire");
    let row = &mut sender.rows[0];
    let una = row.incarnation.send.una;
    let sent = row.incarnation.send.max;
    assert!(una < sent);
    row.incarnation.send_cold.prev_loss_start = una;
    row.incarnation.send_cold.prev_loss_end = sent + 1000;
    row.refresh_cold_mask();
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let ack = build_seg(
        &peer_net,
        80,
        19036,
        wire(row.incarnation.recv.next),
        wire(sent),
        ACK,
        row.incarnation.last_rx_ack_window,
        &[],
    );
    let _ = sender.take(&peer_net, &ack, Syns::Taken, 120);

    let row = &sender.rows[0];
    assert_eq!(row.incarnation.send.una, sent);
    assert_eq!(row.incarnation.send_cold.prev_loss_end, 0);
}

/// The congestion state of a SYN-RECEIVED row before the ACK of its SYN,ACK
/// (`SynRecvFresh` in the TCP proofs): SMSS the effective send MSS, no fast
/// recovery, no duplicate ACK counted and no previous loss window.
fn assert_syn_recv_fresh(row: &Conn<Vec<u8>, Vec<Run>>) {
    assert_eq!(row.incarnation.state, State::SynReceived);
    assert_eq!(
        row.incarnation.congestion.mss,
        row.incarnation.agreed.send_mss
    );
    assert_ne!(
        row.incarnation.congestion.recovery,
        fictionet_layer_tcp::Recovery::Fast
    );
    assert_eq!(row.incarnation.congestion.duplicate_acks, 0);
    assert_eq!(row.incarnation.send_cold.prev_loss_end, 0);
}

fn poison_congestion(row: &mut Conn<Vec<u8>, Vec<Run>>) {
    row.incarnation.congestion.mss = 1;
    row.incarnation.congestion.recovery = fictionet_layer_tcp::Recovery::Fast;
    row.incarnation.congestion.duplicate_acks = 3;
    row.incarnation.send_cold.prev_loss_end = CYCLE + 9;
}

/// A SYN in LISTEN (`accept_syn`) and a fresh SYN in TIME-WAIT
/// (`reopen_from_time_wait`) open the congestion state afresh, whatever the
/// row held before, and an RTO of the SYN,ACK keeps it fresh.
#[test]
fn passive_and_reopened_syn_received_rows_start_fresh_congestion() {
    let mut a = make_host(1, RESETS, 11);
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.listen(0, 8080, Bound::Any).expect("listen");
    poison_congestion(&mut a.rows[0]);
    let syn = build_seg(&peer_net, 22223, 8080, 5000, 0, SYN, 4096, &[]);
    assert_eq!(
        a.take(&peer_net, &syn, Syns::Taken, 100),
        fictionet_layer_tcp::Arrived::Row(0)
    );
    assert_syn_recv_fresh(&a.rows[0]);
    let mut buf = [0u8; 256];
    let (len, net) = crate::common::pull(&mut a, &mut buf, 100).expect("SYN,ACK");
    let syn_ack = segment::decode(&net, &buf[..len]).expect("decode SYN,ACK");
    assert_eq!(syn_ack.fields.flags & (SYN | ACK), SYN | ACK);
    assert_syn_recv_fresh(&a.rows[0]);
    // The SYN,ACK times out and goes again.
    let (len, net) = crate::common::pull(&mut a, &mut buf, 100 + 3000).expect("SYN,ACK again");
    let again = segment::decode(&net, &buf[..len]).expect("decode SYN,ACK again");
    assert_eq!(again.fields.flags & (SYN | ACK), SYN | ACK);
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        fictionet_layer_tcp::Recovery::Timeout
    );
    assert_syn_recv_fresh(&a.rows[0]);

    // TIME-WAIT reopen.
    a.rows[0].incarnation.state = State::TimeWait;
    a.rows[0].incarnation.timers.time_wait = 4000 + 2 * MSL_MS;
    a.rows[0].incarnation.timers.settle();
    poison_congestion(&mut a.rows[0]);
    let syn2 = build_seg(&peer_net, 22223, 8080, 9000, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_net, &syn2, Syns::Taken, 4000);
    assert!(a.rows[0].reopen.from_tw);
    assert_syn_recv_fresh(&a.rows[0]);
}

/// A crossing SYN leaves the SYN,ACK owed (ACK owed); a bare ACK of our SYN
/// before that SYN,ACK goes establishes the connection and leaves the ACK of
/// the peer's SYN owed.
#[test]
fn crossing_syn_then_bare_ack_keeps_the_ack_owed() {
    let mut host = make_host(1, RESETS, 12);
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    host.connect(
        0,
        Ends {
            network,
            local_port: 19027,
            remote_port: 80,
        },
        100,
    )
    .expect("open active connection");
    let mut buffer = [0; 256];
    let (len, net) = crate::common::pull(&mut host, &mut buffer, 100).expect("send initial SYN");
    let local_syn = segment::decode(&net, &buffer[..len]).expect("decode local SYN");
    assert_eq!(local_syn.fields.flags & (SYN | ACK), SYN);
    let peer_isn = 7000;
    let peer_syn = build_seg(&peer_network, 80, 19027, peer_isn, 0, SYN, 4096, &[]);
    let _ = host.take(&peer_network, &peer_syn, Syns::Taken, 110);
    assert_eq!(host.rows[0].incarnation.state, State::SynReceived);
    assert!(host.rows[0].incarnation.ack_owed);
    let bare_ack = build_seg(
        &peer_network,
        80,
        19027,
        peer_isn + 1,
        local_syn.fields.sequence.wrapping_add(1),
        ACK,
        4096,
        &[],
    );
    let _ = host.take(&peer_network, &bare_ack, Syns::Taken, 115);
    assert_eq!(host.rows[0].incarnation.state, State::Established);
    assert!(host.rows[0].incarnation.ack_owed);
    let (len, net) = crate::common::pull(&mut host, &mut buffer, 115).expect("the owed ACK");
    let reply = segment::decode(&net, &buffer[..len]).expect("decode the owed ACK");
    assert_eq!(reply.fields.flags & (SYN | ACK), ACK);
    assert_eq!(reply.fields.acknowledgment, peer_isn + 1);
}

/// RFC 5681 section 3.1's initial window for an SMSS of `mss`.
fn rfc5681_initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

/// A SYN with an MSS option of 1460 from the peer's port 22223.
fn syn_with_mss(net: &Network, src_port: u16, dst_port: u16, seq: u32) -> Vec<u8> {
    let out = Outgoing {
        source_port: src_port,
        destination_port: dst_port,
        sequence: seq,
        acknowledgment: 0,
        flags: SYN,
        window: 4096,
        urgent: 0,
        options: Summary {
            mss: Some(1460),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(net, &out, 0, 0).expect("header fits");
    let mut buf = vec![0u8; hlen];
    assert!(segment::write(net, &out, &[], hlen, &mut buf));
    buf
}

/// RFC 5681 section 3.1: a Fragmentation Needed in SYN-RECEIVED lowers SMSS
/// before any data is sent, and cwnd stays within the initial window of the
/// new SMSS (3 * 1240 = 3720, not the 4380 of SMSS 1460), and at one SMSS
/// after the SYN,ACK was lost.
#[test]
fn syn_received_path_mtu_keeps_cwnd_within_the_initial_window() {
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let frag_needed = fictionet_interface_datagrams::IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, 0x05, 0x00],
    };
    for lost in [false, true] {
        let mut a = make_host(1, RESETS, 11);
        a.listen(0, 8080, Bound::Any).expect("listen");
        let syn = syn_with_mss(&peer_net, 22223, 8080, 5000);
        let _ = a.take(&peer_net, &syn, Syns::Taken, 100);
        let mut buf = [0u8; 256];
        let (len, net) = crate::common::pull(&mut a, &mut buf, 100).expect("SYN,ACK");
        let syn_ack = segment::decode(&net, &buf[..len]).expect("decode SYN,ACK");
        assert_eq!(a.rows[0].incarnation.congestion.cwnd, 4380);
        let mut now = 100;
        if lost {
            now = 3100;
            let _ = crate::common::pull(&mut a, &mut buf, now).expect("SYN,ACK again");
            assert_eq!(a.rows[0].incarnation.congestion.cwnd, 1460);
        }
        let _ = crate::common::icmp_error(&mut a, 0, frag_needed, syn_ack.fields.sequence);
        let row = &a.rows[0];
        assert_eq!(row.incarnation.state, State::SynReceived);
        assert_eq!(row.incarnation.congestion.mss, 1240);
        let bound = if lost {
            1240
        } else {
            rfc5681_initial_window(1240)
        };
        assert_eq!(row.incarnation.congestion.cwnd, bound);
        let ack = build_seg(
            &peer_net,
            22223,
            8080,
            5001,
            syn_ack.fields.sequence.wrapping_add(1),
            ACK,
            4096,
            &[],
        );
        let _ = a.take(&peer_net, &ack, Syns::Taken, now + 5);
        assert_eq!(a.rows[0].incarnation.state, State::Established);
        assert_eq!(a.rows[0].incarnation.congestion.cwnd, bound);
    }
}

/// RFC 5681 section 3.1: a crossing SYN that agrees Timestamps sets SMSS
/// before any data is sent. The crossed SYN,ACK preserves the initial
/// window for that SMSS.
#[test]
fn crossed_timestamps_keep_cwnd_within_the_initial_window() {
    let mut host = make_host(1, RESETS, 195);
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    host.connect(
        0,
        Ends {
            network,
            local_port: 19026,
            remote_port: 80,
        },
        100,
    )
    .expect("open active connection");
    host.rows[0].set_timestamps(true);
    let mut buffer = [0; 256];
    let (len, net) = crate::common::pull(&mut host, &mut buffer, 100).expect("initial SYN");
    let local_syn = segment::decode(&net, &buffer[..len]).expect("decode local SYN");
    let offered = local_syn.options.timestamps.expect("timestamp offer");
    let peer_syn = Outgoing {
        source_port: 80,
        destination_port: 19026,
        sequence: 7000,
        acknowledgment: 0,
        flags: SYN,
        window: 4096,
        urgent: 0,
        options: Summary {
            mss: Some(1460),
            timestamps: Some(Timestamps { value: 10, echo: 0 }),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(&peer_net, &peer_syn, 0, 0).expect("header fits");
    assert!(segment::write(
        &peer_net,
        &peer_syn,
        &[],
        hlen,
        &mut buffer[..hlen]
    ));
    let _ = host.take(&peer_net, &buffer[..hlen], Syns::Taken, 110);
    let row = &host.rows[0].incarnation;
    assert_eq!(row.state, State::SynReceived);
    assert_eq!(row.agreed.stamps, fictionet_layer_tcp::Stamps::On);
    assert_eq!(row.congestion.mss, 1448);
    assert_eq!(row.congestion.cwnd, rfc5681_initial_window(1448));
    let _ = crate::common::pull(&mut host, &mut buffer, 110).expect("crossing SYN,ACK");
    let crossed = Outgoing {
        source_port: 80,
        destination_port: 19026,
        sequence: 7000,
        acknowledgment: local_syn.fields.sequence.wrapping_add(1),
        flags: SYN | ACK,
        window: 4096,
        urgent: 0,
        options: Summary {
            mss: Some(1460),
            timestamps: Some(Timestamps {
                value: 20,
                echo: offered.value,
            }),
            ..Summary::absent()
        },
    };
    let hlen = segment::header_len(&peer_net, &crossed, 0, 0).expect("header fits");
    let mut seg = vec![0u8; hlen];
    assert!(segment::write(&peer_net, &crossed, &[], hlen, &mut seg));
    let _ = host.take(&peer_net, &seg, Syns::Taken, 120);
    let row = &host.rows[0];
    assert_eq!(row.incarnation.state, State::SynReceived);
    assert_eq!(row.incarnation.congestion.mss, 1448);
    assert_eq!(
        row.incarnation.congestion.cwnd,
        rfc5681_initial_window(1448)
    );
}

/// `write_chosen` and `unsent_chosen` step the
/// row clock to the call's clock before recording the segment as sent, as
/// every other host entry point does. The row was prepared at `c0`; the
/// segment goes at `c1 > c0`, where `c1 + rto` saturates to `FAR` but
/// `c0 + max(1000, rto)` does not. Before the fix the row clock stayed at
/// `c0` while the retransmission timer was armed at `FAR`.
fn send_prepared_early_emitted_late(emit: impl FnOnce(&mut Host, u64, usize)) {
    let mut a = make_host(1, RESETS, 16);
    let mut b = make_host(1, RESETS, 17);
    establish_pair(&mut a, &mut b, 0, 16002, 80, 10);
    assert_eq!(a.rows[0].incarnation.timers.retransmit, FAR);
    assert_eq!(
        crate::common::row_send(&mut a, 0, b"data").expect("send"),
        4
    );

    let c0 = FAR - 10_000;
    let c1 = FAR - 1;
    let (len, _) = crate::common::prepare(&mut a, c0).expect("a segment is owed");
    assert_eq!(a.rows[0].now, c0);
    let floor = a.rows[0].rto_ms().max(1000);
    assert!(c0 + floor < FAR);
    assert_eq!(c1.saturating_add(a.rows[0].rto_ms()), FAR);

    emit(&mut a, c1, len);
    let row = &a.rows[0];
    assert!(
        row.incarnation.timers.retransmit != FAR
            || row.now.saturating_add(row.rto_ms().max(1000)) == FAR,
        "retransmit = FAR with the row clock far enough from FAR to arm it"
    );
    assert_eq!(
        row.now, c1,
        "the row clock did not step to the send's clock"
    );
}

#[test]
fn reg_write_chosen_steps_row_clock_before_sent() {
    send_prepared_early_emitted_late(|a, now, len| {
        let mut out = vec![0u8; len];
        a.write_chosen(now, &mut out);
        assert_eq!(
            a.rows[0].incarnation.send.max,
            a.rows[0].incarnation.send.una + 4
        );
    });
}

#[test]
fn reg_unsent_chosen_steps_row_clock_before_sent() {
    send_prepared_early_emitted_late(|a, now, _| a.unsent_chosen(now));
}

/// A timer retransmission that the layer below refuses is still recorded as
/// resent: the record logs the refused segment as sent, so the resend
/// frontier keeps it (RFC 5681 section 3.1, equation 4 on the next timeout).
#[test]
fn reg_refused_timer_retransmission_keeps_resend_frontier() {
    use fictionet_layer_tcp::Recovery;

    let mut a = make_host(1, RESETS, 41);
    let mut b = make_host(1, RESETS, 42);
    establish_pair(&mut a, &mut b, 0, 16010, 80, 10);
    a.rows[0].set_nagle(false);
    assert_eq!(
        crate::common::row_send(&mut a, 0, b"data").expect("send"),
        4
    );
    let mut out = [0u8; 1600];
    crate::common::pull(&mut a, &mut out, 20).expect("first transmission");
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].incarnation.send.max, una + 4);
    let deadline = a.rows[0].incarnation.timers.retransmit;
    assert!(deadline < FAR);

    let _ = crate::common::prepare(&mut a, deadline).expect("the timeout owes a retransmission");
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Timeout);
    a.unsent_chosen(deadline);
    assert!(
        a.rows[0].incarnation.send_cold.timer_resent_end > una,
        "the refused timer retransmission of SND.UNA left no resend mark"
    );
}

/// A crossing SYN processed after the SYN's retransmission timer fired, but
/// before the SYN went again, keeps timeout recovery: the SYN,ACK that
/// follows retransmits the SYN octet for the timer and is marked resent.
#[test]
fn reg_crossing_syn_after_syn_timeout_keeps_timeout_recovery() {
    use fictionet_layer_tcp::Recovery;

    let mut a = make_host(1, RESETS, 43);
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let peer_network = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    a.connect(
        0,
        Ends {
            network,
            local_port: 19031,
            remote_port: 80,
        },
        100,
    )
    .expect("open active connection");
    let mut buffer = [0u8; 256];
    let (len, net) = crate::common::pull(&mut a, &mut buffer, 100).expect("send initial SYN");
    let syn = segment::decode(&net, &buffer[..len]).expect("decode SYN");
    assert_eq!(syn.fields.flags & (SYN | ACK), SYN);
    let iss = a.rows[0].incarnation.send.iss;
    let deadline = a.rows[0].incarnation.timers.retransmit;
    assert!(deadline < FAR);

    let peer_syn = build_seg(&peer_network, 80, 19031, 7000, 0, SYN, 4096, &[]);
    let _ = a.take(&peer_network, &peer_syn, Syns::Taken, deadline);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        a.rows[0].incarnation.congestion.recovery,
        Recovery::Timeout,
        "the crossing SYN cleared the timeout recovery of the unresent SYN"
    );
    let (len, net) = crate::common::pull(&mut a, &mut buffer, deadline).expect("send SYN,ACK");
    let syn_ack = segment::decode(&net, &buffer[..len]).expect("decode SYN,ACK");
    assert_eq!(syn_ack.fields.flags & (SYN | ACK), SYN | ACK);
    assert!(
        a.rows[0].incarnation.send_cold.timer_resent_end > iss,
        "the SYN,ACK after the timeout left no resend mark at ISS"
    );
}

/// A TIME-WAIT row with 2*MSL deadline `D` is reopened by a SYN
/// at `D - 1000` (RFC 9293 section 3.6.1). Its SYN,ACK retransmission is
/// chosen at `T >= D` and the layer below answers `Sending::Later`
/// (`deferred_chosen`), so the row is COLD_DEFERRED at `deferred_at = T`. An
/// in-window RST at `T` (SEG.SEQ = RCV.NXT) resets the reopened
/// incarnation. Its saved TIME-WAIT has run out, so the arrival-path restore
/// must close the row, as the tick-path restore does at R2, and not revive
/// TIME-WAIT with an expired deadline.
#[test]
fn reg_arrival_restore_of_expired_time_wait_closes_the_row() {
    use fictionet_layer_tcp::{COLD_DEFERRED, Prepared};

    let mut a = make_host(1, RESETS, 47);
    let mut b = make_host(1, RESETS, 48);
    establish_pair(&mut a, &mut b, 0, 19010, 80, 100);
    a.rows[0].enter_time_wait(200);
    let deadline = a.rows[0].incarnation.timers.time_wait;
    assert_eq!(deadline, 200 + 2 * MSL_MS);

    let peer_net = Network::V4 {
        source: B_IP,
        destination: A_IP,
    };
    let syn_seq = wire(a.rows[0].incarnation.recv.next).wrapping_add(1000);
    let syn = build_seg(&peer_net, 80, 19010, syn_seq, 0, SYN, 4096, &[]);
    let t0 = deadline - 1_000;
    let _ = a.take(&peer_net, &syn, Syns::Taken, t0);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert!(a.rows[0].reopen.from_tw);
    assert!(a.rows[0].reopen.saved.is_some());

    // The first SYN,ACK goes at T0.
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, t0).expect("A sends its SYN,ACK");
    assert!(n > 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);

    // The SYN,ACK retransmission is chosen at T >= D; the layer below
    // answers Later.
    let t = a.rows[0].incarnation.timers.retransmit.max(deadline);
    assert!(t >= deadline);
    let (len, _) = crate::common::prepare(&mut a, t).expect("the SYN,ACK retransmission is due");
    assert!(len > 0);
    assert!(matches!(a.prepared, Prepared::Row(0)));
    a.deferred_chosen(t);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    assert_ne!(a.rows[0].incarnation.cold_mask & COLD_DEFERRED, 0);
    assert_eq!(a.deferred_at, t);

    // An in-window RST at T resets the reopened incarnation.
    let rcv_nxt = wire(a.rows[0].incarnation.recv.next);
    let rst = build_seg(
        &peer_net,
        80,
        19010,
        rcv_nxt,
        0,
        fictionet_layer_tcp::RST,
        0,
        &[],
    );
    let _ = a.take(&peer_net, &rst, Syns::Taken, t);
    assert_eq!(
        a.rows[0].incarnation.state,
        State::Closed,
        "an expired TIME-WAIT was revived by the arrival-path restore (time_wait {} <= now {})",
        a.rows[0].incarnation.timers.time_wait,
        t
    );
}

#[test]
fn a_deferred_first_syn_retains_its_selection_clock() {
    let mut host = make_host(1, RESETS, 41);
    let ends = Ends {
        network: Network::V4 {
            source: A_IP,
            destination: B_IP,
        },
        local_port: 10_000,
        remote_port: 20_000,
    };
    host.connect(0, ends, 1).unwrap();

    let selected_at = 100;
    assert!(crate::common::prepare(&mut host, selected_at).is_some());
    host.deferred_chosen(137);
    host.unblocked();
    assert!(crate::common::prepare(&mut host, 240).is_some());
    host.deferred_chosen(253);
    host.unblocked();

    let sent_at = 500;
    let mut out = [0; 60];
    crate::common::pull(&mut host, &mut out, sent_at).expect("first SYN is sent");
    assert_eq!(out[13] & (SYN | ACK), SYN);
    let sequence = u32::from_be_bytes(out[4..8].try_into().unwrap());
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&41u32.to_le_bytes());
    assert_eq!(sequence, fictionet_layer_tcp::isn(&key, &ends, selected_at));
    assert_ne!(sequence, fictionet_layer_tcp::isn(&key, &ends, sent_at));
    assert_eq!(host.rows[0].incarnation.isn_chosen_at, selected_at);
}
