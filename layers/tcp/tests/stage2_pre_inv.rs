//! Unit tests for Stage 2 (`tcp-pre-inv-fixes`) invariants:
//! - `Tcp::new` mutable row reset & `MAX_HALF` bounds + overflow-safe `layout`
//! - `Tcp::host_call` (all arms including `Set` and post-CLOSE receive refusal)
//! - `stream.rs` (`InPlace` + `Calls` + `Ending`, `State::Closed` guard, over-receive refusal)
//! - `alive.rs` (`arm_idle` eligibility & positive clamp)
//! - `Owed` `{ tos, hop_limit }` propagation on deferred `<RST>`
//! - Incarnation reuse guards (`reports.pending`, `generation == u64::MAX`, `Reset::Owed`)
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;
use fictionet_core::{Address, Time};
use fictionet_interface_streams::over::Ending;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHopLimit, TcpHostAnswer, TcpHostCall, TcpSetting, TcpState,
};
use fictionet_interface_streams::{Call, Called, Calls, InPlace};
use fictionet_layer_tcp::{
    Arenas, Bound, COLD_DEFERRED, CallError, CloseReport, Config, Conn, Ends, FAR, MAX_HALF,
    Memory, NO_RESET, Owed, RESETS, Receive, Reset, Run, State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn make_host(rows: usize, seed: u32) -> Host {
    let config = Config {
        connections: rows,
        receive_bytes: 1024,
        send_bytes: 1024,
        runs: runs_for(1024),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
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

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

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

#[test]
fn tcp_new_resets_dirty_rows_and_layout_is_overflow_safe() {
    let huge = Config {
        connections: usize::MAX,
        receive_bytes: usize::MAX,
        send_bytes: usize::MAX,
        runs: usize::MAX,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: 1,
    };
    let l = layout(&huge);
    assert_eq!(l.buffer_bytes, usize::MAX);
    assert_eq!(l.run_places, usize::MAX);

    let bad_cfg = Config {
        connections: 1,
        receive_bytes: MAX_HALF + 1,
        send_bytes: 64,
        runs: 2,
        early_runs: 2,
        resets: 1,
    };
    let res = Tcp::<Heap>::new(
        &bad_cfg,
        Arenas {
            rows: vec![Conn::closed(
                vec![0; 64],
                vec![0; 64],
                vec![Run::EMPTY; 2],
                vec![Run::EMPTY; 2],
            )],
            owed: vec![NO_RESET; 1],
        },
        [0; 32],
    );
    assert!(res.is_none());

    let mut dirty = Conn::closed(
        vec![0; 256],
        vec![0; 256],
        vec![Run::EMPTY; 4],
        vec![Run::EMPTY; 4],
    );
    dirty.incarnation.state = State::Established;
    dirty.generation = 42;
    dirty.settings.tos = 0x28;
    dirty.settings.hop_limit = Some(32);
    dirty.incarnation.cold_mask = COLD_DEFERRED;
    dirty.incarnation.challenge.count = 99;
    dirty.reports.close = CloseReport::Aborted;
    dirty.reports.pending = true;
    dirty.settings.ack_delay_ms = 150;
    dirty.set_keep_alive(50);

    let cfg = Config {
        connections: 1,
        receive_bytes: 256,
        send_bytes: 256,
        runs: 4,
        early_runs: 4,
        resets: 1,
    };
    let host = Tcp::<Heap>::new(
        &cfg,
        Arenas {
            rows: vec![dirty],
            owed: vec![NO_RESET; 1],
        },
        [0; 32],
    )
    .expect("dirty row accepted and reset");
    let r = &host.rows[0];
    assert_eq!(r.incarnation.state, State::Closed);
    assert_eq!(r.generation, 0);
    assert_eq!(r.settings.tos, 0);
    assert_eq!(r.settings.hop_limit, None);
    assert_eq!(r.incarnation.cold_mask, 0);
    assert_eq!(r.incarnation.challenge.count, 0);
    assert!(!r.reports.pending);
    assert_eq!(r.settings.ack_delay_ms, 0);
    assert_eq!(r.settings.keep_alive_ms, FAR);
    assert_eq!(r.recv_buffer.capacity(), 256);
    assert_eq!(r.send_buffer.capacity(), 256);
}

#[test]
fn host_call_receive_post_close_refusal_leaves_conn_receive_intact() {
    let mut a = make_host(1, 1);
    let mut b = make_host(1, 2);
    let mut scratch = [0u8; 64];

    let TcpHostAnswer::Named(bn) = b.host_call(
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
    let TcpHostAnswer::Named(an) = a.host_call(
        10,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(A_IP),
            local_port: 12345,
            remote_address: Address::v4(B_IP),
            remote_port: 80,
        },
        &[],
        &mut scratch,
    ) else {
        panic!("connect failed");
    };
    settle(&mut a, &mut b, 20);
    assert_eq!(
        a.host_call(20, TcpHostCall::Status { name: an }, &[], &mut scratch),
        TcpHostAnswer::Status(TcpState::Established)
    );

    // Apply settings via TcpHostCall::Set (including AckDelayMs clamping).
    assert_eq!(
        a.host_call(
            20,
            TcpHostCall::Set {
                name: an,
                setting: TcpSetting::AckDelayMs(999),
            },
            &[],
            &mut scratch,
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(a.rows[0].settings.ack_delay_ms, 200);
    assert_eq!(
        a.host_call(
            20,
            TcpHostCall::Set {
                name: an,
                setting: TcpSetting::Nagle(false),
            },
            &[],
            &mut scratch,
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(
        a.host_call(
            20,
            TcpHostCall::Set {
                name: an,
                setting: TcpSetting::HopLimit(TcpHopLimit::Set(64)),
            },
            &[],
            &mut scratch,
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(a.rows[0].settings.hop_limit, Some(64));

    // Local side A closes first (FIN-WAIT-1 -> FIN-WAIT-2), then peer B sends data + FIN.
    assert_eq!(
        a.host_call(30, TcpHostCall::Close { name: an }, &[], &mut scratch),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 30);
    assert_eq!(
        a.host_call(30, TcpHostCall::Status { name: an }, &[], &mut scratch),
        TcpHostAnswer::Status(TcpState::FinWait2)
    );

    assert_eq!(
        b.host_call(
            40,
            TcpHostCall::Send {
                name: bn,
                urgent: false,
            },
            b"hello",
            &mut scratch,
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(
        b.host_call(40, TcpHostCall::Close { name: bn }, &[], &mut scratch),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 40);

    // A is now in TIME-WAIT with 5 unread bytes buffered.
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].recv_buffer.len, 5);
    // U4 Option A (RFC 9293 §3.6, §3.10.3): both Conn::receive() and
    // Tcp::host_call deliver unread buffered octets in TIME-WAIT before
    // signaling Closing/ConnectionClosing once drained.
    assert_eq!(a.rows[0].receive(), Receive::Ready);
    assert_eq!(
        a.host_call(50, TcpHostCall::Receive { name: an }, &[], &mut scratch),
        TcpHostAnswer::Received(5)
    );
    assert_eq!(&scratch[..5], b"hello");
    assert_eq!(a.rows[0].recv_buffer.len, 0);
    assert_eq!(a.rows[0].receive(), Receive::Closing);
    assert_eq!(
        a.host_call(51, TcpHostCall::Receive { name: an }, &[], &mut scratch),
        TcpHostAnswer::Refused(TcpError::ConnectionClosing)
    );
}

#[test]
fn stream_in_place_and_calls_guard_closed_and_over_receive() {
    let mut a = make_host(1, 3);
    let mut b = make_host(1, 4);
    let bn = b.listen(0, 80, Bound::Any).expect("listen");
    let an = a
        .connect(
            0,
            Ends {
                network: Network::V4 {
                    source: A_IP,
                    destination: B_IP,
                },
                local_port: 20000,
                remote_port: 80,
            },
            10,
        )
        .expect("connect");
    settle(&mut a, &mut b, 20);

    // Write via InPlace + Calls on A and read on B.
    let buf = a.writable_front_mut(&an).expect("writable");
    buf[..4].copy_from_slice(b"ping");
    assert!(matches!(
        Calls::call(
            &mut a,
            Time(20),
            &an,
            Call::Send {
                count: 4,
                params: (),
            }
        ),
        Called::Taken
    ));
    settle(&mut a, &mut b, 30);

    let st = InPlace::status(&b, &bn).expect("live status");
    assert_eq!(st.ready, 4);
    assert!(!st.ended());
    assert_eq!(st.queued(), 0);

    // Over-receive (> ready) MUST be refused with InsufficientResources.
    assert!(matches!(
        Calls::call(&mut b, Time(30), &bn, Call::Receive { count: 5 }),
        Called::Refused(CallError::InsufficientResources)
    ));
    assert!(matches!(
        Calls::call(&mut b, Time(30), &bn, Call::Receive { count: 4 }),
        Called::Taken
    ));
    assert_eq!(b.ready(&bn), 0);

    // After Abort, row is State::Closed: InPlace::status MUST immediately return None!
    assert!(matches!(
        Calls::call(&mut b, Time(40), &bn, Call::Abort),
        Called::Taken
    ));
    assert!(InPlace::status(&b, &bn).is_none());
    assert_eq!(b.readable(&bn), (&[][..], &[][..]));
    assert!(b.writable_front_mut(&bn).is_none());
    assert!(matches!(
        Calls::call(&mut b, Time(40), &bn, Call::Close),
        Called::Gone(CallError::ConnectionDoesNotExist)
    ));
}

#[test]
fn alive_arm_idle_clamps_zero_and_gates_ineligible_states() {
    let mut a = make_host(1, 5);
    let _an = a
        .connect(
            0,
            Ends {
                network: Network::V4 {
                    source: A_IP,
                    destination: B_IP,
                },
                local_port: 30000,
                remote_port: 80,
            },
            100,
        )
        .expect("connect");
    a.rows[0].set_keep_alive(0);
    assert_eq!(a.rows[0].settings.keep_alive_ms, 1);
    // In SynSent (!eligible), keep_alive_at MUST remain FAR (no no-op idle wakeup).
    assert_eq!(a.rows[0].incarnation.keep_alive_at, FAR);
    assert_eq!(a.rows[0].incarnation.timers.idle, FAR);

    a.rows[0].set_user_timeout(0);
    assert_eq!(a.rows[0].settings.user_timeout_ms, 1);
}

#[test]
fn owed_reset_preserves_tos_and_hop_limit_and_reuse_guards_reports() {
    let mut a = make_host(1, 6);
    let mut b = make_host(1, 7);
    let _bn = b.listen(0, 80, Bound::Any).expect("listen");
    let an = a
        .connect(
            0,
            Ends {
                network: Network::V4 {
                    source: A_IP,
                    destination: B_IP,
                },
                local_port: 40000,
                remote_port: 80,
            },
            10,
        )
        .expect("connect");
    settle(&mut a, &mut b, 20);

    a.rows[0].set_tos(0x28);
    assert!(a.rows[0].set_hop_limit(Some(42)));
    assert!(matches!(a.call(30, &an, &Call::Abort), Called::Taken));
    let hdr = a.prepare(30).expect("abort reset prepared");
    assert_eq!(hdr.requested.tos, 0x28);
    assert_eq!(hdr.requested.hop_limit, Some(42));
    let mut wire = [0u8; 64];
    a.emit(30, &mut wire[..hdr.len]);

    // Pending report blocks slot reuse via host_call until drained by pull.
    let mut scratch = [0u8; 64];
    a.rows[0].reports.close = CloseReport::Aborted;
    a.rows[0].reports.pending = true;
    a.reports_owed = true;
    assert_eq!(
        a.host_call(
            30,
            TcpHostCall::OpenPassive {
                row: 0,
                local_port: 81,
                bound: TcpBound::Any,
            },
            &[],
            &mut scratch,
        ),
        TcpHostAnswer::Refused(TcpError::InsufficientResources)
    );
    let _ = a.pull_report();
    assert!(!a.rows[0].reports.pending);
    assert!(matches!(a.rows[0].reset, Reset::None));
    assert!(matches!(
        a.host_call(
            30,
            TcpHostCall::OpenPassive {
                row: 0,
                local_port: 81,
                bound: TcpBound::Any,
            },
            &[],
            &mut scratch,
        ),
        TcpHostAnswer::Named(_)
    ));
}
