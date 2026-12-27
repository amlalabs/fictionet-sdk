//! Unit tests for Stage 2 (`tcp-pre-inv-fixes`) invariants:
//! - `Tcp::new` mutable row reset & `MAX_HALF` bounds + overflow-safe `layout`
//! - `Tcp::host_call` (all arms including `Set` and post-CLOSE receive refusal)
//! - `stream.rs` (the views: `State::Closed` guard, over-receive refusal)
//! - `alive.rs` (`arm_idle` eligibility & positive clamp)
//! - `Owed` `{ tos, hop_limit }` propagation on deferred `<RST>`
//! - Incarnation reuse guards (`reports.pending`, `generation == u64::MAX`, `Reset::Owed`)
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHopLimit, TcpHostAnswer, TcpHostCall, TcpReport, TcpSetting, TcpState,
};
use fictionet_layer_tcp::{
    Arenas, Bound, COLD_DEFERRED, CallError, CloseReport, Config, Conn, Ends, FAR, MAX_HALF,
    Memory, NO_RESET, Owed, RESETS, Reset, Run, State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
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
        early_runs: runs_for(1024),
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

/// `Tcp::new` keeps the ISN key it is given (RFC 6528 section 3: the secret
/// key of `F()`), as it was given.
#[test]
fn new_keeps_the_isn_key() {
    let host = make_host(1, 0x5eed);
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&0x5eed_u32.to_le_bytes());
    assert_eq!(host.key, key);
}

const A_IP: u32 = 0x0a00_0001;
const B_IP: u32 = 0x0a00_0002;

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

#[test]
fn tcp_new_resets_dirty_rows_and_layout_is_overflow_safe() {
    let huge = Config {
        connections: usize::MAX,
        receive_bytes: usize::MAX,
        send_bytes: usize::MAX,
        runs: usize::MAX,
        early_runs: usize::MAX,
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

/// `Tcp::new` gives a host only when the row's buffers have the configured
/// sizes and its run tables hold them.
#[test]
fn tcp_new_refuses_a_row_of_other_sizes_than_configured() {
    let config = Config {
        connections: 1,
        receive_bytes: 65_535,
        send_bytes: 2048,
        early_runs: 3,
        runs: 5,
        resets: 1,
    };
    let gives_host = |receive: usize, send: usize, early: usize, sacked: usize| {
        let row = Conn::closed(
            vec![0; receive],
            vec![0; send],
            vec![Run::EMPTY; early],
            vec![Run::EMPTY; sacked],
        );
        let arenas = Arenas {
            rows: vec![row],
            owed: vec![NO_RESET; 1],
        };
        Tcp::<Heap>::new(&config, arenas, [0; 32]).is_some()
    };
    assert!(gives_host(65_535, 2048, 3, 5), "the configured sizes");
    assert!(!gives_host(65_534, 2048, 3, 5), "receive buffer");
    assert!(!gives_host(65_536, 2048, 3, 5), "a longer receive buffer");
    assert!(!gives_host(65_535, 2047, 3, 5), "send buffer");
    assert!(!gives_host(65_535, 2049, 3, 5), "a longer send buffer");
    assert!(!gives_host(65_535, 2048, 2, 5), "early runs");
    assert!(!gives_host(65_535, 2048, 3, 4), "sacked runs");
    assert!(gives_host(65_535, 2048, 4, 6), "longer run tables");
}

#[test]
fn host_call_receive_post_close_refusal_leaves_conn_receive_intact() {
    let mut a = make_host(1, 1);
    let mut b = make_host(1, 2);

    let TcpHostAnswer::Named(bn) = b.host_call(
        10,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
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
    ) else {
        panic!("connect failed");
    };
    settle(&mut a, &mut b, 20);
    assert_eq!(
        a.host_call(20, TcpHostCall::Status { name: an }),
        TcpHostAnswer::Status(a.status(an).expect("live"))
    );
    assert_eq!(a.status(an).expect("live").state, TcpState::Established);

    // Apply settings via TcpHostCall::Set (including AckDelayMs clamping).
    assert_eq!(
        a.host_call(
            20,
            TcpHostCall::Set {
                name: an,
                setting: TcpSetting::AckDelayMs(999),
            },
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
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(a.rows[0].settings.hop_limit, Some(64));

    // Local side A closes first (FIN-WAIT-1 -> FIN-WAIT-2), then peer B sends data + FIN.
    assert_eq!(
        a.host_call(30, TcpHostCall::Close { name: an }),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 30);
    assert_eq!(
        a.host_call(30, TcpHostCall::Status { name: an }),
        TcpHostAnswer::Status(a.status(an).expect("live"))
    );
    assert_eq!(a.status(an).expect("live").state, TcpState::FinWait2);

    b.send_room(bn).expect("live").0[..5].copy_from_slice(b"hello");
    assert_eq!(
        b.host_call(
            40,
            TcpHostCall::SendWritten {
                name: bn,
                count: 5,
                urgent: false,
            },
        ),
        TcpHostAnswer::Taken
    );
    assert_eq!(
        b.host_call(40, TcpHostCall::Close { name: bn }),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 40);

    // A is now in TIME-WAIT with 5 unread bytes buffered.
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(a.rows[0].recv_buffer.len, 5);
    // U4 Option A (RFC 9293 §3.6, §3.10.3): both Conn::receive_refusal() and
    // Tcp::host_call deliver unread buffered octets in TIME-WAIT before
    // signaling Closing/ConnectionClosing once drained.
    assert_eq!(a.rows[0].receive_refusal(), None);
    let (first, second) = a.readable(an);
    assert_eq!([first, second].concat(), b"hello");
    assert_eq!(
        a.host_call(
            50,
            TcpHostCall::ReceiveRead {
                name: an,
                count: 64
            }
        ),
        TcpHostAnswer::Received(5)
    );
    assert_eq!(a.rows[0].recv_buffer.len, 0);
    assert_eq!(
        a.rows[0].receive_refusal(),
        Some(CallError::ConnectionClosing)
    );
    assert_eq!(
        a.host_call(
            51,
            TcpHostCall::ReceiveRead {
                name: an,
                count: 64
            }
        ),
        TcpHostAnswer::Refused(TcpError::ConnectionClosing)
    );
}

#[test]
fn views_and_host_calls_guard_closed_and_over_receive() {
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

    // Write in place in the send room on A, SEND it, and read on B.
    let (room, _) = a.send_room(an).expect("send room");
    room[..4].copy_from_slice(b"ping");
    assert_eq!(
        a.host_call(
            20,
            TcpHostCall::SendWritten {
                name: an,
                count: 4,
                urgent: false,
            }
        ),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 30);

    let st = b.status(bn).expect("live status");
    assert_eq!(st.ready, 4);
    assert!(!st.closed_there);
    assert_eq!(st.queued, 0);

    // A RECEIVE of more than is ready takes what is ready.
    assert_eq!(
        b.host_call(30, TcpHostCall::ReceiveRead { name: bn, count: 5 }),
        TcpHostAnswer::Received(4)
    );
    assert_eq!(b.status(bn).expect("live status").ready, 0);

    // After Abort, row is State::Closed: STATUS MUST immediately return None!
    assert_eq!(
        b.host_call(40, TcpHostCall::Abort { name: bn }),
        TcpHostAnswer::Taken
    );
    assert!(b.status(bn).is_none());
    assert_eq!(b.readable(bn), (&[][..], &[][..]));
    assert!(b.send_room(bn).is_none());
    assert_eq!(
        b.host_call(40, TcpHostCall::Close { name: bn }),
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
    );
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

    a.rows[0].set_keep_alive_intvl(0);
    assert_eq!(a.rows[0].settings.keep_alive_intvl_ms, 1);
    a.rows[0].set_keep_alive_intvl(FAR);
    assert_eq!(a.rows[0].settings.keep_alive_intvl_ms, u64::MAX / 4);
    a.rows[0].set_keep_alive_intvl(45_000);
    assert_eq!(a.rows[0].settings.keep_alive_intvl_ms, 45_000);

    a.rows[0].set_keep_alive_probes(0);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 2);
    a.rows[0].set_keep_alive_probes(1);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 2);
    a.rows[0].set_keep_alive_probes(2);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 2);
    a.rows[0].set_keep_alive_probes(9);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 9);
    a.rows[0].set_keep_alive_probes(127);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 127);
    a.rows[0].set_keep_alive_probes(200);
    assert_eq!(a.rows[0].settings.keep_alive_probes, 127);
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
    assert_eq!(
        a.host_call(30, TcpHostCall::Abort { name: an }),
        TcpHostAnswer::Taken
    );
    let hdr = a.prepare(30).expect("abort reset prepared");
    assert_eq!(hdr.requested.tos, 0x28);
    assert_eq!(hdr.requested.hop_limit, Some(42));
    let mut wire = [0u8; 64];
    a.emit(30, &mut wire[..hdr.len]);

    // Pending report blocks slot reuse via host_call until drained by pull.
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
        ),
        TcpHostAnswer::Named(_)
    ));
}

/// A connection of `a` to port 80 of `b`, open on both sides.
fn open_pair() -> (Host, Host, fictionet_interface_streams::tcp::TcpName) {
    let (mut a, mut b) = (make_host(1, 8), make_host(1, 9));
    b.listen(0, 80, Bound::Any).expect("listen");
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let ends = Ends {
        network,
        local_port: 40000,
        remote_port: 80,
    };
    let name = a.connect(0, ends, 10).expect("connect");
    settle(&mut a, &mut b, 20);
    (a, b, name)
}

/// A Hop Limit of zero is taken as a call, and the one in force stays
/// (RFC 1122 section 3.2.1.7: never send a datagram with a TTL of zero).
#[test]
fn a_hop_limit_of_zero_is_taken_and_changes_nothing() {
    let (mut a, _b, name) = open_pair();
    for limit in [42, 0] {
        let setting = TcpSetting::HopLimit(TcpHopLimit::Set(limit));
        assert_eq!(
            a.host_call(30, TcpHostCall::Set { name, setting }),
            TcpHostAnswer::Taken
        );
    }
    assert_eq!(
        a.host_call(30, TcpHostCall::Abort { name }),
        TcpHostAnswer::Taken
    );
    let reset = a.prepare(30).expect("the reset");
    assert_eq!(reset.requested.hop_limit, Some(42));
}

/// An OPEN takes a row whose ABORT still owes its reset: the reset goes to
/// the host, which sends it once.
#[test]
fn an_open_of_a_row_that_owes_a_reset_leaves_the_reset_to_the_host() {
    let passive = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 81,
        bound: TcpBound::Any,
    };
    let active = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(A_IP),
        local_port: 40001,
        remote_address: Address::v4(B_IP),
        remote_port: 80,
    };
    for open in [passive, active] {
        let (mut a, _b, name) = open_pair();
        assert_eq!(
            a.host_call(30, TcpHostCall::Abort { name }),
            TcpHostAnswer::Taken
        );
        let TcpHostAnswer::Named(next) = a.host_call(30, open) else {
            panic!("{open:?} of a row that owes a reset")
        };
        assert_ne!(next.generation, name.generation);
        let mut resets = 0;
        while let Some(send) = a.prepare(30) {
            let mut segment = vec![0; send.len];
            a.emit(30, &mut segment);
            if segment[13] & 0x04 != 0 {
                assert_eq!(segment[..4], [0x9c, 0x40, 0, 80], "the old connection");
                resets += 1;
            }
        }
        assert_eq!(resets, 1, "{open:?}");
    }
}

/// CLOSE and RELEASE end a connection in LISTEN or SYN-SENT at once, and an
/// octet that waits is reported as lost (RFC 9293 section 3.10.4). The mark
/// that some row has a report stays until a pull finds none.
#[test]
fn an_early_close_ends_the_connection_and_reports_the_octets_that_waited() {
    let network = Network::V4 {
        source: A_IP,
        destination: B_IP,
    };
    let ends = Ends {
        network,
        local_port: 40000,
        remote_port: 80,
    };
    for release in [false, true] {
        for (active, count) in [(false, 0), (true, 0), (true, 1)] {
            let mut a = make_host(1, 8);
            let name = if active {
                a.connect(0, ends, 10).expect("connect")
            } else {
                a.listen(0, 80, Bound::Any).expect("listen")
            };
            if count > 0 {
                a.send_room(name).expect("room").0[0] = 1;
                let urgent = false;
                let send = TcpHostCall::SendWritten {
                    name,
                    count,
                    urgent,
                };
                assert_eq!(a.host_call(20, send), TcpHostAnswer::Taken);
            }
            let end = if release {
                TcpHostCall::Release { name }
            } else {
                TcpHostCall::Close { name }
            };
            assert_eq!(a.host_call(30, end), TcpHostAnswer::Taken);
            assert_eq!((a.rows[0].incarnation.state, a.clock), (State::Closed, 30));

            assert_eq!(a.reports_owed, count > 0, "{end:?}");
            if count > 0 {
                let Pulled::Up(Notice::Report(told)) = Takes::pull(&mut a, 40) else {
                    panic!("{end:?}: the octet that waited is not reported")
                };
                assert_eq!((told.name, told.report), (name, TcpReport::Closing));
                assert!(a.reports_owed, "the mark stays");
                assert!(matches!(Takes::pull(&mut a, 50), Pulled::Nothing));
                assert_eq!((a.reports_owed, a.clock), (false, 50));
            }
            let before = a.clock;
            assert!(matches!(Takes::pull(&mut a, 60), Pulled::Nothing));
            assert_eq!(a.clock, before, "a pull without the mark does nothing");
        }
    }
}
