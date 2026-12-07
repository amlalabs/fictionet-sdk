//! Witnesses for five lemmas of `OpenGoRowRecords`
//! (`TcpLayerTopOpenGoRowRecords`: `ack_limited_nonadv`, `ack_resent`,
//! `ack_handoff`, `ack_origin`, `ack_sack`): the native side of each, on the
//! row after the ACK stage of a processed arrival. A pure ACK's receive tail
//! keeps every field these lemmas read, so the row after the arrival is the
//! ACK stage's row `c2`.
//!
//! Rows: ESTABLISHED, FIN-WAIT-1, CLOSE-WAIT, CLOSING, LAST-ACK with more text
//! queued than the window takes (Limited Transmit has text to send);
//! FIN-WAIT-1 and CLOSING at SND.UNA = ISS (a CLOSE in SYN-RECEIVED, the
//! SYN,ACK lost); an idle ESTABLISHED row whose first segment the link put
//! off (`FirstHandoff::Deferred`), also after its timer fired and after a
//! zero window. Each optionally after a retransmission timeout (timeout
//! recovery), then 0, 1 or 2 duplicate ACKs (each followed by the row's
//! sends: Limited Transmit), then one arrival of each kind. 16 option sets.
//!
//! Lemma -> test:
//! * `ack_limited_nonadv`: `ack_limited_nonadv` (a non-advancing ACK that
//!   enters no fast recovery keeps or grows `limited_sent`, or the
//!   duplicate count reaches three).
//! * `ack_resent`: `ack_resent` (`timer_resent_end` <= SND.MAX, zero at
//!   SND.MAX = ISS; timeout recovery only with a flight, kept by an ACK of
//!   nothing new, ended only by an ACK of new data or a fast-recovery entry),
//!   with a third duplicate during timeout recovery.
//! * `ack_handoff`: `ack_handoff_deferred` (the waiting hand-off is kept; its
//!   stall clock and timeout count are kept, or restarted at the clock by a
//!   zero window past ISS).
//! * `ack_origin`: `ack_origin` (`DeferredOriginRowInv`'s native clauses).
//! * `ack_sack`: `ack_sack` (every scoreboard run inside `[SND.UNA,
//!   SND.MAX]`), with D-SACK blocks and blocks past SND.MAX.
//! * `ack_origin`, `idle_probe_sync` with the probe clock at `seq.FAR`:
//!   `ack_origin_probe_at_far` (a first segment put off under a zero window
//!   at the clock's last value, then an ECN-Echo ACK, with the window
//!   reopened or not: `handle_ece` re-arms at `now.saturating_add(rto)`, which
//!   is `FAR`, so the waiting hand-off keeps `probe_since = FAR` and
//!   `retransmit = FAR`). A probe clock of `FAR` in the log needs a log entry
//!   at that time, so the clock is at `FAR`: the state is reachable only
//!   there.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::FireTimers;
use crate::common::Opens;

use common::*;
use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{
    Algorithm, Bound, Ends, FAR, Fin, FirstHandoff, Recovery, Stamps, State, Syns, wire,
};
use fictionet_proto_tcp::segment::{
    self, Network, Outgoing, Permitted, SackBlock, Summary, Timestamps,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum St {
    Established,
    FinWait1,
    CloseWait,
    Closing,
    LastAck,
    Fw1Iss,
    ClosingIss,
    Deferred,
    DeferredFired,
    DeferredZero,
}

const STATES: [St; 10] = [
    St::Established,
    St::FinWait1,
    St::CloseWait,
    St::Closing,
    St::LastAck,
    St::Fw1Iss,
    St::ClosingIss,
    St::Deferred,
    St::DeferredFired,
    St::DeferredZero,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Dup,
    DupSackSmall,
    DupSackEntry,
    WinUpdate,
    ZeroWin,
    Old,
    EceDup,
    Dsack,
    SackPastMax,
    AdvPartial,
    AdvAll,
    AdvSackEntry,
}

const KINDS: [Kind; 12] = [
    Kind::Dup,
    Kind::DupSackSmall,
    Kind::DupSackEntry,
    Kind::WinUpdate,
    Kind::ZeroWin,
    Kind::Old,
    Kind::EceDup,
    Kind::Dsack,
    Kind::SackPastMax,
    Kind::AdvPartial,
    Kind::AdvAll,
    Kind::AdvSackEntry,
];

/// The row under test, the network its arrivals come on, and the time.
struct Case {
    h: Host,
    net: Network,
    t: u64,
}

fn row_opts() -> Vec<Opts> {
    Opts::all()
        .into_iter()
        .map(|o| Opts {
            cubic_a: o.cubic_b,
            cubic_b: false,
            ..o
        })
        .collect()
}

fn warm(o: Opts) -> (Host, Host, u64) {
    let (mut a, mut b) = pair(o, 3000);
    let data = vec![1u8; 40000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += row_send(&mut a, 0, &data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    (a, b, t)
}

/// The peer's segment to the row at its RCV.NXT.
fn to_row(
    h: &Host,
    net: &Network,
    ack: u64,
    flags: u8,
    sack: &[(u64, u64)],
    window: u16,
) -> Vec<u8> {
    let r = &h.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent.wrapping_add(1),
            echo: h.rows[0].tx_tsval(),
        });
    }
    options.sack_permitted = Permitted::No;
    for (i, &(l, rr)) in sack.iter().enumerate() {
        options.sack[i] = SackBlock {
            left: wire(l),
            right: wire(rr),
        };
    }
    options.sack_len = sack.len() as u8;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(r.recv.next),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options,
    };
    let header = segment::encode(net, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// B (passive) in FIN-WAIT-1 with SND.UNA = ISS: A's SYN taken, B's SYN,ACK
/// lost, CLOSE, B's FIN sent; then CLOSING on A's FIN when `closing`.
fn at_iss(o: Opts, closing: bool) -> Case {
    let mut a = made(o.bytes, 41);
    let mut b = made(o.bytes, 977);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(o.ts);
    b.rows[0].set_ecn(o.ecn);
    if o.cubic_b {
        b.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(o.ts);
    a.rows[0].set_ecn(o.ecn);
    for mut s in drain(&mut a, 1) {
        if !o.sack {
            s = strip_sack_permitted(&A_TO_B, &s);
        }
        let _ = b.take(&A_TO_B, &s, Syns::Taken, 1);
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let _ = drain(&mut b, 1);
    b.rows[0].close().unwrap();
    let _ = drain(&mut b, 2);
    let mut t = 3;
    if closing {
        let iss = b.rows[0].incarnation.send.iss;
        let w = 65535;
        let s = to_row(&b, &A_TO_B, iss, F_FIN | F_ACK, &[], w);
        let _ = b.take(&A_TO_B, &s, Syns::Taken, t);
        let _ = drain(&mut b, t);
        assert_eq!(b.rows[0].incarnation.state, State::Closing, "{o:?}");
        t += 1;
    }
    let r = b.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.iss);
    assert!(matches!(r.send.fin, Fin::Sent(_)));
    Case {
        h: b,
        net: A_TO_B,
        t,
    }
}

/// A in `st` with more text queued than the window takes.
fn at_state(o: Opts, st: St) -> Case {
    let (mut a, mut b, t) = warm(o);
    let data = vec![5u8; 60000];
    let deferred = |a: &mut Host, t: u64| {
        row_send(a, 0, &[7u8; 300]).unwrap();
        a.prepare(t).expect("first segment offered");
        a.deferred(t);
        let r = &a.rows[0].incarnation;
        assert_eq!(r.retrans.first_handoff, FirstHandoff::Deferred);
        assert_eq!(r.send.una, r.send.max);
    };
    let mut t = t;
    match st {
        St::Established => {
            row_send(&mut a, 0, &data).unwrap();
            let _ = drain(&mut a, t);
        }
        St::FinWait1 => {
            row_send(&mut a, 0, &data).unwrap();
            a.rows[0].close().unwrap();
            let _ = drain(&mut a, t);
        }
        St::CloseWait | St::LastAck => {
            b.rows[0].close().unwrap();
            settle(&mut a, &mut b, t);
            row_send(&mut a, 0, &data).unwrap();
            if st == St::LastAck {
                a.rows[0].close().unwrap();
            }
            let _ = drain(&mut a, t);
        }
        St::Closing => {
            row_send(&mut a, 0, &data).unwrap();
            a.rows[0].close().unwrap();
            let _ = drain(&mut a, t);
            b.rows[0].close().unwrap();
            for s in drain(&mut b, t) {
                let _ = a.take(&B_TO_A, &s, Syns::Taken, t);
            }
        }
        St::Deferred => deferred(&mut a, t),
        St::DeferredFired => {
            deferred(&mut a, t);
            t = a.rows[0].incarnation.timers.retransmit;
            assert_ne!(t, FAR);
            a.fire_timers(t);
            assert_eq!(
                a.rows[0].incarnation.retrans.first_handoff,
                FirstHandoff::Deferred
            );
        }
        St::DeferredZero => {
            let una = a.rows[0].incarnation.send.una;
            let s = to_row(&a, &B_TO_A, una, F_ACK, &[], 0);
            let _ = a.take(&B_TO_A, &s, Syns::Taken, t);
            assert_eq!(a.rows[0].incarnation.send.window, 0);
            t += 1;
            row_send(&mut a, 0, &[7u8; 300]).unwrap();
            // A zero window offers a probe, or nothing; put it off when offered.
            if a.prepare(t).is_some() {
                a.deferred(t);
            }
        }
        St::Fw1Iss | St::ClosingIss => unreachable!(),
    }
    Case {
        h: a,
        net: B_TO_A,
        t: t + 1,
    }
}

fn build(o: Opts, st: St, rto: bool) -> Option<Case> {
    let mut c = match st {
        St::Fw1Iss => at_iss(o, false),
        St::ClosingIss => at_iss(o, true),
        _ => at_state(o, st),
    };
    if rto {
        let r = c.h.rows[0].incarnation;
        if r.send.una == r.send.max || r.timers.retransmit == FAR {
            return None;
        }
        c.t = r.timers.retransmit;
        let _ = drain(&mut c.h, c.t);
        if c.h.rows[0].incarnation.congestion.recovery != Recovery::Timeout {
            return None;
        }
        c.t += 1;
    }
    Some(c)
}

fn data_end(h: &Host) -> u64 {
    let s = &h.rows[0].incarnation.send;
    if matches!(s.fin, Fin::Sent(_)) {
        s.max - 1
    } else {
        s.max
    }
}

/// Duplicate ACK number `k` (0-based) before the tested arrival: same
/// window, with one more SACKed segment than the last when SACK is on.
fn pre_dup(o: &Opts, c: &mut Case, k: u64) {
    let r = c.h.rows[0].incarnation;
    let mss = r.congestion.mss;
    let una = r.send.una;
    let w = r.last_rx_ack_window;
    let end = data_end(&c.h);
    let sack: Vec<(u64, u64)> = if o.sack && end >= una + (k + 3) * mss {
        vec![(una + mss, una + (k + 2) * mss)]
    } else {
        vec![]
    };
    let s = to_row(&c.h, &c.net, una, F_ACK, &sack, w);
    let _ = c.h.take(&c.net, &s, Syns::Taken, c.t);
    let _ = drain(&mut c.h, c.t);
}

fn arrival(o: &Opts, kind: Kind, c: &Case) -> Option<Vec<u8>> {
    let r = c.h.rows[0].incarnation;
    let mss = r.congestion.mss;
    let w = r.last_rx_ack_window;
    let una = r.send.una;
    let max = r.send.max;
    let flight = max - una;
    let end = data_end(&c.h);
    let p = |ack: u64, flags: u8, sack: &[(u64, u64)], w: u16| {
        Some(to_row(&c.h, &c.net, ack, flags, sack, w))
    };
    match kind {
        Kind::Dup => p(una, F_ACK, &[], w),
        Kind::DupSackSmall if o.sack && end >= una + 2 * mss => {
            p(una, F_ACK, &[(una + mss, una + 2 * mss)], w)
        }
        Kind::DupSackEntry if o.sack && end > una + 5 * mss => {
            p(una, F_ACK, &[(una + mss, end)], w)
        }
        Kind::WinUpdate if w > 0 => p(una, F_ACK, &[], w - 1),
        Kind::ZeroWin => p(una, F_ACK, &[], 0),
        Kind::Old => p(una - 100, F_ACK, &[], w),
        Kind::EceDup if o.ecn => p(una, F_ACK | F_ECE, &[], w),
        Kind::Dsack if o.sack && una > 200 => p(una, F_ACK, &[(una - 200, una - 100)], w),
        Kind::SackPastMax if o.sack && flight > 0 => p(una, F_ACK, &[(max, max + 1000)], w),
        Kind::AdvPartial if flight > mss => p(una + mss, F_ACK, &[], w),
        Kind::AdvAll if flight > 0 => p(max, F_ACK, &[], w),
        Kind::AdvSackEntry if o.sack && end > una + 5 * mss => {
            p(una + mss, F_ACK, &[(una + 2 * mss, end)], w)
        }
        _ => None,
    }
}

fn four(s: State) -> bool {
    !matches!(s, State::Closed | State::Listen)
}

fn live(s: State) -> bool {
    !matches!(s, State::Closed | State::Listen | State::TimeWait)
}

fn sacked(h: &Host) -> Vec<(u64, u64)> {
    let s = &h.rows[0].sacked;
    s.rows[..s.len].iter().map(|r| (r.start, r.end)).collect()
}

#[derive(Default)]
struct Seen {
    cases: usize,
    nonadv_no_entry: usize,
    limited_before: usize,
    limited_cleared_by_third: usize,
    timeout_third: usize,
    timeout_third_entered: usize,
    timeout_kept: usize,
    timeout_ended: usize,
    iss_rows: usize,
    deferred: usize,
    deferred_restarted: usize,
    deferred_fired: usize,
    board_nonempty: usize,
}

/// Drives every case and calls `check` on (label, before, after, now, seen).
/// A check on (label, before, after, row, now, counts).
type Check<'a> = dyn FnMut(&str, &Snap, &Snap, &Host, u64, &mut Seen) + 'a;

fn every(check: &mut Check<'_>, seen: &mut Seen) {
    for o in row_opts() {
        for st in STATES {
            for rto in [false, true] {
                for pre in 0..3u64 {
                    for kind in KINDS {
                        let Some(mut c) = build(o, st, rto) else {
                            continue;
                        };
                        if c.h.rows[0].incarnation.send.una == c.h.rows[0].incarnation.send.max
                            && pre > 0
                        {
                            continue;
                        }
                        for k in 0..pre {
                            pre_dup(&o, &mut c, k);
                        }
                        let r = c.h.rows[0].incarnation;
                        if !live(r.state) || r.state == State::FinWait2 {
                            continue;
                        }
                        let Some(seg) = arrival(&o, kind, &c) else {
                            continue;
                        };
                        let before = snap(&c.h);
                        let _ = c.h.take(&c.net, &seg, Syns::Taken, c.t);
                        let after = snap(&c.h);
                        if !four(after.inc.state) {
                            continue;
                        }
                        seen.cases += 1;
                        let l = format!("{o:?} {st:?} rto {rto} pre {pre} {kind:?}");
                        check(&l, &before, &after, &c.h, c.t, seen);
                    }
                }
            }
        }
    }
}

#[test]
fn ack_limited_nonadv() {
    let mut seen = Seen::default();
    every(
        &mut |l, b, a, _h, _t, seen| {
            let (r0, c2) = (&b.inc, &a.inc);
            let entered = c2.congestion.recovery == Recovery::Fast
                && r0.congestion.recovery != Recovery::Fast;
            if c2.send.una != r0.send.una || entered {
                return;
            }
            seen.nonadv_no_entry += 1;
            if r0.send_cold.limited_sent > 0 {
                seen.limited_before += 1;
            }
            if c2.send_cold.limited_sent < r0.send_cold.limited_sent {
                seen.limited_cleared_by_third += 1;
            }
            assert!(
                c2.send_cold.limited_sent >= r0.send_cold.limited_sent
                    || c2.congestion.duplicate_acks >= 3,
                "{l}: ack_limited_nonadv: limited_sent {} -> {}, duplicates {}",
                r0.send_cold.limited_sent,
                c2.send_cold.limited_sent,
                c2.congestion.duplicate_acks
            );
        },
        &mut seen,
    );
    eprintln!(
        "ack_limited_nonadv: {} cases, {} non-advancing without entry, {} with limited_sent > 0 before, {} lowered (third duplicate)",
        seen.cases, seen.nonadv_no_entry, seen.limited_before, seen.limited_cleared_by_third
    );
    assert!(seen.nonadv_no_entry > 1000);
    assert!(seen.limited_before > 0, "Limited Transmit reached");
}

#[test]
fn ack_resent() {
    let mut seen = Seen::default();
    every(
        &mut |l, b, a, _h, _t, seen| {
            let (r0, c2) = (&b.inc, &a.inc);
            if r0.send.una == r0.send.iss {
                seen.iss_rows += 1;
            }
            assert!(
                c2.send_cold.timer_resent_end <= c2.send.max,
                "{l}: ack_resent end <= SND.MAX"
            );
            if c2.send.max == c2.send.iss {
                assert_eq!(
                    c2.send_cold.timer_resent_end, 0,
                    "{l}: ack_resent max = iss"
                );
            }
            let t0 = r0.congestion.recovery == Recovery::Timeout;
            let t2 = c2.congestion.recovery == Recovery::Timeout;
            if t2 {
                assert!(
                    c2.send.una < c2.send.max,
                    "{l}: ack_resent Timeout -> flight"
                );
                assert!(
                    t0 && c2.send.una == r0.send.una,
                    "{l}: ack_resent Timeout only kept, by an ACK of nothing new"
                );
                seen.timeout_kept += 1;
            }
            if t0 && !t2 {
                assert!(
                    c2.send.una > r0.send.una || c2.congestion.recovery == Recovery::Fast,
                    "{l}: ack_resent Timeout ends only on new data or a fast entry"
                );
                seen.timeout_ended += 1;
            }
            if t0 && r0.congestion.duplicate_acks == 2 && c2.send.una == r0.send.una {
                seen.timeout_third += 1;
                if c2.congestion.recovery == Recovery::Fast {
                    seen.timeout_third_entered += 1;
                }
            }
        },
        &mut seen,
    );
    eprintln!(
        "ack_resent: {} cases, {} at SND.UNA = ISS, Timeout kept {}, ended {}, third duplicate in Timeout {} (entered fast {})",
        seen.cases,
        seen.iss_rows,
        seen.timeout_kept,
        seen.timeout_ended,
        seen.timeout_third,
        seen.timeout_third_entered
    );
    assert!(seen.iss_rows > 0 && seen.timeout_third > 0 && seen.timeout_kept > 0);
}

#[test]
fn ack_handoff_deferred() {
    let mut seen = Seen::default();
    every(
        &mut |l, b, a, _h, t, seen| {
            let (r0, c2) = (&b.inc, &a.inc);
            if r0.retrans.first_handoff != FirstHandoff::Deferred {
                assert_eq!(
                    c2.retrans.first_handoff,
                    FirstHandoff::None,
                    "{l}: ack_handoff None kept"
                );
                return;
            }
            seen.deferred += 1;
            if r0.retrans.retransmissions > 0 {
                seen.deferred_fired += 1;
            }
            assert_eq!(
                c2.retrans.first_handoff,
                FirstHandoff::Deferred,
                "{l}: ack_handoff Deferred kept"
            );
            assert!(
                c2.send.una == c2.send.max && c2.send.una == r0.send.una,
                "{l}: ack_handoff idle"
            );
            let zw = (r0.send.window == 0) | (c2.send.window == 0);
            if zw && r0.send.una > r0.send.iss {
                seen.deferred_restarted += 1;
                assert_eq!(
                    c2.retrans.una_since,
                    t.max(b.now),
                    "{l}: restart at the clock"
                );
                assert_eq!(c2.retrans.retransmissions, 0, "{l}: restart count");
                assert_eq!(c2.retrans.probe_since, FAR, "{l}: probe clock off");
            } else {
                assert_eq!(
                    c2.retrans.una_since, r0.retrans.una_since,
                    "{l}: ack_handoff origin time kept"
                );
                assert_eq!(
                    c2.retrans.retransmissions, r0.retrans.retransmissions,
                    "{l}: ack_handoff timeouts kept"
                );
            }
        },
        &mut seen,
    );
    eprintln!(
        "ack_handoff: {} cases, {} deferred ({} after a timeout), {} restarted by a zero window",
        seen.cases, seen.deferred, seen.deferred_fired, seen.deferred_restarted
    );
    assert!(seen.deferred > 0 && seen.deferred_restarted > 0 && seen.deferred_fired > 0);
}

#[test]
fn ack_origin() {
    let mut seen = Seen::default();
    every(
        &mut |l, _b, a, _h, _t, _seen| {
            let c2 = &a.inc;
            if live(c2.state)
                && c2.send.una == c2.send.max
                && c2.timers.retransmit != FAR
                && !c2.ecn.timer_hold
            {
                assert_eq!(
                    c2.retrans.first_handoff,
                    FirstHandoff::Deferred,
                    "{l}: unheld_deferred"
                );
            }
            if c2.send.una < c2.send.max {
                assert_eq!(
                    c2.retrans.first_handoff,
                    FirstHandoff::None,
                    "{l}: flight_no_handoff"
                );
            }
            if !live(c2.state) || c2.state == State::FinWait2 {
                assert_eq!(
                    c2.retrans.first_handoff,
                    FirstHandoff::None,
                    "{l}: non_live / fin_acked no handoff"
                );
            }
        },
        &mut seen,
    );
    eprintln!("ack_origin: {} cases", seen.cases);
    assert!(seen.cases > 1000);
}

#[test]
fn ack_sack() {
    let mut seen = Seen::default();
    every(
        &mut |l, _b, a, h, _t, seen| {
            let c2 = &a.inc;
            let board = sacked(h);
            if !board.is_empty() {
                seen.board_nonempty += 1;
            }
            for (s, e) in board {
                assert!(
                    c2.send.una <= s && s < e && e <= c2.send.max,
                    "{l}: ack_sack run ({s},{e}) in [{}, {}]",
                    c2.send.una,
                    c2.send.max
                );
            }
        },
        &mut seen,
    );
    eprintln!(
        "ack_sack: {} cases, {} with a non-empty board",
        seen.cases, seen.board_nonempty
    );
    assert!(seen.board_nonempty > 0);
}

/// A first segment put off under a zero window at `now = FAR`, which runs
/// at the clock's last value (`FAR - 1`, `seq::clock_at`), then one arrival
/// at that clock: an ECN-Echo ACK or a plain ACK, with the window reopened
/// or still zero. The probe clock starts at `FAR - 1`; a waiting idle
/// hand-off after the ACK leaves the probe clock and the retransmission
/// deadline at `FAR`; an ECN-Echo re-arm saturates to `FAR`.
#[test]
fn ack_origin_probe_at_far() {
    let mut deferred = 0usize;
    let mut held = 0usize;
    let mut reopened = 0usize;
    for o in row_opts() {
        for (flags, reopen, small) in [
            (F_ACK | F_ECE, true, false),
            (F_ACK | F_ECE, false, false),
            (F_ACK | F_ECE, true, true),
            (F_ACK | F_ECE, false, true),
            (F_ACK, true, false),
            (F_ACK, false, false),
        ] {
            let (mut a, _b, t) = warm(o);
            let una = a.rows[0].incarnation.send.una;
            let s = to_row(&a, &B_TO_A, una, F_ACK, &[], 0);
            let _ = a.take(&B_TO_A, &s, Syns::Taken, t);
            assert_eq!(a.rows[0].incarnation.send.window, 0, "{o:?}");
            row_send(&mut a, 0, &[7u8; 300]).unwrap();
            // the zero window arms the persist timer; it is due at the clock's last value
            let _ = drain(&mut a, t + 1);
            a.fire_timers(FAR);
            let offered = a.prepare(FAR).is_some();
            if offered {
                a.deferred(FAR);
            }
            let r0 = a.rows[0].incarnation;
            if r0.retrans.first_handoff != FirstHandoff::Deferred {
                continue;
            }
            deferred += 1;
            assert_eq!(r0.send.una, r0.send.max, "{o:?}: idle hand-off");
            assert_eq!(
                r0.retrans.probe_since,
                FAR - 1,
                "{o:?}: probe clock at FAR - 1"
            );
            assert_eq!(a.rows[0].now, FAR - 1, "{o:?}: clock at FAR - 1");
            if small {
                // `handle_ece`'s re-arm branch: cwnd at one segment and the last
                // reduction behind SND.UNA (as after a retransmission timeout)
                let r = &mut a.rows[0].incarnation;
                r.congestion.cwnd = r.congestion.mss;
                r.ecn.reduced_until = 0;
            }
            let w = if reopen { 4000 } else { 0 };
            let seg = to_row(&a, &B_TO_A, una, flags, &[], w);
            let _ = a.take(&B_TO_A, &seg, Syns::Taken, FAR);
            let c2 = a.rows[0].incarnation;
            if c2.ecn.timer_hold && !r0.ecn.timer_hold {
                held += 1;
            }
            if c2.retrans.first_handoff == FirstHandoff::Deferred && c2.send.una == c2.send.max {
                if c2.send.window != 0 {
                    reopened += 1;
                }
                assert_eq!(
                    c2.retrans.probe_since, FAR,
                    "{o:?} {flags:#x} {reopen} {small}: probe clock FAR"
                );
                assert_eq!(
                    c2.timers.retransmit, FAR,
                    "{o:?} {flags:#x} {reopen} {small}: retransmit FAR"
                );
            }
        }
    }
    eprintln!(
        "ack_origin_probe_at_far: {deferred} deferred at FAR, {held} ECN-Echo holds set, {reopened} reopened"
    );
    assert!(deferred > 0, "a first segment put off at FAR");
    assert!(held > 0, "an ECN-Echo re-arm at FAR");
    assert!(reopened > 0, "a reopened window with the hand-off waiting");
}
