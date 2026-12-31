//! Witnesses for the lemmas of `TcpLayerTopOpenGoRowRecords`
//! (`OpenGoRowRecords`, the records of an open
//! row after a processed arrival: the ACK stage `arrive_ack_with` to `c2`,
//! then the receive tail to `c'`).
//!
//! Row A is the row under test, in each open state (ESTABLISHED, FIN-WAIT-1,
//! FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK) with eight full segments (and
//! its FIN where sent) outstanding, warm, and optionally after a
//! retransmission timeout (RTO recovery). It takes one arrival of each kind:
//! advancing (partial, all text, all), first and third duplicate, window
//! update, old ACK, advancing ACK with a SACK loss entry (arm AE), duplicate
//! with a SACK loss entry, ECN-Echo, text, FIN. The ACK stage's row `c2` is
//! not visible natively; a twin run takes the arrival's header alone (same
//! ACK, no text, no FIN), whose row is the ACK stage's for the text and FIN
//! arrivals (the tail of a bare ACK keeps every field the lemmas read).
//! 16 option sets (Timestamps, ECN, SACK, Reno/CUBIC on A).
//!
//! Lemma -> check (all in `every_open_state_every_arrival`, one labelled
//! assertion group each; the AE arm also in `ae_arm_after_rto_clears_the_old_point`):
//! adv_enter_syncs, go_agreed, go_four, go_matched, go_cong_records,
//! ack_snd_before, ack_snd_after, ack_cases, tail_keep, tail_four,
//! tail_synSent, tail_live, tail_no_handoff, tail_timer, tail_sacked,
//! ack_handoff, ack_synResent, ack_karnBefore, ack_rtoEst, ack_lastSend,
//! ack_karnAfter, ack_origin, ack_sinceFar, ack_flightCover, ack_resent,
//! ack_sack, go_rowReads, go_path_keep, burst_no_path.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{
    Answered, Ecn, FAR, Fin, FirstHandoff, Recovery, Stamps, State, Syns, wire,
};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum St {
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
}

const STATES: [St; 6] = [
    St::Established,
    St::FinWait1,
    St::FinWait2,
    St::CloseWait,
    St::Closing,
    St::LastAck,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    AdvPartial,
    AdvAllText,
    AdvAll,
    Dup1,
    Dup3,
    WinUpdate,
    Old,
    AdvSackEntry,
    DupSackEntry,
    Ece,
    Text,
    Fin,
}

const KINDS: [Kind; 12] = [
    Kind::AdvPartial,
    Kind::AdvAllText,
    Kind::AdvAll,
    Kind::Dup1,
    Kind::Dup3,
    Kind::WinUpdate,
    Kind::Old,
    Kind::AdvSackEntry,
    Kind::DupSackEntry,
    Kind::Ece,
    Kind::Text,
    Kind::Fin,
];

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

/// A in `st`, `segments` segments (and its FIN where sent) unseen by B, after a
/// retransmission timeout when `rto`. FIN-WAIT-2 has nothing outstanding.
fn at_state(o: Opts, st: St, rto: bool, segments: usize) -> (Host, Host, u64) {
    let (mut a, mut b, mut t) = warm(o);
    let mss = a.rows[0].incarnation.congestion.mss as usize;
    let data = vec![5u8; segments * mss];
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
        St::FinWait2 => {
            a.rows[0].close().unwrap();
            settle(&mut a, &mut b, t);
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
                let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, t, 0);
            }
        }
    }
    let want = match st {
        St::Established => State::Established,
        St::FinWait1 => State::FinWait1,
        St::FinWait2 => State::FinWait2,
        St::CloseWait => State::CloseWait,
        St::Closing => State::Closing,
        St::LastAck => State::LastAck,
    };
    assert_eq!(a.rows[0].incarnation.state, want);
    if rto && st != St::FinWait2 {
        t = a.rows[0].incarnation.timers.retransmit;
        let _ = drain(&mut a, t);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Timeout);
    }
    (a, b, t)
}

/// B's segment to A at A's RCV.NXT.
fn to_a(a: &Host, ack: u64, flags: u8, sack: &[(u64, u64)], window: u16, text: &[u8]) -> Vec<u8> {
    let r = &a.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent,
            echo: a.rows[0].tx_tsval(),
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
    let header = segment::encode(&B_TO_A, &out, text).expect("fits");
    let mut s = header.bytes[..header.len as usize].to_vec();
    s.extend_from_slice(text);
    s
}

fn data_end(a: &Host) -> u64 {
    let s = &a.rows[0].incarnation.send;
    if matches!(s.fin, Fin::Sent(_)) {
        s.max - 1
    } else {
        s.max
    }
}

/// The arrival of `kind` for A now, or `None` when it does not apply. The
/// second value is the twin's arrival (the header alone).
fn arrival(o: &Opts, st: St, kind: Kind, a: &mut Host, t: u64) -> Option<(Vec<u8>, Vec<u8>)> {
    let r = a.rows[0].incarnation;
    let mss = r.congestion.mss;
    let w = r.last_rx_ack_window;
    let una = r.send.una;
    let flight = r.send.max - una;
    let end = data_end(a);
    let pure = |a: &Host, ack: u64, flags: u8, sack: &[(u64, u64)], w: u16| {
        let s = to_a(a, ack, flags, sack, w, &[]);
        Some((s.clone(), s))
    };
    match kind {
        Kind::AdvPartial if flight > mss => pure(a, una + mss, F_ACK, &[], w),
        Kind::AdvAllText if end > una => pure(a, end, F_ACK, &[], w),
        Kind::AdvAll if flight > 0 && st != St::LastAck => pure(a, r.send.max, F_ACK, &[], w),
        Kind::Dup1 => pure(a, una, F_ACK, &[], w),
        Kind::Dup3 if flight > 0 => {
            for _ in 0..2 {
                let s = to_a(a, una, F_ACK, &[], w, &[]);
                let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, t, 0);
            }
            pure(a, una, F_ACK, &[], w)
        }
        Kind::WinUpdate => pure(a, una, F_ACK, &[], w - 1),
        Kind::Old => pure(a, una - 100, F_ACK, &[], w),
        Kind::AdvSackEntry if o.sack && end > una + 5 * mss => {
            pure(a, una + mss, F_ACK, &[(una + 2 * mss, end)], w)
        }
        Kind::DupSackEntry if o.sack && end > una + 5 * mss => {
            pure(a, una, F_ACK, &[(una + mss, end)], w)
        }
        Kind::Ece if o.ecn && flight > mss => pure(a, una + mss, F_ACK | F_ECE, &[], w),
        Kind::Text if matches!(st, St::Established | St::FinWait1 | St::FinWait2) => {
            let ack = if flight > mss { una + mss } else { una };
            let s = to_a(a, ack, F_ACK, &[], w, &[4u8; 100]);
            Some((s, to_a(a, ack, F_ACK, &[], w, &[])))
        }
        Kind::Fin if matches!(st, St::Established | St::FinWait1 | St::FinWait2) => {
            // An advancing ACK where there is a flight: a header with the same
            // ACK and no FIN is a duplicate, which the FIN segment is not.
            let ack = if st == St::FinWait1 {
                r.send.max
            } else if flight > mss {
                una + mss
            } else {
                una
            };
            let s = to_a(a, ack, F_ACK | F_FIN, &[], w, &[]);
            Some((s, to_a(a, ack, F_ACK, &[], w, &[])))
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

/// The SACK scoreboard of A's row.
fn sacked(a: &Host) -> Vec<(u64, u64)> {
    let s = &a.rows[0].sacked;
    s.rows[..s.len].iter().map(|r| (r.start, r.end)).collect()
}

struct Seen {
    cases: usize,
    arms: [usize; 4],
}

fn one(o: Opts, st: St, rto: bool, kind: Kind, seen: &mut Seen) {
    let (mut a, _b, t) = at_state(o, st, rto, 8);
    let (mut ta, _tb, _) = at_state(o, st, rto, 8);
    let now = t + 1;
    let Some((seg, _)) = arrival(&o, st, kind, &mut a, now) else {
        return;
    };
    let (_, twin_seg) = arrival(&o, st, kind, &mut ta, now).unwrap();
    let before = snap(&a);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, 0, now, 0);
    let _ = ta.take(&B_TO_A, &twin_seg, Syns::Taken, 0, now, 0);
    let after = snap(&a);
    let twin = snap(&ta);
    if after.inc.state == State::Closed {
        // LAST-ACK's FIN ACK or a reset: not a go step.
        return;
    }
    seen.cases += 1;
    let l = format!("{o:?} {st:?} rto {rto} {kind:?}");
    let (r0, r, c2) = (&before.inc, &after.inc, &twin.inc);

    // go_agreed
    let (g0, g) = (r0.agreed, r.agreed);
    assert_eq!(
        (g.send_mss, g.receive_mss, g.send_shift, g.receive_shift),
        (g0.send_mss, g0.receive_mss, g0.send_shift, g0.receive_shift),
        "{l}: go_agreed"
    );
    assert!(
        g.stamps == g0.stamps && g.scaling == g0.scaling && g.sack == g0.sack && g.ecn == g0.ecn,
        "{l}: go_agreed"
    );
    // go_four, ack_synResent, tail_synSent
    assert!(four(r.state), "{l}: go_four");
    assert_ne!(r.state, State::SynSent, "{l}: tail_synSent");
    assert_ne!(c2.state, State::SynSent, "{l}: ack_synResent");
    // go_matched: the row's own orders
    assert!(
        r.send.una <= r.send.next && r.send.next <= r.send.max,
        "{l}: go_matched"
    );
    assert!(r.recv.next <= r.recv.edge + 1, "{l}: go_matched");
    // go_cong_records
    let cg = r.congestion;
    assert!(
        cg.cwnd >= cg.mss && cg.ssthresh >= 2 * cg.mss,
        "{l}: go_cong_records"
    );
    // ack_snd_before
    assert!(
        r0.send.una <= r0.send.max
            && r0.send.max - r0.send.una <= 1_073_741_826
            && r0.send.iss < r0.send.max,
        "{l}: ack_snd_before"
    );
    // ack_snd_after (the ACK stage = the twin)
    assert!(
        c2.send.iss == r0.send.iss && c2.send.max == r0.send.max,
        "{l}: ack_snd_after"
    );
    // ack_mss (the ACK stage = the twin keeps SMSS)
    assert_eq!(c2.congestion.mss, r0.congestion.mss, "{l}: ack_mss");
    // ack_cases: exactly one arm, with its native facts
    let adv = c2.send.una > r0.send.una;
    let entered = c2.congestion.recover != r0.congestion.recover
        || (c2.congestion.recovery == Recovery::Fast && r0.congestion.recovery != Recovery::Fast);
    let arm = match (adv, entered) {
        (true, false) => 0,
        (false, false) => 1,
        (true, true) => 2,
        (false, true) => 3,
    };
    seen.arms[arm] += 1;
    match arm {
        0 => {
            assert!(c2.send.una <= r0.send.max, "{l}: ack_cases (A)");
            assert_eq!(
                c2.congestion.recover, r0.congestion.recover,
                "{l}: ack_cases (A)"
            );
            if c2.send.una < c2.send.max {
                assert_eq!(
                    c2.retrans.una_since, now,
                    "{l}: ack_cases (A) stall restarts"
                );
                assert_eq!(c2.retrans.retransmissions, 0, "{l}: ack_cases (A)");
            }
        }
        1 => {
            assert_eq!(c2.send.una, r0.send.una, "{l}: ack_cases (D)");
            assert_eq!(
                c2.congestion.recover, r0.congestion.recover,
                "{l}: ack_cases (D)"
            );
            assert_eq!(
                c2.retrans.una_since, r0.retrans.una_since,
                "{l}: ack_cases (D) no zw"
            );
            assert_eq!(
                c2.retrans.retransmissions, r0.retrans.retransmissions,
                "{l}: ack_cases (D)"
            );
            assert!(
                c2.send_cold.limited_sent >= r0.send_cold.limited_sent
                    || c2.congestion.duplicate_acks >= 3,
                "{l}: ack_cases (D) limited"
            );
        }
        2 => {
            // adv_enter_syncs premises and conclusion (native parts)
            assert!(c2.send.una <= r0.send.max, "{l}: ack_cases (AE)");
            assert_eq!(
                c2.congestion.recover + 1,
                r0.send.max,
                "{l}: ack_cases (AE) recover"
            );
            assert!(
                r0.congestion.recover < c2.send.una,
                "{l}: ack_cases (AE) guard"
            );
            if c2.send.una < c2.send.max {
                assert_eq!(c2.retrans.una_since, now, "{l}: ack_cases (AE)");
                assert_eq!(c2.retrans.retransmissions, 0, "{l}: ack_cases (AE)");
            }
            assert!(
                c2.send.una <= c2.congestion.recover + 1 && c2.congestion.recover < c2.send.max,
                "{l}: adv_enter_syncs"
            );
            assert!(
                c2.send.una <= c2.congestion.recover,
                "{l}: adv_enter_syncs rto clause"
            );
        }
        _ => {
            assert_eq!(c2.send.una, r0.send.una, "{l}: ack_cases (E)");
            assert_eq!(
                c2.congestion.recover + 1,
                r0.send.max,
                "{l}: ack_cases (E) recover"
            );
        }
    }
    // tail_keep (c2 = twin)
    assert!(
        r.send.una == c2.send.una
            && r.send.next == c2.send.next
            && r.send.max == c2.send.max
            && r.send.window == c2.send.window
            && r.send.wl1 == c2.send.wl1
            && r.send.wl2 == c2.send.wl2,
        "{l}: tail_keep send"
    );
    assert_eq!(r.congestion, c2.congestion, "{l}: tail_keep cong");
    assert_eq!(r.send_cold, c2.send_cold, "{l}: tail_keep cold");
    assert_eq!(r.retrans, c2.retrans, "{l}: tail_keep retrans");
    assert!(
        r.karn.active == c2.karn.active
            && r.karn.seq == c2.karn.seq
            && r.karn.sent_at == c2.karn.sent_at,
        "{l}: tail_keep karn"
    );
    assert_eq!(
        (after.rto, after.srtt),
        (twin.rto, twin.srtt),
        "{l}: tail_keep rtt"
    );
    assert_eq!(r.last_send, c2.last_send, "{l}: tail_keep lastSend");
    assert_eq!(r.ecn.timer_hold, c2.ecn.timer_hold, "{l}: tail_keep hold");
    // tail_four, tail_live, tail_no_handoff, tail_timer, tail_sacked
    if four(r.state) {
        assert!(four(c2.state), "{l}: tail_four");
    }
    if live(r.state) {
        assert!(live(c2.state), "{l}: tail_live");
    } else {
        assert_eq!(
            c2.retrans.first_handoff,
            FirstHandoff::None,
            "{l}: tail_no_handoff"
        );
    }
    assert!(
        r.timers.retransmit == c2.timers.retransmit
            || (r.state == State::TimeWait && r.timers.retransmit == FAR),
        "{l}: tail_timer"
    );
    assert_eq!(after.sacked_len, twin.sacked_len, "{l}: tail_sacked");
    assert_eq!(sacked(&a), sacked(&ta), "{l}: tail_sacked");
    // ack_handoff, ack_origin: no hand-off is pending (nothing here is put
    // off by the layer below), so the deferred origin is none.
    assert_eq!(
        c2.retrans.first_handoff,
        FirstHandoff::None,
        "{l}: ack_handoff/origin"
    );
    // ack_karnBefore / ack_karnAfter: an active marker is outstanding
    if c2.agreed.stamps == Stamps::Off && c2.karn.active {
        assert!(
            c2.send.una < c2.karn.seq && c2.karn.seq <= c2.send.max,
            "{l}: ack_karnBefore/After marker outstanding"
        );
    }
    // ack_rtoEst
    assert!(twin.rto > 0, "{l}: ack_rtoEst");
    // ack_lastSend: the ACK stage sends nothing
    assert_eq!(c2.last_send, r0.last_send, "{l}: ack_lastSend");
    // ack_sinceFar
    if (c2.send.una < c2.send.max || c2.retrans.first_handoff == FirstHandoff::Deferred)
        && c2.retrans.una_since == FAR
    {
        assert_eq!(c2.timers.retransmit, FAR, "{l}: ack_sinceFar");
    }
    // ack_flightCover: text in flight has a recorded largest segment
    if data_end(&ta) > c2.send.una {
        assert!(
            c2.send_cold.largest_flight_segment > 0
                && c2.send_cold.largest_flight_segment <= c2.congestion.mss.max(1460),
            "{l}: ack_flightCover"
        );
    }
    // ack_resent
    assert!(
        c2.send_cold.timer_resent.end <= c2.send.max,
        "{l}: ack_resent"
    );
    if c2.congestion.recovery == Recovery::Timeout {
        assert!(
            c2.send.una < c2.send.max,
            "{l}: ack_resent Timeout -> flight"
        );
    }
    // ack_sack: the scoreboard lies inside the flight
    for (s, e) in sacked(&ta) {
        assert!(
            c2.send.una <= s && s < e && e <= c2.send.max,
            "{l}: ack_sack run ({s},{e})"
        );
    }
    // go_rowReads, one labelled group per field lemma (native conjuncts;
    // the SYN-state fields are proved: the final row is past SYN-RECEIVED)
    assert_eq!(r.recv.irs, r0.recv.irs, "{l}: go_rowReads");
    let cr = &a.rows[0];
    assert!(
        r.state != State::SynSent && r.state != State::SynReceived,
        "{l}: go_rowReads tail state"
    );
    if four(r.state) && cr.settings.keep_alive_ms == FAR {
        assert_eq!(r.probes_unanswered, 0, "{l}: go_kaOffProbes");
    }
    if r.state == State::TimeWait {
        assert_eq!(r.probes_unanswered, 0, "{l}: go_twProbesZero");
        assert_eq!(
            r.retrans.first_handoff,
            FirstHandoff::None,
            "{l}: go_twNoHandoff"
        );
    }
    if four(r.state) && r.agreed.ecn == Ecn::Off {
        assert!(!r.ecn.ece_owed, "{l}: go_ecnOffQuiet");
    }
    assert_eq!(r.agreed.ecn, r0.agreed.ecn, "{l}: go_ecnMayMark");
    if four(r.state) {
        assert!(r.challenge.window_ms <= cr.now, "{l}: go_challengeSync");
        assert!(
            r.challenge.count <= r0.challenge.count
                || r.challenge.window_ms != r0.challenge.window_ms,
            "{l}: go_challengeSync count"
        );
        if r.probe_answered == Answered::Yes {
            assert!(r.retrans.probe_seen, "{l}: go_probeSync");
        }
        assert_eq!(
            r.retrans.probe_seen, r0.retrans.probe_seen,
            "{l}: go_probeSync"
        );
    }
    if four(r.state) && r.state != State::TimeWait && r.recv.fin && r.timers.ack != FAR {
        assert!(r.ack_owed, "{l}: go_finAckOwed");
    }
    if r.state != State::TimeWait && four(r.state) && r.send.una == r.send.iss {
        assert!(!r.retrans.probe_seen, "{l}: go_synUnseen");
    }
    if r.state != State::TimeWait && four(r.state) {
        assert!(
            r.send.una > r.send.iss || matches!(r.send.fin, Fin::None | Fin::Queued),
            "{l}: go_synackHead"
        );
    }
    if r.state == State::Closing && r.send.una == r.send.iss {
        assert_eq!(after.send_len, 0, "{l}: go_closingNoText");
    }
    if matches!(
        r.state,
        State::SynReceived | State::FinWait1 | State::Closing
    ) && r.send.una == r.send.iss
    {
        assert!(r.send.max == r.send.iss || r.ack_owed, "{l}: go_synackAck");
    }
    if four(r.state) && !r.ecn.timer_hold && r.send.una < r.send.max {
        assert!(
            r.timers.retransmit != FAR
                || u128::from(FAR) <= u128::from(cr.now) + after.rto.max(1000),
            "{l}: go_rtoArmed"
        );
    }
    if r.state == State::FinWait1 && r.send.una == r.send.iss {
        assert!(
            r.congestion.mss == r.agreed.send_mss
                && r.congestion.recovery != Recovery::Fast
                && r.send_cold.prev_loss_end == 0,
            "{l}: fw1SynCong"
        );
    }
    if r.state == State::CloseWait {
        assert!(r.recv.fin, "{l}: go_recvFinState");
    }
    if r.state == State::FinWait1 {
        assert!(!r.recv.fin, "{l}: go_recvFinState");
    }
    // go_path_keep, burst_no_path
    assert_eq!(
        r.send_cold.path_mss, r0.send_cold.path_mss,
        "{l}: go_path_keep/burst_no_path"
    );
    assert_eq!(r.congestion.mss, r0.congestion.mss, "{l}: go_path_keep");
    assert_eq!(r.agreed.stamps, r0.agreed.stamps, "{l}: go_path_keep");
}

#[test]
fn every_open_state_every_arrival() {
    let mut seen = Seen {
        cases: 0,
        arms: [0; 4],
    };
    for o in row_opts() {
        for st in STATES {
            for rto in [false, true] {
                for kind in KINDS {
                    one(o, st, rto, kind, &mut seen);
                }
            }
        }
    }
    eprintln!("cases {} arms (A, D, AE, E) {:?}", seen.cases, seen.arms);
    assert!(seen.cases > 1000, "cases {}", seen.cases);
    assert!(
        seen.arms.iter().all(|&n| n > 0),
        "every arm reached: {:?}",
        seen.arms
    );
}

/// `adv_enter_syncs`'s flagged case: an RTO recovery point standing before
/// the arrival (SND.UNA <= recover) that an ACK of new data passes while a
/// SACK loss entry starts: the entry sets recover = SND.MAX - 1 with
/// SND.UNA <= recover (the RecoveryPoint clause), from a row whose old
/// recover is below the new SND.UNA.
#[test]
fn ae_arm_after_rto_clears_the_old_point() {
    let mut n = 0;
    for o in row_opts().into_iter().filter(|o| o.sack) {
        // Reno halves the flight at timeout. Leave room to send more
        // than four new segments before passing the recovery point.
        let (mut a, _b, t) = at_state(o, St::Established, true, 10);
        let mut now = t + 1;
        // Acknowledge the resent segments one by one until new text is out
        // beyond the old recovery point.
        let old_recover = a.rows[0].incarnation.congestion.recover;
        row_send(&mut a, 0, &vec![9u8; 16 * 1460]).unwrap();
        for _ in 0..40 {
            if a.rows[0].incarnation.send.max > old_recover + 1 + 6 * 1460 {
                break;
            }
            let _ = drain(&mut a, now);
            let una = a.rows[0].incarnation.send.una;
            let nxt = a.rows[0].incarnation.send.next;
            let ack = (una + 1460).min(nxt).min(old_recover);
            if ack <= una {
                let _ = drain(&mut a, now);
                now += 1;
                continue;
            }
            let w = a.rows[0].incarnation.last_rx_ack_window;
            let s = to_a(&a, ack, F_ACK, &[], w, &[]);
            let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
            now += 1;
        }
        let _ = drain(&mut a, now);
        let r0 = a.rows[0].incarnation;
        if !(r0.send.una <= r0.congestion.recover && r0.send.max > old_recover + 1 + 4 * 1460) {
            continue;
        }
        let mss = r0.congestion.mss;
        let ack = old_recover + 1 + mss;
        let w = r0.last_rx_ack_window;
        let s = to_a(&a, ack, F_ACK, &[(ack + mss, r0.send.max)], w, &[]);
        let _ = a.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
        let r = a.rows[0].incarnation;
        let l = format!("{o:?}");
        assert_eq!(r.send.una, ack, "{l}");
        assert_eq!(r.congestion.recovery, Recovery::Fast, "{l}: SACK entry");
        assert_eq!(r.congestion.recover + 1, r0.send.max, "{l}");
        assert!(
            r.send.una <= r.congestion.recover,
            "{l}: RecoveryPoint clause"
        );
        n += 1;
    }
    eprintln!("AE after RTO: {n} option sets");
    assert!(n > 0, "the case is reached");
}

/// B's segment to A at sequence number `seq` (`to_a` sends at RCV.NXT).
fn to_a_at(a: &Host, seq: u64, ack: u64, flags: u8, window: u16, text: &[u8]) -> Vec<u8> {
    let r = &a.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent,
            echo: a.rows[0].tx_tsval(),
        });
    }
    options.sack_permitted = Permitted::No;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options,
    };
    let header = segment::encode(&B_TO_A, &out, text).expect("fits");
    let mut s = header.bytes[..header.len as usize].to_vec();
    s.extend_from_slice(text);
    s
}

/// `open_tail_kept` and the general text-stage
/// spec behind it: a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 holding the
/// peer's FIN beyond RCV.NXT (`KeptFin`: 30 octets from RCV.NXT + 50, the FIN
/// after them) takes a segment in one of the four arms: (a) text out of order below
/// the held FIN (at RCV.NXT + 10, with or without its own FIN); (b) text in
/// order short of it (20 octets, with or without FIN); (c) text in order
/// joining up to it (50 octets: the held FIN is taken by `arrive_fin`, with or
/// without the segment's own FIN); (d) a bare FIN at RCV.NXT (taken), or at
/// or beyond RCV.NXT + 1 (`hold_fin`: below, at and beyond the held run). Each
/// with an ACK of new data where there is a flight (FIN-WAIT-1 also with the
/// ACK of everything, our FIN included). Against the twin (the header alone,
/// the ACK stage's row `c2`): the tail keeps every `TailKeep` field and the
/// SACK scoreboard, the retransmission timer is kept or off in TIME-WAIT,
/// the state moves only as `OpenTailState` allows, the FIN conjunct (state
/// and receive FIN kept, or the FIN taken with an ACK owed and the state
/// left), an owed ACK stays owed, and the row is not closed.
#[test]
fn open_tail_kept_fin() {
    let mut cases = 0;
    let mut reached = [0usize; 3];
    // (a) out of order, (b) in order short, (c) joining, (d) bare FIN
    let mut arms = [0usize; 4];
    for o in row_opts() {
        for st in [St::Established, St::FinWait1, St::FinWait2] {
            // (offset from RCV.NXT, octets, FIN on the segment)
            for (off, fill, fin) in [
                (0u64, 50usize, false),
                (0, 20, false),
                (0, 0, false),
                (10, 10, false),
                (10, 10, true),
                (0, 20, true),
                (0, 50, true),
                (0, 0, true),
                (40, 0, true),
                (60, 0, true),
                (80, 0, true),
                (90, 0, true),
            ] {
                for all in [false, true] {
                    if all && st != St::FinWait1 {
                        continue;
                    }
                    let (mut a, _b, t) = at_state(o, st, false, 8);
                    let (mut ta, _tb, _) = at_state(o, st, false, 8);
                    let now = t + 1;
                    for h in [&mut a, &mut ta] {
                        let r = h.rows[0].incarnation;
                        let s = to_a_at(
                            h,
                            r.recv.next + 50,
                            r.send.una,
                            F_ACK | F_FIN,
                            r.last_rx_ack_window,
                            &[6u8; 30],
                        );
                        let _ = h.take(&B_TO_A, &s, Syns::Taken, 0, now, 0);
                    }
                    let l = format!("{o:?} {st:?} off {off} fill {fill} fin {fin} all {all}");
                    let r = a.rows[0].incarnation;
                    assert!(
                        r.recv.next <= r.recv_cold.early_fin
                            && r.recv_cold.early_fin < r.recv.edge
                            && !r.recv.fin,
                        "{l}: the FIN is held (KeptFin), not taken"
                    );
                    let owed0 = r.ack_owed;
                    let flight = r.send.max - r.send.una;
                    let mss = r.congestion.mss;
                    let ack = if all {
                        r.send.max
                    } else if flight > mss {
                        r.send.una + mss
                    } else {
                        r.send.una
                    };
                    let w = r.last_rx_ack_window;
                    let flags = if fin { F_ACK | F_FIN } else { F_ACK };
                    let seg = to_a_at(&a, r.recv.next + off, ack, flags, w, &vec![7u8; fill]);
                    let tr = ta.rows[0].incarnation;
                    // the twin at the same sequence number: the ACK stage records SND.WL1 = SEG.SEQ
                    let twin_seg = to_a_at(&ta, tr.recv.next + off, ack, F_ACK, w, &[]);
                    let _ = a.take(&B_TO_A, &seg, Syns::Taken, 0, now, 0);
                    let _ = ta.take(&B_TO_A, &twin_seg, Syns::Taken, 0, now, 0);
                    let after = snap(&a);
                    let twin = snap(&ta);
                    let (r, c2) = (&after.inc, &twin.inc);
                    cases += 1;
                    assert_ne!(r.state, State::Closed, "{l}: not closed");
                    let allowed = r.state == c2.state
                        || (c2.state == State::Established && r.state == State::CloseWait)
                        || (c2.state == State::FinWait1
                            && matches!(r.state, State::Closing | State::TimeWait))
                        || (c2.state == State::FinWait2 && r.state == State::TimeWait);
                    assert!(
                        allowed,
                        "{l}: OpenTailState ({:?} -> {:?})",
                        c2.state, r.state
                    );
                    if r.state != c2.state {
                        reached[match c2.state {
                            State::Established => 0,
                            State::FinWait1 => 1,
                            _ => 2,
                        }] += 1;
                    }
                    assert!(
                        r.send.una == c2.send.una
                            && r.send.next == c2.send.next
                            && r.send.max == c2.send.max
                            && r.send.window == c2.send.window
                            && r.send.wl1 == c2.send.wl1
                            && r.send.wl2 == c2.send.wl2
                            && r.send.fin == c2.send.fin,
                        "{l}: TailKeep send"
                    );
                    assert_eq!(r.congestion, c2.congestion, "{l}: TailKeep cong");
                    assert_eq!(r.send_cold, c2.send_cold, "{l}: TailKeep cold");
                    assert_eq!(r.retrans, c2.retrans, "{l}: TailKeep retrans");
                    assert!(
                        r.karn.active == c2.karn.active
                            && r.karn.seq == c2.karn.seq
                            && r.karn.sent_at == c2.karn.sent_at,
                        "{l}: TailKeep karn"
                    );
                    assert_eq!(
                        (after.rto, after.srtt),
                        (twin.rto, twin.srtt),
                        "{l}: TailKeep rtt"
                    );
                    assert_eq!(r.agreed.stamps, c2.agreed.stamps, "{l}: TailKeep agreed");
                    assert_eq!(r.last_send, c2.last_send, "{l}: TailKeep lastSend");
                    assert_eq!(r.ecn.timer_hold, c2.ecn.timer_hold, "{l}: TailKeep hold");
                    assert!(
                        r.timers.retransmit == c2.timers.retransmit
                            || (r.state == State::TimeWait && r.timers.retransmit == FAR),
                        "{l}: text-stage timer"
                    );
                    assert_eq!(after.sacked_len, twin.sacked_len, "{l}: sacked");
                    assert_eq!(sacked(&a), sacked(&ta), "{l}: sacked");
                    assert!(!owed0 || r.ack_owed, "{l}: an owed ACK stays owed");
                    assert!(
                        (r.state == c2.state && r.recv.fin == c2.recv.fin)
                            || (r.recv.fin && r.ack_owed && r.state != c2.state),
                        "{l}: FIN conjunct"
                    );
                    if r.recv.fin {
                        arms[match (off, fill, fin) {
                            (0, 50, _) => 2,
                            (0, 0, true) => 3,
                            _ => 1,
                        }] += 1;
                    } else if off > 0 && fill > 0 {
                        arms[0] += 1;
                    } else if fill > 0 {
                        arms[1] += 1;
                    } else if fin {
                        arms[3] += 1;
                    }
                }
            }
        }
    }
    eprintln!(
        "open_tail_kept: {cases} cases, held FIN taken from (Est, FW1, FW2) = {reached:?}, arms (a, b, c, d) = {arms:?}"
    );
    assert!(arms.iter().all(|&n| n > 0), "every arm reached: {arms:?}");
    assert!(
        reached.iter().all(|&n| n > 0),
        "every open state takes its held FIN"
    );
}
