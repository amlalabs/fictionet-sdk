//! Witnesses for the lemmas about an ESTABLISHED row that joins a kept FIN
//! (an ESTABLISHED row holding
//! the peer's FIN above RCV.NXT (`KeptFin`) takes in-order text that reaches
//! the FIN's backing run; RFC 9293 section 3.10.7.4, eighth check).
//!
//! B is the row under test. B first sends 100 octets that A never sees, so
//! B has data outstanding; A then sends three segments and its FIN; B takes
//! all but the first (the FIN is kept), then the first, whose ACK number is
//! rewritten to pick the ACK class. A twin run, identical up to the last
//! step, takes the first segment's header alone (same ACK, no text): it is
//! the row the ACK stage alone leaves, against which the text stage's frame
//! is checked.
//!
//! Lemma -> test:
//! * `TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`:
//!   `text_stage_joins_retained_fin_every_ack_class`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.est_adv_kept_join_reaction_ok`:
//!   `kept_join_reaction_is_the_ack_stage_reaction`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk`:
//!   `kept_join_row_is_close_wait_with_reports_kept`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.kept_join_timers`:
//!   `kept_join_timers_every_idle_and_ack_delay`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.kept_join_ts_sync`:
//!   `kept_join_keeps_note_timestamp_state`
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{
    Algorithm, Answered, COLD_RX, COLD_TX, Ecn, FAR, FirstHandoff, Idle, KeepAlive, Recovery,
    Stamps, State, Syns, wire,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AckClass {
    /// SEG.ACK acknowledges all 100 outstanding octets.
    Adv,
    /// SEG.ACK acknowledges 50 of the 100.
    AdvPartial,
    /// SEG.ACK = SND.UNA with data outstanding.
    Same,
    /// SEG.ACK = SND.UNA = SND.NXT (nothing outstanding).
    SameIdle,
    /// SEG.ACK < SND.UNA.
    Old,
}

const CLASSES: [AckClass; 5] = [
    AckClass::Adv,
    AckClass::AdvPartial,
    AckClass::Same,
    AckClass::SameIdle,
    AckClass::Old,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FinKind {
    /// The FIN rides on A's last text segment.
    WithText,
    /// The FIN is a segment of its own after the last text.
    Bare,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fill {
    /// The first segment ends where the held run starts.
    Exact,
    /// The first segment runs 10 octets into the held run.
    Overlap,
    /// The first segment carries only its first 10 octets: in-order text
    /// that stops short of the held run (`TailGeometry`, retained-FIN arm).
    Short,
    /// `Short` with URG set and an urgent pointer of 5 (the fourth arm:
    /// URG set on a row with a retained FIN).
    ShortUrg,
    /// The first segment's header alone, at RCV.NXT (`KeptFinEmpty`).
    Empty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alive {
    /// Neither keep-alive nor a user timeout: `idle` Off.
    Off,
    /// Keep-alive probes on (`idle` On).
    Probes,
    /// A user timeout (`idle` On).
    UserTimeout,
}

struct Case {
    o: Opts,
    fin: FinKind,
    class: AckClass,
    fill: Fill,
    alive: Alive,
    /// B's delayed-ACK setting (`ack_delay_ms`): 0, or a delay that lets
    /// `text_taken` arm the ACK timer.
    delay: u64,
}

/// Drives one case up to the last segment; `twin` takes its header alone.
/// Returns (A, B, B before the last segment, the octets A sent).
fn drive(k: &Case, twin: bool) -> (Host, Host, Snap, Vec<u8>) {
    let (a, b, before, sent, _) = drive_last(k, twin);
    (a, b, before, sent)
}

/// `drive`, also returning the last segment B took.
fn drive_last(k: &Case, twin: bool) -> (Host, Host, Snap, Vec<u8>, Vec<u8>) {
    let (mut a, mut b) = pair(k.o, 4242);
    match k.alive {
        Alive::Off => {}
        Alive::Probes => b.rows[0].set_keep_alive(7_200_000),
        Alive::UserTimeout => b.rows[0].set_user_timeout(100_000),
    }
    b.rows[0].settings.ack_delay_ms = k.delay;
    let b0 = b.rows[0].recv_buffer.len;
    b.rows[0].consume(b0);
    if k.class != AckClass::SameIdle {
        assert_eq!(row_send(&mut b, 0, &[3; 100]).unwrap(), 100);
        let lost = drain(&mut b, 2);
        assert!(!lost.is_empty(), "B's text, lost on the way");
    }
    let una0 = b.rows[0].incarnation.send.una;
    let mut out = vec![0u8; 1600];
    let mut segs = Vec::new();
    let mut sent = Vec::new();
    for (i, v) in [7u8, 8, 9].into_iter().enumerate() {
        row_send(&mut a, 0, &[v; 20]).unwrap();
        sent.extend_from_slice(&[v; 20]);
        if i < 2 || k.fin == FinKind::Bare {
            let (n, _) = pull(&mut a, &mut out, 2).unwrap();
            segs.push(out[..n].to_vec());
        }
    }
    a.rows[0].close().unwrap();
    segs.extend(drain(&mut a, 2));
    let last = segs.last().unwrap();
    assert_ne!(
        flags_of(last) & F_FIN,
        0,
        "the last segment carries the FIN"
    );
    match k.fin {
        FinKind::WithText => assert_eq!(segs.len(), 3),
        FinKind::Bare => {
            assert_eq!(segs.len(), 4);
            assert_eq!(text_len(last), 0);
        }
    }
    let (tail_ack, first_ack) = match k.class {
        AckClass::Adv => (una0, una0 + 100),
        AckClass::AdvPartial => (una0, una0 + 50),
        AckClass::Same | AckClass::SameIdle => (una0, una0),
        AckClass::Old => (una0 + 100, una0),
    };
    for s in &segs[1..] {
        let s = with_ack(&A_TO_B, s, wire(tail_ack));
        let _ = b.take(&A_TO_B, &s, Syns::Taken, 3);
    }
    let r = &b.rows[0].incarnation;
    assert_eq!(r.state, State::Established);
    assert!(!r.recv.fin);
    assert!(
        r.recv.next <= r.recv_cold.early_fin && r.recv_cold.early_fin < r.recv.edge,
        "KeptFin"
    );
    assert!(b.rows[0].early.len > 0);
    let first = &segs[0];
    let first = match k.fill {
        Fill::Exact => first.clone(),
        Fill::Overlap => {
            let mut t = vec![7u8; 20];
            t.extend_from_slice(&[8u8; 10]);
            text_at(&A_TO_B, first, seq_of(first), &t)
        }
        Fill::Short => text_at(&A_TO_B, first, seq_of(first), &[7u8; 10]),
        Fill::ShortUrg => {
            let mut s = text_at(&A_TO_B, first, seq_of(first), &[7u8; 10]);
            s[18..20].copy_from_slice(&5u16.to_be_bytes());
            with_flags(&A_TO_B, &s, F_URG, 0)
        }
        Fill::Empty => bare(&A_TO_B, first),
    };
    let first = with_ack(&A_TO_B, &first, wire(first_ack));
    let before = snap(&b);
    let last = if twin { bare(&A_TO_B, &first) } else { first };
    let _ = b.take(&A_TO_B, &last, Syns::Taken, 4);
    (a, b, before, sent, last)
}

fn cases() -> Vec<Case> {
    let mut v = Vec::new();
    for o in Opts::all() {
        for fin in [FinKind::WithText, FinKind::Bare] {
            for class in CLASSES {
                for fill in [Fill::Exact, Fill::Overlap] {
                    v.push(Case {
                        o,
                        fin,
                        class,
                        fill,
                        alive: Alive::Off,
                        delay: 0,
                    });
                }
            }
        }
    }
    v
}

/// The slice's cases (advancing ACKs) for every idle setting and delayed-ACK
/// setting.
fn timer_cases() -> Vec<Case> {
    let mut v = Vec::new();
    for o in Opts::all() {
        for fin in [FinKind::WithText, FinKind::Bare] {
            for class in [AckClass::Adv, AckClass::AdvPartial] {
                for fill in [Fill::Exact, Fill::Overlap] {
                    for alive in [Alive::Off, Alive::Probes, Alive::UserTimeout] {
                        for delay in [0, 200] {
                            v.push(Case {
                                o,
                                fin,
                                class,
                                fill,
                                alive,
                                delay,
                            });
                        }
                    }
                }
            }
        }
    }
    v
}

fn label(k: &Case) -> String {
    format!(
        "{:?} {:?} {:?} {:?} {:?} delay {}",
        k.o, k.fin, k.class, k.fill, k.alive, k.delay
    )
}

/// The TSval of a segment's Timestamps option, if it has one.
fn tsval_of(seg: &[u8]) -> Option<u32> {
    let end = header_len(seg);
    let mut i = 20;
    while i < end {
        match seg[i] {
            0 => return None,
            1 => i += 1,
            kind => {
                let len = seg[i + 1] as usize;
                if kind == 8 && len == 10 {
                    return Some(word(seg, i + 2));
                }
                i += len.max(2);
            }
        }
    }
    None
}

/// `keepAliveDeadline` (TcpLayerTopInv) of a row.
fn keep_alive_deadline<B, E>(c: &fictionet_layer_tcp::Conn<B, E>, rto: u64) -> u64 {
    let r = &c.incarnation;
    let eligible = matches!(
        r.state,
        State::Established | State::CloseWait | State::FinWait2
    );
    if c.settings.keep_alive_ms == FAR
        || !eligible
        || r.send.max != r.send.una
        || matches!(r.keep_alive_owed, KeepAlive::Owed)
    {
        return FAR;
    }
    let by_idle = r
        .keep_alive_from
        .saturating_add(c.settings.keep_alive_ms + 1);
    if r.probes_unanswered > 0 {
        by_idle.max(r.keep_alive_from.saturating_add(rto + 1))
    } else {
        by_idle
    }
}

/// `userTimeoutDeadline` (TcpLayerTopInv) of a row.
fn user_timeout_deadline<B, E>(c: &fictionet_layer_tcp::Conn<B, E>, rto: u64) -> u64 {
    let r = &c.incarnation;
    let inactive = matches!(r.state, State::Closed | State::Listen | State::TimeWait);
    let ut = c.settings.user_timeout_ms;
    let held_by_zero_window =
        r.send.window == 0 && matches!(r.probe_answered, Answered::Yes) && r.send.una != r.send.iss;
    if ut == FAR || inactive || held_by_zero_window {
        FAR
    } else if r.send.una < r.send.max || matches!(r.retrans.first_handoff, FirstHandoff::Deferred) {
        r.retrans.retry_since.saturating_add(ut)
    } else if c.settings.keep_alive_ms != FAR && r.probes_unanswered >= 2 {
        r.last_heard
            .saturating_add(ut)
            .max(r.keep_alive_from.saturating_add(rto + 1))
    } else {
        FAR
    }
}

/// `go_text_stage_joins_retained_fin`: for every ACK class, the row moves to
/// CLOSE-WAIT with the FIN taken, RCV.NXT = early_fin + 1, the early runs
/// empty, RCV edge and IRS kept, the ACK owed, the received octets through
/// the FIN in the ring, and the retransmission timer, the clock and the RTT
/// state those the ACK stage left (the twin).
#[test]
fn text_stage_joins_retained_fin_every_ack_class() {
    for k in cases() {
        let l = label(&k);
        let (_a, b, before, sent) = drive(&k, false);
        let (_ta, tb, tbefore, _) = drive(&k, true);
        assert_eq!(before.inc.recv.next, tbefore.inc.recv.next, "{l}: twins");
        let after = snap(&b);
        let twin = snap(&tb);
        assert_eq!(
            twin.inc.state,
            State::Established,
            "{l}: twin keeps the FIN"
        );
        let r = &after.inc;
        assert_eq!(r.state, State::CloseWait, "{l}");
        assert!(r.recv.fin, "{l}");
        assert_eq!(
            r.recv.next,
            before.inc.recv_cold.early_fin + 1,
            "{l}: RCV.NXT one past the FIN"
        );
        assert_eq!(after.early_len, 0, "{l}: early runs cleared");
        assert_eq!(r.recv.edge, before.inc.recv.edge, "{l}: edge kept");
        assert_eq!(r.recv.irs, before.inc.recv.irs, "{l}: IRS kept");
        assert!(r.ack_owed, "{l}: ACK owed");
        assert_eq!(
            r.timers.retransmit, twin.inc.timers.retransmit,
            "{l}: retransmit timer as the ACK stage left it"
        );
        assert_eq!(after.now, twin.now, "{l}: clock");
        assert_eq!((after.rto, after.srtt), (twin.rto, twin.srtt), "{l}: RTT");
        assert_eq!(received(&b), sent, "{l}: octets through the FIN");
    }
}

/// `est_adv_kept_join_reaction_ok`: on an advancing ACK (the slice), the
/// congestion record of the CLOSE-WAIT row is the ACK stage's (the twin's),
/// SND.* likewise, and it is a no-cut, no-recovery reaction that grows cwnd
/// by at most one SMSS (Reno; CUBIC in slow start or without growth, the
/// slice's own condition).
#[test]
fn kept_join_reaction_is_the_ack_stage_reaction() {
    let mut seen = 0;
    for k in cases()
        .into_iter()
        .filter(|k| matches!(k.class, AckClass::Adv | AckClass::AdvPartial))
    {
        let l = label(&k);
        let (_a, b, before, _) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let after = snap(&b);
        let twin = snap(&tb);
        let (g0, g, gt) = (
            before.inc.congestion,
            after.inc.congestion,
            twin.inc.congestion,
        );
        // The slice: SND.UNA < ack, not Fast, no entry, no cut.
        assert!(before.inc.send.una < after.inc.send.una, "{l}");
        assert_ne!(g0.recovery, Recovery::Fast, "{l}");
        assert_eq!(g.recovery, Recovery::None, "{l}: no recovery entered");
        if k.o.cubic_b {
            assert!(
                g.cwnd <= g0.cwnd || (g0.cwnd <= g0.ssthresh && g.cwnd <= g0.cwnd + g0.mss),
                "{l}: CUBIC slice condition"
            );
        }
        assert_eq!(
            (g.cwnd, g.ssthresh, g.mss, g.recovery, g.recover),
            (gt.cwnd, gt.ssthresh, gt.mss, gt.recovery, gt.recover),
            "{l}: c'.congestion = the ACK stage's"
        );
        let (s, st) = (after.inc.send, twin.inc.send);
        assert_eq!(
            (s.una, s.next, s.max, s.window, s.wl1, s.wl2, s.max_window),
            (
                st.una,
                st.next,
                st.max,
                st.window,
                st.wl1,
                st.wl2,
                st.max_window
            ),
            "{l}: c'.send = the ACK stage's"
        );
        assert!(g.cwnd >= g0.cwnd, "{l}: no cut");
        assert!(g.cwnd <= g0.cwnd + g0.mss, "{l}: growth at most one SMSS");
        assert_eq!(g.ssthresh, g0.ssthresh, "{l}: ssthresh kept");
        seen += 1;
    }
    assert_eq!(seen, 16 * 2 * 2 * 2);
}

/// `peerFin_est_kept_adv_procRowOk`: the row after the receive is CLOSE-WAIT,
/// its reports those before, nothing queued early, the ACK owed and the row
/// owing, the octets in order; the peer then sees its FIN acknowledged
/// (FIN-WAIT-2) and a CLOSE from CLOSE-WAIT moves the row to LAST-ACK.
#[test]
fn kept_join_row_is_close_wait_with_reports_kept() {
    for k in cases()
        .into_iter()
        .filter(|k| matches!(k.class, AckClass::Adv | AckClass::AdvPartial))
    {
        let l = label(&k);
        let (mut a, mut b, before, sent) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let after = snap(&b);
        let twin = snap(&tb);
        assert_eq!(after.inc.state, State::CloseWait, "{l}");
        assert_eq!(after.reports, before.reports, "{l}: reports kept");
        assert_eq!(after.early_len, 0, "{l}: no queued position");
        assert!(after.inc.ack_owed && after.owes, "{l}: ACK owed");
        assert_eq!(
            after.inc.recv_cold.urgent_signaled,
            before.inc.recv_cold.urgent_signaled
        );
        assert_eq!(after.inc.agreed.ecn, before.inc.agreed.ecn, "{l}");
        assert_eq!(after.inc.agreed.stamps, before.inc.agreed.stamps, "{l}");
        assert_eq!(after.inc.agreed.sack, before.inc.agreed.sack, "{l}");
        assert_eq!(after.inc.karn.active, twin.inc.karn.active, "{l}: Karn");
        assert_eq!(after.inc.karn.seq, twin.inc.karn.seq, "{l}: Karn");
        assert_eq!(
            after.inc.retrans.first_handoff, twin.inc.retrans.first_handoff,
            "{l}"
        );
        assert_eq!(after.inc.last_send, twin.inc.last_send, "{l}: last send");
        assert_eq!(
            after.send_len, twin.send_len,
            "{l}: send buffer as the ACK stage left it"
        );
        assert_eq!(received(&b), sent, "{l}");
        settle(&mut a, &mut b, 5);
        assert_eq!(a.rows[0].incarnation.state, State::FinWait2, "{l}");
        assert_eq!(b.rows[0].incarnation.state, State::CloseWait, "{l}");
        b.rows[0].close().unwrap();
        // The forged ACK told B its 100 octets arrived, so A cannot take
        // B's FIN; B's CLOSE from CLOSE-WAIT still moves it to LAST-ACK.
        settle(&mut a, &mut b, 6);
        assert_eq!(b.rows[0].incarnation.state, State::LastAck, "{l}");
    }
}

/// `kept_join_timers`: on the slice (advancing ACK), for each idle setting
/// (Off, keep-alive, user timeout) and delayed-ACK setting (0, 200 ms), the
/// CLOSE-WAIT row owes output, keeps the generation, the retransmission and
/// persist timers, Karn-free host fields and the outstanding mark the ACK
/// stage left (the twin), its ACK deadline is the old one or it holds
/// unacknowledged octets, TIME-WAIT is off, the idle timer and its deadlines
/// match `keepAliveDeadline` / `userTimeoutDeadline`, the wake is the minimum
/// of the five timers, the settings are kept and, idle On, the probe count is
/// 0 with the last-heard and keep-alive marks at the arrival's clock.
#[test]
fn kept_join_timers_every_idle_and_ack_delay() {
    let mut armed = 0;
    let mut seen = 0;
    for k in timer_cases() {
        let l = label(&k);
        let (_a, b, before, _) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let c = &b.rows[0];
        let t = &tb.rows[0];
        let r = &c.incarnation;
        let rt = &t.incarnation;
        let r0 = &before.inc;
        assert_eq!(r.state, State::CloseWait, "{l}");
        assert!(c.owes, "{l}: owes");
        assert_eq!(c.generation, t.generation, "{l}: generation");
        assert_eq!(r.timers.retransmit, rt.timers.retransmit, "{l}: retransmit");
        assert!(
            r.timers.ack == r0.timers.ack || r.recv.unacknowledged > 0,
            "{l}: ACK deadline"
        );
        if r.timers.ack != r0.timers.ack {
            armed += 1;
        }
        assert_eq!(r.timers.persist, rt.timers.persist, "{l}: persist");
        assert_eq!(r.timers.time_wait, FAR, "{l}: TIME-WAIT off");
        assert!(!r.tw_at_far, "{l}");
        // ColdMaskSound (coldTx / coldRx of TcpLayerTopInv).
        let cold_tx = c.settings.tos != 0
            || c.settings.hop_limit.is_some()
            || matches!(r.ecn.enabled, Ecn::On)
            || matches!(r.agreed.ecn, Ecn::On)
            || matches!(r.agreed.stamps, Stamps::On)
            || r.ecn.timer_hold
            || r.ecn.ece_owed
            || r.ecn.cwr_owed
            || r.send_cold.urgent_active
            || r.send_cold.prev_loss_end != 0
            || matches!(r.congestion.recovery, Recovery::Fast | Recovery::Timeout)
            || r.send.window == 0
            || c.early.len > 0
            || !matches!(c.settings.algorithm, Algorithm::Reno);
        let cold_rx = r.send_cold.urgent_active
            || r.send_cold.prev_loss_end != 0
            || matches!(r.congestion.recovery, Recovery::Fast)
            || c.sacked.len > 0
            || c.reopen.from_tw
            || r.retrans.r1_advised
            || r.ecn.timer_hold
            || matches!(r.agreed.ecn, Ecn::On)
            || !matches!(c.settings.algorithm, Algorithm::Reno)
            || r.recv_cold.urgent_signaled;
        assert!(
            !cold_tx || r.cold_mask & COLD_TX != 0,
            "{l}: ColdMaskSound tx"
        );
        assert!(
            !cold_rx || r.cold_mask & COLD_RX != 0,
            "{l}: ColdMaskSound rx"
        );
        // The arming clauses: some t_arm <= now with the bound (t_arm = 0
        // is the weakest witness the statement allows).
        let rto = c.rto_ms();
        if r.timers.retransmit != FAR {
            assert!(
                rto.max(1000) <= r.timers.retransmit,
                "{l}: retransmit armed"
            );
        }
        if r.timers.persist != FAR {
            assert!(1 <= r.timers.persist, "{l}: persist armed");
        }
        if r.timers.persist != FAR {
            assert!(
                r.send.next == r.send.una
                    || (matches!(r.agreed.stamps, Stamps::On) && r.timers.persist <= c.now + 1),
                "{l}: PersistWake"
            );
        }
        if r.user_timeout_at != FAR {
            assert_ne!(c.settings.user_timeout_ms, FAR, "{l}");
            assert!(
                r.send.una < r.send.max
                    || (c.settings.keep_alive_ms != FAR && r.probes_unanswered >= 2),
                "{l}: user timeout armed"
            );
        }
        assert_eq!(
            r.timers.idle,
            r.keep_alive_at.min(r.user_timeout_at),
            "{l}: idle timer"
        );
        if r.timers.idle != FAR {
            // IdleEligibleOrUserTimeoutActive.
            let ka = r.keep_alive_at != FAR
                && c.settings.keep_alive_ms != FAR
                && matches!(r.keep_alive_owed, KeepAlive::No)
                && r.send.max == r.send.una;
            let ut = r.user_timeout_at != FAR
                && c.settings.user_timeout_ms != FAR
                && !(r.send.window == 0
                    && matches!(r.probe_answered, Answered::Yes)
                    && r.send.una != r.send.iss)
                && (r.send.una < r.send.max
                    || (c.settings.keep_alive_ms != FAR && r.probes_unanswered >= 2));
            assert!(
                matches!(r.idle, Idle::On) && (ka || ut),
                "{l}: idle eligible"
            );
            assert!(r.timers.idle > 0, "{l}: idle armed");
        }
        if c.settings.keep_alive_ms == FAR {
            assert!(matches!(r.keep_alive_owed, KeepAlive::No), "{l}");
        }
        match r.idle {
            Idle::Off => {
                assert_eq!(k.alive, Alive::Off, "{l}");
                assert_eq!(
                    (r.keep_alive_at, r.user_timeout_at),
                    (FAR, FAR),
                    "{l}: idle Off"
                );
                assert!(matches!(r.keep_alive_owed, KeepAlive::No), "{l}");
                assert_eq!(
                    r.probes_unanswered, r0.probes_unanswered,
                    "{l}: probes kept"
                );
            }
            Idle::On => {
                assert_ne!(k.alive, Alive::Off, "{l}");
                assert_eq!(r.keep_alive_at, keep_alive_deadline(c, rto), "{l}");
                assert_eq!(r.user_timeout_at, user_timeout_deadline(c, rto), "{l}");
                assert_eq!(r.probes_unanswered, 0, "{l}: probes reset");
                assert_eq!(r.last_heard, c.now, "{l}: heard now");
                assert_eq!(r.keep_alive_from, c.now, "{l}: keep-alive from now");
            }
        }
        assert_eq!(
            r.timers.wake,
            r.timers
                .retransmit
                .min(r.timers.ack)
                .min(r.timers.time_wait)
                .min(r.timers.persist)
                .min(r.timers.idle),
            "{l}: wake"
        );
        assert!(!c.reopen.from_tw, "{l}");
        assert!((1000..=60000).contains(&rto), "{l}: RTO bounds");
        assert!(r.keep_alive_from <= c.now, "{l}");
        assert!(r.retrans.una_since <= c.now, "{l}");
        assert!(r.retrans.retry_since <= c.now, "{l}");
        assert!(r.last_heard <= c.now, "{l}");
        assert!(
            r.retrans.probe_since == FAR || r.retrans.probe_since <= c.now,
            "{l}"
        );
        assert_eq!(r.idle, r0.idle, "{l}: idle kept");
        assert_eq!(c.settings.ack_delay_ms, t.settings.ack_delay_ms, "{l}");
        assert_eq!(r.challenge, rt.challenge, "{l}: challenge");
        assert_eq!(r.tx_base_sum, rt.tx_base_sum, "{l}");
        assert_eq!(r.tx_max_len, rt.tx_max_len, "{l}");
        assert_eq!(c.settings.nagle, t.settings.nagle, "{l}");
        assert_eq!(r.opened, rt.opened, "{l}");
        assert_eq!(c.settings.tos, t.settings.tos, "{l}");
        assert_eq!(c.settings.hop_limit, t.settings.hop_limit, "{l}");
        assert_eq!(c.settings.keep_alive_ms, t.settings.keep_alive_ms, "{l}");
        assert_eq!(
            c.settings.user_timeout_ms, t.settings.user_timeout_ms,
            "{l}"
        );
        assert_eq!(r.probe_answered, rt.probe_answered, "{l}");
        assert_eq!(r.retrans.retry_since, rt.retrans.retry_since, "{l}");
        seen += 1;
    }
    assert_eq!(seen, 16 * 2 * 2 * 2 * 3 * 2);
    assert!(
        armed > 0,
        "some case arms the delayed-ACK timer in the text stage"
    );
}

/// `kept_join_ts_sync`: for every ACK class, the CLOSE-WAIT row keeps the
/// Timestamps receive state `note_timestamp` left (TS.Recent, when it was
/// recorded, Last.ACK.sent: those of the twin, which took the same header),
/// and with Timestamps on TS.Recent is the segment's TSval, recorded at the
/// arrival's clock (the segment starts at RCV.NXT, which is at most
/// Last.ACK.sent); the TSval budget fields are the ACK stage's.
#[test]
fn kept_join_keeps_note_timestamp_state() {
    let mut on = 0;
    for k in cases() {
        let l = label(&k);
        let (_a, b, before, _, last) = drive_last(&k, false);
        let (_ta, tb, _, _, _) = drive_last(&k, true);
        let r = &b.rows[0].incarnation;
        let rt = &tb.rows[0].incarnation;
        assert_eq!(r.state, State::CloseWait, "{l}");
        assert_eq!(r.ts_recent, rt.ts_recent, "{l}: TS.Recent");
        assert_eq!(
            r.recv_cold.ts_recent_at, rt.recv_cold.ts_recent_at,
            "{l}: TS.Recent time"
        );
        assert_eq!(r.last_ack_sent, rt.last_ack_sent, "{l}: Last.ACK.sent");
        assert_eq!(
            r.last_ack_sent, before.inc.last_ack_sent,
            "{l}: nothing sent"
        );
        assert_eq!(r.send_cold.ts_bytes, rt.send_cold.ts_bytes, "{l}");
        assert_eq!(r.send_cold.ts_bytes_at, rt.send_cold.ts_bytes_at, "{l}");
        if matches!(r.agreed.stamps, Stamps::On) {
            assert!(before.inc.recv.next <= before.inc.last_ack_sent, "{l}");
            assert_eq!(Some(r.ts_recent), tsval_of(&last), "{l}: TSval taken");
            assert_eq!(r.recv_cold.ts_recent_at, b.rows[0].now, "{l}: at now");
            on += 1;
        } else {
            assert_eq!(tsval_of(&last), None, "{l}");
            assert_eq!(r.ts_recent, before.inc.ts_recent, "{l}");
        }
    }
    assert_eq!(on, 8 * 2 * 5 * 2);
}

/// Piece 3 of the shape file (`DataQuietGoLeafResidual.established_same_quiet`
/// widened to `TailGeometry`): an ESTABLISHED row holding the peer's FIN
/// above RCV.NXT (`KeptFin`) takes a segment with SEG.ACK = SND.UNA whose
/// in-order text stops short of the held run (`Short`, `ShortUrg`) or that
/// has no text at RCV.NXT (`Empty`; only with nothing outstanding, so it is
/// not a duplicate ACK). The receive is quiet: the row stays ESTABLISHED
/// with the FIN still held (`KeptFin`, early runs and `early_fin` kept),
/// RCV.NXT moves by the text taken, the ACK is owed when text was taken, the
/// send side and the congestion state are those before, and without URG
/// the reports are those before. With URG (`ShortUrg`) RCV.UP becomes
/// SEG.SEQ + 5 and an urgent report is queued; the FIN stays held.
#[test]
fn kept_fin_same_ack_short_or_empty_stays_quiet() {
    for o in Opts::all() {
        for fin in [FinKind::WithText, FinKind::Bare] {
            for (class, fill) in [
                (AckClass::Same, Fill::Short),
                (AckClass::Same, Fill::ShortUrg),
                (AckClass::SameIdle, Fill::Short),
                (AckClass::SameIdle, Fill::ShortUrg),
                (AckClass::SameIdle, Fill::Empty),
            ] {
                let k = Case {
                    o,
                    fin,
                    class,
                    fill,
                    alive: Alive::Off,
                    delay: 0,
                };
                let l = label(&k);
                let (_a, b, before, _sent, last) = drive_last(&k, false);
                let after = snap(&b);
                let (r, p) = (&after.inc, &before.inc);
                assert_eq!(r.state, State::Established, "{l}");
                assert!(!r.recv.fin, "{l}: the FIN is not taken");
                assert_eq!(r.recv_cold.early_fin, p.recv_cold.early_fin, "{l}");
                assert!(
                    r.recv.next <= r.recv_cold.early_fin && r.recv_cold.early_fin < r.recv.edge,
                    "{l}: KeptFin after"
                );
                assert_eq!(after.early_len, before.early_len, "{l}: held runs kept");
                let taken = if fill == Fill::Empty { 0 } else { 10 };
                assert_eq!(r.recv.next, p.recv.next + taken, "{l}: RCV.NXT");
                assert_eq!(r.recv.edge, p.recv.edge, "{l}: edge");
                if taken > 0 {
                    assert!(r.ack_owed, "{l}: ACK owed");
                }
                assert_eq!(
                    (r.send.una, r.send.next, r.send.max),
                    (p.send.una, p.send.next, p.send.max),
                    "{l}: send side"
                );
                assert_eq!(r.congestion, p.congestion, "{l}: no reaction");
                assert!(r.has_rx_ack_window, "{l}");
                if fill == Fill::ShortUrg {
                    let up = p.recv.next + 5;
                    assert_eq!(r.recv.urgent, up.max(p.recv.urgent), "{l}: RCV.UP");
                    assert!(after.reports.urgent, "{l}: urgent report");
                } else {
                    assert_eq!(r.recv.urgent, p.recv.urgent, "{l}: RCV.UP kept");
                    assert_eq!(
                        (after.reports.urgent, after.reports.pending),
                        (before.reports.urgent, before.reports.pending),
                        "{l}: reports kept"
                    );
                }
                assert_eq!(seq_of(&last), wire(p.recv.next), "{l}: at RCV.NXT");
            }
        }
    }
}
