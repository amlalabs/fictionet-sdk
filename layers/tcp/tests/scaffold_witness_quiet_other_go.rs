//! Witnesses for the sorried lemmas of `rebuild/scaffold-quiet-other-go`
//! (`DataQuietGoLeafResidual.other_go`, the arms where an ESTABLISHED row
//! holding the peer's FIN above RCV.NXT (`KeptFin`) takes in-order text that
//! reaches the FIN's backing run, on a quiet ACK (SEG.ACK at or below
//! SND.UNA, arms B2b and B2c) or with URG set; RFC 9293 section 3.10.7.4,
//! fifth, sixth and eighth checks).
//!
//! B is the row under test. B first sends 100 octets that A never sees, so
//! B has data outstanding; in the fast-recovery cases B then sends three more
//! segments that A takes, and A's three duplicate ACKs put B in fast
//! recovery. A then sends three segments and its FIN; B takes all but the
//! first (the FIN is kept), then the first, whose ACK number is rewritten to
//! pick the ACK class (and, for URG, whose URG bit and pointer are set). A
//! twin run, identical up to the last step, takes the first segment's header
//! alone: it is the row the ACK stage alone leaves.
//!
//! sorry -> test:
//! * `TcpLayerTopDataArriveOtherGoKeptQuiet.kept_quiet_reaction_step`:
//!   `kept_quiet_reaction_is_the_quiet_reaction`
//! * `TcpLayerTopDataArriveOtherGoKeptQuiet.peerFin_est_kept_quiet_procRowOk`:
//!   `kept_quiet_row_is_close_wait_with_reports_kept`
//! * `TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinUrg`:
//!   `kept_urg_join_reports_urgent_and_closes`
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, State, Syns, wire};
use witness_common::*;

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

impl AckClass {
    fn quiet(self) -> bool {
        matches!(self, Self::Same | Self::SameIdle | Self::Old)
    }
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
}

#[derive(Clone, Copy, Debug)]
struct Case {
    o: Opts,
    fin: FinKind,
    class: AckClass,
    fill: Fill,
    /// B is in fast recovery when the first segment arrives (class Same).
    fast: bool,
    /// The first segment carries URG with this pointer.
    urg: Option<u16>,
}

/// Drives one case up to the last segment; `twin` takes its header alone.
/// Returns (A, B, B before the last segment, the octets A sent).
fn drive(k: &Case, twin: bool) -> (Host, Host, Snap, Vec<u8>) {
    let (mut a, mut b) = pair(k.o, 4343);
    let b0 = b.rows[0].receive_queue();
    b.rows[0].consume(b0);
    if k.fast {
        // Octets A acknowledges first: SND.UNA past ISS + 1 covers
        // `recover` (RFC 6582 section 3.2 step 2).
        assert_eq!(b.rows[0].send(&[2; 10]).unwrap(), 10);
        settle(&mut a, &mut b, 1);
        let a0 = a.rows[0].receive_queue();
        a.rows[0].consume(a0);
    }
    if k.class != AckClass::SameIdle {
        assert_eq!(b.rows[0].send(&[3; 100]).unwrap(), 100);
        let lost = drain(&mut b, 2);
        assert!(!lost.is_empty(), "B's text, lost on the way");
    }
    if k.fast {
        // One more segment A takes out of order; its duplicate ACK, taken
        // three times, starts fast recovery on B.
        assert_eq!(b.rows[0].send(&[4; 100]).unwrap(), 100);
        let mut dups = Vec::new();
        for s in drain(&mut b, 2) {
            let _ = a.take(&B_TO_A, &s, Syns::Taken, 2);
            dups.extend(drain(&mut a, 2));
        }
        assert_eq!(dups.len(), 1, "A's duplicate ACK");
        for _ in 0..4 {
            let _ = b.take(&A_TO_B, &dups[0], Syns::Taken, 3);
        }
        assert_eq!(
            b.rows[0].incarnation.congestion.recovery,
            Recovery::Fast,
            "B in fast recovery"
        );
    }
    let una0 = b.rows[0].incarnation.send.una;
    let mut out = vec![0u8; 1600];
    let mut segs = Vec::new();
    let mut sent = Vec::new();
    for (i, v) in [7u8, 8, 9].into_iter().enumerate() {
        a.rows[0].send(&[v; 20]).unwrap();
        sent.extend_from_slice(&[v; 20]);
        if i < 2 || k.fin == FinKind::Bare {
            let (n, _) = a.pull(&mut out, 5).unwrap();
            segs.push(out[..n].to_vec());
        }
    }
    a.rows[0].close().unwrap();
    segs.extend(drain(&mut a, 5));
    let last = segs.last().unwrap();
    assert_ne!(
        flags_of(last) & F_FIN,
        0,
        "the last segment carries the FIN"
    );
    let (tail_ack, first_ack) = match k.class {
        AckClass::Adv => (una0, una0 + 100),
        AckClass::AdvPartial => (una0, una0 + 50),
        AckClass::Same | AckClass::SameIdle => (una0, una0),
        AckClass::Old => (una0 + 100, una0),
    };
    for s in &segs[1..] {
        let s = with_ack(&A_TO_B, s, wire(tail_ack));
        let _ = b.take(&A_TO_B, &s, Syns::Taken, 6);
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
    };
    let mut first = with_ack(&A_TO_B, &first, wire(first_ack));
    if let Some(p) = k.urg {
        first[18..20].copy_from_slice(&p.to_be_bytes());
        first = with_flags(&A_TO_B, &first, F_URG, 0);
    }
    let before = snap(&b);
    let last = if twin { bare(&A_TO_B, &first) } else { first };
    let _ = b.take(&A_TO_B, &last, Syns::Taken, 7);
    (a, b, before, sent)
}

fn cases(urg: Option<u16>) -> Vec<Case> {
    let mut v = Vec::new();
    for o in Opts::all() {
        for fin in [FinKind::WithText, FinKind::Bare] {
            for class in CLASSES {
                for fill in [Fill::Exact, Fill::Overlap] {
                    for fast in [false, true] {
                        if fast && class != AckClass::Same {
                            continue;
                        }
                        v.push(Case {
                            o,
                            fin,
                            class,
                            fill,
                            fast,
                            urg,
                        });
                    }
                }
            }
        }
    }
    v
}

fn label(k: &Case) -> String {
    format!(
        "{:?} {:?} {:?} {:?} fast {} urg {:?}",
        k.o, k.fin, k.class, k.fill, k.fast, k.urg
    )
}

/// Whether the ACK check kept recovery and the episode's sent count (the
/// twin is the row the ACK stage leaves), the slice's own premise.
fn ack_stage_quiet(before: &Snap, twin: &Snap) -> bool {
    twin.inc.congestion.recovery == before.inc.congestion.recovery
        && twin.inc.send_cold.ep_seg_sent == before.inc.send_cold.ep_seg_sent
}

/// `kept_quiet_reaction_step`: on a quiet ACK (same or old) that keeps
/// recovery and the episode's sent count, the reaction is
/// `quietReaction c c' t false`: outside fast recovery cwnd, ssthresh and
/// `reduced_until` are kept (the empty reaction); in fast recovery the
/// CLOSE-WAIT row's congestion state is the one the ACK check left (the
/// twin's), still fast recovery. The text stage takes the retained FIN.
#[test]
fn kept_quiet_reaction_is_the_quiet_reaction() {
    let mut fast_seen = 0;
    let mut seen = 0;
    for k in cases(None).into_iter().filter(|k| k.class.quiet()) {
        let l = label(&k);
        let (_a, b, before, _) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let after = snap(&b);
        let twin = snap(&tb);
        if !ack_stage_quiet(&before, &twin) {
            continue;
        }
        assert_eq!(after.inc.state, State::CloseWait, "{l}");
        assert_eq!(after.inc.send.una, before.inc.send.una, "{l}: SND.UNA kept");
        let (g0, g, gt) = (
            before.inc.congestion,
            after.inc.congestion,
            twin.inc.congestion,
        );
        // In fast recovery the twin's header alone is a duplicate ACK (no
        // text, the same window), which the real segment is not: it is no
        // ACK-stage stand-in there.
        if !k.fast {
            assert_eq!(
                (g.cwnd, g.ssthresh, g.mss, g.recovery, g.recover),
                (gt.cwnd, gt.ssthresh, gt.mss, gt.recovery, gt.recover),
                "{l}: c'.congestion = the ACK stage's"
            );
        }
        if g0.recovery == Recovery::Fast {
            assert_eq!(g.recovery, Recovery::Fast, "{l}: still fast recovery");
            assert_eq!(g.recover, g0.recover, "{l}");
            fast_seen += 1;
        }
        assert_eq!(
            (g.cwnd, g.ssthresh, after.inc.ecn.reduced_until),
            (g0.cwnd, g0.ssthresh, before.inc.ecn.reduced_until),
            "{l}: the empty reaction"
        );
        seen += 1;
    }
    assert_eq!(seen, 16 * 2 * 4 * 2);
    assert_eq!(fast_seen, 16 * 2 * 2, "fast recovery cases");
}

/// `peerFin_est_kept_quiet_procRowOk`: on a quiet ACK the row after the
/// receive is CLOSE-WAIT, its reports those before, nothing queued early, the
/// ACK owed and the row owing, SND.* and the RTT state kept (no sample), Karn
/// and the send buffer as the ACK stage left them, the octets in order; the
/// peer then sees its FIN acknowledged (FIN-WAIT-2) and a CLOSE from
/// CLOSE-WAIT moves the row to LAST-ACK.
#[test]
fn kept_quiet_row_is_close_wait_with_reports_kept() {
    let mut seen = 0;
    for k in cases(None).into_iter().filter(|k| k.class.quiet()) {
        let l = label(&k);
        let (mut a, mut b, before, sent) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let after = snap(&b);
        let twin = snap(&tb);
        if !ack_stage_quiet(&before, &twin) {
            continue;
        }
        assert_eq!(after.inc.state, State::CloseWait, "{l}");
        assert!(after.inc.recv.fin, "{l}: FIN taken");
        assert_eq!(
            after.inc.recv.next,
            before.inc.recv_cold.early_fin + 1,
            "{l}: RCV.NXT one past the FIN"
        );
        assert_eq!(after.reports, before.reports, "{l}: reports kept");
        assert_eq!(after.early_len, 0, "{l}: no queued position");
        assert!(after.inc.ack_owed && after.owes, "{l}: ACK owed");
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
        assert_eq!(s.una, before.inc.send.una, "{l}: SND.UNA kept");
        assert_eq!(
            (after.rto, after.srtt),
            (before.rto, before.srtt),
            "{l}: no RTT sample"
        );
        assert_eq!(after.inc.karn.active, twin.inc.karn.active, "{l}: Karn");
        assert_eq!(after.inc.karn.seq, twin.inc.karn.seq, "{l}: Karn");
        assert_eq!(after.inc.last_send, twin.inc.last_send, "{l}: last send");
        assert_eq!(after.send_len, twin.send_len, "{l}: send buffer");
        assert_eq!(
            after.inc.timers.retransmit, twin.inc.timers.retransmit,
            "{l}"
        );
        assert_eq!(received(&b), sent, "{l}");
        settle(&mut a, &mut b, 8);
        assert_eq!(a.rows[0].incarnation.state, State::FinWait2, "{l}");
        assert_eq!(b.rows[0].incarnation.state, State::CloseWait, "{l}");
        b.rows[0].close().unwrap();
        settle(&mut a, &mut b, 9);
        // B's CLOSE from CLOSE-WAIT moves it to LAST-ACK; when nothing
        // of B's is missing at A (nothing outstanding, or resent at once in
        // fast recovery) A acknowledges B's FIN and the row closes.
        let st = b.rows[0].incarnation.state;
        assert!(
            st == State::LastAck
                || ((k.fast || k.class == AckClass::SameIdle) && st == State::Closed),
            "{l}: {st:?}"
        );
        seen += 1;
    }
    assert_eq!(seen, 16 * 2 * 4 * 2);
}

/// `otherGoKeptJoinUrg`: with URG set (pointer 5, inside the new text) on
/// every ACK class, the row takes the text and the retained FIN (CLOSE-WAIT,
/// RCV.NXT one past the FIN, the octets in order), RCV.UP is the segment's
/// SEQ + 5 and an urgent report is queued with the urgent octets past the
/// consumed ones; SND.* and the congestion state are the ACK stage's.
#[test]
fn kept_urg_join_reports_urgent_and_closes() {
    let mut seen = 0;
    for k in cases(Some(5)) {
        let l = label(&k);
        let (_a, b, before, sent) = drive(&k, false);
        let (_ta, tb, _, _) = drive(&k, true);
        let after = snap(&b);
        let twin = snap(&tb);
        assert_eq!(after.inc.state, State::CloseWait, "{l}");
        assert!(after.inc.recv.fin, "{l}: FIN taken");
        assert_eq!(
            after.inc.recv.next,
            before.inc.recv_cold.early_fin + 1,
            "{l}: RCV.NXT one past the FIN"
        );
        assert_eq!(after.early_len, 0, "{l}");
        assert_eq!(received(&b), sent, "{l}: octets in order, URG in line");
        assert_eq!(
            after.inc.recv.urgent,
            before.inc.recv.next + 5,
            "{l}: RCV.UP = SEG.SEQ + SEG.UP"
        );
        assert!(
            after.reports.urgent && after.reports.pending,
            "{l}: urgent report"
        );
        assert!(after.reports.urgent_remaining > 0, "{l}");
        assert!(after.inc.recv_cold.urgent_signaled, "{l}");
        assert_eq!(after.reports.close, before.reports.close, "{l}");
        let (s, st) = (after.inc.send, twin.inc.send);
        assert_eq!((s.una, s.max, s.window), (st.una, st.max, st.window), "{l}");
        let (g, gt, g0) = (
            after.inc.congestion,
            twin.inc.congestion,
            before.inc.congestion,
        );
        if k.fast {
            assert_eq!(
                (g.cwnd, g.ssthresh, g.recovery),
                (g0.cwnd, g0.ssthresh, g0.recovery),
                "{l}"
            );
        } else {
            assert_eq!(
                (g.cwnd, g.ssthresh, g.recovery),
                (gt.cwnd, gt.ssthresh, gt.recovery),
                "{l}"
            );
        }
        seen += 1;
    }
    assert_eq!(seen, 16 * 2 * 6 * 2);
}
