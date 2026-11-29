//! Witnesses for the sorried lemmas of `rebuild/scaffold-quiet-b2`
//! (`DataQuietGoLeafResidual.other_go`, arm B2: an ESTABLISHED row holding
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
//! sorry -> test:
//! * `TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`:
//!   `text_stage_joins_retained_fin_every_ack_class`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.est_adv_kept_join_reaction_ok`:
//!   `kept_join_reaction_is_the_ack_stage_reaction`
//! * `TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk`:
//!   `kept_join_row_is_close_wait_with_reports_kept`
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

struct Case {
    o: Opts,
    fin: FinKind,
    class: AckClass,
    fill: Fill,
}

/// Drives one case up to the last segment; `twin` takes its header alone.
/// Returns (A, B, B before the last segment, the octets A sent).
fn drive(k: &Case, twin: bool) -> (Host, Host, Snap, Vec<u8>) {
    let (mut a, mut b) = pair(k.o, 4242);
    let b0 = b.rows[0].receive_queue();
    b.rows[0].consume(b0);
    if k.class != AckClass::SameIdle {
        assert_eq!(b.rows[0].send(&[3; 100]).unwrap(), 100);
        let lost = drain(&mut b, 2);
        assert!(!lost.is_empty(), "B's text, lost on the way");
    }
    let una0 = b.rows[0].incarnation.send.una;
    let mut out = vec![0u8; 1600];
    let mut segs = Vec::new();
    let mut sent = Vec::new();
    for (i, v) in [7u8, 8, 9].into_iter().enumerate() {
        a.rows[0].send(&[v; 20]).unwrap();
        sent.extend_from_slice(&[v; 20]);
        if i < 2 || k.fin == FinKind::Bare {
            let (n, _) = a.pull(&mut out, 2).unwrap();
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
    };
    let first = with_ack(&A_TO_B, &first, wire(first_ack));
    let before = snap(&b);
    let last = if twin { bare(&A_TO_B, &first) } else { first };
    let _ = b.take(&A_TO_B, &last, Syns::Taken, 4);
    (a, b, before, sent)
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
                    });
                }
            }
        }
    }
    v
}

fn label(k: &Case) -> String {
    format!("{:?} {:?} {:?} {:?}", k.o, k.fin, k.class, k.fill)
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
