//! Witnesses for the sorried lemmas of `rebuild/scaffold-close-go`
//! (`TcpLayerTopCloseArriveClosingGoInputs`: `CloseGoInputs` by ACK class on
//! a CLOSING or LAST-ACK row). Row A is the row under test. It is warmed by
//! a bulk transfer, then sends eight full segments and its FIN, none of them
//! seen by B, and
//!
//! * CLOSING: B closes before it hears anything; A takes B's FIN;
//! * LAST-ACK: B closed first; A took B's FIN (CLOSE-WAIT), then sent the
//!   eight segments and closed.
//!
//! B's answers are made by hand at A's RCV.NXT (with a timestamp when
//! Timestamps are agreed), with the window A last took, so an ACK of nothing
//! new is a duplicate. Every case runs under the 16 option sets (Timestamps,
//! ECN, SACK on/off, Reno or CUBIC on A) unless it needs one setting.
//!
//! sorry -> test:
//! * `close_go_karn_covered`: `karn_marker_cleared_only_when_covered`
//! * `classA_reaction`: `class_a_reaction_no_cut_no_recovery_bounded_growth`
//! * `classA_cong`: `class_a_cong_sync_row_facts`
//! * `classA_ecn`: `class_a_ecn_sync_row_facts`
//! * `classE_reaction`, `classE_cong`: `class_e_same_ack_keeps_congestion_values`
//! * `classE_ecn`: `class_e_f_ecn_sync_row_facts`
//! * `classF_reaction`, `classF_cong`: `class_f_old_ack_keeps_congestion_values`
//! * `classF_ecn`: `class_e_f_ecn_sync_row_facts`
//! * `classS_out`: `class_s_ack_of_our_syn_in_closing`
//! * `classB_out`: `class_b_ack_in_fast_recovery`
//! * `classC_out`: `class_c_advancing_ack_with_sack_entry`
//! * `classE3_out` (third duplicate): `class_e3_third_duplicate_loss_reaction`
//! * `classE3_sack_out`: `class_e3_sack_entry_on_a_same_ack`
//! * `classD_out`: `class_d_ece_cut`, `class_d_ece_cut_at_one_smss_holds_the_timer`
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, Stamps, State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};
use witness_common::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Close {
    Closing,
    LastAck,
}

const CLOSES: [Close; 2] = [Close::Closing, Close::LastAck];

/// The 16 option sets with CUBIC on the row under test (A).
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

/// A and B established with `o`, A's congestion window opened by a bulk
/// transfer.
fn warm(o: Opts) -> (Host, Host, u64) {
    let (mut a, mut b) = pair(o, 1000);
    let data = vec![1u8; 40000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += a.rows[0].send(&data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].receive_queue();
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    (a, b, t)
}

/// A in `which` with `segs` full segments and its FIN outstanding, none seen
/// by B. Returns A's unseen segments.
fn closed(o: Opts, which: Close, segs: usize) -> (Host, Host, Vec<Vec<u8>>, u64) {
    let (mut a, mut b, t) = warm(o);
    let mss = a.rows[0].incarnation.congestion.mss as usize;
    let data = vec![5u8; segs * mss];
    let from_a = match which {
        Close::Closing => {
            assert_eq!(a.rows[0].send(&data).unwrap(), data.len());
            a.rows[0].close().unwrap();
            let from_a = drain(&mut a, t);
            b.rows[0].close().unwrap();
            for s in drain(&mut b, t) {
                let _ = a.take(&B_TO_A, &s, Syns::Taken, t);
            }
            from_a
        }
        Close::LastAck => {
            b.rows[0].close().unwrap();
            settle(&mut a, &mut b, t);
            assert_eq!(a.rows[0].incarnation.state, State::CloseWait);
            assert_eq!(a.rows[0].send(&data).unwrap(), data.len());
            a.rows[0].close().unwrap();
            drain(&mut a, t)
        }
    };
    let r = &a.rows[0].incarnation;
    let want = match which {
        Close::Closing => State::Closing,
        Close::LastAck => State::LastAck,
    };
    assert_eq!(r.state, want);
    assert!(r.recv.fin);
    assert!(r.send.iss < r.send.una && r.send.una < r.send.max);
    assert_eq!(r.send.max - r.send.una, (segs * mss) as u64 + 1);
    assert_eq!(r.congestion.recovery, Recovery::None);
    (a, b, from_a, t)
}

/// B's answer to A: SEQ = A's RCV.NXT, ACK `ack`, `flags`, the window A last
/// took, SACK blocks `sack`, a timestamp echoing A's clock when agreed.
fn to_a(a: &Host, ack: u64, flags: u8, sack: &[(u64, u64)]) -> Vec<u8> {
    to_a_window(
        a,
        ack,
        flags,
        sack,
        a.rows[0].incarnation.last_rx_ack_window,
    )
}

fn to_a_window(a: &Host, ack: u64, flags: u8, sack: &[(u64, u64)], window: u16) -> Vec<u8> {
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
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn ack_a(a: &mut Host, ack: u64, flags: u8, sack: &[(u64, u64)], t: u64) {
    let seg = to_a(a, ack, flags, sack);
    give(a, &seg, t);
}

fn give(a: &mut Host, seg: &[u8], t: u64) {
    let _ = a.take(&B_TO_A, seg, Syns::Taken, t);
}

fn state_ok(which: Close, before: &Snap, after: &Snap, l: &str) {
    let acked_all = after.inc.send.una == before.inc.send.max;
    match (which, acked_all) {
        (Close::Closing, true) => assert_eq!(after.inc.state, State::TimeWait, "{l}"),
        (Close::Closing, false) => assert_eq!(after.inc.state, State::Closing, "{l}"),
        (Close::LastAck, false) => assert_eq!(after.inc.state, State::LastAck, "{l}"),
        (Close::LastAck, true) => unreachable!("not a go step"),
    }
}

/// The advancing ACKs of class A: inside the first segment, one segment, all
/// the text but not the FIN, and (CLOSING only) everything, FIN included.
fn class_a_acks(a: &Host, which: Close) -> Vec<u64> {
    let r = &a.rows[0].incarnation;
    let mss = r.congestion.mss;
    let mut v = vec![r.send.una + 1, r.send.una + mss, r.send.max - 1];
    if which == Close::Closing {
        v.push(r.send.max);
    }
    v
}

/// `close_go_karn_covered`: Timestamps off, an advancing ACK on a CLOSING
/// or LAST-ACK row that leaves the Karn marker inactive had it at or below
/// the ACK; an ACK below the marker keeps it. Both arms are reached.
#[test]
fn karn_marker_cleared_only_when_covered() {
    for o in row_opts().into_iter().filter(|o| !o.ts) {
        for which in CLOSES {
            let (a0, _, _, _) = closed(o, which, 8);
            let r0 = &a0.rows[0].incarnation;
            assert!(r0.karn.active, "{o:?} {which:?}: a segment is timed");
            let (mut kept, mut cleared) = (0, 0);
            let mss = r0.congestion.mss;
            let top = if which == Close::Closing {
                r0.send.max
            } else {
                r0.send.max - 1
            };
            let mut acks: Vec<u64> = (1..=8).map(|k| r0.send.una + k * mss).collect();
            acks.extend([r0.send.una + 1, r0.karn.seq, r0.karn.seq + 1, top]);
            for ack in acks.into_iter().filter(|&x| x <= top && x > r0.send.una) {
                let (mut a, _, _, t) = closed(o, which, 8);
                let before = snap(&a);
                ack_a(&mut a, ack, F_ACK, &[], t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} ack +{}", ack - before.inc.send.una);
                assert_eq!(after.inc.send.una, ack, "{l}");
                assert_eq!(after.inc.agreed.stamps, Stamps::Off);
                if before.inc.karn.active && !after.inc.karn.active {
                    assert!(before.inc.karn.seq <= ack, "{l}: cleared below the marker");
                    cleared += 1;
                } else {
                    kept += 1;
                }
            }
            assert!(kept > 0 && cleared > 0, "{o:?} {which:?}: both arms");
        }
    }
}

/// `classA_reaction`: an advancing ACK outside fast recovery with no SACK
/// entry and no ECN-Echo cut records the congestion values the row holds
/// after it, with no cut (emitCwndRed = false): cwnd grows by at most one
/// SMSS, ssthresh is kept, the row stays outside fast recovery.
#[test]
fn class_a_reaction_no_cut_no_recovery_bounded_growth() {
    let mut n = 0;
    for o in row_opts() {
        for which in CLOSES {
            let (a0, _, _, _) = closed(o, which, 8);
            for ack in class_a_acks(&a0, which) {
                let (mut a, _, _, t) = closed(o, which, 8);
                let before = snap(&a);
                ack_a(&mut a, ack, F_ACK, &[], t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} ack +{}", ack - before.inc.send.una);
                let (g0, g) = (before.inc.congestion, after.inc.congestion);
                state_ok(which, &before, &after, &l);
                assert_eq!(after.inc.send.una, ack, "{l}");
                assert_eq!(g.recovery, Recovery::None, "{l}");
                assert!(g.cwnd >= g0.cwnd, "{l}: no cut");
                assert!(g.cwnd <= g0.cwnd + g0.mss, "{l}: at most one SMSS");
                assert_eq!(g.ssthresh, g0.ssthresh, "{l}");
                assert_eq!(g.mss, g0.mss, "{l}");
                assert!(!after.inc.ecn.cwr_owed, "{l}: no reduction signalled");
                n += 1;
            }
        }
    }
    assert_eq!(n, 16 * 7);
}

/// The native facts `cong_sync` reads on the processed row (mss bounds,
/// duplicate count, recovery, recovery point, the ACK window record).
fn cong_row_facts(o: &Opts, before: &Snap, after: &Snap, window: u16, dup: bool, l: &str) {
    let r = &after.inc;
    let g = r.congestion;
    assert!(r.agreed.send_mss <= g.mss, "{l}: send_mss <= mss");
    let ts = if o.ts { 12 } else { 0 };
    assert!(g.mss <= 1460 - ts, "{l}: mss <= 1460 - options");
    assert_ne!(g.recovery, Recovery::Fast, "{l}");
    if dup {
        assert_eq!(
            g.duplicate_acks,
            before.inc.congestion.duplicate_acks + 1,
            "{l}: one more duplicate"
        );
    } else if r.send.una > before.inc.send.una {
        assert_eq!(
            g.duplicate_acks, 0,
            "{l}: an advancing ACK clears the count"
        );
    } else {
        assert_eq!(
            g.duplicate_acks, before.inc.congestion.duplicate_acks,
            "{l}: count kept"
        );
    }
    assert!(r.has_rx_ack_window, "{l}");
    assert_eq!(r.last_rx_ack_window, window, "{l}: last ACK window");
    assert!(
        r.send.una <= r.send.max && r.send.max == before.inc.send.max,
        "{l}"
    );
}

/// `classA_cong`: class A's row facts for `cong_sync`.
#[test]
fn class_a_cong_sync_row_facts() {
    for o in row_opts() {
        for which in CLOSES {
            let (a0, _, _, _) = closed(o, which, 8);
            for ack in class_a_acks(&a0, which) {
                let (mut a, _, _, t) = closed(o, which, 8);
                let before = snap(&a);
                let w = before.inc.last_rx_ack_window;
                ack_a(&mut a, ack, F_ACK, &[], t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} ack +{}", ack - before.inc.send.una);
                cong_row_facts(&o, &before, &after, w, false, &l);
            }
        }
    }
}

/// The native facts `ecn_sync` reads (no CE seen, so nothing echoed; no CWR
/// owed without a cut; the reduced window inside SND.MAX), and, with ECN off,
/// the ECN state left alone.
fn ecn_row_facts(o: &Opts, before: &Snap, after: &Snap, l: &str) {
    let (e0, e) = (before.inc.ecn, after.inc.ecn);
    assert_eq!(e.ece_owed, e0.ece_owed, "{l}: no CE seen");
    assert_eq!(e.cwr_owed, e0.cwr_owed, "{l}: no cut");
    assert_eq!(e.reduced_until, e0.reduced_until, "{l}: no cut");
    assert!(e.reduced_until <= after.inc.send.max, "{l}");
    assert_eq!(e.timer_hold, e0.timer_hold, "{l}");
    if !o.ecn {
        assert!(!e.ece_owed && !e.cwr_owed, "{l}: ECN off");
    }
}

/// `classA_ecn`: class A, with and without an ECN-Echo the row already
/// answered (a second ECE in the reduced window is no cut).
#[test]
fn class_a_ecn_sync_row_facts() {
    for o in row_opts() {
        for which in CLOSES {
            let (a0, _, _, _) = closed(o, which, 8);
            for ack in class_a_acks(&a0, which) {
                for echoed in [false, true] {
                    if echoed && !o.ecn {
                        continue;
                    }
                    let (mut a, _, _, t) = closed(o, which, 8);
                    let mut flags = F_ACK;
                    if echoed {
                        // The first ECE (a duplicate, class D) cuts; the advancing
                        // ACK's ECE then falls in the reduced window.
                        let una = a.rows[0].incarnation.send.una;
                        ack_a(&mut a, una, F_ACK | F_ECE, &[], t);
                        assert!(a.rows[0].incarnation.ecn.cwr_owed);
                        flags |= F_ECE;
                    }
                    let before = snap(&a);
                    ack_a(&mut a, ack, flags, &[], t);
                    let after = snap(&a);
                    let l = format!(
                        "{o:?} {which:?} ack +{} echoed {echoed}",
                        ack - before.inc.send.una
                    );
                    state_ok(which, &before, &after, &l);
                    assert_eq!(
                        after.inc.congestion.ssthresh,
                        before.inc.congestion.ssthresh
                    );
                    assert!(
                        after.inc.congestion.cwnd >= before.inc.congestion.cwnd,
                        "{l}"
                    );
                    ecn_row_facts(&o, &before, &after, &l);
                }
            }
        }
    }
}

/// `classE_reaction` / `classE_cong`: SEG.ACK = SND.UNA outside fast
/// recovery, not the third duplicate (first and second duplicates, and a
/// window update): no congestion record (cwnd, ssthresh, mss kept), no cut,
/// SND.UNA kept, the duplicate count as `cong_sync` reads it.
#[test]
fn class_e_same_ack_keeps_congestion_values() {
    for o in row_opts() {
        for which in CLOSES {
            for variant in 0..3 {
                let (mut a, _, _, t) = closed(o, which, 8);
                let una = a.rows[0].incarnation.send.una;
                let w0 = a.rows[0].incarnation.last_rx_ack_window;
                if variant == 1 {
                    ack_a(&mut a, una, F_ACK, &[], t);
                }
                let before = snap(&a);
                let (seg, w, dup) = if variant == 2 {
                    (to_a_window(&a, una, F_ACK, &[], w0 - 1), w0 - 1, false)
                } else {
                    (to_a(&a, una, F_ACK, &[]), w0, true)
                };
                give(&mut a, &seg, t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} variant {variant}");
                let (g0, g) = (before.inc.congestion, after.inc.congestion);
                state_ok(which, &before, &after, &l);
                assert_eq!(after.inc.send.una, una, "{l}");
                assert_eq!(
                    (g.cwnd, g.ssthresh, g.mss, g.recovery),
                    (g0.cwnd, g0.ssthresh, g0.mss, g0.recovery),
                    "{l}: no congestion record"
                );
                cong_row_facts(&o, &before, &after, w, dup, &l);
            }
        }
    }
}

/// `classF_reaction` / `classF_cong`: SEG.ACK < SND.UNA (1, 100 and one
/// SMSS back; the window as before or changed): nothing of the congestion
/// state moves, SND.UNA kept; the row records the processed ACK's window
/// (`cong_sync`'s last ACK window clause).
#[test]
fn class_f_old_ack_keeps_congestion_values() {
    for o in row_opts() {
        for which in CLOSES {
            for back in [1u64, 100, 1460] {
                for dw in [0u16, 1] {
                    let (mut a, _, _, t) = closed(o, which, 8);
                    let before = snap(&a);
                    let una = before.inc.send.una;
                    let w = before.inc.last_rx_ack_window - dw;
                    let seg = to_a_window(&a, una - back, F_ACK, &[], w);
                    give(&mut a, &seg, t);
                    let after = snap(&a);
                    let l = format!("{o:?} {which:?} back {back} dw {dw}");
                    state_ok(which, &before, &after, &l);
                    assert_eq!(after.inc.send.una, una, "{l}");
                    assert_eq!(after.inc.congestion, before.inc.congestion, "{l}");
                    cong_row_facts(&o, &before, &after, w, false, &l);
                }
            }
        }
    }
}

/// `classE_ecn` / `classF_ecn`: the ECN row facts for the same-ACK and
/// old-ACK classes, with and without an already-answered ECE.
#[test]
fn class_e_f_ecn_sync_row_facts() {
    for o in row_opts() {
        for which in CLOSES {
            for back in [0u64, 100] {
                for echoed in [false, true] {
                    if echoed && !o.ecn {
                        continue;
                    }
                    let (mut a, _, _, t) = closed(o, which, 8);
                    let una = a.rows[0].incarnation.send.una;
                    let mut flags = F_ACK;
                    if echoed {
                        ack_a(&mut a, una, F_ACK | F_ECE, &[], t);
                        flags |= F_ECE;
                    }
                    let before = snap(&a);
                    ack_a(&mut a, una - back, flags, &[], t);
                    let after = snap(&a);
                    let l = format!("{o:?} {which:?} back {back} echoed {echoed}");
                    state_ok(which, &before, &after, &l);
                    assert_eq!(
                        after.inc.congestion.cwnd, before.inc.congestion.cwnd,
                        "{l}: no second cut"
                    );
                    ecn_row_facts(&o, &before, &after, &l);
                }
            }
        }
    }
}

/// Class E3 and the entry into fast recovery it shares with class B:
/// three duplicates. Returns A after the third.
fn third_duplicate(a: &mut Host, t: u64) {
    let una = a.rows[0].incarnation.send.una;
    for k in 0..3 {
        assert_ne!(
            a.rows[0].incarnation.congestion.recovery,
            Recovery::Fast,
            "dup {k}"
        );
        ack_a(a, una, F_ACK, &[], t);
    }
}

/// `classE3_out`: the third duplicate enters fast recovery in CLOSING and
/// LAST-ACK: ssthresh cut to the loss threshold (Reno: max(FlightSize/2,
/// 2 SMSS); CUBIC: below the old cwnd), the row CLOSING/LAST-ACK, SND.UNA
/// kept, and the loss reaction (the segment at SND.UNA) goes at once.
#[test]
fn class_e3_third_duplicate_loss_reaction() {
    for o in row_opts() {
        for which in CLOSES {
            let (mut a, _, _, t) = closed(o, which, 8);
            let before = snap(&a);
            third_duplicate(&mut a, t);
            let after = snap(&a);
            let l = format!("{o:?} {which:?}");
            let (g0, g) = (before.inc.congestion, after.inc.congestion);
            state_ok(which, &before, &after, &l);
            assert_eq!(g.recovery, Recovery::Fast, "{l}");
            assert_eq!(after.inc.send.una, before.inc.send.una, "{l}");
            let flight = before.inc.send.max - before.inc.send.una;
            if !o.cubic_a {
                assert_eq!(
                    g.ssthresh,
                    (flight / 2).max(2 * g0.mss),
                    "{l}: RFC 5681 (4)"
                );
            } else {
                assert!(g.ssthresh < g0.cwnd, "{l}: CUBIC beta cut");
            }
            assert!(
                g.cwnd <= g.ssthresh + 3 * g0.mss,
                "{l}: RFC 5681 / 6675 window"
            );
            let out = drain(&mut a, t);
            assert!(
                out.iter()
                    .any(|s| seq_of(s) == wire(before.inc.send.una) && text_len(s) > 0),
                "{l}: the segment at SND.UNA goes again"
            );
        }
    }
}

/// `classE3_sack_out`: SACK on, a first duplicate ACK at SND.UNA (no third
/// duplicate: the count before it is 0) whose SACK block covers every segment
/// but the first. The scoreboard marks SND.UNA lost (RFC 6675 section 5), so
/// the row enters fast recovery in CLOSING or LAST-ACK: SND.UNA kept, the
/// duplicate count below three, ssthresh cut below the old cwnd, cwnd at most
/// ssthresh, and the segment at SND.UNA goes again.
#[test]
fn class_e3_sack_entry_on_a_same_ack() {
    for o in row_opts().into_iter().filter(|o| o.sack) {
        for which in CLOSES {
            let (mut a, _, _, t) = closed(o, which, 8);
            let before = snap(&a);
            let r = &before.inc;
            assert_eq!(r.congestion.duplicate_acks, 0);
            let mss = r.congestion.mss;
            let blocks = [(r.send.una + mss, r.send.max - 1)];
            ack_a(&mut a, r.send.una, F_ACK, &blocks, t);
            let after = snap(&a);
            let l = format!("{o:?} {which:?}");
            let (g0, g) = (before.inc.congestion, after.inc.congestion);
            state_ok(which, &before, &after, &l);
            assert_eq!(after.inc.send.una, before.inc.send.una, "{l}");
            assert_eq!(g.recovery, Recovery::Fast, "{l}: SACK entry");
            assert!(g.duplicate_acks < 3, "{l}: not the third duplicate");
            assert!(g.ssthresh < g0.cwnd, "{l}: ssthresh cut");
            assert!(g.cwnd <= g.ssthresh, "{l}: cwnd at most ssthresh");
            let out = drain(&mut a, t);
            assert!(
                out.iter()
                    .any(|s| seq_of(s) == wire(before.inc.send.una) && text_len(s) > 0),
                "{l}: the segment at SND.UNA goes again"
            );
        }
    }
}

/// `classB_out`: an ACK while in fast recovery (entered by three
/// duplicates): a further duplicate, a partial ACK, an ACK of all the text,
/// and (CLOSING) of everything. The row stays CLOSING/LAST-ACK (TIME-WAIT
/// on the ACK of the FIN in CLOSING), ssthresh is kept, cwnd grows by at most
/// one SMSS, and an ACK past the recovery point leaves recovery.
#[test]
fn class_b_ack_in_fast_recovery() {
    for o in row_opts() {
        for which in CLOSES {
            for variant in 0..4 {
                if variant == 3 && which == Close::LastAck {
                    continue;
                }
                let (mut a, _, _, t) = closed(o, which, 8);
                third_duplicate(&mut a, t);
                let _ = drain(&mut a, t);
                let before = snap(&a);
                assert_eq!(before.inc.congestion.recovery, Recovery::Fast);
                let r = &before.inc;
                let mss = r.congestion.mss;
                let ack = match variant {
                    0 => r.send.una,
                    1 => r.send.una + mss,
                    2 => r.send.max - 1,
                    _ => r.send.max,
                };
                ack_a(&mut a, ack, F_ACK, &[], t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} variant {variant}");
                let (g0, g) = (before.inc.congestion, after.inc.congestion);
                state_ok(which, &before, &after, &l);
                assert_eq!(after.inc.send.una, ack, "{l}");
                assert_eq!(g.ssthresh, g0.ssthresh, "{l}: ssthresh kept in recovery");
                assert!(g.cwnd <= g0.cwnd + g0.mss, "{l}: at most one SMSS");
                if ack > g0.recover {
                    assert_eq!(g.recovery, Recovery::None, "{l}: full ACK leaves recovery");
                    assert!(g.cwnd <= g.ssthresh + g.mss, "{l}: window deflated");
                } else {
                    assert_eq!(g.recovery, Recovery::Fast, "{l}: still in recovery");
                }
            }
        }
    }
}

/// `classC_out`: SACK on, an advancing ACK whose SACK blocks show the rest
/// of the flight above a hole enters fast recovery (RFC 6675): the row stays
/// CLOSING/LAST-ACK, SND.UNA moves to the ACK, ssthresh is cut, the hole goes
/// at once.
#[test]
fn class_c_advancing_ack_with_sack_entry() {
    for o in row_opts().into_iter().filter(|o| o.sack) {
        for which in CLOSES {
            let (mut a, _, _, t) = closed(o, which, 8);
            let before = snap(&a);
            let r = &before.inc;
            let mss = r.congestion.mss;
            let ack = r.send.una + mss;
            let blocks = [(r.send.una + 2 * mss, r.send.max - 1)];
            ack_a(&mut a, ack, F_ACK, &blocks, t);
            let after = snap(&a);
            let l = format!("{o:?} {which:?}");
            state_ok(which, &before, &after, &l);
            assert_eq!(after.inc.send.una, ack, "{l}");
            assert_eq!(
                after.inc.congestion.recovery,
                Recovery::Fast,
                "{l}: SACK entry"
            );
            assert!(
                after.inc.congestion.ssthresh < before.inc.congestion.cwnd,
                "{l}: ssthresh cut"
            );
            let out = drain(&mut a, t);
            assert!(
                out.iter()
                    .any(|s| seq_of(s) == wire(ack) && text_len(s) > 0),
                "{l}: the hole goes again"
            );
        }
    }
}

/// `classD_out`: ECN on, an ACK carrying ECN-Echo outside a reduced window
/// (advancing or not) cuts once: ssthresh to the loss threshold (Reno) or
/// CUBIC's, cwnd to ssthresh, CWR owed, the reduced window to the data end
/// (SND.MAX - 1 with the FIN sent); the row stays outside fast recovery.
#[test]
fn class_d_ece_cut() {
    for o in row_opts().into_iter().filter(|o| o.ecn) {
        for which in CLOSES {
            for advancing in [false, true] {
                let (mut a, _, _, t) = closed(o, which, 8);
                let before = snap(&a);
                let r = &before.inc;
                let ack = if advancing {
                    r.send.una + r.congestion.mss
                } else {
                    r.send.una
                };
                ack_a(&mut a, ack, F_ACK | F_ECE, &[], t);
                let after = snap(&a);
                let l = format!("{o:?} {which:?} advancing {advancing}");
                let (g0, g) = (before.inc.congestion, after.inc.congestion);
                state_ok(which, &before, &after, &l);
                assert_ne!(g.recovery, Recovery::Fast, "{l}");
                assert!(after.inc.ecn.cwr_owed, "{l}: CWR owed");
                assert_eq!(after.inc.ecn.reduced_until, before.inc.send.max - 1, "{l}");
                assert!(g.cwnd < g0.cwnd, "{l}: strict cut (emitCwndRed arm (a))");
                assert!(g.ssthresh <= g0.ssthresh, "{l}");
                if !o.cubic_a {
                    let flight = before.inc.send.max - before.inc.send.una;
                    assert_eq!(g.ssthresh, (flight / 2).max(2 * g0.mss).min(g0.ssthresh));
                }
                // A second ECE in the same window: no further cut.
                let mid = snap(&a);
                ack_a(&mut a, after.inc.send.una, F_ACK | F_ECE, &[], t);
                let again = snap(&a);
                assert_eq!(
                    again.inc.congestion.ssthresh, mid.inc.congestion.ssthresh,
                    "{l}"
                );
                assert!(again.inc.congestion.cwnd >= mid.inc.congestion.cwnd, "{l}");
            }
        }
    }
}

/// A CLOSING row with cwnd = one SMSS outside a reduced window: A's first
/// SYN is lost, so its initial window is one segment (RFC 5681 3.1); A sends
/// one segment and closes, B closes, A takes B's FIN. Returns (A, B, t).
fn closing_one_smss(o: Opts) -> (Host, Host, u64) {
    let mut a = made(o.bytes, 77);
    let mut b = made(o.bytes, 78);
    b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
    b.rows[0].set_timestamps(o.ts);
    b.rows[0].set_ecn(o.ecn);
    let ends = fictionet_layer_tcp::Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(o.ts);
    a.rows[0].set_ecn(o.ecn);
    if o.cubic_a {
        a.rows[0].set_congestion_control(fictionet_layer_tcp::Algorithm::Cubic);
    }
    let lost = drain(&mut a, 1);
    assert_eq!(lost.len(), 1, "the first SYN, lost");
    let at = a.rows[0].incarnation.timers.retransmit;
    settle_with(&mut a, &mut b, at, o.sack);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    let mss = a.rows[0].incarnation.congestion.mss;
    assert_eq!(
        a.rows[0].incarnation.congestion.cwnd, mss,
        "one-segment initial window"
    );
    let t = at + 1;
    a.rows[0].set_nagle(false);
    assert_eq!(
        a.rows[0].send(&vec![6u8; mss as usize]).unwrap(),
        mss as usize
    );
    a.rows[0].close().unwrap();
    let _ = drain(&mut a, t);
    b.rows[0].close().unwrap();
    for s in drain(&mut b, t) {
        give(&mut a, &s, t);
    }
    assert_eq!(a.rows[0].incarnation.state, State::Closing);
    (a, b, t)
}

/// `classD_out`, the cwnd <= SMSS arm (reverse ECN's cut-arm case,
/// `eceCut -> reducedThisWindow = false`): a CLOSING row with cwnd = one SMSS
/// outside a reduced window takes an ECE (same or advancing ACK): the cut
/// happens (CWR owed), the retransmission timer is held (RFC 3168 6.1.2):
/// timer_hold set, the timer at least now + RTO, cwnd not below one SMSS.
/// After a retransmission timeout in CLOSING the reduced window covers
/// SND.MAX, so an ECE there is no cut (class A/E, not D).
#[test]
fn class_d_ece_cut_at_one_smss_holds_the_timer() {
    let mut n = 0;
    for o in row_opts().into_iter().filter(|o| o.ecn) {
        for advancing in [false, true] {
            let (mut a, _, t) = closing_one_smss(o);
            let before = snap(&a);
            let mss = before.inc.congestion.mss;
            assert_eq!(before.inc.congestion.cwnd, mss);
            assert!(
                before.inc.ecn.reduced_until <= before.inc.send.una,
                "outside a reduced window"
            );
            let ack = if advancing {
                before.inc.send.una + 1
            } else {
                before.inc.send.una
            };
            let now = t + 1;
            ack_a(&mut a, ack, F_ACK | F_ECE, &[], now);
            let after = snap(&a);
            let l = format!("{o:?} advancing {advancing}");
            assert_eq!(after.inc.state, State::Closing, "{l}");
            assert!(
                after.inc.ecn.cwr_owed && !before.inc.ecn.cwr_owed,
                "{l}: the cut arm"
            );
            assert!(after.inc.ecn.timer_hold, "{l}: timer held");
            assert!(
                after.inc.timers.retransmit >= now + after.rto as u64,
                "{l}: timer at least now + RTO"
            );
            assert!(after.inc.congestion.cwnd >= mss, "{l}");
            assert_ne!(after.inc.congestion.recovery, Recovery::Fast, "{l}");
            n += 1;
        }
        for which in CLOSES {
            let (mut a, _, _, _) = closed(o, which, 8);
            let rto_at = a.rows[0].incarnation.timers.retransmit;
            let _ = drain(&mut a, rto_at);
            let before = snap(&a);
            assert_eq!(
                before.inc.congestion.cwnd, before.inc.congestion.mss,
                "loss window"
            );
            assert_eq!(before.inc.ecn.reduced_until, before.inc.send.max);
            let ack = before.inc.send.una + before.inc.congestion.mss;
            ack_a(&mut a, ack, F_ACK | F_ECE, &[], rto_at + 1);
            let after = snap(&a);
            let l = format!("{o:?} {which:?} after RTO");
            state_ok(which, &before, &after, &l);
            assert_eq!(
                after.inc.ecn.reduced_until, before.inc.ecn.reduced_until,
                "{l}: no cut"
            );
            assert_eq!(
                after.inc.congestion.ssthresh, before.inc.congestion.ssthresh,
                "{l}"
            );
            assert!(
                after.inc.congestion.cwnd >= before.inc.congestion.cwnd,
                "{l}"
            );
        }
    }
    assert_eq!(n, 8 * 2);
}

/// `classS_out`: SND.UNA = ISS in CLOSING (CLOSE in SYN-RECEIVED, the peer's
/// FIN acknowledging only ISS), before and after the retransmission timeout:
/// an ACK of nothing (ISS), of the SYN (ISS + 1) and of SYN and FIN (ISS + 2,
/// TIME-WAIT). The window starts at most at the RFC 5681 initial window, no
/// fast recovery, and the RTT is sampled only from a segment not sent twice
/// (Karn).
#[test]
fn class_s_ack_of_our_syn_in_closing() {
    use fictionet_core::Address;
    use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
    const IRS: u32 = 7000;
    for after_rto in [false, true] {
        for k in 0..3u64 {
            let mut b = made(4096, 9);
            let mut out = [0u8; 0];
            let name = match b.host_call(
                0,
                TcpHostCall::OpenPassive {
                    row: 0,
                    local_port: 80,
                    bound: TcpBound::Any,
                },
                &[],
                &mut out,
            ) {
                TcpHostAnswer::Named(n) => n,
                other => panic!("{other:?}"),
            };
            let _ = Address::V4([0; 4]);
            let mk = |seq: u32, ack: u32, flags: u8| {
                let o = Outgoing {
                    source_port: 10000,
                    destination_port: 80,
                    sequence: seq,
                    acknowledgment: ack,
                    flags,
                    window: 65535,
                    urgent: 0,
                    options: Summary::absent(),
                };
                let h = segment::encode(&A_TO_B, &o, &[]).expect("fits");
                h.bytes[..h.len as usize].to_vec()
            };
            let _ = b.take(&A_TO_B, &mk(IRS, 0, F_SYN), Syns::Taken, 0);
            let _ = drain(&mut b, 0);
            let iss = b.rows[0].incarnation.send.iss;
            let _ = b.host_call(
                10,
                TcpHostCall::Close {
                    name: TcpName {
                        row: name.row,
                        generation: name.generation,
                    },
                },
                &[],
                &mut out,
            );
            let _ = drain(&mut b, 10);
            let _ = b.take(
                &A_TO_B,
                &mk(IRS + 1, wire(iss), F_FIN | F_ACK),
                Syns::Taken,
                20,
            );
            let _ = drain(&mut b, 20);
            assert_eq!(b.rows[0].incarnation.state, State::Closing);
            assert_eq!(b.rows[0].incarnation.send.una, iss);
            let mut now = 30;
            if after_rto {
                now = b.rows[0].incarnation.timers.retransmit;
                let _ = drain(&mut b, now);
                now += 5;
            }
            let before = snap(&b);
            let _ = b.take(
                &A_TO_B,
                &mk(IRS + 2, wire(iss + k), F_ACK),
                Syns::Taken,
                now,
            );
            let after = snap(&b);
            let l = format!("after_rto {after_rto} ack ISS+{k}");
            let want = match k {
                2 => State::TimeWait,
                _ => State::Closing,
            };
            assert_eq!(after.inc.state, want, "{l}");
            assert_eq!(after.inc.send.una, iss + k, "{l}");
            let g = after.inc.congestion;
            // After the timeout the row is in RTO recovery (RFC 6582 recover).
            assert_ne!(g.recovery, Recovery::Fast, "{l}");
            if !after_rto {
                assert_eq!(g.recovery, Recovery::None, "{l}");
            }
            assert_eq!(g.ssthresh, before.inc.congestion.ssthresh, "{l}");
            let iw = (4 * g.mss).min((2 * g.mss).max(4380));
            assert!(
                g.cwnd >= g.mss && g.cwnd <= iw,
                "{l}: initial window {}",
                g.cwnd
            );
            if after_rto && k > 0 {
                assert_eq!(after.srtt, before.srtt, "{l}: Karn, no sample");
            }
        }
    }
}
