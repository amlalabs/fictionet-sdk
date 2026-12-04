//! Witnesses for `go_fw1SynCong` of `rebuild/scaffold-open-go-row-records`
//! (`TcpLayerTopOpenGoRowRecords`) and the lemmas it is built from: a
//! FIN-WAIT-1 row that a CLOSE in SYN-RECEIVED left (SND.UNA = ISS, our SYN
//! and FIN sent) takes an ACK that does not acknowledge our SYN.
//!
//! Row B is passive: A's SYN arrives, B's SYN,ACK is lost, CLOSE sends B's
//! FIN (FIN-WAIT-1), optionally followed by a retransmission timeout. A's
//! arrival acknowledges SND.UNA (= ISS), ISS - 1 or ISS - 50, with or
//! without ECN-Echo, SACK blocks (the FIN octet, and one past SND.MAX), text
//! or a FIN, once or three times. 16 option sets (Timestamps, ECN, SACK,
//! Reno/CUBIC on B).
//!
//! sorry / lemma -> check:
//! * `snd_max_le_iss2` (SND.MAX <= ISS + 2 at FIN-WAIT-1, SND.UNA = ISS):
//!   "snd_max_le_iss2" on the row before each arrival.
//! * `lost_edge_le_una` (SND.MAX <= SND.UNA + 2 -> lost_edge(SMSS) <=
//!   SND.UNA): "lost_edge_le_una" on the twin's scoreboard after the ACK.
//! * `fw1_iss_dup_cong` (the non-advancing ACK on that row: SMSS, no fast
//!   recovery, cwnd not raised, prev_loss_end kept, SND.UNA, SND.NXT kept):
//!   "fw1_iss_dup_cong" on the twin (the header alone: the ACK stage's row).
//! * `go_fw1SynCong` (`Fw1SynCong` of the final row): "go_fw1SynCong".
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Algorithm, Bound, Ecn, Ends, Fin, Recovery, Sack, Stamps, State, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};

fn initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

/// B (passive) in FIN-WAIT-1 with SND.UNA = ISS: A's SYN taken, B's
/// SYN,ACK lost, CLOSE, B's FIN sent; after a retransmission timeout when
/// `rto`. Returns B and the time.
fn fw1_iss(o: Opts, rto: bool) -> (Host, u64) {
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
        let _ = b.take(&A_TO_B, &s, fictionet_layer_tcp::Syns::Taken, 1);
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    // The SYN,ACK is lost.
    let _ = drain(&mut b, 1);
    b.rows[0].close().unwrap();
    let _ = drain(&mut b, 2);
    let mut t = 2;
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::FinWait1, "{o:?}: CLOSE in SYN-RECEIVED");
    assert_eq!(r.send.una, r.send.iss);
    assert!(matches!(r.send.fin, Fin::Sent(_)), "{o:?}: our FIN sent");
    if rto {
        t = r.timers.retransmit;
        let _ = drain(&mut b, t);
        let r = b.rows[0].incarnation;
        assert_eq!(r.state, State::FinWait1);
        assert_eq!(r.congestion.recovery, Recovery::Timeout);
    }
    (b, t)
}

/// A's segment to B at B's RCV.NXT.
fn to_b(b: &Host, ack: u64, flags: u8, sack: &[(u64, u64)], text: &[u8]) -> Vec<u8> {
    let r = &b.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent.wrapping_add(1),
            echo: b.rows[0].tx_tsval(),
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
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &out, text).expect("fits");
    let mut s = header.bytes[..header.len as usize].to_vec();
    s.extend_from_slice(text);
    s
}

#[test]
fn fw1_iss_non_advancing_ack() {
    let mut cases = 0usize;
    let mut final_fw1 = 0usize;
    let mut sacked_cases = 0usize;
    for o in Opts::all() {
        for rto in [false, true] {
            for back in [0u64, 1, 50] {
                for ece in [false, true] {
                    for sk in 0..3usize {
                        for tail in 0..3usize {
                            for times in [1usize, 3] {
                                let (mut b, t) = fw1_iss(o, rto);
                                let (mut tb, _) = fw1_iss(o, rto);
                                let r0 = b.rows[0].incarnation;
                                if ece && !matches!(r0.agreed.ecn, Ecn::On) {
                                    continue;
                                }
                                if sk > 0 && !matches!(r0.agreed.sack, Sack::On) {
                                    continue;
                                }
                                let l = format!(
                                    "{o:?} rto {rto} back {back} ece {ece} sack {sk} tail {tail} x{times}"
                                );
                                assert!(
                                    r0.state == State::FinWait1 && r0.send.una == r0.send.iss,
                                    "{l}: setup"
                                );
                                assert!(r0.send.max <= r0.send.iss + 2, "{l}: snd_max_le_iss2");
                                let una = r0.send.una;
                                let ack = una - back;
                                let blocks: Vec<(u64, u64)> = match sk {
                                    0 => vec![],
                                    1 => vec![(una + 1, una + 2)],
                                    _ => vec![(una + 1, una + 2), (una + 5, una + 9)],
                                };
                                let mut fl = ack_flags(ece);
                                let text: Vec<u8> = if tail == 1 { vec![3u8; 10] } else { vec![] };
                                if tail == 2 {
                                    fl |= F_FIN;
                                }
                                let now = t + 1;
                                for _ in 0..times {
                                    let seg = to_b(&b, ack, fl, &blocks, &text);
                                    let twin = to_b(&tb, ack, fl & !F_FIN, &blocks, &[]);
                                    let _ = b.take(
                                        &A_TO_B,
                                        &seg,
                                        fictionet_layer_tcp::Syns::Taken,
                                        now,
                                    );
                                    let _ = tb.take(
                                        &A_TO_B,
                                        &twin,
                                        fictionet_layer_tcp::Syns::Taken,
                                        now,
                                    );
                                }
                                cases += 1;
                                // The ACK stage's row (the twin).
                                let c2 = tb.rows[0].incarnation;
                                assert!(
                                    c2.state == State::FinWait1
                                        && c2.send.una == r0.send.una
                                        && c2.send.next == r0.send.next
                                        && c2.send.iss == r0.send.iss
                                        && c2.send.max == r0.send.max,
                                    "{l}: fw1_iss_dup_cong (state, SND.UNA, SND.NXT, ISS, SND.MAX)"
                                );
                                assert!(
                                    c2.congestion.mss == r0.congestion.mss
                                        && c2.congestion.recovery != Recovery::Fast
                                        && c2.congestion.cwnd <= r0.congestion.cwnd
                                        && c2.send_cold.prev_loss_end == r0.send_cold.prev_loss_end
                                        && c2.agreed.send_mss == r0.agreed.send_mss,
                                    "{l}: fw1_iss_dup_cong (SMSS, not Fast, cwnd, prev_loss_end)"
                                );
                                if tb.rows[0].sacked.len > 0 {
                                    sacked_cases += 1;
                                }
                                assert!(
                                    tb.rows[0].sacked.lost_edge(c2.congestion.mss) <= c2.send.una,
                                    "{l}: lost_edge_le_una"
                                );
                                // The final row.
                                let r = b.rows[0].incarnation;
                                if r.state == State::FinWait1 && r.send.una == r.send.iss {
                                    final_fw1 += 1;
                                    assert!(
                                        r.congestion.mss == r.agreed.send_mss
                                            && r.congestion.recovery != Recovery::Fast
                                            && r.send_cold.prev_loss_end == 0
                                            && r.congestion.cwnd
                                                <= initial_window(r.congestion.mss),
                                        "{l}: go_fw1SynCong (SynUnackedCong)"
                                    );
                                    assert!(
                                        r0.congestion.cwnd > r0.congestion.mss
                                            || r.congestion.cwnd <= r.congestion.mss,
                                        "{l}: go_fw1SynCong (one SMSS kept)"
                                    );
                                    assert_eq!(r.send.next, r0.send.next, "{l}: SND.NXT kept");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "fw1_iss_non_advancing_ack: {cases} cases, {final_fw1} end in FIN-WAIT-1 at ISS, {sacked_cases} with a SACKed run"
    );
    assert!(cases > 0 && final_fw1 > 0);
}

fn ack_flags(ece: bool) -> u8 {
    if ece { F_ACK | F_ECE } else { F_ACK }
}
