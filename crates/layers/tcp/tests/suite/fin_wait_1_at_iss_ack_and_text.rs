//! Witnesses for case (5) of `other_go_unreachable` (`TcpLayerTopDataArriveQuietResidual`):
//! a FIN-WAIT-1 row at SND.UNA = ISS (a CLOSE in SYN-RECEIVED, our SYN,ACK lost, our FIN
//! sent) takes an ACK without <FIN>, with or without text, accepted or outside a zero
//! receive window (RFC 9293 section 3.10.7.4: "valid ACKs, URGs, and RSTs" are still
//! processed).
//!
//! Sub-cases, each reached on every option set (Timestamps, ECN, SACK, Reno/CUBIC on B),
//! with and without a retransmission timeout before the arrival, with and without ECN-Echo:
//! * SEG.ACK below ISS: an ACK of octets that were never sent. It is answered with an ACK, and its
//!   text is not taken (RFC 5961 section 5.2; Linux `tcp_ack`, `min(max_window, bytes_acked)`).
//! * SEG.ACK = SND.UNA = ISS: our SYN not covered, so not of the peer of this connection; the same.
//! * SEG.ACK = ISS + 1: our SYN acknowledged, our FIN not; the row stays FIN-WAIT-1
//!   (SND.UNA = ISS + 1).
//! * SEG.ACK = ISS + 2: our SYN and FIN acknowledged; the row enters FIN-WAIT-2.
//!
//! Checked on the final row: the state, SND.UNA, the text taken in order (accepted) or not
//! taken (outside the window), and no ECN-Echo reduction while our SYN is unacknowledged (RFC 3168
//! section 6.1.1: nothing we sent before was ECN-Capable; `handle_ece` returns at SND.UNA = ISS).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_layer_tcp::{Bound, Ecn, Ends, Fin, State, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, Summary, Timestamps};

/// B (passive) in FIN-WAIT-1 with SND.UNA = ISS, after a retransmission timeout when `rto`.
fn fw1_iss(o: Opts, rto: bool) -> (Host, u64) {
    let mut a = made(o.bytes, 41);
    let mut b = made(o.bytes, 977);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(o.ts);
    b.rows[0].set_ecn(o.ecn);
    b.rows[0].apply_setting(TcpSetting::Cubic(o.cubic_b));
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
        let _ = b.take(&A_TO_B, &s, fictionet_layer_tcp::Syns::Taken, 0, 1, 0);
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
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
        assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    }
    (b, t)
}

/// A's segment to B at B's RCV.NXT.
fn to_b(b: &Host, ack: u64, flags: u8, text: &[u8]) -> Vec<u8> {
    let r = &b.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, fictionet_layer_tcp::Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent.wrapping_add(1),
            echo: b.rows[0].tx_tsval(),
        });
    }
    options.sack_permitted = Permitted::No;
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AckAt {
    Below,
    AtIss,
    Syn,
    SynFin,
}

#[test]
fn fw1_iss_text_sub_cases() {
    let mut reached = std::collections::BTreeSet::new();
    for mut o in Opts::all() {
        for zero in [false, true] {
            // A small receive buffer lets the zero-window cases fill it.
            o.bytes = if zero { 2048 } else { 65536 };
            for rto in [false, true] {
                for at in [AckAt::Below, AckAt::AtIss, AckAt::Syn, AckAt::SynFin] {
                    for ece in [false, true] {
                        for text_len in [0usize, 10] {
                            let (mut b, t) = fw1_iss(o, rto);
                            let r0 = b.rows[0].incarnation;
                            if ece && !matches!(r0.agreed.ecn, Ecn::On) {
                                continue;
                            }
                            let iss = r0.send.iss;
                            let Fin::Sent(fin_at) = r0.send.fin else {
                                panic!("FIN sent")
                            };
                            assert_eq!(fin_at, iss + 1, "{o:?}: our FIN at ISS + 1");
                            assert_eq!(r0.send.max, iss + 2, "{o:?}: SND.MAX = ISS + 2");
                            let now = t + 1;
                            if zero {
                                // Fill the receive window with text that acknowledges our SYN.
                                loop {
                                    let r = b.rows[0].incarnation;
                                    let room = r.recv.edge - r.recv.next;
                                    if room == 0 {
                                        break;
                                    }
                                    let n = room.min(500) as usize;
                                    let seg = to_b(&b, iss + 1, F_ACK, &vec![7u8; n]);
                                    let _ = b.take(
                                        &A_TO_B,
                                        &seg,
                                        fictionet_layer_tcp::Syns::Taken,
                                        0,
                                        now,
                                        0,
                                    );
                                    let r1 = b.rows[0].incarnation;
                                    assert_eq!(r1.state, State::FinWait1);
                                    assert_eq!(r1.recv.next, r.recv.next + n as u64);
                                }
                            }
                            let before = b.rows[0].incarnation;
                            let held = received(&b).len();
                            let ack = match at {
                                AckAt::Below => iss - 1,
                                AckAt::AtIss => iss,
                                AckAt::Syn => iss + 1,
                                AckAt::SynFin => iss + 2,
                            };
                            let fl = if ece { F_ACK | F_ECE } else { F_ACK };
                            let seg = to_b(&b, ack, fl, &vec![3u8; text_len]);
                            let _ =
                                b.take(&A_TO_B, &seg, fictionet_layer_tcp::Syns::Taken, 0, now, 0);
                            let l = format!(
                                "{o:?} zero {zero} rto {rto} {at:?} ece {ece} text {text_len}"
                            );
                            let r = b.rows[0].incarnation;
                            let (st, una) = match at {
                                AckAt::Below | AckAt::AtIss => (State::FinWait1, before.send.una),
                                AckAt::Syn => (State::FinWait1, iss + 1),
                                AckAt::SynFin => (State::FinWait2, iss + 2),
                            };
                            assert_eq!(r.state, st, "{l}: state");
                            assert_eq!(r.send.una, una, "{l}: SND.UNA");
                            let refused = matches!(at, AckAt::Below | AckAt::AtIss);
                            if refused {
                                assert!(r.ack_owed, "{l}: answered with an ACK");
                            }
                            if zero || refused {
                                assert_eq!(r.recv.next, before.recv.next, "{l}: nothing taken");
                                assert_eq!(received(&b).len(), held, "{l}: nothing taken");
                            } else {
                                assert_eq!(
                                    r.recv.next,
                                    before.recv.next + text_len as u64,
                                    "{l}: text taken in order"
                                );
                                assert_eq!(received(&b).len(), held + text_len, "{l}: text held");
                            }
                            // An ECN-Echo counts once our SYN is acknowledged, here by the text
                            // that filled the window, on an ACK that is not refused, and once per
                            // window: a timeout has reduced this one already.
                            let cut = ece && zero && !refused && !rto;
                            let ecn = if cut {
                                (true, iss + 1)
                            } else {
                                (before.ecn.cwr_owed, before.ecn.reduced_until)
                            };
                            assert_eq!(
                                (r.ecn.cwr_owed, r.ecn.reduced_until),
                                ecn,
                                "{l}: ECN-Echo reduction"
                            );
                            reached.insert((format!("{at:?}"), zero, text_len > 0, ece));
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "fw1_iss_text_sub_cases: {} classes reached: {reached:?}",
        reached.len()
    );
    assert_eq!(reached.len(), 4 * 2 * 2 * 2);
}
