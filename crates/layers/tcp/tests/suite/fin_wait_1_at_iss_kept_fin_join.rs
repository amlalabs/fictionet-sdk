//! Falsity check for the FIN-WAIT-1 kept join at SND.UNA = ISS (`other_go_unreachable`,
//! `TcpLayerTopDataArriveQuietResidual`): a FIN-WAIT-1 row at SND.UNA = ISS (a CLOSE in
//! SYN-RECEIVED, our SYN,ACK lost, our FIN sent) holds out-of-order text with the peer's FIN
//! (SEG.ACK = ISS + 1), then in-order text fills the gap and the text stage takes the FIN
//! (RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 STATE).
//!
//! * SEG.ACK below ISS: an ACK of octets that were never sent; the text is not taken, and the FIN
//!   stays held (RFC 5961 section 5.2; Linux `tcp_ack`, `min(max_window, bytes_acked)`).
//! * SEG.ACK = ISS: our SYN not covered, so not of the peer of this connection; the same.
//! * SEG.ACK = ISS + 1: our SYN acknowledged, our FIN not; the row enters CLOSING.
//! * SEG.ACK = ISS + 2: our SYN and FIN acknowledged; FIN-WAIT-2, then TIME-WAIT.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_layer_tcp::{Bound, Ends, Fin, State, wire};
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

/// A's segment to B at B's RCV.NXT + `off`.
fn to_b(b: &Host, off: u64, ack: u64, flags: u8, text: &[u8]) -> Vec<u8> {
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
        sequence: wire(r.recv.next + off),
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
fn fw1_iss_text_joining_a_kept_fin() {
    let mut reached = std::collections::BTreeSet::new();
    for o in Opts::all() {
        for rto in [false, true] {
            for at in 0..4u64 {
                let (mut b, t) = fw1_iss(o, rto);
                let r0 = b.rows[0].incarnation;
                let iss = r0.send.iss;
                let next = r0.recv.next;
                let Fin::Sent(_) = r0.send.fin else {
                    panic!("FIN sent")
                };
                let now = t + 1;
                let foreign = to_b(&b, 10, iss, F_ACK | F_FIN, &[5u8; 10]);
                let _ = b.take(
                    &A_TO_B,
                    &foreign,
                    fictionet_layer_tcp::Syns::Taken,
                    0,
                    now,
                    0,
                );
                let kept = b.rows[0].incarnation.recv_cold.early_fin;
                assert_eq!(kept, u64::MAX, "an ACK that misses our SYN keeps no FIN");
                let held = to_b(&b, 10, iss + 1, F_ACK | F_FIN, &[5u8; 10]);
                let _ = b.take(&A_TO_B, &held, fictionet_layer_tcp::Syns::Taken, 0, now, 0);
                let r1 = b.rows[0].incarnation;
                let l = format!("{o:?} rto {rto} at {at}");
                assert_eq!(r1.state, State::FinWait1, "{l}: still FIN-WAIT-1");
                assert_eq!(r1.send.una, iss + 1, "{l}: our SYN acknowledged");
                assert_eq!(r1.recv.next, next, "{l}: text held");
                assert!(!r1.recv.fin, "{l}: FIN not taken");
                assert_eq!(r1.recv_cold.early_fin, next + 20, "{l}: the FIN is kept");
                let ack = match at {
                    0 => iss - 1,
                    1 => iss,
                    2 => iss + 1,
                    _ => iss + 2,
                };
                let seg = to_b(&b, 0, ack, F_ACK, &[3u8; 10]);
                let _ = b.take(&A_TO_B, &seg, fictionet_layer_tcp::Syns::Taken, 0, now, 0);
                let r = b.rows[0].incarnation;
                reached.insert(at);
                if at <= 1 {
                    assert_eq!(r.state, State::FinWait1, "{l}: state");
                    assert_eq!(r.send.una, iss + 1, "{l}: SND.UNA");
                    assert_eq!(r.recv.next, next, "{l}: nothing taken");
                    assert!(!r.recv.fin, "{l}: FIN not taken");
                    assert!(r.ack_owed, "{l}: answered with an ACK");
                    continue;
                }
                let (st, una) = match at {
                    2 => (State::Closing, iss + 1),
                    _ => (State::TimeWait, iss + 2),
                };
                assert_eq!(r.state, st, "{l}: state");
                assert_eq!(r.send.una, una, "{l}: SND.UNA");
                assert!(r.recv.fin, "{l}: the kept FIN taken");
                assert_eq!(r.recv.next, next + 21, "{l}: RCV.NXT past the FIN");
                assert_eq!(received(&b).len(), 20, "{l}: all text delivered");
            }
        }
    }
    assert_eq!(reached.len(), 4);
}
