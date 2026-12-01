//! Witness for `EmitStreamOblResidual.cwndBnd_new` (RFC 5681 section 3.2
//! step 1, RFC 3042): with SACK agreed, a first duplicate ACK with new SACK
//! information gives one Limited Transmit credit; a second duplicate ACK with
//! no new SACK information keeps it. The pull after the second sends new data
//! at SND.MAX with the flight already at cwnd, while the last ACK received
//! carried no new SACK information.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, Sack, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};
use witness_common::{B_TO_A, F_ACK, Host, Opts, drain, pair, text_len};

fn b_ack(a: &mut Host, seq: u64, ack: u64, sack: &[(u64, u64)], now: u64) {
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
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
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window: u16::MAX,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, fictionet_layer_tcp::Syns::Taken, now);
}

#[test]
fn limited_transmit_after_a_duplicate_ack_without_new_sack_information() {
    let (mut a, b) = pair(Opts::PLAIN, 4242);
    assert!(matches!(a.rows[0].incarnation.agreed.sack, Sack::On));
    let bseq = b.rows[0].incarnation.send.next;
    let mss = a.rows[0].incarnation.congestion.mss;
    let now = 10;
    a.rows[0].send(&vec![7u8; 20 * mss as usize]).unwrap();
    let first = drain(&mut a, now);
    let r0 = a.rows[0].incarnation;
    let u = r0.send.una;
    let flight = r0.send.max - u;
    assert!(!first.is_empty());
    assert!(flight >= r0.congestion.cwnd, "flight {flight} cwnd {}", r0.congestion.cwnd);
    // Duplicate ACK 1: SACKs the second segment (new SACK information).
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], now + 1);
    let r1 = a.rows[0].incarnation;
    assert_eq!(r1.congestion.duplicate_acks, 1);
    assert_eq!(r1.send_cold.limited_credit, 1);
    // Duplicate ACK 2, before any pull: the same block, nothing new.
    b_ack(&mut a, bseq, u, &[(u + mss, u + 2 * mss)], now + 1);
    let r2 = a.rows[0].incarnation;
    assert_eq!(r2.congestion.duplicate_acks, 2);
    assert_eq!(r2.congestion.recovery, Recovery::None);
    assert_eq!(r2.send_cold.limited_credit, 1, "the credit is kept");
    let out = drain(&mut a, now + 1);
    let sent: Vec<_> = out.iter().filter(|s| text_len(s) > 0).collect();
    assert_eq!(sent.len(), 1, "one Limited Transmit segment");
    let r3 = a.rows[0].incarnation;
    // New octets at SND.MAX, at or past SND.UNA + cwnd.
    assert_eq!(r3.send.max, r2.send.max + text_len(sent[0]) as u64);
    assert!(r2.send.max - u >= r2.congestion.cwnd);
}
