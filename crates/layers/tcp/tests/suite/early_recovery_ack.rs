//! Acknowledging an original send soon after a retry keeps the recovery round open.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;
use crate::common::row_send;

use common::{A_TO_B, B_TO_A, F_ACK, Host, drain, made, seq_of, text_len};
use fictionet_layer_tcp::{Bound, Ends, Recovery, State, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, SackBlock, Summary};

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
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, 0, now, 0);
}

fn pair_delayed(bytes: usize, seed: u32, delay: u64) -> (Host, u64, u64) {
    let mut a = made(bytes, seed);
    let mut b = made(bytes, seed.wrapping_mul(7).wrapping_add(900_000));
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    let syn = drain(&mut a, 1);
    assert_eq!(syn.len(), 1);
    let _ = b.take(&A_TO_B, &syn[0], Syns::Taken, 0, 1 + delay, 0);
    let syn_ack = drain(&mut b, 1 + delay);
    assert_eq!(syn_ack.len(), 1);
    let _ = a.take(&B_TO_A, &syn_ack[0], Syns::Taken, 0, 1 + 2 * delay, 0);
    let ack = drain(&mut a, 1 + 2 * delay);
    assert_eq!(ack.len(), 1);
    let _ = b.take(&A_TO_B, &ack[0], Syns::Taken, 0, 1 + 3 * delay, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    a.rows[0].set_nagle(false);
    let bseq = b.rows[0].incarnation.send.next;
    (a, bseq, 1 + 3 * delay)
}

#[test]
fn early_ack_of_original_send_keeps_recovery_round_open() {
    let (mut a, bseq, t) = pair_delayed(1 << 20, 9191, 40);
    let mss = a.rows[0].incarnation.congestion.mss;
    let mut now = t + 10;
    // Grow cwnd to at least 7 segments, every ACK 40 ms after its segment.
    for _ in 0..20 {
        let r = a.rows[0].incarnation;
        if r.congestion.cwnd >= 7 * mss {
            break;
        }
        let k = (r.congestion.cwnd / mss) as usize;
        row_send(&mut a, 0, &vec![1u8; k * mss as usize]).unwrap();
        let _ = drain(&mut a, now);
        let max = a.rows[0].incarnation.send.max;
        now += 40;
        let mut at = a.rows[0].incarnation.send.una;
        while at < max {
            at = (at + mss).min(max);
            b_ack(&mut a, bseq, at, &[], now);
            let _ = drain(&mut a, now);
        }
        assert_eq!(
            a.rows[0].incarnation.send.una,
            a.rows[0].incarnation.send.max
        );
        now += 1;
    }
    let r = a.rows[0].incarnation;
    assert!(r.congestion.cwnd >= 7 * mss, "cwnd {}", r.congestion.cwnd);
    // Seven segments out at T.
    let u = r.send.una;
    let p = |i: u64| u + i * mss;
    row_send(&mut a, 0, &vec![2u8; 7 * mss as usize]).unwrap();
    let t0 = now;
    let out0 = drain(&mut a, t0);
    assert_eq!(out0.len(), 7, "seven segments");
    row_send(&mut a, 0, &vec![3u8; 40 * mss as usize]).unwrap();
    // T + 40: a duplicate ACK SACKing P1..P3.
    now = t0 + 40;
    b_ack(&mut a, bseq, u, &[(p(1), p(4))], now);
    let out1 = drain(&mut a, now);
    let r1 = a.rows[0].incarnation;
    assert_eq!(r1.congestion.recovery, Recovery::Fast, "recovery entered");
    let recover = r1.congestion.recover;
    // T + 41: the ACK of P0's first transmission and P1..P5, P6 SACKed.
    now += 1;
    b_ack(&mut a, bseq, p(6), &[(p(6), p(7))], now);
    let r2 = a.rows[0].incarnation;
    let out2 = drain(&mut a, now);
    let r3 = a.rows[0].incarnation;
    let first_repair = out1.iter().find(|s| text_len(s) > 0).expect("repair");
    assert_eq!(lift_seq(u, seq_of(first_repair)), u);
    let with_data = out1.iter().chain(&out2).filter(|s| text_len(s) > 0).count();
    assert_eq!(
        r3.congestion.recovery,
        Recovery::Fast,
        "still in the episode"
    );
    assert!(
        r2.send.una < recover + 1,
        "SND.UNA below the recovery point"
    );
    assert!(
        with_data <= 7 / 2,
        "{with_data} stream sends with data within 1 ms of the resend, budget {}",
        7 / 2
    );
}
