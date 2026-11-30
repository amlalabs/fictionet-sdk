//! RFC 9438 section 4.3: in the Reno-friendly region cwnd "SHOULD be set to"
//! `W_est` "at each reception of a new ACK". When ACKs are thinned to one
//! per round trip, each acknowledging the whole flight, `W_est` grows faster
//! than the concave `W_cubic(t)` flattening toward `W_max`, and the ACK where
//! `W_est` overtakes `W_cubic(t)` sets cwnd to `W_est`: one step of several
//! SMSS. Every concave step before it stays within one SMSS (RFC 9438
//! section 4.2's target clamp). The spec's CUBIC congestion-avoidance rule
//! (`TcpProtoSpec.CongestionStepOk`) allows both.

#![cfg(feature = "cubic")]

use fictionet_layer_tcp::{Congestion, Cubic, Recovery, cubic_new_ack, cubic_on_loss, cubic_w};

#[test]
fn reno_friendly_jump_after_thinned_acks() {
    let mss = 1_460u64;
    let rtt_ms = 50u64;

    // Fast recovery from a flight of 121 segments: W_max = cwnd_prior = 121
    // segments, cwnd = ssthresh = 0.7 * flight.
    let mut c = Congestion::new(mss);
    c.cwnd = 121 * mss;
    let (mut c, mut cb) = cubic_on_loss(c, Cubic::INITIAL, 121 * mss);
    assert_eq!(cb.w_max, 121 * mss);
    assert_eq!(c.cwnd, c.ssthresh);
    // The full ACK leaves recovery with cwnd = ssthresh.
    c.recovery = Recovery::None;

    // The next ACK is slow start (cwnd = ssthresh): cwnd rises above ssthresh.
    let mut now = 1_000u64;
    let mut ack = 1u64;
    let acked = c.cwnd;
    ack += acked;
    (c, cb) = cubic_new_ack(c, cb, acked, ack, rtt_ms, now, false);
    assert!(c.cwnd > c.ssthresh);

    // Congestion avoidance with one ACK per RTT, each for the whole flight.
    let mut jump = None;
    for _ in 0..400 {
        now += rtt_ms;
        let before = c.cwnd;
        let acked = before;
        ack += acked;
        let (next, next_cb) = cubic_new_ack(c, cb, acked, ack, rtt_ms, now, false);
        let w_now = cubic_w(next_cb.w_max, next_cb.k_ms, mss, now - next_cb.t_epoch);
        if next.cwnd > before + mss {
            // The step beyond one SMSS is the Reno-friendly region: W_cubic(t)
            // below W_est, cwnd set to W_est.
            assert!(w_now < next_cb.w_est);
            assert_eq!(next.cwnd, next_cb.w_est);
            jump = Some((before, next.cwnd));
            break;
        }
        c = next;
        cb = next_cb;
    }
    let (before, after) = jump.expect("W_est overtakes W_cubic(t) under thinned ACKs");
    assert!(after > before + 8 * mss, "jump {before} -> {after}");
    assert!(after < 121 * mss);
}
