//! Witnesses for the CUBIC avoidance-state lemmas of `TcpLayerTopCubicSync`
//! (`rowCubicSync`): `congestion::cubic_new_ack` run on concrete states, each
//! lemma's conclusion checked on the state it leaves.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{Congestion, Cubic, Recovery, cubic_new_ack};

const LARGEST_WINDOW: u64 = 65535 << 14;

fn ceil_div(a: u64, b: u64) -> u64 {
    a.div_ceil(b)
}

/// `rowCubicSync`'s bounds on an active epoch, with `w` the log's `W_est` bound.
fn bounds_hold(c: &Congestion, cb: &Cubic, w: u64) -> bool {
    !cb.epoch_active
        || (cb.w_est <= w.max(c.cwnd) && cb.est_rem < 17 * c.cwnd && cb.cwnd_cnt < c.cwnd)
}

/// The avoidance states: fresh and active epochs, remainders at their top
/// (`est_rem = 17 * cwnd - 1`, `cwnd_cnt = cwnd - 1`), `W_est` below and at
/// `cwnd_prior` (alpha 9/17 and 1), concave (`W_max > cwnd`) and convex, odd
/// and even SMSS, cwnd near `LARGEST_WINDOW`.
fn avoidance_states() -> Vec<(Congestion, Cubic, u64)> {
    let mut out = Vec::new();
    for mss in [536u64, 1460, 1461, 1] {
        for cwnd_segs in [3u64, 10, 121, 4000] {
            let cwnd = cwnd_segs * mss;
            let mut c = Congestion::new(mss);
            c.cwnd = cwnd;
            c.ssthresh = cwnd - 1;
            c.recovery = Recovery::None;
            // Fresh epoch.
            out.push((c, Cubic::INITIAL, 0));
            for w_max in [cwnd / 2, cwnd, cwnd + 50 * mss] {
                for (w_est, prior) in [(cwnd, cwnd + mss), (cwnd + 7 * mss, cwnd), (cwnd, 0)] {
                    for (rem, cnt) in [(0, 0), (17 * cwnd - 1, cwnd - 1)] {
                        let mut cb = Cubic::INITIAL;
                        cb.epoch_active = true;
                        cb.w_max = w_max;
                        cb.cwnd_prior = prior;
                        cb.cwnd_epoch = cwnd;
                        cb.w_est = w_est;
                        cb.est_rem = rem;
                        cb.cwnd_cnt = cnt;
                        cb.t_epoch = 1_000;
                        cb.k_ms = if w_max > cwnd { 2_000 } else { 0 };
                        out.push((c, cb, w_est));
                    }
                }
            }
        }
    }
    // cwnd near LARGEST_WINDOW: the convex region above the cap adds nothing.
    let mut c = Congestion::new(1460);
    c.cwnd = LARGEST_WINDOW - 10;
    c.ssthresh = 1460 * 2;
    let mut cb = Cubic::INITIAL;
    cb.epoch_active = true;
    cb.w_max = LARGEST_WINDOW;
    cb.w_est = c.cwnd;
    cb.cwnd_cnt = c.cwnd - 1;
    out.push((c, cb, c.cwnd));
    out
}

/// `cubic_new_ack_ca_bounds` and `ca_inc_le_half` / `est_inc_le_ceil`.
#[test]
fn cubic_new_ack_ca_bounds_witness() {
    let mut reno_arm = 0;
    let mut concave_arm = 0;
    for (c, cb, w) in avoidance_states() {
        assert!(bounds_hold(&c, &cb, w));
        for acked in [1u64, c.mss, 3 * c.mss, 40 * c.mss] {
            for now in [1_000u64, 1_050, 3_000, 60_000] {
                let (c2, cb2) = cubic_new_ack(c, cb, acked, 1 + acked, 50, now, false);
                let west = w.max(c.cwnd) + ceil_div(3 * acked * c.mss, c.cwnd);
                assert!(c.cwnd <= c2.cwnd, "cwnd falls: {c:?} {cb:?} {c2:?}");
                let half = c2.cwnd <= c.cwnd + c.mss.div_ceil(2);
                assert!(half || c2.cwnd <= west, "{c:?} {cb:?} acked {acked} {c2:?}");
                if half && c2.cwnd > c.cwnd {
                    concave_arm += 1;
                }
                if !half {
                    reno_arm += 1;
                }
                assert!(cb2.epoch_active);
                assert!(cb2.w_est <= west, "{cb:?} -> {cb2:?} west {west}");
                assert!(cb2.est_rem < 17 * c.cwnd);
                assert!(cb2.cwnd_cnt < c.cwnd);
                assert_eq!(c2.mss, c.mss);
                assert_eq!(c2.ssthresh, c.ssthresh);
                assert_eq!(c2.recovery, Recovery::None);
            }
        }
    }
    assert!(reno_arm > 0 && concave_arm > 0, "{reno_arm} {concave_arm}");
}

/// `cubic_new_ack_other_arms`: no octets ACKed, application-limited, slow start.
#[test]
fn cubic_new_ack_other_arms_witness() {
    for (c0, cb, _) in avoidance_states() {
        for recovery in [Recovery::None, Recovery::Timeout] {
            let mut c = c0;
            c.recovery = recovery;
            // No octets ACKed: cwnd and CUBIC's state kept.
            let (c2, cb2) = cubic_new_ack(c, cb, 0, 1, 50, 2_000, false);
            assert_eq!((c2.cwnd, cb2), (c.cwnd, cb));
            // Application-limited: cwnd, the epoch and W_est kept.
            let (c2, cb2) = cubic_new_ack(c, cb, c.mss, 1 + c.mss, 50, 2_000, true);
            assert_eq!(c2.cwnd, c.cwnd);
            assert_eq!(
                cb2,
                Cubic {
                    limited_since: 2_000,
                    ..cb
                }
            );
            // Slow start (cwnd <= ssthresh, including cwnd = ssthresh).
            for ss in [c.cwnd, c.cwnd + 1] {
                let mut s = c;
                s.ssthresh = ss;
                for app in [false, true] {
                    let (c2, cb2) = cubic_new_ack(s, cb, 5 * c.mss, 1, 50, 2_000, app);
                    assert!(c2.cwnd <= s.cwnd + s.mss);
                    assert_eq!(cb2.epoch_active, app & cb.epoch_active);
                    assert_eq!(
                        (c2.mss, c2.ssthresh, c2.recovery),
                        (s.mss, s.ssthresh, Recovery::None)
                    );
                }
            }
        }
    }
}

/// `cubic_new_ack_fast_epoch`: in fast recovery the epoch ends.
#[test]
fn cubic_new_ack_fast_epoch_witness() {
    for (c0, cb, _) in avoidance_states() {
        let mut c = c0;
        c.recovery = Recovery::Fast;
        c.recover = 100_000;
        for (acked, ack) in [(0u64, 1u64), (c.mss, 1 + c.mss), (c.mss, 200_000)] {
            let (_, cb2) = cubic_new_ack(c, cb, acked, ack, 50, 2_000, false);
            assert!(!cb2.epoch_active);
        }
    }
}
