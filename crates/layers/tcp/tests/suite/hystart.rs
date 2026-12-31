//! HyStart++ (RFC 9406) in the initial slow start, over a pair of hosts
//! whose round-trip time the test sets round by round: A sends all that
//! cwnd allows at once, B takes it and acknowledges it, and every ACK
//! reaches A one RTT after the flight left. With Timestamps each ACK
//! carries an RTT sample of exactly that RTT.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{A_TO_B, B_TO_A, Host, Opts, SendData, drain, pair};
use fictionet_layer_tcp::Syns;

const LARGEST_WINDOW: u64 = 65535 << 14;
/// RFC 9406 section 4.3.
const CSS_GROWTH_DIVISOR: u64 = 4;
const CSS_ROUNDS: usize = 5;
/// The base RTT, and one far enough above it to be a delay increase:
/// RttThresh = max(4, min(40 / 8, 16)) = 5 ms.
const BASE_RTT: u64 = 40;
const RAISED_RTT: u64 = 50;

/// One ACK as A took it: cwnd and ssthresh before and after, and the
/// octets it acknowledged.
#[derive(Clone, Copy, Debug)]
struct Took {
    cwnd: u64,
    cwnd_after: u64,
    ssthresh: u64,
    ssthresh_after: u64,
    acked: u64,
}

struct Link {
    a: Host,
    b: Host,
    /// A's clock: when the next flight leaves.
    t: u64,
    /// B's clock, which only moves forward.
    bt: u64,
}

impl Link {
    fn new(ts: bool, cubic: bool) -> Self {
        let o = Opts {
            ts,
            ecn: false,
            sack: true,
            cubic_a: cubic,
            cubic_b: false,
            bytes: 4 << 20,
        };
        let (mut a, b) = pair(o, 77);
        let data = vec![0x5a; 4 << 20];
        a.rows[0].send_data(&data, false).unwrap();
        Self { a, b, t: 2, bt: 2 }
    }

    fn mss(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.mss
    }

    fn cwnd(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.cwnd
    }

    fn ssthresh(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.ssthresh
    }

    /// The segments A sends now, all at `t`.
    fn flight(&mut self) -> Vec<Vec<u8>> {
        drain(&mut self.a, self.t)
    }

    /// B takes `flight` and answers it, its delayed ACK included.
    fn answers(&mut self, flight: &[Vec<u8>]) -> Vec<Vec<u8>> {
        let mut acks = Vec::new();
        for s in flight {
            let _ = self.b.take(&A_TO_B, s, Syns::Taken, 0, self.bt, 0);
            acks.extend(drain(&mut self.b, self.bt));
        }
        self.bt += 600;
        acks.extend(drain(&mut self.b, self.bt));
        self.bt += 1;
        acks
    }

    /// A takes `acks` at `at`, one by one.
    fn take_acks(&mut self, acks: &[Vec<u8>], at: u64) -> Vec<Took> {
        let mut took = Vec::new();
        for s in acks {
            let (cwnd, ssthresh) = (self.cwnd(), self.ssthresh());
            let una = self.a.rows[0].incarnation.send.una;
            let _ = self.a.take(&B_TO_A, s, Syns::Taken, 0, at, 0);
            took.push(Took {
                cwnd,
                cwnd_after: self.cwnd(),
                ssthresh,
                ssthresh_after: self.ssthresh(),
                acked: self.a.rows[0].incarnation.send.una - una,
            });
        }
        took
    }

    /// One round at `rtt`: A's flight out, B's ACKs back one RTT later.
    fn round(&mut self, rtt: u64) -> Vec<Took> {
        let flight = self.flight();
        assert!(!flight.is_empty(), "A sends every round");
        let acks = self.answers(&flight);
        let took = self.take_acks(&acks, self.t + rtt);
        self.t += rtt;
        took
    }

    /// Rounds at the base RTT until a round brings at least 12 ACKs (RFC
    /// 9406 checks a round once it has N_RTT_SAMPLE = 8 samples).
    fn grow(&mut self) {
        for _ in 0..40 {
            if self.round(BASE_RTT).len() >= 12 {
                // One more, so the last round's minimum is the base RTT.
                assert!(self.round(BASE_RTT).len() >= 12);
                return;
            }
        }
        panic!("slow start never reached 12 ACKs a round");
    }
}

/// The slow start increase of RFC 5681 equation (2).
fn full(t: &Took, mss: u64) -> u64 {
    t.acked.min(mss)
}

/// The CSS increase (RFC 9406 section 4.2, L * SMSS = SMSS).
fn conservative(t: &Took, mss: u64) -> u64 {
    t.acked.min(mss) / CSS_GROWTH_DIVISOR
}

/// In the first round at the raised RTT, the first 7 ACKs grow cwnd as
/// slow start does; from the 8th sample on, the round's minimum RTT is
/// 50 ms >= 40 + 5 and each ACK grows cwnd by a quarter (CSS).
fn enters_css(l: &mut Link) {
    let mss = l.mss();
    let took = l.round(RAISED_RTT);
    assert!(took.len() >= 12);
    for (i, t) in took.iter().enumerate() {
        assert_eq!(
            t.ssthresh_after, LARGEST_WINDOW,
            "ACK {i}: still slow start"
        );
        let step = if i < 7 {
            full(t, mss)
        } else {
            conservative(t, mss)
        };
        assert_eq!(
            t.cwnd_after,
            t.cwnd + step,
            "ACK {i} of the raised round: {t:?}"
        );
    }
}

fn rising_rtt_enters_conservative_slow_start(cubic: bool) {
    let mut l = Link::new(true, cubic);
    l.grow();
    enters_css(&mut l);
    // The next round at the raised RTT stays in CSS: its minimum is not
    // below the baseline.
    let mss = l.mss();
    for (i, t) in l.round(RAISED_RTT).iter().enumerate() {
        assert_eq!(t.ssthresh_after, LARGEST_WINDOW);
        assert_eq!(
            t.cwnd_after,
            t.cwnd + conservative(t, mss),
            "ACK {i}: {t:?}"
        );
    }
}

#[test]
fn rising_rtt_enters_conservative_slow_start_reno() {
    rising_rtt_enters_conservative_slow_start(false);
}

#[cfg(feature = "cubic")]
#[test]
fn rising_rtt_enters_conservative_slow_start_cubic() {
    rising_rtt_enters_conservative_slow_start(true);
}

fn falling_rtt_returns_to_slow_start(cubic: bool) {
    let mut l = Link::new(true, cubic);
    l.grow();
    enters_css(&mut l);
    // Back at the base RTT: from the 8th sample the round's minimum, 40 ms,
    // is below the CSS baseline, 50 ms, and slow start resumes.
    let mss = l.mss();
    let took = l.round(BASE_RTT);
    assert!(took.len() >= 12);
    for (i, t) in took.iter().enumerate() {
        assert_eq!(t.ssthresh_after, LARGEST_WINDOW);
        let step = if i < 7 {
            conservative(t, mss)
        } else {
            full(t, mss)
        };
        assert_eq!(
            t.cwnd_after,
            t.cwnd + step,
            "ACK {i} of the base round: {t:?}"
        );
    }
    // And slow start includes HyStart++ again: a later rise enters CSS.
    l.round(BASE_RTT);
    enters_css(&mut l);
}

#[test]
fn falling_rtt_returns_to_slow_start_reno() {
    falling_rtt_returns_to_slow_start(false);
}

#[cfg(feature = "cubic")]
#[test]
fn falling_rtt_returns_to_slow_start_cubic() {
    falling_rtt_returns_to_slow_start(true);
}

fn css_rounds_end_in_congestion_avoidance(cubic: bool) {
    let mut l = Link::new(true, cubic);
    l.grow();
    // The partial round in which CSS starts counts as the first of
    // CSS_ROUNDS; the four after it complete them.
    enters_css(&mut l);
    let mss = l.mss();
    for _ in 1..CSS_ROUNDS {
        for t in l.round(RAISED_RTT) {
            assert_eq!(t.ssthresh_after, LARGEST_WINDOW);
            assert_eq!(t.cwnd_after, t.cwnd + conservative(&t, mss));
        }
    }
    // The first ACK of the next round ends the fifth: ssthresh = cwnd, and
    // the sender is in congestion avoidance.
    let took = l.round(RAISED_RTT);
    let first = took[0];
    assert_eq!(first.ssthresh_after, first.cwnd, "{first:?}");
    assert!(first.ssthresh_after < LARGEST_WINDOW);
    let ssthresh = first.ssthresh_after;
    for t in &took[1..] {
        assert_eq!(t.ssthresh_after, ssthresh);
    }
    #[cfg(feature = "cubic")]
    if cubic {
        // RFC 9438 section 4.10: the first avoidance epoch after a loss-free
        // exit takes K = 0 and W_max = the cwnd it starts at.
        let cb = l.a.rows[0].incarnation.cc.cubic;
        assert!(cb.epoch_active, "{cb:?}");
        assert_eq!((cb.k_ms, cb.w_max), (0, cb.cwnd_epoch), "{cb:?}");
    }
    // From here cwnd grows by at most one SMSS a round in Reno's
    // avoidance, and by less than slow start would in CUBIC's.
    for _ in 0..3 {
        let before = l.cwnd();
        let took = l.round(RAISED_RTT);
        let acked: u64 = took.iter().map(|t| t.acked).sum();
        assert!(took.iter().all(|t| t.ssthresh_after == ssthresh));
        if cubic {
            assert!(l.cwnd() < before + acked.min(took.len() as u64 * mss));
        } else {
            assert!(l.cwnd() <= before + mss, "{before} -> {}", l.cwnd());
        }
    }
}

#[test]
fn css_rounds_end_in_congestion_avoidance_reno() {
    css_rounds_end_in_congestion_avoidance(false);
}

#[cfg(feature = "cubic")]
#[test]
fn css_rounds_end_in_congestion_avoidance_cubic() {
    css_rounds_end_in_congestion_avoidance(true);
}

/// Without Timestamps the RTT is timed once a round (Karn's algorithm,
/// RFC 6298 section 3): a round never has N_RTT_SAMPLE samples, and slow
/// start runs on at full rate however the RTT rises.
#[test]
fn one_sample_a_round_keeps_standard_slow_start() {
    let mut l = Link::new(false, false);
    l.grow();
    let mss = l.mss();
    for _ in 0..3 {
        for t in l.round(RAISED_RTT + 40) {
            assert_eq!(t.ssthresh_after, LARGEST_WINDOW);
            assert_eq!(t.cwnd_after, t.cwnd + full(&t, mss));
        }
    }
}

/// A retransmission timeout in CSS lowers ssthresh, which ends HyStart++
/// (RFC 9406 section 4.3: only the initial slow start uses it): the slow
/// start after the timeout grows cwnd by the full step on every ACK, even
/// at the raised RTT.
fn timeout_in_css_ends_hystart(cubic: bool) {
    let mut l = Link::new(true, cubic);
    l.grow();
    enters_css(&mut l);
    // The next flight is lost; A's timer expires and it resends the first
    // segment with cwnd = 1 SMSS.
    let lost = l.flight();
    assert!(!lost.is_empty());
    l.t += 5_000;
    let mss = l.mss();
    let mut grown = 0;
    for _ in 0..6 {
        let took = l.round(RAISED_RTT);
        for t in &took {
            assert!(t.ssthresh_after < LARGEST_WINDOW);
            if t.cwnd < t.ssthresh && t.acked > 0 && t.cwnd_after > t.cwnd {
                assert_eq!(t.cwnd_after, t.cwnd + full(t, mss), "{t:?}");
                grown += 1;
            }
        }
    }
    assert!(grown > 0, "slow start ran after the timeout");
}

#[test]
fn timeout_in_css_ends_hystart_reno() {
    timeout_in_css_ends_hystart(false);
}

#[cfg(feature = "cubic")]
#[test]
fn timeout_in_css_ends_hystart_cubic() {
    timeout_in_css_ends_hystart(true);
}

/// The ACK of a SYN acknowledges no data, so its RTT sample is no sample
/// of the initial slow start (RFC 9406 section 4.2: "for each arriving ACK
/// in slow start, where N is the number of previously unacknowledged bytes
/// acknowledged"; Linux starts HyStart in `tcp_init_transfer`, after the
/// handshake's sample). After the handshake, on both ends, HyStart++ has no
/// round minimum and no sample.
#[test]
fn the_handshake_gives_hystart_no_sample() {
    for ts in [false, true] {
        let l = Link::new(ts, false);
        for h in [&l.a, &l.b] {
            let s = h.rows[0].incarnation.congestion.hystart;
            assert_eq!(s.rtt_sample_count, 0, "ts {ts}: {s:?}");
            assert_eq!(s.current_round_min_rtt, u64::MAX, "ts {ts}: {s:?}");
            assert_eq!(s.last_round_min_rtt, u64::MAX, "ts {ts}: {s:?}");
        }
    }
}
