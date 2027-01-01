//! Proportional Rate Reduction (RFC 9937), replayed from the wire for a
//! connection without SACK.

use super::Seen;

/// A fast recovery, as section 6 counts it. In octets.
struct Episode {
    smss: u64,
    ssthresh: u64,
    /// `RecoverFS`.
    flight: u64,
    /// The highest octet sent when it began.
    recover: u64,
    /// `prr_delivered` and `prr_out`.
    delivered: u64,
    out: u64,
    cwnd: u64,
    /// Duplicate ACKs that no `DeliveredData` has made up for yet.
    uncounted: u64,
    /// What duplicate ACKs told of that lies above SND.UNA.
    held: u64,
    /// The segment at SND.UNA is marked lost, and not sent again yet.
    is_hole_open: bool,
}

impl Episode {
    /// Section 6.1, on the third duplicate ACK with `flight` octets sent and
    /// not acknowledged, `before` of them before the first. Reno's ssthresh
    /// (RFC 5681 equation 4) leaves out "additional data sent in limited
    /// transmit".
    fn new(before: u64, flight: u64, recover: u64, smss: u64) -> Self {
        let mut new = Self {
            smss,
            ssthresh: (before / 2).max(2 * smss),
            flight,
            recover,
            delivered: 0,
            out: 0,
            cwnd: 0,
            uncounted: 2 * smss,
            held: 2 * smss,
            is_hole_open: true,
        };
        new.duplicate(flight);
        new
    }

    /// With `outstanding` octets from SND.UNA to SND.NXT.
    fn inflight(&self, outstanding: u64) -> u64 {
        let lost = if self.is_hole_open { self.smss } else { 0 };
        outstanding.saturating_sub(self.held.min(self.flight) + lost)
    }

    /// "`DeliveredData` is estimated to be 1 SMSS on each received duplicate
    /// ACK".
    fn duplicate(&mut self, outstanding: u64) {
        self.uncounted += self.smss;
        self.held += self.smss;
        self.count(self.smss, outstanding);
    }

    /// "the change in SND.UNA, minus 1 SMSS for each preceding duplicate ACK"
    fn partial(&mut self, acked: u64, outstanding: u64) {
        let delivered = acked.saturating_sub(self.uncounted);
        self.uncounted = self.uncounted.saturating_sub(acked);
        // All of it but the segment that was lost had come before. The RFC
        // subtracts "1 SMSS for each preceding duplicate ACK" and says nothing
        // of a partial ACK. Here it takes back what it acknowledges: SND.UNA has
        // passed those octets, and they would be subtracted twice.
        self.held = (self.held).saturating_sub(acked.saturating_sub(self.smss));
        self.is_hole_open = true;
        self.count(delivered, outstanding);
    }

    /// Section 6.2, once `DeliveredData` is known: no more than `RecoverFS` in
    /// all. An ACK that tells of none leaves cwnd as it is.
    fn count(&mut self, delivered: u64, outstanding: u64) {
        let delivered = delivered.min(self.flight - self.delivered);
        if delivered == 0 {
            return;
        }
        self.delivered += delivered;
        let inflight = self.inflight(outstanding);
        let mut more = if inflight > self.ssthresh {
            (self.delivered * self.ssthresh)
                .div_ceil(self.flight)
                .saturating_sub(self.out)
        } else {
            // No `SafeACK`: a duplicate ACK acknowledges nothing new, and a
            // partial one tells of a further loss.
            let more = self.delivered.saturating_sub(self.out).max(delivered);
            more.min(self.ssthresh - inflight)
        };
        if self.out == 0 && more == 0 {
            more = self.smss;
        }
        self.cwnd = inflight + more;
    }
}

/// Fails at the first segment of new data that takes `inflight` past cwnd in a
/// fast recovery.
pub(super) fn window(events: &[(i64, Seen)], smss: u64) -> Result<(), String> {
    let (mut una, mut max_sent, mut duplicates) = (0, 0, 0u32);
    let mut before = 0;
    let mut last_sent = None;
    let mut episode: Option<Episode> = None;
    let mut last_recover = None;
    for &(at, seen) in events {
        match seen {
            Seen::Sent(start, end) => {
                let is_timeout =
                    start < max_sent && last_sent.is_some_and(|last| at - last >= 200_000);
                if is_timeout {
                    episode = None;
                }
                last_sent = Some(at);
                if let Some(e) = &mut episode {
                    e.out += end - start;
                    e.is_hole_open &= start != una;
                    let inflight = e.inflight(end.max(max_sent) - una);
                    if end > max_sent && inflight > e.cwnd {
                        return Err(format!(
                            "new data {start}..{end} sent in fast recovery with {inflight} octets in flight: over the cwnd of {} RFC 9937 6.2 sets (SMSS {smss}, ssthresh {}, RecoverFS {}, prr_delivered {}, prr_out {})",
                            e.cwnd, e.ssthresh, e.flight, e.delivered, e.out
                        ));
                    }
                }
                max_sent = max_sent.max(end);
            }
            Seen::Ack(ack) if ack > max_sent + 1 => {}
            Seen::Ack(ack) if ack == una && max_sent > una => {
                duplicates += 1;
                if duplicates == 1 {
                    before = max_sent - una;
                }
                match &mut episode {
                    Some(e) => e.duplicate(max_sent - una),
                    None if duplicates == 3 && last_recover.is_none_or(|r| una > r) => {
                        episode = Some(Episode::new(before, max_sent - una, max_sent, smss));
                    }
                    None => {}
                }
            }
            Seen::Ack(ack) if ack > una => {
                let acked = ack - una;
                una = ack;
                duplicates = 0;
                if let Some(e) = &mut episode {
                    if ack >= e.recover {
                        last_recover = Some(e.recover);
                        episode = None;
                    } else {
                        e.partial(acked, max_sent.saturating_sub(una));
                    }
                }
            }
            Seen::Ack(_) => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::recovery_window;
    use super::{Seen, window};

    /// A sender with 20 segments of 1000 octets out, the first of them lost,
    /// that sends a segment of new data on each of the duplicate ACKs `on`, and
    /// the lost one on the third.
    fn sends(on: &[u32]) -> Result<(), String> {
        let segment = |n: u64| (0, Seen::Sent(n * 1000, (n + 1) * 1000));
        let mut events: Vec<_> = (0..20).map(segment).collect();
        let mut next = 20;
        for duplicate in 1..=11 {
            events.push((0, Seen::Ack(0)));
            if duplicate == 3 {
                events.push(segment(0));
            } else if on.contains(&duplicate) {
                events.push(segment(next));
                next += 1;
            }
        }
        window(&events, 1000)
    }

    #[test]
    fn new_data_past_the_reduced_rate_is_found() {
        // Two go by limited transmit. `RecoverFS` is then 22 segments and
        // ssthresh 10, so `prr_out` may be 2, 3 and 4 segments once
        // `prr_delivered` is 5, 7 and 9 (4.4, 6.6 and 8.8 rounded up), and the
        // third duplicate ACK is the first that counts.
        assert_eq!(sends(&[1, 2, 7, 9, 11]), Ok(()));
        for too_early in [&[1, 2, 6][..], &[1, 2, 7, 8], &[1, 2, 7, 9, 10]] {
            assert!(sends(too_early).is_err(), "{too_early:?}");
        }
    }

    /// The same sender with the eleventh segment lost too, held to the rule of
    /// the cases ([`recovery_window`]): new data on the duplicate ACKs `on`, and
    /// `after` more segments when the ACK of the first hole comes, behind the
    /// resend of the second.
    fn sends_past_two_holes(on: &[u32], after: u64) -> Result<(), String> {
        let segment = |n: u64| (0, Seen::Sent(n * 1000, (n + 1) * 1000));
        let mut events: Vec<_> = (0..20).map(segment).collect();
        let mut next = 20;
        for duplicate in 1..=18 {
            events.push((0, Seen::Ack(0)));
            if duplicate == 3 {
                events.push(segment(0));
            } else if on.contains(&duplicate) {
                events.push(segment(next));
                next += 1;
            }
        }
        events.extend([(0, Seen::Ack(10_000)), segment(10)]);
        events.extend((next..next + after).map(segment));
        recovery_window(&events, 1000)
    }

    #[test]
    fn a_sender_past_both_windows_is_refused() {
        // At the rate of RFC 9937: as above while more than ssthresh is in
        // flight, then up to ssthresh. Past it: one segment early, and a burst
        // after the partial ACK.
        let rate = [1, 2, 7, 9, 11, 13, 17, 18];
        assert_eq!(sends_past_two_holes(&rate, 0), Ok(()));
        for (on, after) in [(&[1, 2, 6][..], 0), (&[1, 2, 7, 8], 0), (&rate, 6)] {
            let refused = sends_past_two_holes(on, after).expect_err("past both");
            assert!(refused.contains("RFC 6582 3.2 allows"), "{refused}");
            assert!(refused.contains("RFC 9937 6.2 sets"), "{refused}");
        }
    }
}
