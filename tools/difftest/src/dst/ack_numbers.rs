//! Forged ACKs whose number is out of range, and the ACK each is owed.
//!
//! RFC 5961 5.2: "The ACK value is considered acceptable only if it is in the
//! range of ((SND.UNA - MAX.SND.WND) <= SEG.ACK <= SND.NXT). All incoming
//! segments whose ACK value doesn't satisfy the above condition MUST be
//! discarded and an ACK sent back."

use super::judge::{Finding, Level, Who, finding, ports, segments};
use super::peer_faults::lt;
use super::plan::{Event, Forge, Net, Rng, Scenario, opened_at};
use super::world::{Outcome, SubjectSide};
use crate::link::Direction;
use crate::stack::TcpState;
use crate::wire::flag;

/// The largest window there is (RFC 7323 2.3: a shift of 14).
pub(super) const WINDOW_MAX: u32 = 65_535 << 14;

/// The delay of an ACK "MUST be less than 0.5 seconds" (RFC 9293 3.8.6.3).
const HALF_SECOND_US: i64 = 500_000;

/// RFC 5961 7 has a host limit how many of these ACKs it sends, and leaves the
/// number to it: smoltcp sends one a second at most, Linux two.
const LIMIT_US: i64 = 1_000_000;

/// `s` with one to six ACKs out of range in one scenario of five, from a draw
/// of its own. Only a few may come in the handshake: one there is answered with
/// a reset, and then the judge excuses how the connection ends.
pub(super) fn draw(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0f17_2026_1231_0017);
    if s.conns.is_empty() || !r.chance(20) {
        return s;
    }
    for _ in 0..r.range(1, 6) {
        let conn = r.range(0, s.conns.len() as u64 - 1) as usize;
        let after = r.log(1, s.finish_at.max(2) as u64) as i64;
        let toward = r.pick(&[Direction::In, Direction::In, Direction::Out]);
        let (forge, wait) = if r.chance(10) {
            (Forge::AckUnsent, 0)
        } else {
            let unsent = r.chance(50);
            (Forge::AckOpen { unsent }, LIMIT_US)
        };
        s.events.push(Event {
            at: opened_at(&s.conns[conn]) + wait + after,
            net: Net::Forge(conn, toward, forge),
        });
    }
    s
}

/// Whether the connection was open on `side` from `at` until `until`.
fn is_open(side: &SubjectSide, at: i64, until: i64) -> bool {
    let is_synchronized = |state| {
        !matches!(
            state,
            TcpState::Closed | TcpState::Listen | TcpState::SynSent | TcpState::SynReceived
        )
    };
    let before = side.states.iter().rev().find(|(t, _)| *t < at);
    before.is_some_and(|(_, state)| is_synchronized(*state))
        && side
            .states
            .iter()
            .all(|(t, state)| *t < at || *t > until || is_synchronized(*state))
}

/// An ACK out of range that reached the stack under test on connection `i`,
/// open and without an ACK of its own for [`LIMIT_US`] before, and drew none
/// within half a second.
fn unanswered(s: &Scenario, out: &Outcome, i: usize) -> Option<String> {
    let (c, side) = (&s.conns[i], &out.subject[i]);
    // Those the host sent, and those that reached it.
    let mut segments = segments(out);
    segments.retain(|(_, way, sent, _, t)| {
        *sent == (*way == Direction::Out)
            && (t.sport, t.dport) == ports(c, *way)
            && !t.has(flag::RST)
    });
    // SND.NXT and SND.UNA as the wire shows them, and whether the two SYNs had
    // timestamps.
    let (mut next, mut una) = (None, None);
    let mut has_stamps = [false; 2];
    let mut last_ack = None;
    for (n, (at, way, _, _, t)) in segments.iter().enumerate() {
        let (at, is_ours) = (*at, *way == Direction::Out);
        if t.has(flag::SYN) {
            has_stamps[usize::from(is_ours)] = t.options.timestamps.is_some();
        }
        if is_ours {
            let end = t.seq.wrapping_add(t.len());
            if t.has(flag::SYN) {
                (next, una) = (Some(end), Some(t.seq));
            } else if next.is_none_or(|n| lt(n, end)) {
                next = Some(end);
            }
            if t.has(flag::ACK) {
                last_ack = Some(at);
            }
            continue;
        }
        let (Some(next), Some(acked)) = (next, una) else {
            continue;
        };
        if !t.has(flag::ACK) || t.has(flag::SYN) {
            continue;
        }
        let is_unsent = lt(next, t.ack);
        if !is_unsent && !lt(t.ack.wrapping_add(WINDOW_MAX), acked) {
            if lt(acked, t.ack) {
                una = Some(t.ack);
            }
            continue;
        }
        // RFC 7323 3.2: "If a non-<RST> segment is received without a TSopt, a
        // TCP SHOULD silently drop the segment."
        let may_drop = has_stamps == [true; 2] && t.options.timestamps.is_none();
        let until = at + HALF_SECOND_US;
        if may_drop
            || last_ack.is_some_and(|t| at - t < LIMIT_US)
            || out.elapsed < until
            || !is_open(side, at, until)
        {
            continue;
        }
        let is_answered = segments[n..]
            .iter()
            .take_while(|(t, ..)| *t <= until)
            .any(|(_, way, _, _, t)| *way == Direction::Out && t.has(flag::ACK));
        if !is_answered {
            let what = if is_unsent {
                format!("SND.NXT is {next}")
            } else {
                format!("SND.UNA is {acked}")
            };
            return Some(format!(
                "at {at} us: no ACK within 0.5 s for a segment with SEG.ACK {}, where {what}",
                t.ack
            ));
        }
    }
    None
}

/// The connections with an ACK out of range that went without its ACK.
pub(super) fn checks(s: &Scenario, out: &Outcome) -> Vec<Finding> {
    (0..s.conns.len())
        .filter_map(|i| {
            Some(finding(
                "ack-out-of-range-unanswered",
                "RFC 5961 5.2 (\"MUST be discarded and an ACK sent back\"), RFC 9293 3.10.7.4 fifth check",
                Level::Must,
                Who::Subject,
                format!("conn {i}"),
                unanswered(s, out, i)?,
            ))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::plan::{DrawSettings, generate};
    use super::*;

    #[test]
    fn the_draw_adds_acks_out_of_range_and_changes_nothing_else() {
        // By kind and by direction.
        let mut n = [[0; 2]; 3];
        let before = DrawSettings {
            round17: true,
            ..DrawSettings::default()
        };
        let after = DrawSettings {
            round20: true,
            ..DrawSettings::default()
        };
        for seed in 17_000_001..17_003_001 {
            let old = generate(seed, 300, &before);
            let mut s = generate(seed, 300, &after);
            for e in s.events.split_off(old.events.len()) {
                let Net::Forge(_, toward, forge) = e.net else {
                    panic!("seed {seed}: {e:?}");
                };
                let kind = match forge {
                    Forge::AckUnsent => 0,
                    Forge::AckOpen { unsent } => 1 + usize::from(unsent),
                    _ => panic!("seed {seed}: {forge:?}"),
                };
                n[kind][usize::from(toward == Direction::In)] += 1;
            }
            assert_eq!(format!("{old:?}"), format!("{s:?}"));
        }
        assert!(n.iter().flatten().all(|n| *n >= 30), "{n:?}");
    }
}
