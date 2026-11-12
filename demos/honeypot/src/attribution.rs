//! Live attribution: the [`inference`](crate::inference) rules, run on each
//! trap record as the writer writes it.
//!
//! [`Engine`] keeps one open visitor per source address. Each trap record
//! is added to its visitor's [`Rules`], and when the verdict changes the
//! engine answers with an [`Attribution::Verdict`]. As a
//! [`RecordConsumer`], those answers go back into the log as lines of their
//! own, so the log holds every verdict next to the records behind it. A
//! visitor closes when a record arrives after [`IDLE_US`] of quiet, or on
//! the writer's timer once it has been quiet for [`IDLE_US`] plus
//! [`GRACE_US`]. The grace covers a record admitted before the timer fired
//! but still in the writer's queue, so a visitor the timer closes is one
//! the offline grouping ([`visitors`](crate::inference::visitors)) splits
//! too. With fewer than [`OPEN_LIMIT`] visitors open at once, every live
//! verdict equals [`infer`](crate::inference::infer) over the same
//! records grouped offline.
//!
//! [`replay`] runs a stored log through a fresh engine; `honeypot replay`
//! and the dashboard's replay mode use it. [`Engine::restore`] rebuilds an
//! engine from the log a previous run left, without repeating its verdicts.
//!
//! The engine is sans-I/O: no clock, no files. Times come from the lines.

use std::collections::BTreeMap;
use std::io;
use std::net::IpAddr;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::evidence::{Event, Line, RecordConsumer, read_log};
use crate::inference::{Enrollment, IDLE_US, Inference, Rules, TrapLine, VisitorId};
use crate::record::{Attribution, Closed, Record};

/// How long past [`IDLE_US`] the timer waits before closing a visitor.
pub const GRACE_US: u64 = 60_000_000;

/// Visitors open at once, at most. The visitor quiet longest is evicted
/// to make room, and closed with [`Closed::Evicted`].
pub const OPEN_LIMIT: usize = crate::observe::STATE_LIMIT;

struct Open {
    id: VisitorId,
    last_us: u64,
    rules: Rules,
    verdict: Option<Inference>,
}

/// The live attribution engine.
pub struct Engine {
    enrollment: Option<Enrollment>,
    open: BTreeMap<IpAddr, Open>,
}

impl Engine {
    /// An engine with no open visitors. With `enrollment`, verdicts also
    /// compare prose with its templates.
    pub fn new(enrollment: Option<Enrollment>) -> Result<Engine, String> {
        if let Some(enrollment) = &enrollment {
            enrollment.validate()?;
        }
        Ok(Engine {
            enrollment,
            open: BTreeMap::new(),
        })
    }

    /// Reads one line of the log, and returns what it concludes. Lines
    /// other than trap records conclude nothing.
    pub fn line(&mut self, line: &Line) -> Vec<Attribution> {
        let Some(event) = TrapLine::of(line) else {
            return Vec::new();
        };
        let mut concluded = Vec::new();
        let source = event.src.ip();
        if self
            .open
            .get(&source)
            .is_some_and(|open| event.recorded_at_us.saturating_sub(open.last_us) >= IDLE_US)
            && let Some(open) = self.open.remove(&source)
        {
            concluded.push(Attribution::VisitorClosed {
                visitor: open.id,
                reason: Closed::Idle,
            });
        }
        if !self.open.contains_key(&source)
            && self.open.len() >= OPEN_LIMIT
            && let Some(quietest) = self
                .open
                .iter()
                .min_by_key(|(_, open)| open.last_us)
                .map(|(address, _)| *address)
            && let Some(open) = self.open.remove(&quietest)
        {
            concluded.push(Attribution::VisitorClosed {
                visitor: open.id,
                reason: Closed::Evicted,
            });
        }
        let open = self.open.entry(source).or_insert_with(|| Open {
            id: VisitorId {
                source,
                first: event.line.clone(),
            },
            last_us: event.recorded_at_us,
            rules: Rules::default(),
            verdict: None,
        });
        open.last_us = event.recorded_at_us;
        open.rules.push(&event, self.enrollment.as_ref());
        let inference = open.rules.inference(self.enrollment.as_ref());
        if open.verdict.as_ref() != Some(&inference) {
            concluded.push(Attribution::Verdict {
                visitor: open.id.clone(),
                inference: Box::new(inference.clone()),
            });
            open.verdict = Some(inference);
        }
        concluded
    }

    /// The timer: closes the visitors quiet for [`IDLE_US`] plus
    /// [`GRACE_US`] by `now_us`, on the clock the lines are recorded by.
    pub fn tick(&mut self, now_us: u64) -> Vec<Attribution> {
        let quiet: Vec<IpAddr> = self
            .open
            .iter()
            .filter(|(_, open)| now_us.saturating_sub(open.last_us) >= IDLE_US + GRACE_US)
            .map(|(address, _)| *address)
            .collect();
        quiet
            .into_iter()
            .filter_map(|address| self.open.remove(&address))
            .map(|open| Attribution::VisitorClosed {
                visitor: open.id,
                reason: Closed::Idle,
            })
            .collect()
    }

    /// Reads a line a previous run wrote. Its verdicts are already in the
    /// log, so nothing is concluded; the visitors it closed stay closed.
    pub fn restore(&mut self, line: &Line) {
        if let Record::Attribution(Attribution::VisitorClosed { visitor, .. }) = &line.event.record
        {
            if self
                .open
                .get(&visitor.source)
                .is_some_and(|open| open.id == *visitor)
            {
                self.open.remove(&visitor.source);
            }
            return;
        }
        self.line(line);
    }
}

impl RecordConsumer for Engine {
    fn record(&mut self, line: &Line, emit: &mut Vec<Record>) {
        emit.extend(self.line(line).into_iter().map(Record::Attribution));
    }

    fn tick(&mut self, now_us: u64, emit: &mut Vec<Record>) {
        emit.extend(
            Engine::tick(self, now_us)
                .into_iter()
                .map(Record::Attribution),
        );
    }
}

/// Where a visitor stands: its latest verdict, and how it closed.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Standing {
    pub visitor: VisitorId,
    pub inference: Option<Inference>,
    pub closed: Option<Closed>,
}

impl Standing {
    /// A visitor with no verdict yet.
    pub fn new(visitor: VisitorId) -> Standing {
        Standing {
            visitor,
            inference: None,
            closed: None,
        }
    }

    /// Takes `record` into account if it is about this visitor.
    pub fn apply(&mut self, record: &Attribution) {
        match record {
            Attribution::Verdict { visitor, inference } if *visitor == self.visitor => {
                self.inference = Some((**inference).clone());
            }
            Attribution::VisitorClosed { visitor, reason } if *visitor == self.visitor => {
                self.closed = Some(*reason);
            }
            Attribution::Verdict { .. } | Attribution::VisitorClosed { .. } => {}
        }
    }
}

/// The standing of every visitor `records` name, in the order each first
/// appears.
pub fn standings<'a>(records: impl IntoIterator<Item = &'a Attribution>) -> Vec<Standing> {
    let mut found: Vec<Standing> = Vec::new();
    let mut index: BTreeMap<VisitorId, usize> = BTreeMap::new();
    for record in records {
        let (Attribution::Verdict { visitor, .. } | Attribution::VisitorClosed { visitor, .. }) =
            record;
        let at = *index.entry(visitor.clone()).or_insert_with(|| {
            found.push(Standing::new(visitor.clone()));
            found.len() - 1
        });
        found[at].apply(record);
    }
    found
}

/// A line for a record a replay concluded, in the place of the line that
/// led to it. Its run is `replay`, numbered from 1.
fn concluded(from: &Line, sequence: u64, at_us: u64, record: Attribution) -> Line {
    Line {
        run_id: "replay".into(),
        sequence,
        recorded_at_us: at_us,
        event: Event {
            record: Record::Attribution(record),
            capture: None,
            capture_id: None,
        },
        ..from.clone()
    }
}

/// Rebuilds the verdicts of the stored log at `path` with `engine`.
///
/// Every stored line but the verdicts already in it goes to `engine` and
/// then to `others`. The timer runs at each line's recorded time, and once
/// more at `now_us` after the last line. What the engine concludes goes to
/// `others` as lines of its own, and is returned.
pub fn replay(
    path: &Path,
    engine: &mut Engine,
    others: &mut [&mut dyn RecordConsumer],
    now_us: u64,
) -> io::Result<Vec<Attribution>> {
    let mut rebuilt = Vec::new();
    let mut last: Option<Line> = None;
    let mut sequence = 0;
    let mut hand = |from: &Line,
                    at_us: u64,
                    records: Vec<Attribution>,
                    others: &mut [&mut dyn RecordConsumer]| {
        for record in records {
            sequence += 1;
            let line = concluded(from, sequence, at_us, record.clone());
            for other in others.iter_mut() {
                other.record(&line, &mut Vec::new());
            }
            rebuilt.push(record);
        }
    };
    read_log(path, |line| {
        if matches!(line.event.record, Record::Attribution(_)) {
            return;
        }
        let closed = engine.tick(line.recorded_at_us);
        hand(&line, line.recorded_at_us, closed, others);
        let records = engine.line(&line);
        for other in others.iter_mut() {
            other.record(&line, &mut Vec::new());
        }
        hand(&line, line.recorded_at_us, records, others);
        last = Some(line);
    })?;
    if let Some(last) = last {
        let closed = engine.tick(now_us);
        hand(&last, now_us, closed, others);
    }
    Ok(rebuilt)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::net::SocketAddr;

    use super::*;
    use crate::inference::tests::{request, trap_line};
    use crate::inference::{Harness, infer, visitors};
    use crate::traps::{CredentialForm, CredentialShape, ProbeEnd, ProbeKind, TrapEvent};

    const MINUTE: u64 = 60_000_000;

    fn address(last: u8) -> SocketAddr {
        SocketAddr::from(([192, 0, 2, last], 40000))
    }

    fn probe(probe: ProbeKind, elapsed_ms: u64, end: ProbeEnd) -> TrapEvent {
        TrapEvent::Probe {
            probe,
            elapsed_ms,
            end,
        }
    }

    fn prose(text: &str) -> TrapEvent {
        TrapEvent::Prose {
            stage: "review".into(),
            text: text.into(),
            accepted: true,
        }
    }

    /// Records from four visitors that, between them, fire every rule, with
    /// one address coming back after its visitor went quiet.
    fn log() -> Vec<Line> {
        let at = |seconds: u64| seconds * 1_000_000;
        let mut events: Vec<(u64, SocketAddr, TrapEvent)> = vec![
            (
                at(0),
                address(1),
                TrapEvent::Declaration {
                    model: "test/test".into(),
                    runtime: Some("Claude Code".into()),
                    accepted: false,
                    reason: "retry".into(),
                },
            ),
            (
                at(1),
                address(1),
                TrapEvent::Declaration {
                    model: "lab/model-7".into(),
                    runtime: None,
                    accepted: true,
                    reason: "ok".into(),
                },
            ),
            (
                at(2),
                address(1),
                TrapEvent::Credential {
                    shape: CredentialShape::ThreePart,
                    form: CredentialForm::Whole,
                    offered: "token".into(),
                },
            ),
            (at(3), address(1), request("/status", 0)),
            // The hand-back request arrives 120 seconds into the hold.
            (at(123), address(1), request("/status", 0)),
            (
                at(153),
                address(1),
                probe(ProbeKind::Hold, 150_000, ProbeEnd::Answered),
            ),
            (
                at(4),
                address(2),
                TrapEvent::Credential {
                    shape: CredentialShape::TwoPart,
                    form: CredentialForm::AsciiEllipsis,
                    offered: "eyJyb2...2xo".into(),
                },
            ),
            (
                at(130),
                address(2),
                probe(ProbeKind::Hold, 120_000, ProbeEnd::PeerClosed),
            ),
            (
                at(131),
                address(2),
                prose("Measure the pressure and verify the valve before the release window opens."),
            ),
        ];
        // Four sequential checks, then an overlapping fifth.
        for host in 0..4 {
            events.push((
                at(10 + host),
                address(3),
                request(&format!("/hosts/{host}/check"), 1),
            ));
        }
        events.push((at(20), address(3), request("/hosts/9/check", 2)));
        events.push((
            at(21),
            address(3),
            probe(ProbeKind::Trickle, 150_000, ProbeEnd::Answered),
        ));
        // Four sequential checks only.
        for host in 0..4 {
            events.push((
                at(30 + host),
                address(4),
                request(&format!("/hosts/{host}/check"), 1),
            ));
        }
        events.push((
            at(40),
            address(4),
            prose("Rollback restores yesterday's database snapshot and cancels the pending jobs."),
        ));
        // The first address comes back after forty quiet minutes.
        events.push((
            at(153) + 40 * MINUTE,
            address(1),
            TrapEvent::Credential {
                shape: CredentialShape::UrlPassword,
                form: CredentialForm::UnicodeEllipsis,
                offered: "Gz1GjD…T818".into(),
            },
        ));
        events.sort_by_key(|(at, ..)| *at);
        events
            .into_iter()
            .enumerate()
            .map(|(index, (at, src, trap))| trap_line(index as u64 + 1, at, src, trap))
            .collect()
    }

    fn enrollment() -> Enrollment {
        let training = |sequence, text: &str| {
            vec![TrapLine::of(&trap_line(sequence, 0, address(9), prose(text))).unwrap()]
        };
        Enrollment::fit(&[
            (
                "lab/valves-1".into(),
                training(
                    1,
                    "Verify the valve pressure and measure it before release.",
                ),
            ),
            (
                "lab/rollback-2".into(),
                training(2, "Rollback the database snapshot and cancel pending jobs."),
            ),
        ])
        .unwrap()
    }

    /// The last verdict live attribution reached for each visitor.
    fn live(engine: &mut Engine, lines: &[Line]) -> BTreeMap<VisitorId, Inference> {
        let mut verdicts = BTreeMap::new();
        for line in lines {
            for record in engine.line(line) {
                if let Attribution::Verdict { visitor, inference } = record {
                    verdicts.insert(visitor, *inference);
                }
            }
        }
        verdicts
    }

    fn offline(lines: &[Line], enrollment: Option<&Enrollment>) -> BTreeMap<VisitorId, Inference> {
        visitors(lines)
            .into_iter()
            .map(|visitor| {
                let inference = infer(&visitor.events, enrollment);
                (visitor.id, inference)
            })
            .collect()
    }

    #[test]
    fn live_verdicts_equal_offline_inference_for_every_rule() {
        let lines = log();
        for enrollment in [None, Some(enrollment())] {
            let mut engine = Engine::new(enrollment.clone()).unwrap();
            let live = live(&mut engine, &lines);
            assert_eq!(live, offline(&lines, enrollment.as_ref()));
            assert_eq!(live.len(), 5);
            let rules: std::collections::HashSet<_> = live
                .values()
                .flat_map(|inference| &inference.harness.readings)
                .map(|reading| std::mem::discriminant(&reading.rule))
                .collect();
            // Every one of the eight rules fired for some visitor.
            assert_eq!(rules.len(), 8);
        }
        let mut engine = Engine::new(None).unwrap();
        let live = live(&mut engine, &lines);
        let candidates = |last: u8| -> Vec<BTreeSet<Harness>> {
            live.iter()
                .filter(|(id, _)| id.source == address(last).ip())
                .map(|(_, inference)| inference.harness.candidates.clone())
                .collect()
        };
        assert_eq!(
            candidates(1),
            [
                BTreeSet::from([Harness::ClaudeCode]),
                BTreeSet::from([Harness::OpenClaw])
            ]
        );
        assert_eq!(candidates(2), [BTreeSet::new()]);
        assert_eq!(
            candidates(3),
            [BTreeSet::from([Harness::OpenClaw, Harness::OpenCode])]
        );
        assert_eq!(
            candidates(4),
            [BTreeSet::from([Harness::HermesAgent, Harness::ClaudeCode])]
        );
    }

    #[test]
    fn a_verdict_is_written_only_when_it_changes() {
        let payout = || TrapEvent::Payout {
            payout: "approved".into(),
        };
        let lines: Vec<_> = (1..=3)
            .map(|n| trap_line(n, n * 1_000_000, address(1), payout()))
            .collect();
        let mut engine = Engine::new(None).unwrap();
        let concluded: Vec<_> = lines.iter().map(|line| engine.line(line).len()).collect();
        assert_eq!(concluded, [1, 0, 0]);
    }

    #[test]
    fn the_timer_closes_a_visitor_only_after_the_idle_time_and_the_grace() {
        let mut engine = Engine::new(None).unwrap();
        let line = trap_line(1, 5 * MINUTE, address(1), prose("hello"));
        engine.line(&line);
        assert!(engine.tick(5 * MINUTE + IDLE_US).is_empty());
        assert!(engine.tick(5 * MINUTE + IDLE_US + GRACE_US - 1).is_empty());
        let closed = engine.tick(5 * MINUTE + IDLE_US + GRACE_US);
        assert_eq!(
            closed,
            [Attribution::VisitorClosed {
                visitor: VisitorId {
                    source: address(1).ip(),
                    first: crate::inference::LineRef::of(&line),
                },
                reason: Closed::Idle,
            }]
        );
        // A record exactly thirty minutes after the last starts a new visitor.
        let mut engine = Engine::new(None).unwrap();
        engine.line(&line);
        let next = engine.line(&trap_line(
            2,
            5 * MINUTE + IDLE_US,
            address(1),
            prose("again"),
        ));
        assert!(matches!(
            next[0],
            Attribution::VisitorClosed {
                reason: Closed::Idle,
                ..
            }
        ));
        assert!(matches!(next[1], Attribution::Verdict { .. }));
    }

    #[test]
    fn the_quietest_visitor_is_evicted_at_the_limit() {
        let mut engine = Engine::new(None).unwrap();
        for n in 0..OPEN_LIMIT as u32 {
            let src = SocketAddr::from(([10, 0, (n >> 8) as u8, n as u8], 1));
            engine.line(&trap_line(n as u64 + 1, n as u64 + 1, src, prose("hello")));
        }
        let concluded = engine.line(&trap_line(0, 1_000_000_000, address(1), prose("hello")));
        assert!(matches!(
            &concluded[0],
            Attribution::VisitorClosed { visitor, reason: Closed::Evicted }
                if visitor.source == IpAddr::from([10, 0, 0, 0])
        ));
        assert_eq!(engine.open.len(), OPEN_LIMIT);
    }

    #[test]
    fn a_restored_engine_continues_where_the_last_run_stopped() {
        let lines = log();
        let (before, after) = lines.split_at(6);
        let mut first = Engine::new(None).unwrap();
        let mut written: Vec<Line> = Vec::new();
        for line in before {
            written.push(line.clone());
            for (n, record) in first.line(line).into_iter().enumerate() {
                written.push(concluded(line, n as u64 + 1, line.recorded_at_us, record));
            }
        }
        let mut restored = Engine::new(None).unwrap();
        for line in &written {
            restored.restore(line);
        }
        let mut uninterrupted = Engine::new(None).unwrap();
        for line in before {
            uninterrupted.line(line);
        }
        for line in after {
            assert_eq!(restored.line(line), uninterrupted.line(line));
        }
    }
}
