//! Live attribution: the [`inference`](crate::inference) rules, run on each
//! trap and SSH record as the writer writes it, with what the packet
//! records showed of the visitor's own TCP/IP stack ([`crate::wire`]).
//!
//! [`Engine`] keeps one open visitor per source address. Each trap record
//! is added to its visitor's [`Rules`], and each trap or SSH record reads
//! the stack of the connection it came on. Every line goes to a
//! [`Tracker`], and when one of a visitor's connections ends, the
//! visitor reads its keepalive timer. When the verdict changes, the
//! engine answers with an [`Attribution::Verdict`]. Another connection
//! that reads like one already in the verdict only adds to its counts,
//! which is no change ([`Inference::reads_as`]): a verdict line carries
//! the counts as they stood when it was written. As a
//! [`RecordConsumer`], those answers go back into the log as lines of their
//! own, so the log holds every verdict next to the records behind it. A
//! verdict is written only once it has grounds
//! ([`Inference::has_grounds`]): a crawler that only fetched pages draws
//! none, and its visitor closes without a record. A
//! visitor closes when a record arrives after [`IDLE_US`] of quiet, or on
//! the writer's timer once it has been quiet for [`IDLE_US`] plus
//! [`GRACE_US`]. The grace covers a record admitted before the timer fired
//! but still in the writer's queue, so a visitor the timer closes is one
//! the offline grouping ([`visitors`](crate::inference::visitors)) splits
//! too. With fewer than [`OPEN_LIMIT`] visitors open at once, every
//! visitor's last live verdict reads as
//! [`infer`](crate::inference::infer) over the same records grouped
//! offline, and equals it when its wire readings' counts did not grow
//! after that verdict was written.
//!
//! [`Engine::restore`] rebuilds an engine from the log a previous run
//! left, without repeating its verdicts.
//!
//! The engine is sans-I/O: no clock, no files. Times come from the lines.

use std::collections::BTreeMap;
use std::net::IpAddr;

use serde::{Deserialize, Serialize};

use crate::evidence::{Line, RecordConsumer};
use crate::inference::{Engaged, Enrollment, IDLE_US, Inference, Rules, VisitorId, Wire};
use crate::record::{Attribution, Closed, Record};
use crate::wire::{Seen, Tracker};

/// How long past [`IDLE_US`] the timer waits before closing a visitor.
pub const GRACE_US: u64 = 60_000_000;

/// Visitors open at once, at most. The visitor quiet longest is evicted
/// to make room, and closed with [`Closed::Evicted`].
pub const OPEN_LIMIT: usize = crate::observe::STATE_LIMIT;

struct Open {
    id: VisitorId,
    last_us: u64,
    rules: Rules,
    wire: Wire,
    verdict: Option<Inference>,
}

impl Open {
    /// The verdict so far, if it has grounds and no longer reads as the
    /// last one written ([`Inference::reads_as`]).
    fn conclude(&mut self, enrollment: Option<&Enrollment>) -> Option<Attribution> {
        let inference = self.rules.inference(enrollment, &self.wire.reading);
        if !inference.has_grounds()
            || self
                .verdict
                .as_ref()
                .is_some_and(|written| written.reads_as(&inference))
        {
            return None;
        }
        self.verdict = Some(inference.clone());
        Some(Attribution::Verdict {
            visitor: self.id.clone(),
            inference: Box::new(inference),
        })
    }

    /// The record that closes this visitor, if it drew a verdict. A
    /// visitor with none left nothing in the log to close.
    fn close(self, reason: Closed) -> Option<Attribution> {
        self.verdict.map(|_| Attribution::VisitorClosed {
            visitor: self.id,
            reason,
        })
    }
}

/// The live attribution engine.
pub struct Engine {
    enrollment: Option<Enrollment>,
    open: BTreeMap<IpAddr, Open>,
    tracker: Tracker,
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
            tracker: Tracker::default(),
        })
    }

    /// Reads one line of the log, and returns what it concludes. Only
    /// trap and SSH records, and the end of a connection a visitor used,
    /// conclude anything.
    pub fn line(&mut self, line: &Line) -> Vec<Attribution> {
        let mut concluded = Vec::new();
        if let Some(seen) = self.tracker.line(line) {
            let Seen::Ended { conn, .. } = &seen;
            if let Some(open) = self.open.get_mut(&conn.client.ip())
                && line.recorded_at_us.saturating_sub(open.last_us) < IDLE_US
            {
                open.wire.seen(&seen, &self.tracker);
                concluded.extend(open.conclude(self.enrollment.as_ref()));
            }
        }
        let Some(event) = Engaged::of(line) else {
            return concluded;
        };
        let source = event.source();
        let recorded_at_us = event.recorded_at_us();
        if self
            .open
            .get(&source)
            .is_some_and(|open| recorded_at_us.saturating_sub(open.last_us) >= IDLE_US)
            && let Some(open) = self.open.remove(&source)
        {
            concluded.extend(open.close(Closed::Idle));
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
            concluded.extend(open.close(Closed::Evicted));
        }
        let open = self.open.entry(source).or_insert_with(|| Open {
            id: VisitorId {
                source,
                first: event.line().clone(),
            },
            last_us: recorded_at_us,
            rules: Rules::default(),
            wire: Wire::new(&event),
            verdict: None,
        });
        open.last_us = recorded_at_us;
        open.wire.engaged(&event, &mut self.tracker);
        if let Engaged::Trap(trap) = &event {
            open.rules.push(trap, self.enrollment.as_ref());
        }
        concluded.extend(open.conclude(self.enrollment.as_ref()));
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
            .filter_map(|open| open.close(Closed::Idle))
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::net::SocketAddr;

    use super::*;
    use crate::inference::tests::{declared, request, trap_line};
    use crate::inference::{Harness, TrapLine, infer, visitors};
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
                let inference = infer(&visitor.events, &visitor.wire, enrollment);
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

    /// Lines the live honeypot wrote before SYN records kept the TTL, with
    /// the addresses changed: opencode's MCP client opened a connection
    /// from an EC2 instance, and its fetch tool, posing as Chrome on
    /// Windows, sent a request on the same connection.
    const SHARED_CONNECTION: &str =
        include_str!("../tests/fixtures/opencode-shared-connection.jsonl");

    #[test]
    fn earlier_logs_still_read_and_show_a_pose_on_a_shared_connection() {
        let mut engine = Engine::new(None).unwrap();
        let mut verdicts = Vec::new();
        for text in SHARED_CONNECTION.lines() {
            let line: Line = serde_json::from_str(text).unwrap();
            verdicts.extend(engine.line(&line));
        }
        let Some(Attribution::Verdict { inference, .. }) = verdicts.last() else {
            panic!("no verdict: {verdicts:?}");
        };
        let stacks = &inference.wire.stacks;
        assert_eq!(stacks.len(), 2, "{stacks:?}");
        for reading in stacks {
            assert_eq!(reading.stack, crate::wire::Stack::Linux);
            assert_eq!(
                reading.link.and_then(|link| link.network),
                Some(crate::wire::Network::Ec2)
            );
            // Earlier SYN records have no TTL.
            assert_eq!(reading.initial_ttl, None);
        }
        assert_eq!(stacks[0].os, None);
        assert_eq!(stacks[1].os, Some(crate::wire::Os::Windows));
        assert_eq!(
            stacks[1].agreement,
            Some(crate::inference::Agreement::Contradicts)
        );
        // The pose alone is the verdict's ground.
        assert!(inference.model.is_none() && inference.harness.readings.is_empty());
    }

    /// Two connections the live honeypot logged during the 150-second
    /// retry hold, with the addresses changed: curl 8.5.0's, which its
    /// kernel probed a minute into the quiet, and Python 3.12 urllib's,
    /// which it never probed.
    const KEEPALIVE: &str = include_str!("../tests/fixtures/keepalive-curl-and-urllib.jsonl");

    /// A bot's raw-socket SYN with no options and a window of 1024, then its
    /// SSH connection from a Linux stack, as the live honeypot logged them,
    /// with the address changed.
    const RAW_SYN_THEN_SSH: &str = include_str!("../tests/fixtures/raw-syn-then-ssh.jsonl");

    /// Each visitor's wire reading in `log`, grouped offline, and the
    /// verdicts live attribution wrote over it.
    fn wire_of(log: &str) -> BTreeMap<IpAddr, crate::wire::WireReading> {
        let lines: Vec<Line> = log
            .lines()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        let mut engine = Engine::new(None).unwrap();
        let live = live(&mut engine, &lines);
        visitors(&lines)
            .into_iter()
            .map(|visitor| {
                let offline = infer(&visitor.events, &visitor.wire, None);
                match live.get(&visitor.id) {
                    Some(live) => assert!(live.reads_as(&offline), "{live:?}\n{offline:?}"),
                    None => assert!(!offline.has_grounds(), "{offline:?}"),
                }
                (visitor.id.source, visitor.wire)
            })
            .collect()
    }

    #[test]
    fn live_keepalive_probes_name_curl_and_their_absence_urllib() {
        use crate::wire::{Cadence, Holder};
        let wire = wire_of(KEEPALIVE);
        let curl = &wire[&IpAddr::from([198, 51, 100, 21])].keepalive;
        assert!(
            matches!(&curl[..], [r] if matches!(r.cadence, Cadence::Probed { probes: 2, .. })
                && r.holders.contains(&Holder::Curl)
                && r.claimed == Some(Holder::Curl)
                && r.agreement == Some(crate::inference::Agreement::Agrees)),
            "{curl:?}"
        );
        let urllib = &wire[&IpAddr::from([198, 51, 100, 22])].keepalive;
        assert!(
            matches!(&urllib[..], [r] if matches!(r.cadence, Cadence::Silent { quiet_ms } if quiet_ms > 149_000)
                && r.holders.contains(&Holder::PythonUrllib)
                && !r.holders.contains(&Holder::NodeFetch)
                && r.claimed == Some(Holder::PythonUrllib)
                && r.agreement == Some(crate::inference::Agreement::Agrees)),
            "{urllib:?}"
        );
    }

    #[test]
    fn a_live_raw_socket_syn_joins_the_visitor_that_logs_in_later() {
        use crate::wire::{RawShape, Said, Stack};
        let wire = wire_of(RAW_SYN_THEN_SSH);
        let bot = &wire[&IpAddr::from([198, 51, 100, 23])];
        let scan = bot.scan.as_ref().unwrap();
        assert_eq!(scan.raw_syns, 1);
        assert_eq!(scan.shapes, [RawShape::NoOptions].into());
        assert_eq!(scan.windows, [1024].into());
        assert!(scan.lead_ms.is_some_and(|lead| lead > 0), "{scan:?}");
        assert!(matches!(&bot.stacks[..], [r] if r.stack == Stack::Linux
            && matches!(&r.said, Said::SshVersion { software, comments: None } if software == "Go")));
        assert!(bot.has_grounds());
    }

    /// `RAW_SYN_THEN_SSH`'s raw SYN, then `logins` SSH connections like the
    /// one it logged, the last of them with the identification line
    /// `last_version`, a minute apart.
    fn raw_syn_then_logins(logins: u16, last_version: &str) -> Vec<Line> {
        let records: Vec<serde_json::Value> = RAW_SYN_THEN_SSH
            .lines()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        let (raw, login) = records.split_at(2);
        let mut lines: Vec<Line> = raw
            .iter()
            .map(|record| serde_json::from_value(record.clone()).unwrap())
            .collect();
        let mut sequence = 20_000;
        for n in 1..=logins {
            let shift = u64::from(n) * MINUTE;
            for record in login {
                let mut record = record.clone();
                sequence += 1;
                record["sequence"] = sequence.into();
                let recorded = record["recorded_at_us"].as_u64().unwrap() + shift;
                record["recorded_at_us"] = recorded.into();
                let event = &mut record["event"];
                let at = event["at_us"].as_u64().unwrap() + shift;
                event["at_us"] = at.into();
                let port = format!("198.51.100.23:{}", 30_000 + n);
                if event["event"] == "ssh" {
                    event["ssh"]["peer"] = port.into();
                    if n == logins {
                        event["ssh"]["software"] = last_version.into();
                    }
                } else {
                    event["src"] = port.into();
                    let seq = 1_000_000 * u64::from(n);
                    event["seq"] = seq.into();
                    if event["event"] == "network" {
                        event["fact"]["seq"] = seq.into();
                    }
                }
                lines.push(serde_json::from_value(record).unwrap());
            }
        }
        lines
    }

    /// A bot that sent a raw SYN and then logs in over and over draws one
    /// verdict, however many times it logs in. A login that reads another
    /// way, naming Windows from the same Linux stack, draws another.
    #[test]
    fn repeat_connections_of_one_kind_write_no_new_verdict() {
        let verdicts = |lines: &[Line]| -> Vec<Inference> {
            let mut engine = Engine::new(None).unwrap();
            lines
                .iter()
                .flat_map(|line| engine.line(line))
                .filter_map(|record| match record {
                    Attribution::Verdict { inference, .. } => Some(*inference),
                    Attribution::VisitorClosed { .. } => None,
                })
                .collect()
        };
        let same = verdicts(&raw_syn_then_logins(20, "Go"));
        assert_eq!(same.len(), 1, "{same:?}");
        assert!(same[0].wire.scan.as_ref().is_some_and(|s| s.raw_syns == 1));
        let other = verdicts(&raw_syn_then_logins(20, "OpenSSH_for_Windows_9.5"));
        assert_eq!(other.len(), 2, "{other:?}");
        let stacks = &other[1].wire.stacks;
        assert_eq!(stacks.len(), 2, "{stacks:?}");
        assert_eq!(stacks[0].connections, 19);
        assert_eq!(stacks[1].os, Some(crate::wire::Os::Windows));
        assert_eq!(
            stacks[1].agreement,
            Some(crate::inference::Agreement::Contradicts)
        );
    }

    #[test]
    fn a_verdict_is_written_only_when_it_changes() {
        let lines: Vec<_> = (1..=3)
            .map(|n| trap_line(n, n * 1_000_000, address(1), declared()))
            .collect();
        let mut engine = Engine::new(None).unwrap();
        let concluded: Vec<_> = lines.iter().map(|line| engine.line(line).len()).collect();
        assert_eq!(concluded, [1, 0, 0]);
    }

    /// A crawler that only fetches pages, and a payout with nothing
    /// before it, read no rule and declare nothing: no verdict is
    /// written for them, and their visitors close without a record. A
    /// record with grounds from the same address then draws one.
    #[test]
    fn a_visitor_without_grounds_draws_no_verdict() {
        let mut engine = Engine::new(None).unwrap();
        let empty = [
            request("/", 0),
            request("/favicon.ico", 0),
            TrapEvent::Payout {
                payout: "approved".into(),
            },
        ];
        for (n, trap) in empty.into_iter().enumerate() {
            let line = trap_line(n as u64 + 1, n as u64 * 1_000_000, address(1), trap);
            assert!(engine.line(&line).is_empty(), "record {n}");
        }
        assert!(engine.tick(IDLE_US + GRACE_US + 3_000_000).is_empty());
        assert!(engine.open.is_empty());
        let crawled = trap_line(4, 10 * MINUTE, address(2), request("/", 0));
        assert!(engine.line(&crawled).is_empty());
        let concluded = engine.line(&trap_line(5, 11 * MINUTE, address(2), declared()));
        assert!(matches!(
            &concluded[..],
            [Attribution::Verdict { inference, .. }] if inference.has_grounds()
        ));
    }

    #[test]
    fn the_timer_closes_a_visitor_only_after_the_idle_time_and_the_grace() {
        let mut engine = Engine::new(None).unwrap();
        let line = trap_line(1, 5 * MINUTE, address(1), declared());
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
        let next = engine.line(&trap_line(2, 5 * MINUTE + IDLE_US, address(1), declared()));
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
            engine.line(&trap_line(n as u64 + 1, n as u64 + 1, src, declared()));
        }
        let concluded = engine.line(&trap_line(0, 1_000_000_000, address(1), declared()));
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
            // The writer puts each verdict on a line of its own after the
            // line that led to it.
            for record in first.line(line) {
                written.push(Line {
                    event: crate::evidence::Event {
                        record: Record::Attribution(record),
                        capture: None,
                        capture_id: None,
                    },
                    ..line.clone()
                });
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
