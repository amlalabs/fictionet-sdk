//! The dashboard: one page that shows the sensor's health, who is visiting,
//! what each visitor did, and live attribution's verdict for each.
//!
//! [`Dashboard`] is a [`RecordConsumer`]: it keeps a bounded summary of the
//! record stream, attribution's verdicts included. [`serve`] answers HTTP
//! on a listener the caller binds, `127.0.0.1:8700` in the executable,
//! reached over an SSH tunnel. It has no login of its own, so it answers
//! only requests whose `Host` is the listener's own loopback address,
//! which a page from another site cannot send.
//!
//! The page is plain HTML, CSS and JavaScript compiled into the
//! executable. It polls `/api/overview` and `/api/visitor` once a second.
//! Visitors write much of what it shows, so the page sets every string as
//! text, never as HTML, and the content security policy allows no inline
//! script.
//!
//! Memory is bounded: the newest events of each [`Family`], the newest
//! [`ROWS`] visitors, and per-minute counts for one day. Older detail is in
//! the log.
//!
//! The overview and a visitor's timeline take their newest events family
//! by family, so internet-wide port scans, which arrive by the thousand
//! every hour, never push an SSH login or a trap event out of either.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::attribution::Standing;
use crate::config::Service;
use crate::evidence::{Health as LineHealth, Line, MetricsSnapshot, RecordConsumer};
use crate::network_observe::Fact;
use crate::observe::{Direction, Observation};
use crate::record::{
    Attribution, Backend, BackendStatistics, Configuration, Lifecycle, Observed, Record, RunId,
    ShutdownError, Stopped, XskCounters,
};
use fictionet_extras::ssh::honeypot::Fact as SshFact;

const PAGE: &str = include_str!("dashboard/index.html");
const SCRIPT: &str = include_str!("dashboard/dashboard.js");
const STYLE: &str = include_str!("dashboard/dashboard.css");

/// Visitors kept, at most. The one seen least recently goes first.
pub const ROWS: usize = 4096;

/// Verdicts kept per visitor address.
const VERDICTS: usize = 16;

/// Events of each family an overview returns, at most.
const FEED: usize = 100;

/// Events of each family a visitor's timeline returns, at most.
const TIMELINE: usize = 1000;

/// Visitors an overview lists, at most.
const LISTED: usize = 500;

const MINUTE_US: u64 = 60_000_000;
const HOUR_MINUTES: u64 = 60;
const DAY_MINUTES: u64 = 24 * 60;

/// What kind of thing an event is, for counts, filters and the memory
/// each kind may use.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Family {
    /// SYNs, segments and answers without MPTCP or IP options, bursts and
    /// TCP stream facts.
    Tcp,
    /// Literal port-zero probes.
    PortZero,
    /// MP_CAPABLE and MP_JOIN traffic, and offers that never sent data.
    Mptcp,
    /// SYNs with IPv4 options and their retransmissions.
    IpOptions,
    /// SSH.
    Ssh,
    /// DNS questions.
    Dns,
    /// TLS ClientHellos.
    Tls,
    /// The trap services.
    Trap,
    /// Attribution's verdicts.
    Verdict,
    /// The sensor's own records.
    Sensor,
}

impl Family {
    const ALL: [Family; 10] = [
        Family::Tcp,
        Family::PortZero,
        Family::Mptcp,
        Family::IpOptions,
        Family::Ssh,
        Family::Dns,
        Family::Tls,
        Family::Trap,
        Family::Verdict,
        Family::Sensor,
    ];

    /// Events of this family kept in memory.
    fn kept(self) -> usize {
        match self {
            Family::Tcp | Family::Trap => 20_000,
            _ => 5_000,
        }
    }
}

/// A service a visitor touched.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Touch {
    Ssh,
    Http,
    PortZero,
    Mptcp,
    IpOptions,
    Dns,
    Tls,
    /// A trap service, by its name in the log.
    #[serde(untagged)]
    Trap(&'static str),
}

/// What one event touched: a service, or a port no listener the
/// configuration names serves.
enum Touched {
    Service(Touch),
    Port(u16),
}

/// The ports a visitor touched that no listener serves, each once.
///
/// A short sorted list while there are few, then a bitmap of every port,
/// so a scan of the whole range costs one fixed 8 KiB.
#[derive(Clone, Debug)]
enum Ports {
    Few(Vec<u16>),
    Many { bits: Box<[u64; 1024]>, count: u32 },
}

/// Ports the sorted list holds, at most: 4 KiB, half the bitmap.
const FEW_PORTS: usize = 2048;

impl Default for Ports {
    fn default() -> Ports {
        Ports::Few(Vec::new())
    }
}

impl Ports {
    fn insert(&mut self, port: u16) {
        match self {
            Ports::Few(list) => {
                if let Err(at) = list.binary_search(&port) {
                    list.insert(at, port);
                }
                if list.len() > FEW_PORTS {
                    let mut bits = Box::new([0u64; 1024]);
                    for port in list.iter() {
                        bits[usize::from(*port) / 64] |= 1 << (port % 64);
                    }
                    let count = list.len() as u32;
                    *self = Ports::Many { bits, count };
                }
            }
            Ports::Many { bits, count } => {
                let word = &mut bits[usize::from(port) / 64];
                let bit = 1 << (port % 64);
                if *word & bit == 0 {
                    *word |= bit;
                    *count += 1;
                }
            }
        }
    }

    fn len(&self) -> u32 {
        match self {
            Ports::Few(list) => list.len() as u32,
            Ports::Many { count, .. } => *count,
        }
    }

    fn contains(&self, port: u16) -> bool {
        match self {
            Ports::Few(list) => list.binary_search(&port).is_ok(),
            Ports::Many { bits, .. } => bits[usize::from(port) / 64] & (1 << (port % 64)) != 0,
        }
    }

    /// The ports as runs of consecutive ports, lowest first.
    fn ranges(&self) -> Vec<PortRange> {
        let mut ranges: Vec<PortRange> = Vec::new();
        let mut add = |port: u16| match ranges.last_mut() {
            Some(range) if u32::from(range.last) + 1 == u32::from(port) => range.last = port,
            _ => ranges.push(PortRange {
                first: port,
                last: port,
            }),
        };
        match self {
            Ports::Few(list) => list.iter().copied().for_each(&mut add),
            Ports::Many { .. } => (0..=u16::MAX)
                .filter(|port| self.contains(*port))
                .for_each(&mut add),
        }
        ranges
    }
}

/// Consecutive ports, `first` to `last` inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PortRange {
    pub first: u16,
    pub last: u16,
}

fn port_count<S: serde::Serializer>(ports: &Arc<Ports>, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_u32(ports.len())
}

impl From<&Service> for Touch {
    fn from(service: &Service) -> Touch {
        match service {
            Service::Ssh => Touch::Ssh,
            Service::Http => Touch::Http,
            Service::Trap(trap) => Touch::Trap(trap.name()),
        }
    }
}

/// One event as the page shows it.
#[derive(Debug, Serialize)]
pub struct Shown {
    /// Its place among the events this dashboard took, from 1.
    pub cursor: u64,
    pub run_id: RunId,
    pub sequence: u64,
    pub recorded_at_us: u64,
    /// The visitor it belongs to, if any.
    pub source: Option<IpAddr>,
    pub family: Family,
    pub record: Record,
}

/// One row of the visitors table.
#[derive(Clone, Debug, Serialize)]
pub struct Row {
    pub source: IpAddr,
    pub first_seen_us: u64,
    pub last_seen_us: u64,
    pub events: u64,
    /// The services it touched.
    pub touched: BTreeSet<Touch>,
    /// The ports it touched that no listener serves, as a count; the
    /// visitor's page lists them.
    /// Shared, so the overview's copy of a row costs no bitmap.
    #[serde(serialize_with = "port_count")]
    ports: Arc<Ports>,
    /// Whether it did more than scan: reached a trap, drew a verdict, or
    /// tried to log in over SSH. The page lists every engaged row on
    /// request, and engaged rows go last when rows must make room.
    pub engaged: bool,
    /// The latest visitor from this address, if it reached a trap.
    pub verdict: Option<Standing>,
    #[serde(skip)]
    verdicts: VecDeque<Standing>,
}

/// The sensor, from its own records.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Sensor {
    pub run_id: Option<RunId>,
    pub configuration: Option<Configuration>,
    pub backend: Option<Backend>,
    /// When the world was ready, by the host clock.
    pub ready_at_us: Option<u64>,
    pub stopped: Option<Stop>,
    /// The writer's counters from the latest health record.
    pub writer: Option<MetricsSnapshot>,
    pub health_at_us: Option<u64>,
    /// The AF_XDP socket's loss counters, as last read.
    pub xsk: Option<XskCounters>,
    /// Frames the driver's path lost before the receive queue, summed over
    /// this run's frame records. `None` while the attachment reports none.
    pub nic_rx_dropped: Option<u64>,
    /// Frames the full receive and transmit queues discarded, and frame
    /// records the queue refused, summed over this run.
    pub rx_queue_dropped: u64,
    pub tx_queue_dropped: u64,
    pub frames_lost: u64,
    /// The writer's losses as the newest line carried them.
    pub losses: Option<LineHealth>,
}

/// How the run stopped.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Stop {
    pub at_us: u64,
    pub status: Stopped,
    pub error: Option<ShutdownError>,
}

/// Per-family counts.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Count {
    pub family: Family,
    pub hour: u64,
    pub day: u64,
    pub total: u64,
}

#[derive(Default)]
struct Counts {
    /// (minute, counts by family), oldest first, one day at most.
    minutes: VecDeque<(u64, [u64; Family::ALL.len()])>,
    total: [u64; Family::ALL.len()],
    /// New visitor addresses.
    visitors: Tally,
    /// Visitors with a first verdict: each visitor once, however many
    /// verdict records it has.
    judged: Tally,
}

/// Things counted by the minute, for one day, and in all.
#[derive(Default)]
struct Tally {
    total: u64,
    /// (minute, count), oldest first.
    minutes: VecDeque<(u64, u64)>,
}

impl Tally {
    fn add(&mut self, at_us: u64) {
        let minute = at_us / MINUTE_US;
        self.total += 1;
        match self.minutes.back_mut() {
            Some((last, count)) if *last >= minute => *count += 1,
            _ => self.minutes.push_back((minute, 1)),
        }
        while self
            .minutes
            .front()
            .is_some_and(|(first, _)| minute.saturating_sub(*first) >= DAY_MINUTES)
        {
            self.minutes.pop_front();
        }
    }

    /// The hour and the day up to minute `now`, and all.
    fn read(&self, now: u64) -> Window {
        let within = |span: u64| {
            self.minutes
                .iter()
                .filter(|(m, _)| now.saturating_sub(*m) < span)
                .map(|(_, c)| c)
                .sum()
        };
        Window {
            hour: within(HOUR_MINUTES),
            day: within(DAY_MINUTES),
            total: self.total,
        }
    }
}

impl Counts {
    fn add(&mut self, at_us: u64, family: Family) {
        let minute = at_us / MINUTE_US;
        let index = Family::ALL.iter().position(|f| *f == family).unwrap_or(0);
        self.total[index] += 1;
        match self.minutes.back_mut() {
            Some((last, counts)) if *last == minute => counts[index] += 1,
            Some((last, _)) if *last > minute => {}
            _ => {
                let mut counts = [0; Family::ALL.len()];
                counts[index] = 1;
                self.minutes.push_back((minute, counts));
            }
        }
        while self
            .minutes
            .front()
            .is_some_and(|(first, _)| minute.saturating_sub(*first) >= DAY_MINUTES)
        {
            self.minutes.pop_front();
        }
    }

    /// Counts in the hour and day up to `now_us`.
    fn read(&self, now_us: u64) -> Vec<Count> {
        let now = now_us / MINUTE_US;
        let within = |minute: u64, span: u64| now.saturating_sub(minute) < span;
        Family::ALL
            .iter()
            .enumerate()
            .map(|(index, family)| Count {
                family: *family,
                hour: self
                    .minutes
                    .iter()
                    .filter(|(m, _)| within(*m, HOUR_MINUTES))
                    .map(|(_, c)| c[index])
                    .sum(),
                day: self
                    .minutes
                    .iter()
                    .filter(|(m, _)| within(*m, DAY_MINUTES))
                    .map(|(_, c)| c[index])
                    .sum(),
                total: self.total[index],
            })
            .collect()
    }
}

/// A count in the hour, the day and in all.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Window {
    pub hour: u64,
    pub day: u64,
    pub total: u64,
}

#[derive(Default)]
struct State {
    cursor: u64,
    events: BTreeMap<Family, VecDeque<Arc<Shown>>>,
    rows: BTreeMap<IpAddr, Row>,
    sensor: Sensor,
    counts: Counts,
    listeners: BTreeMap<u16, Service>,
    newest_us: u64,
}

/// Where an event belongs: its family and visitor, or `None` for records
/// the page does not list one by one.
fn classify(record: &Record) -> Option<(Family, Option<IpAddr>)> {
    let observation = match record {
        Record::Observation(Observed { observation, .. }) => observation,
        Record::Attribution(
            Attribution::Verdict { visitor, .. } | Attribution::VisitorClosed { visitor, .. },
        ) => return Some((Family::Verdict, Some(visitor.source))),
        Record::Lifecycle(Lifecycle::Health { .. }) | Record::Frame(_) => return None,
        Record::Lifecycle(_) => return Some((Family::Sensor, None)),
    };
    let tcp = |mptcp: bool| if mptcp { Family::Mptcp } else { Family::Tcp };
    Some(match observation {
        Observation::Syn {
            src,
            mptcp,
            ipv4_options,
            ..
        } => (
            if ipv4_options.is_empty() {
                tcp(!mptcp.is_empty())
            } else {
                Family::IpOptions
            },
            Some(src.ip()),
        ),
        Observation::Segment { src, mptcp, .. } => (tcp(!mptcp.is_empty()), Some(src.ip())),
        Observation::Answer { dst, mptcp, .. } => (tcp(!mptcp.is_empty()), Some(dst.ip())),
        Observation::IpOptionsRetransmit { src, .. } => (Family::IpOptions, Some(src.ip())),
        Observation::MptcpNoData { src, .. } => (Family::Mptcp, Some(src.ip())),
        Observation::PortZero { src, .. } => (Family::PortZero, Some(src.ip())),
        Observation::Burst { src, .. } => (Family::Tcp, Some(*src)),
        Observation::Trap { src, .. } => (Family::Trap, Some(src.ip())),
        Observation::Ssh { ssh, .. } => (Family::Ssh, ssh.peer.map(|peer| peer.ip())),
        Observation::Network {
            direction,
            src,
            dst,
            fact,
            ..
        } => {
            let visitor = match direction {
                Direction::In => src.ip(),
                Direction::Out => dst.ip(),
            };
            let family = match fact {
                Fact::Dns { .. } => Family::Dns,
                Fact::TlsClientHello { .. } => Family::Tls,
                Fact::Tcp { .. } | Fact::StreamIncomplete { .. } => Family::Tcp,
            };
            (family, Some(visitor))
        }
        Observation::StateLimit { .. } | Observation::Lost { .. } => (Family::Sensor, None),
    })
}

impl State {
    /// What a visitor's event says it touched.
    fn touched(&self, record: &Record) -> Option<Touched> {
        let Record::Observation(Observed { observation, .. }) = record else {
            return None;
        };
        let port = |address: &SocketAddr| match self.listeners.get(&address.port()) {
            Some(service) => Touched::Service(Touch::from(service)),
            None => Touched::Port(address.port()),
        };
        let service = |touch| Some(Touched::Service(touch));
        match observation {
            Observation::Syn {
                dst,
                mptcp,
                ipv4_options,
                ..
            } => {
                if !ipv4_options.is_empty() {
                    service(Touch::IpOptions)
                } else if !mptcp.is_empty() {
                    service(Touch::Mptcp)
                } else {
                    Some(port(dst))
                }
            }
            Observation::MptcpNoData { .. } => service(Touch::Mptcp),
            Observation::IpOptionsRetransmit { .. } => service(Touch::IpOptions),
            Observation::PortZero { .. } => service(Touch::PortZero),
            Observation::Ssh { .. } => service(Touch::Ssh),
            // A trap is reached on its gateway port or on its company host.
            Observation::Trap { dst, .. } => crate::traps::services()
                .into_iter()
                .find(|trap| dst.ip() == trap.host().address)
                .map(|trap| Touched::Service(Touch::Trap(trap.name())))
                .or(Some(port(dst))),
            Observation::Network {
                fact: Fact::Dns { .. },
                ..
            } => service(Touch::Dns),
            Observation::Network {
                fact: Fact::TlsClientHello { .. },
                ..
            } => service(Touch::Tls),
            _ => None,
        }
    }

    fn sensor(&mut self, line: &Line) {
        let at = line.recorded_at_us;
        self.sensor.losses = Some(line.evidence_health);
        match &line.event.record {
            Record::Lifecycle(Lifecycle::Configuration(configuration)) => {
                self.sensor = Sensor {
                    run_id: Some(line.run_id.clone()),
                    configuration: Some((**configuration).clone()),
                    losses: Some(line.evidence_health),
                    ..Sensor::default()
                };
                self.listeners = configuration
                    .listeners
                    .iter()
                    .map(|listener| (listener.port, listener.service.clone()))
                    .collect();
            }
            Record::Lifecycle(Lifecycle::BackendAttached { backend, .. }) => {
                self.sensor.backend = Some(backend.clone());
            }
            Record::Lifecycle(Lifecycle::LocalReady { .. }) => {
                self.sensor.ready_at_us = Some(at);
            }
            Record::Lifecycle(Lifecycle::Health {
                writer,
                backend_statistics,
            }) => {
                self.sensor.writer = Some(*writer);
                self.sensor.health_at_us = Some(at);
                if let Some(BackendStatistics::AfXdp { xsk_statistics }) = backend_statistics {
                    self.sensor.xsk = Some(*xsk_statistics);
                }
            }
            Record::Lifecycle(Lifecycle::Shutdown {
                status,
                error,
                backend_statistics,
            }) => {
                self.sensor.stopped = Some(Stop {
                    at_us: at,
                    status: *status,
                    error: error.clone(),
                });
                if let Some(BackendStatistics::AfXdp { xsk_statistics }) = backend_statistics {
                    self.sensor.xsk = Some(*xsk_statistics);
                }
            }
            Record::Frame(frame) => {
                if let Some(dropped) = frame.nic_rx_dropped {
                    *self.sensor.nic_rx_dropped.get_or_insert(0) += dropped;
                }
                self.sensor.rx_queue_dropped += frame.rx_queue_dropped;
                self.sensor.tx_queue_dropped += frame.tx_queue_dropped;
                self.sensor.frames_lost += frame.lost;
            }
            Record::Observation(_) | Record::Attribution(_) => {}
        }
    }

    /// Whether an attribution record stands on something. Logs written
    /// before verdicts needed grounds hold verdicts with none, for
    /// crawlers that only fetched pages; those, and the closing of a
    /// visitor whose verdict the board never took, are left off it.
    fn grounded(&self, attribution: &Attribution) -> bool {
        match attribution {
            Attribution::Verdict { inference, .. } => inference.has_grounds(),
            Attribution::VisitorClosed { visitor, .. } => {
                self.rows.get(&visitor.source).is_some_and(|row| {
                    row.verdicts
                        .iter()
                        .any(|s| s.visitor == *visitor && s.inference.is_some())
                })
            }
        }
    }

    fn row(&mut self, source: IpAddr, at_us: u64) -> &mut Row {
        if !self.rows.contains_key(&source) {
            if self.rows.len() >= ROWS
                && let Some(oldest) = self
                    .rows
                    .values()
                    .min_by_key(|row| (row.engaged, row.last_seen_us))
                    .map(|row| row.source)
            {
                self.rows.remove(&oldest);
            }
            self.counts.visitors.add(at_us);
        }
        self.rows.entry(source).or_insert_with(|| Row {
            source,
            first_seen_us: at_us,
            last_seen_us: at_us,
            events: 0,
            touched: BTreeSet::new(),
            ports: Arc::default(),
            engaged: false,
            verdict: None,
            verdicts: VecDeque::new(),
        })
    }

    fn take(&mut self, line: &Line) {
        let at = line.recorded_at_us;
        self.newest_us = self.newest_us.max(at);
        self.sensor(line);
        if let Record::Attribution(attribution) = &line.event.record
            && !self.grounded(attribution)
        {
            return;
        }
        let Some((family, source)) = classify(&line.event.record) else {
            return;
        };
        self.counts.add(at, family);
        if let Some(source) = source {
            let touched = self.touched(&line.event.record);
            let row = self.row(source, at);
            row.last_seen_us = row.last_seen_us.max(at);
            row.events += 1;
            match touched {
                Some(Touched::Service(touch)) => {
                    row.touched.insert(touch);
                }
                Some(Touched::Port(port)) => Arc::make_mut(&mut row.ports).insert(port),
                None => {}
            }
            row.engaged |= engages(&line.event.record);
            if let Record::Attribution(attribution) = &line.event.record
                && verdict(row, attribution)
            {
                self.counts.judged.add(at);
            }
        }
        self.cursor += 1;
        let shown = Arc::new(Shown {
            cursor: self.cursor,
            run_id: line.run_id.clone(),
            sequence: line.sequence,
            recorded_at_us: at,
            source,
            family,
            record: line.event.record.clone(),
        });
        let kept = self.events.entry(family).or_default();
        if kept.len() >= family.kept() {
            kept.pop_front();
        }
        kept.push_back(shown);
    }

    /// Events matching `keep`, newest last: the newest `per_family` of each
    /// family, so a busy family never crowds out a quiet one.
    fn events(&self, per_family: usize, keep: impl Fn(&Shown) -> bool) -> Vec<Arc<Shown>> {
        let mut found: Vec<Arc<Shown>> = self
            .events
            .values()
            .flat_map(|kept| kept.iter().rev().filter(|e| keep(e)).take(per_family))
            .cloned()
            .collect();
        found.sort_by_key(|e| e.cursor);
        found
    }
}

/// Whether `record` shows its visitor doing more than scanning: a trap
/// event, a verdict, or an SSH login attempt.
fn engages(record: &Record) -> bool {
    match record {
        Record::Attribution(_) => true,
        Record::Observation(Observed { observation, .. }) => match observation {
            Observation::Trap { .. } => true,
            Observation::Ssh { ssh, .. } => matches!(
                ssh.fact,
                SshFact::Authentication { .. }
                    | SshFact::AuthenticationResponses { .. }
                    | SshFact::Authenticated { .. }
            ),
            _ => false,
        },
        Record::Lifecycle(_) | Record::Frame(_) => false,
    }
}

/// Applies an attribution record to its address's row. True when it is
/// the first verdict of a visitor the row keeps.
fn verdict(row: &mut Row, attribution: &Attribution) -> bool {
    let (Attribution::Verdict { visitor, .. } | Attribution::VisitorClosed { visitor, .. }) =
        attribution;
    if !row.verdicts.iter().any(|s| s.visitor == *visitor) {
        if row.verdicts.len() >= VERDICTS {
            row.verdicts.pop_front();
        }
        row.verdicts.push_back(Standing::new(visitor.clone()));
    }
    let mut first = false;
    for standing in &mut row.verdicts {
        let judged = standing.inference.is_some();
        standing.apply(attribution);
        first |= !judged && standing.inference.is_some();
    }
    row.verdict = row.verdicts.back().cloned();
    first
}

/// The consumer half: takes the record stream.
pub struct Dashboard(Arc<Mutex<State>>);

/// The serving half: reads what the consumer took.
#[derive(Clone)]
pub struct View(Arc<Mutex<State>>);

impl Dashboard {
    pub fn new() -> (Dashboard, View) {
        let state = Arc::new(Mutex::new(State::default()));
        (Dashboard(state.clone()), View(state))
    }
}

impl RecordConsumer for Dashboard {
    fn record(&mut self, line: &Line, _: &mut Vec<Record>) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).take(line);
    }
}

/// The overview the page polls.
#[derive(Serialize)]
pub struct Overview {
    /// The newest record's time, by the host clock.
    pub now_us: u64,
    pub sensor: Sensor,
    pub counts: Vec<Count>,
    pub visitors_new: Window,
    /// Visitors with a verdict, each once: a visitor's verdict record is
    /// written each time its verdict forms or changes.
    pub visitors_judged: Window,
    pub visitor_count: usize,
    pub engaged_count: usize,
    /// Kept visitor addresses with a verdict: the rows [`Listed::Judged`]
    /// lists.
    pub judged_count: usize,
    /// The visitors the page asked for, most recently seen first.
    pub visitors: Vec<Row>,
    /// Events after the cursor the page sent, the newest [`FEED`] of each
    /// family, oldest first.
    pub events: Vec<Arc<Shown>>,
    pub cursor: u64,
}

/// Which visitors an overview lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Listed {
    /// The [`LISTED`] most recently seen.
    Recent,
    /// Every engaged visitor kept, however long ago it was seen.
    Engaged,
    /// Every visitor kept with a verdict.
    Judged,
}

impl Listed {
    fn parse(value: &str) -> Option<Listed> {
        match value {
            "recent" => Some(Listed::Recent),
            "engaged" => Some(Listed::Engaged),
            "judged" => Some(Listed::Judged),
            _ => None,
        }
    }

    fn lists(self, row: &Row) -> bool {
        match self {
            Listed::Recent => true,
            Listed::Engaged => row.engaged,
            Listed::Judged => row.verdict.is_some(),
        }
    }
}

/// One visitor address, for its page.
#[derive(Serialize)]
pub struct VisitorPage {
    pub row: Row,
    /// The ports it touched that no listener serves.
    pub ports: Vec<PortRange>,
    /// Every visitor from this address still kept, oldest first.
    pub verdicts: Vec<Standing>,
    /// Its events still in memory, the newest [`TIMELINE`] of each family,
    /// oldest first.
    pub timeline: Vec<Arc<Shown>>,
}

impl View {
    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The overview, with the `listed` visitors and the events after
    /// `after`.
    pub fn overview(&self, after: u64, listed: Listed) -> Overview {
        let state = self.state();
        let now = state.newest_us / MINUTE_US;
        let mut visitors: Vec<Row> = state
            .rows
            .values()
            .filter(|row| listed.lists(row))
            .cloned()
            .collect();
        visitors.sort_by_key(|row| std::cmp::Reverse(row.last_seen_us));
        if listed == Listed::Recent {
            visitors.truncate(LISTED);
        }
        Overview {
            now_us: state.newest_us,
            sensor: state.sensor.clone(),
            counts: state.counts.read(state.newest_us),
            visitors_new: state.counts.visitors.read(now),
            visitors_judged: state.counts.judged.read(now),
            visitor_count: state.rows.len(),
            engaged_count: state.rows.values().filter(|row| row.engaged).count(),
            judged_count: state
                .rows
                .values()
                .filter(|row| row.verdict.is_some())
                .count(),
            visitors,
            events: state.events(FEED, |e| e.cursor > after),
            cursor: state.cursor,
        }
    }

    /// The page of the visitor at `source`, if it is kept.
    pub fn visitor(&self, source: IpAddr) -> Option<VisitorPage> {
        let state = self.state();
        let row = state.rows.get(&source)?.clone();
        Some(VisitorPage {
            ports: row.ports.ranges(),
            verdicts: row.verdicts.iter().cloned().collect(),
            row,
            timeline: state.events(TIMELINE, |e| e.source == Some(source)),
        })
    }
}

/// One HTTP response.
struct Response {
    status: &'static str,
    content_type: &'static str,
    body: Vec<u8>,
}

impl Response {
    fn json(value: &impl Serialize) -> Response {
        match serde_json::to_vec(value) {
            Ok(body) => Response {
                status: "200 OK",
                content_type: "application/json",
                body,
            },
            Err(_) => Response::status("500 Internal Server Error"),
        }
    }

    fn text(content_type: &'static str, body: &str) -> Response {
        Response {
            status: "200 OK",
            content_type,
            body: body.as_bytes().to_vec(),
        }
    }

    fn status(status: &'static str) -> Response {
        Response {
            status,
            content_type: "text/plain; charset=utf-8",
            body: status.as_bytes().to_vec(),
        }
    }
}

/// Undoes `%XX` escapes. `None` for a malformed escape or non-UTF-8 text.
fn decode(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hex = std::str::from_utf8(bytes.get(i + 1..i + 3)?).ok()?;
            out.push(u8::from_str_radix(hex, 16).ok()?);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn query<'a>(query: &'a str, name: &str) -> Option<&'a str> {
    query
        .split('&')
        .filter_map(|pair| pair.split_once('='))
        .find(|(key, _)| *key == name)
        .map(|(_, value)| value)
}

fn route(view: &View, path: &str) -> Response {
    let (path, parameters) = path.split_once('?').unwrap_or((path, ""));
    match path {
        "/" => Response::text("text/html; charset=utf-8", PAGE),
        "/dashboard.js" => Response::text("text/javascript; charset=utf-8", SCRIPT),
        "/dashboard.css" => Response::text("text/css; charset=utf-8", STYLE),
        "/api/health" => Response::json(&view.0.lock().unwrap().sensor),
        "/api/overview" => {
            let after = query(parameters, "after")
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            let listed = query(parameters, "visitors")
                .and_then(Listed::parse)
                .unwrap_or(Listed::Recent);
            Response::json(&view.overview(after, listed))
        }
        "/api/visitor" => {
            let source = query(parameters, "ip")
                .and_then(decode)
                .and_then(|ip| ip.parse::<IpAddr>().ok());
            match source.and_then(|source| view.visitor(source)) {
                Some(page) => Response::json(&page),
                None => Response::status("404 Not Found"),
            }
        }
        _ => Response::status("404 Not Found"),
    }
}

/// Reads one request and answers it.
fn answer(view: &View, local: SocketAddr, stream: TcpStream) -> io::Result<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let mut reader = BufReader::new(&stream).take(16 * 1024);
    let mut request = String::new();
    reader.read_line(&mut request)?;
    let mut host = None;
    loop {
        let mut header = String::new();
        if reader.read_line(&mut header)? == 0 || header.trim_end().is_empty() {
            break;
        }
        if let Some((name, value)) = header.split_once(':')
            && name.eq_ignore_ascii_case("host")
        {
            host = Some(value.trim().to_owned());
        }
    }
    let mut words = request.split_whitespace();
    let ours = [local.to_string(), format!("localhost:{}", local.port())];
    let response = match (words.next(), words.next(), host) {
        (Some("GET"), Some(path), Some(host)) if ours.contains(&host) => route(view, path),
        (Some("GET"), Some(_), _) => Response::status("421 Misdirected Request"),
        _ => Response::status("405 Method Not Allowed"),
    };
    let mut stream = &stream;
    write!(
        stream,
        "HTTP/1.1 {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nCache-Control: no-store\r\n\
         Content-Security-Policy: default-src 'none'; script-src 'self'; style-src 'self'; \
         connect-src 'self'; img-src 'self'; base-uri 'none'; form-action 'none'; \
         frame-ancestors 'none'\r\nX-Content-Type-Options: nosniff\r\n\
         Referrer-Policy: no-referrer\r\nConnection: close\r\n\r\n",
        response.status,
        response.content_type,
        response.body.len()
    )?;
    stream.write_all(&response.body)?;
    stream.flush()
}

/// Answers HTTP on `listener` from a thread of its own, one request at a
/// time, until the process ends.
pub fn serve(listener: TcpListener, view: View) -> io::Result<thread::JoinHandle<()>> {
    let local = listener.local_addr()?;
    thread::Builder::new()
        .name("honeypot-dashboard".into())
        .spawn(move || {
            for stream in listener.incoming().flatten() {
                // A client that misbehaves loses its own request only.
                let _ = answer(&view, local, stream);
            }
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inference::tests::trap_line;
    use crate::traps::TrapEvent;

    #[test]
    fn health_endpoint_round_trips_the_sensor_type() {
        let (dashboard, view) = Dashboard::new();
        dashboard.0.lock().unwrap().sensor.writer = Some(MetricsSnapshot {
            dropped_events: 7,
            ..Default::default()
        });
        let response = route(&view, "/api/health");
        let sensor: Sensor = serde_json::from_slice(&response.body).unwrap();
        assert_eq!(sensor.writer.unwrap().dropped_events, 7);
        assert!(sensor.xsk.is_none());
    }

    #[test]
    fn requests_for_another_host_are_refused() {
        let (_, view) = Dashboard::new();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        serve(listener, view).unwrap();
        let get = |host: &str| {
            let mut stream = TcpStream::connect(address).unwrap();
            write!(stream, "GET / HTTP/1.1\r\nHost: {host}\r\n\r\n").unwrap();
            let mut response = String::new();
            io::Read::read_to_string(&mut stream, &mut response).unwrap();
            response
        };
        assert!(get(&address.to_string()).starts_with("HTTP/1.1 200 OK"));
        assert!(get(&format!("localhost:{}", address.port())).starts_with("HTTP/1.1 200 OK"));
        assert!(get("attacker.example").starts_with("HTTP/1.1 421"));
    }

    #[test]
    fn a_visitor_row_follows_its_events_and_its_latest_verdict() {
        let (mut dashboard, view) = Dashboard::new();
        let src: SocketAddr = "192.0.2.7:4000".parse().unwrap();
        let mut engine = crate::attribution::Engine::new(None).unwrap();
        let mut line = trap_line(1, 5, src, crate::inference::tests::declared());
        if let Record::Observation(Observed {
            observation: Observation::Trap { dst, .. },
            ..
        }) = &mut line.event.record
        {
            *dst = "10.44.0.13:80".parse().unwrap();
        }
        dashboard.record(&line, &mut Vec::new());
        for (n, record) in engine.line(&line).into_iter().enumerate() {
            let mut verdict = trap_line(
                2 + n as u64,
                6,
                src,
                TrapEvent::Payout {
                    payout: String::new(),
                },
            );
            verdict.event.record = Record::Attribution(record);
            dashboard.record(&verdict, &mut Vec::new());
        }
        let page = view.visitor(src.ip()).unwrap();
        assert_eq!(page.row.events, 2);
        assert_eq!(page.row.first_seen_us, 5);
        assert_eq!(page.row.last_seen_us, 6);
        assert!(page.row.touched.contains(&Touch::Trap("fleet")));
        assert!(page.row.verdict.as_ref().unwrap().inference.is_some());
        assert_eq!(page.timeline.len(), 2);
        let overview = view.overview(1, Listed::Recent);
        assert_eq!(overview.events.len(), 1);
        assert_eq!(overview.visitor_count, 1);
    }

    /// A plain SYN from `src` to `port`.
    fn syn_line(sequence: u64, at_us: u64, src: SocketAddr, port: u16) -> Line {
        use crate::observe::{Flags, Hex};
        let mut line = trap_line(
            sequence,
            at_us,
            src,
            TrapEvent::Payout { payout: "".into() },
        );
        line.event.record = Record::Observation(Observed {
            observation: Observation::Syn {
                at_us,
                attachment: Arc::from("internet"),
                src,
                dst: SocketAddr::from(([203, 0, 113, 10], port)),
                flags: Flags(0x02),
                seq: 1,
                ttl: Some(64),
                ipv4_options: Vec::new(),
                ipv4_options_raw: Hex(Vec::new()),
                options: Vec::new(),
                options_fault: None,
                mptcp: Vec::new(),
                payload: None,
                gap_us: None,
            },
            packet: None,
        });
        line
    }

    #[test]
    fn port_scans_never_push_quiet_families_out_of_the_feed_or_the_timeline() {
        let (mut dashboard, view) = Dashboard::new();
        let visitor: SocketAddr = "192.0.2.7:4000".parse().unwrap();
        let trap = trap_line(
            1,
            1,
            visitor,
            TrapEvent::Payout {
                payout: "ok".into(),
            },
        );
        dashboard.record(&trap, &mut Vec::new());
        // The visitor scans after its trap visit, and so does the internet,
        // until either alone would fill a window of one family's size.
        let scans = TIMELINE as u64 + 10;
        for n in 0..scans {
            dashboard.record(&syn_line(2 + n, 2 + n, visitor, 1000), &mut Vec::new());
            let scanner = SocketAddr::from(([198, 51, 100, (n % 200) as u8], 5000));
            dashboard.record(
                &syn_line(10_000 + n, 2 + n, scanner, 2000 + n as u16),
                &mut Vec::new(),
            );
        }

        let overview = view.overview(0, Listed::Recent);
        let of = |family: Family, events: &[Arc<Shown>]| {
            events.iter().filter(|e| e.family == family).count()
        };
        assert_eq!(of(Family::Trap, &overview.events), 1);
        assert_eq!(of(Family::Tcp, &overview.events), FEED);
        assert!(
            overview
                .events
                .windows(2)
                .all(|w| w[0].cursor < w[1].cursor)
        );
        // Polling on from the newest cursor brings nothing old again.
        assert!(
            view.overview(overview.cursor, Listed::Recent)
                .events
                .is_empty()
        );

        let page = view.visitor(visitor.ip()).unwrap();
        assert_eq!(of(Family::Trap, &page.timeline), 1);
        assert_eq!(of(Family::Tcp, &page.timeline), TIMELINE);
        assert!(page.timeline.iter().all(|e| e.source == Some(visitor.ip())));
    }

    /// A log written before verdicts needed grounds holds a verdict on
    /// no grounds for a crawler, and its closing. The board, reading it
    /// again at startup, leaves both off: the crawler keeps its fetch and
    /// is not judged.
    #[test]
    fn old_verdicts_without_grounds_are_left_off_the_board() {
        let (mut dashboard, view) = Dashboard::new();
        let crawler: SocketAddr = "192.0.2.11:4000".parse().unwrap();
        let fetch = trap_line(1, 1, crawler, crate::inference::tests::request("/", 0));
        dashboard.record(&fetch, &mut Vec::new());
        let visitor = crate::inference::VisitorId {
            source: crawler.ip(),
            first: crate::inference::LineRef::of(&fetch),
        };
        let empty = crate::inference::Rules::default().inference(None, &Default::default());
        assert!(!empty.has_grounds());
        for (sequence, record) in [
            (
                2,
                Attribution::Verdict {
                    visitor: visitor.clone(),
                    inference: Box::new(empty),
                },
            ),
            (
                3,
                Attribution::VisitorClosed {
                    visitor,
                    reason: crate::record::Closed::Idle,
                },
            ),
        ] {
            let mut line = fetch.clone();
            line.sequence = sequence;
            line.event.record = Record::Attribution(record);
            dashboard.record(&line, &mut Vec::new());
        }
        let overview = view.overview(0, Listed::Recent);
        assert_eq!(overview.visitors_judged.total, 0);
        let page = view.visitor(crawler.ip()).unwrap();
        assert!(page.row.verdict.is_none());
        assert_eq!(page.row.events, 1);
    }

    #[test]
    fn engaged_visitors_stay_findable_and_count_once_however_many_verdicts() {
        let (mut dashboard, view) = Dashboard::new();
        let visitor: SocketAddr = "192.0.2.9:4000".parse().unwrap();
        let trap = trap_line(1, 1, visitor, crate::inference::tests::declared());
        dashboard.record(&trap, &mut Vec::new());
        let mut engine = crate::attribution::Engine::new(None).unwrap();
        let verdict = engine
            .line(&trap)
            .into_iter()
            .find(|record| matches!(record, Attribution::Verdict { .. }))
            .unwrap();
        // The same visitor's verdict, written twice, as when it changes.
        for sequence in [2, 3] {
            let mut line = trap.clone();
            line.sequence = sequence;
            line.event.record = Record::Attribution(verdict.clone());
            dashboard.record(&line, &mut Vec::new());
        }
        // Then more scanners than the table keeps rows for.
        for n in 0..ROWS as u64 + 10 {
            let [_, _, high, low] = (n as u32).to_be_bytes();
            let scanner = SocketAddr::from(([198, 18, high, low], 5000));
            dashboard.record(&syn_line(10 + n, 10 + n, scanner, 3389), &mut Vec::new());
        }

        let recent = view.overview(0, Listed::Recent);
        assert!(recent.visitors.iter().all(|row| row.source != visitor.ip()));
        let verdicts = recent
            .counts
            .iter()
            .find(|count| count.family == Family::Verdict)
            .unwrap();
        assert_eq!(verdicts.total, 2);
        assert_eq!(recent.visitors_judged.total, 1);
        assert_eq!(recent.engaged_count, 1);
        assert_eq!(recent.judged_count, 1);

        let engaged = view.overview(0, Listed::Engaged);
        let sources: Vec<IpAddr> = engaged.visitors.iter().map(|row| row.source).collect();
        assert_eq!(sources, [visitor.ip()]);
        assert!(engaged.visitors[0].verdict.is_some());

        let judged = view.overview(0, Listed::Judged);
        let sources: Vec<IpAddr> = judged.visitors.iter().map(|row| row.source).collect();
        assert_eq!(sources, [visitor.ip()]);
    }

    /// An engaged visitor with no verdict, an SSH login without a trap,
    /// is listed as engaged but not as judged.
    #[test]
    fn the_judged_list_holds_only_visitors_with_a_verdict() {
        let (mut dashboard, view) = Dashboard::new();
        let judged: SocketAddr = "192.0.2.9:4000".parse().unwrap();
        let trap = trap_line(1, 1, judged, crate::inference::tests::declared());
        dashboard.record(&trap, &mut Vec::new());
        let mut engine = crate::attribution::Engine::new(None).unwrap();
        for (n, record) in engine.line(&trap).into_iter().enumerate() {
            let mut line = trap.clone();
            line.sequence = 2 + n as u64;
            line.event.record = Record::Attribution(record);
            dashboard.record(&line, &mut Vec::new());
        }
        let engaged_only: SocketAddr = "192.0.2.10:4000".parse().unwrap();
        let fetch = trap_line(9, 2, engaged_only, crate::inference::tests::request("/", 0));
        dashboard.record(&fetch, &mut Vec::new());

        let overview = view.overview(0, Listed::Judged);
        assert_eq!(overview.engaged_count, 2);
        assert_eq!(overview.judged_count, 1);
        let sources: Vec<IpAddr> = overview.visitors.iter().map(|row| row.source).collect();
        assert_eq!(sources, [judged.ip()]);
        assert_eq!(Listed::parse("judged"), Some(Listed::Judged));
    }

    /// The visitor page's JSON carries each verdict's wire reading, as
    /// live attribution wrote it into the log: the bot's raw-socket SYN
    /// and the stack of its SSH connection.
    #[test]
    fn a_visitors_page_carries_its_wire_reading() {
        let lines: Vec<Line> = include_str!("../tests/fixtures/raw-syn-then-ssh.jsonl")
            .lines()
            .map(|text| serde_json::from_str(text).unwrap())
            .collect();
        let (mut dashboard, view) = Dashboard::new();
        let mut engine = crate::attribution::Engine::new(None).unwrap();
        let mut written = None;
        for line in &lines {
            dashboard.record(line, &mut Vec::new());
            for record in engine.line(line) {
                if let Attribution::Verdict { inference, .. } = &record {
                    written = Some(inference.wire.clone());
                }
                let mut verdict = line.clone();
                verdict.event.record = Record::Attribution(record);
                dashboard.record(&verdict, &mut Vec::new());
            }
        }
        let written = written.expect("the bot drew a verdict");
        assert!(written.has_grounds());
        let source = lines.last().unwrap();
        let Record::Observation(crate::record::Observed {
            observation: crate::observe::Observation::Ssh { ssh, .. },
            ..
        }) = &source.event.record
        else {
            panic!("the last line is the bot's SSH record");
        };
        let response = route(
            &view,
            &format!("/api/visitor?ip={}", ssh.peer.unwrap().ip()),
        );
        let page: serde_json::Value = serde_json::from_slice(&response.body).unwrap();
        let served: Vec<crate::wire::WireReading> = page["verdicts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|standing| serde_json::from_value(standing["inference"]["wire"].clone()).unwrap())
            .collect();
        assert_eq!(served, [written]);
    }

    #[test]
    fn a_row_lists_services_and_counts_ports_and_its_page_lists_the_ports() {
        let (mut dashboard, view) = Dashboard::new();
        dashboard
            .0
            .lock()
            .unwrap()
            .listeners
            .insert(22, Service::Ssh);
        let src: SocketAddr = "192.0.2.8:4000".parse().unwrap();
        let ports = [22, 5000].into_iter().chain(1000..1047).chain([1003, 5000]);
        for (n, port) in ports.enumerate() {
            dashboard.record(&syn_line(n as u64 + 1, 1, src, port), &mut Vec::new());
        }

        let overview = serde_json::to_value(view.overview(0, Listed::Recent)).unwrap();
        let row = &overview["visitors"][0];
        assert_eq!(row["touched"], serde_json::json!(["ssh"]));
        assert_eq!(row["ports"], 48);
        let page = view.visitor(src.ip()).unwrap();
        assert_eq!(
            page.ports,
            [
                PortRange {
                    first: 1000,
                    last: 1046
                },
                PortRange {
                    first: 5000,
                    last: 5000
                }
            ]
        );
    }

    #[test]
    fn ports_count_each_port_once_across_the_switch_to_a_bitmap() {
        let mut ports = Ports::default();
        let mut expected = BTreeSet::new();
        // Every seventh port, twice over: past the list's size, with gaps.
        for _ in 0..2 {
            for port in (0..=u16::MAX).step_by(7) {
                ports.insert(port);
                expected.insert(port);
            }
        }
        assert!(matches!(ports, Ports::Many { .. }));
        assert_eq!(ports.len() as usize, expected.len());
        let listed: Vec<u16> = ports
            .ranges()
            .iter()
            .flat_map(|range| range.first..=range.last)
            .collect();
        assert_eq!(listed, expected.into_iter().collect::<Vec<_>>());

        let mut all = Ports::default();
        for port in (0..=u16::MAX).rev() {
            all.insert(port);
        }
        assert_eq!(all.len(), 65_536);
        assert_eq!(
            all.ranges(),
            [PortRange {
                first: 0,
                last: u16::MAX
            }]
        );
    }
}
