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

const PAGE: &str = include_str!("dashboard/index.html");
const SCRIPT: &str = include_str!("dashboard/dashboard.js");
const STYLE: &str = include_str!("dashboard/dashboard.css");

/// Visitors kept, at most. The one seen least recently goes first.
pub const ROWS: usize = 4096;

/// Verdicts kept per visitor address.
const VERDICTS: usize = 16;

/// Events an overview returns, at most.
const FEED: usize = 300;

/// Events a visitor's timeline returns, at most.
const TIMELINE: usize = 2000;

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

/// What a visitor touched.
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
    /// A port no listener the configuration names serves.
    Port(u16),
    /// More such ports than a row lists.
    MorePorts,
    /// A trap service, by its name in the log.
    #[serde(untagged)]
    Trap(&'static str),
}

/// Ports a row lists one by one.
const PORTS: usize = 16;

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
    pub touched: BTreeSet<Touch>,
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
    visitors_total: u64,
    /// (minute, new visitor addresses).
    new_visitors: VecDeque<(u64, u64)>,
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

    fn visitor(&mut self, at_us: u64) {
        let minute = at_us / MINUTE_US;
        self.visitors_total += 1;
        match self.new_visitors.back_mut() {
            Some((last, count)) if *last >= minute => *count += 1,
            _ => self.new_visitors.push_back((minute, 1)),
        }
        while self
            .new_visitors
            .front()
            .is_some_and(|(first, _)| minute.saturating_sub(*first) >= DAY_MINUTES)
        {
            self.new_visitors.pop_front();
        }
    }

    /// Counts in the hour and day up to `now_us`.
    fn read(&self, now_us: u64) -> (Vec<Count>, Window) {
        let now = now_us / MINUTE_US;
        let within = |minute: u64, span: u64| now.saturating_sub(minute) < span;
        let counts = Family::ALL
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
            .collect();
        let visitors = Window {
            hour: self
                .new_visitors
                .iter()
                .filter(|(m, _)| within(*m, HOUR_MINUTES))
                .map(|(_, c)| c)
                .sum(),
            day: self
                .new_visitors
                .iter()
                .filter(|(m, _)| within(*m, DAY_MINUTES))
                .map(|(_, c)| c)
                .sum(),
            total: self.visitors_total,
        };
        (counts, visitors)
    }
}

/// New visitor addresses in the hour, the day and in all.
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
    fn touched(&self, record: &Record) -> Option<Touch> {
        let Record::Observation(Observed { observation, .. }) = record else {
            return None;
        };
        let port = |address: &SocketAddr| match self.listeners.get(&address.port()) {
            Some(service) => Touch::from(service),
            None => Touch::Port(address.port()),
        };
        match observation {
            Observation::Syn {
                dst,
                mptcp,
                ipv4_options,
                ..
            } => Some(if !ipv4_options.is_empty() {
                Touch::IpOptions
            } else if !mptcp.is_empty() {
                Touch::Mptcp
            } else {
                port(dst)
            }),
            Observation::MptcpNoData { .. } => Some(Touch::Mptcp),
            Observation::IpOptionsRetransmit { .. } => Some(Touch::IpOptions),
            Observation::PortZero { .. } => Some(Touch::PortZero),
            Observation::Ssh { .. } => Some(Touch::Ssh),
            // A trap is reached on its gateway port or on its company host.
            Observation::Trap { dst, .. } => crate::traps::services()
                .into_iter()
                .find(|trap| dst.ip() == trap.host().address)
                .map(|trap| Touch::Trap(trap.name()))
                .or(Some(port(dst))),
            Observation::Network {
                fact: Fact::Dns { .. },
                ..
            } => Some(Touch::Dns),
            Observation::Network {
                fact: Fact::TlsClientHello { .. },
                ..
            } => Some(Touch::Tls),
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

    fn row(&mut self, source: IpAddr, at_us: u64) -> &mut Row {
        if !self.rows.contains_key(&source) {
            if self.rows.len() >= ROWS
                && let Some(oldest) = self
                    .rows
                    .values()
                    .min_by_key(|row| row.last_seen_us)
                    .map(|row| row.source)
            {
                self.rows.remove(&oldest);
            }
            self.counts.visitor(at_us);
        }
        self.rows.entry(source).or_insert_with(|| Row {
            source,
            first_seen_us: at_us,
            last_seen_us: at_us,
            events: 0,
            touched: BTreeSet::new(),
            verdict: None,
            verdicts: VecDeque::new(),
        })
    }

    fn take(&mut self, line: &Line) {
        let at = line.recorded_at_us;
        self.newest_us = self.newest_us.max(at);
        self.sensor(line);
        let Some((family, source)) = classify(&line.event.record) else {
            return;
        };
        self.counts.add(at, family);
        if let Some(source) = source {
            let touched = self.touched(&line.event.record);
            let row = self.row(source, at);
            row.last_seen_us = row.last_seen_us.max(at);
            row.events += 1;
            if let Some(touch) = touched {
                let ports = row
                    .touched
                    .iter()
                    .filter(|t| matches!(t, Touch::Port(_)))
                    .count();
                let listed = !matches!(touch, Touch::Port(_))
                    || ports < PORTS
                    || row.touched.contains(&touch);
                row.touched
                    .insert(if listed { touch } else { Touch::MorePorts });
            }
            if let Record::Attribution(attribution) = &line.event.record {
                verdict(row, attribution);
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

    /// Events matching `keep`, newest last, at most `limit`.
    fn events(&self, limit: usize, keep: impl Fn(&Shown) -> bool) -> Vec<Arc<Shown>> {
        let mut found: Vec<Arc<Shown>> = self
            .events
            .values()
            .flat_map(|kept| kept.iter().rev().filter(|e| keep(e)).take(limit))
            .cloned()
            .collect();
        found.sort_by_key(|e| e.cursor);
        let skip = found.len().saturating_sub(limit);
        found.split_off(skip)
    }
}

/// Applies an attribution record to its address's row.
fn verdict(row: &mut Row, attribution: &Attribution) {
    let (Attribution::Verdict { visitor, .. } | Attribution::VisitorClosed { visitor, .. }) =
        attribution;
    if !row.verdicts.iter().any(|s| s.visitor == *visitor) {
        if row.verdicts.len() >= VERDICTS {
            row.verdicts.pop_front();
        }
        row.verdicts.push_back(Standing::new(visitor.clone()));
    }
    for standing in &mut row.verdicts {
        standing.apply(attribution);
    }
    row.verdict = row.verdicts.back().cloned();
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
    pub visitor_count: usize,
    /// The most recently seen visitors, newest first.
    pub visitors: Vec<Row>,
    /// Events after the cursor the page sent.
    pub events: Vec<Arc<Shown>>,
    pub cursor: u64,
}

/// One visitor address, for its page.
#[derive(Serialize)]
pub struct VisitorPage {
    pub row: Row,
    /// Every visitor from this address still kept, oldest first.
    pub verdicts: Vec<Standing>,
    /// Its events still in memory, oldest first.
    pub timeline: Vec<Arc<Shown>>,
}

impl View {
    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The overview, with the events after `after`.
    pub fn overview(&self, after: u64) -> Overview {
        let state = self.state();
        let (counts, visitors_new) = state.counts.read(state.newest_us);
        let mut visitors: Vec<Row> = state.rows.values().cloned().collect();
        visitors.sort_by_key(|row| std::cmp::Reverse(row.last_seen_us));
        visitors.truncate(LISTED);
        Overview {
            now_us: state.newest_us,
            sensor: state.sensor.clone(),
            counts,
            visitors_new,
            visitor_count: state.rows.len(),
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
            Response::json(&view.overview(after))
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
        let payout = TrapEvent::Payout {
            payout: "ok".into(),
        };
        let mut engine = crate::attribution::Engine::new(None).unwrap();
        let mut line = trap_line(1, 5, src, payout);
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
        let overview = view.overview(1);
        assert_eq!(overview.events.len(), 1);
        assert_eq!(overview.visitor_count, 1);
    }
}
