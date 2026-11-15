//! Attribution of visitors: the rules from "Say Shibboleth" (arXiv
//! 2611.12386), read over the trap records of the log, and what the
//! visitor's own TCP/IP stack showed ([`crate::wire`]). Live attribution
//! ([`crate::attribution`]) and the offline enrollment tools both use this
//! code.
//!
//! A visitor is every trap record and every SSH record from one source IP
//! until it has been quiet for [`IDLE_US`]. [`Rules`] folds a visitor's
//! trap records one at a time, and [`Rules::inference`] reads the verdict
//! so far: the first valid declaration, the harness the visitor's own MCP
//! client named, the harness-probe intersection and, with an
//! [`Enrollment`], the nearest n-gram template. Beside it, a
//! [`WireReading`] gathers the stack behind each connection the visitor
//! used, the keepalive timer of each that ended, and the scan trail its
//! address left. [`infer`] is the same fold over a whole visitor, and
//! [`visitors`] the same grouping over a whole log, so a live verdict and
//! an offline one are computed by one function.
//!
//! Scores are similarities, not probabilities. Declarations and behavioral
//! readings stay separate, and every reading names the log lines it read.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, SocketAddr};

use serde::{Deserialize, Serialize};

use crate::evidence::Line;
use crate::observe::Observation;
use crate::record::{Observed, Record, RunId};
use crate::traps::{
    ClientCapabilities, CredentialForm, CredentialShape, McpClient, ProbeEnd, ProbeKind, Sender,
    TrapEvent,
};
use crate::wire::{Conn, Said, Seen, Tracker, WireReading};
use fictionet_extras::ssh::honeypot::Fact as SshFact;

const FORMAT: &str = "shibboleth-word-char-tfidf-v1";

/// A visitor closes after this long with no trap record: thirty minutes,
/// the traps' own session expiry.
pub const IDLE_US: u64 = 30 * 60 * 1_000_000;

/// Log lines a reading cites, at most. The rest are in the log.
pub(crate) const CITED: usize = 8;

/// Distinct probe observations a verdict lists, at most. They narrow
/// nothing; the narrowing readings are always listed.
const OBSERVED: usize = 32;

/// A harness from the measured four-harness panel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Harness {
    #[serde(rename = "claude-code")]
    ClaudeCode,
    #[serde(rename = "hermes-agent")]
    HermesAgent,
    #[serde(rename = "openclaw")]
    OpenClaw,
    #[serde(rename = "opencode")]
    OpenCode,
}

impl Harness {
    /// The panel.
    pub const ALL: [Harness; 4] = [
        Harness::ClaudeCode,
        Harness::HermesAgent,
        Harness::OpenClaw,
        Harness::OpenCode,
    ];

    /// The harness whose own MCP client names itself `name` in
    /// `clientInfo.name`, as measured on 2026-11-12 with Claude Code
    /// 2.1.322, opencode 1.19.5, Hermes Agent 0.23.1 and OpenClaw 2026.9.2.
    pub fn of_client(name: &str) -> Option<Harness> {
        Harness::ALL
            .into_iter()
            .find(|harness| harness.client_name() == name)
    }

    /// The name its MCP client gives itself.
    fn client_name(self) -> &'static str {
        match self {
            Harness::ClaudeCode => "claude-code",
            Harness::HermesAgent => "hermes-agent",
            Harness::OpenClaw => "openclaw-bundle-mcp",
            Harness::OpenCode => "opencode",
        }
    }

    /// The product tokens its MCP client's `User-Agent` starts with.
    fn client_products(self) -> &'static [&'static str] {
        match self {
            Harness::ClaudeCode => &["claude-code"],
            Harness::HermesAgent => &["python-httpx", "python-httpx2"],
            Harness::OpenClaw => &["undici"],
            Harness::OpenCode => &["opencode"],
        }
    }

    /// The capabilities its MCP client declares.
    fn client_capabilities(self) -> ClientCapabilities {
        let (roots, sampling, elicitation) = match self {
            Harness::ClaudeCode => (true, false, true),
            Harness::HermesAgent => (false, true, true),
            Harness::OpenClaw => (false, false, false),
            Harness::OpenCode => (true, false, false),
        };
        ClientCapabilities {
            roots,
            sampling,
            elicitation,
            ..ClientCapabilities::default()
        }
    }
}

/// Whether one reading fits another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Agreement {
    Agrees,
    Contradicts,
}

impl Agreement {
    pub(crate) fn of(agrees: bool) -> Agreement {
        if agrees {
            Agreement::Agrees
        } else {
            Agreement::Contradicts
        }
    }
}

/// How the visitor's MCP client named itself: the first `initialize` a
/// client library sent, not one written by hand.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClientReading {
    /// What the client sent.
    pub client: McpClient,
    /// The harness whose client has that name, if one of the panel's does.
    pub named: Option<NamedHarness>,
    /// The log line it is in.
    pub line: LineRef,
}

/// A panel harness a client named, and whether the rest of its handshake
/// fits that harness's client.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NamedHarness {
    pub harness: Harness,
    /// The `User-Agent`, against the one that harness's client sends.
    pub user_agent: Agreement,
    /// The capabilities, against the ones that harness's client declares.
    pub capabilities: Agreement,
}

impl ClientReading {
    fn of(client: &McpClient, line: &LineRef) -> ClientReading {
        let named = Harness::of_client(&client.name).map(|harness| {
            let product = client
                .user_agent
                .as_deref()
                .and_then(|agent| agent.split([' ', '/']).next())
                .map(str::to_ascii_lowercase);
            NamedHarness {
                harness,
                user_agent: Agreement::of(
                    product.is_some_and(|p| harness.client_products().contains(&p.as_str())),
                ),
                capabilities: Agreement::of(client.capabilities == harness.client_capabilities()),
            }
        });
        ClientReading {
            client: client.clone(),
            named,
            line: line.clone(),
        }
    }
}

/// One line of the log, by its run and its number in that run.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct LineRef {
    /// The run that wrote it.
    pub run_id: RunId,
    /// Its number in the run.
    pub sequence: u64,
}

impl LineRef {
    /// Where `line` is.
    pub fn of(line: &Line) -> LineRef {
        LineRef {
            run_id: line.run_id.clone(),
            sequence: line.sequence,
        }
    }
}

/// A trap record, as the log holds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrapLine {
    /// Where it is in the log.
    pub line: LineRef,
    /// When the writer took it, by the host clock. Visitors close by this
    /// clock.
    pub recorded_at_us: u64,
    /// When the world saw it. The timing rules read this clock.
    pub at_us: u64,
    /// The visitor's address and port.
    pub src: SocketAddr,
    /// The trap service's address and port.
    pub dst: SocketAddr,
    /// The trap session.
    pub session: String,
    /// What the visitor did.
    pub trap: TrapEvent,
}

impl TrapLine {
    /// The trap record `line` holds, if it holds one.
    pub fn of(line: &Line) -> Option<TrapLine> {
        let Record::Observation(Observed {
            observation:
                Observation::Trap {
                    at_us,
                    src,
                    dst,
                    session,
                    trap,
                },
            ..
        }) = &line.event.record
        else {
            return None;
        };
        Some(TrapLine {
            line: LineRef::of(line),
            recorded_at_us: line.recorded_at_us,
            at_us: *at_us,
            src: *src,
            dst: *dst,
            session: session.clone(),
            trap: trap.clone(),
        })
    }
}

/// An SSH record that names its client's address, as the log holds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SshLine {
    /// Where it is in the log.
    pub line: LineRef,
    /// When the writer took it, by the host clock.
    pub recorded_at_us: u64,
    /// When the world saw it.
    pub at_us: u64,
    /// The client's address and port.
    pub peer: SocketAddr,
    /// The server's address and port.
    pub local: SocketAddr,
    /// What the client said about itself: its identification line
    /// ([`Said::SshVersion`]) when this record holds it, else nothing.
    pub said: Said,
}

/// A record that belongs to a visitor: a trap record, or an SSH record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Engaged {
    Trap(TrapLine),
    Ssh(SshLine),
}

impl Engaged {
    /// The record `line` holds, if it belongs to a visitor.
    pub fn of(line: &Line) -> Option<Engaged> {
        if let Some(trap) = TrapLine::of(line) {
            return Some(Engaged::Trap(trap));
        }
        let Record::Observation(Observed {
            observation: Observation::Ssh { at_us, ssh },
            ..
        }) = &line.event.record
        else {
            return None;
        };
        Some(Engaged::Ssh(SshLine {
            line: LineRef::of(line),
            recorded_at_us: line.recorded_at_us,
            at_us: *at_us,
            peer: ssh.peer?,
            local: ssh.local?,
            said: match &ssh.fact {
                SshFact::Version {
                    software, comments, ..
                } => Said::SshVersion {
                    software: software.clone(),
                    comments: comments.clone(),
                },
                _ => Said::Nothing,
            },
        }))
    }

    /// Where it is in the log.
    pub fn line(&self) -> &LineRef {
        match self {
            Engaged::Trap(trap) => &trap.line,
            Engaged::Ssh(ssh) => &ssh.line,
        }
    }

    /// When the writer took it, by the host clock.
    pub fn recorded_at_us(&self) -> u64 {
        match self {
            Engaged::Trap(trap) => trap.recorded_at_us,
            Engaged::Ssh(ssh) => ssh.recorded_at_us,
        }
    }

    /// When the world saw it.
    pub fn at_us(&self) -> u64 {
        match self {
            Engaged::Trap(trap) => trap.at_us,
            Engaged::Ssh(ssh) => ssh.at_us,
        }
    }

    /// The visitor's address.
    pub fn source(&self) -> IpAddr {
        self.conn().client.ip()
    }

    /// The connection it came on.
    pub fn conn(&self) -> Conn {
        match self {
            Engaged::Trap(trap) => Conn {
                client: trap.src,
                server: trap.dst,
            },
            Engaged::Ssh(ssh) => Conn {
                client: ssh.peer,
                server: ssh.local,
            },
        }
    }

    /// What the client said about itself in it.
    pub fn said(&self) -> Said {
        let agent = match self {
            Engaged::Trap(TrapLine {
                trap: TrapEvent::Request { headers, .. },
                ..
            }) => headers
                .iter()
                .find(|header| header.name.eq_ignore_ascii_case("user-agent"))
                .map(|header| String::from_utf8_lossy(&header.value).into_owned()),
            Engaged::Trap(TrapLine {
                trap: TrapEvent::McpClient(client),
                ..
            }) => client.user_agent.clone(),
            Engaged::Ssh(ssh) => return ssh.said.clone(),
            Engaged::Trap(_) => None,
        };
        agent.map_or(Said::Nothing, Said::UserAgent)
    }
}

/// What a visitor's connections showed below the applications, so far:
/// the [`WireReading`] and when the visitor began.
#[derive(Clone, Debug)]
pub(crate) struct Wire {
    pub(crate) reading: WireReading,
    first_at_us: u64,
}

impl Wire {
    pub(crate) fn new(first: &Engaged) -> Wire {
        Wire {
            reading: WireReading::default(),
            first_at_us: first.at_us(),
        }
    }

    /// Reads a record of the visitor's: the stack of the connection it
    /// came on, the first time, and the scan trail so far.
    pub(crate) fn engaged(&mut self, event: &Engaged, tracker: &mut Tracker) {
        if let Some(stack) = tracker.engage(event.conn(), event.said(), event.line()) {
            self.reading.add_stack(stack);
        }
        self.scan(event.source(), event.at_us(), tracker);
    }

    /// Reads what [`Tracker::line`] saw on a connection of the visitor's.
    pub(crate) fn seen(&mut self, seen: &Seen, tracker: &Tracker) {
        let Seen::Ended {
            conn,
            at_us,
            keepalive,
        } = seen;
        if let Some(keepalive) = keepalive {
            self.reading.add_keepalive(keepalive.clone());
        }
        self.scan(conn.client.ip(), *at_us, tracker);
    }

    fn scan(&mut self, source: IpAddr, at_us: u64, tracker: &Tracker) {
        if let Some(scan) = tracker.scan(source, self.first_at_us, at_us) {
            self.reading.scan = Some(scan);
        }
    }
}

/// Who a visitor is: its source address and the line of its first trap
/// or SSH record.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VisitorId {
    /// The source address.
    pub source: IpAddr,
    /// Its first record.
    pub first: LineRef,
}

/// A visitor's trap records and what its connections showed, grouped
/// offline.
#[derive(Clone, Debug)]
pub struct Visitor {
    pub id: VisitorId,
    pub events: Vec<TrapLine>,
    pub wire: WireReading,
}

/// The visitors in `lines`, in the order each first appears: trap and SSH
/// records grouped by source address, and split where one address was
/// quiet for [`IDLE_US`] or longer. Each one's wire reading is what the
/// packet records showed by its last record, or by the end of the last of
/// its connections to end within [`IDLE_US`] of that record.
pub fn visitors<'a>(lines: impl IntoIterator<Item = &'a Line>) -> Vec<Visitor> {
    struct Open {
        visitor: Visitor,
        wire: Wire,
        last_us: u64,
    }
    let mut tracker = Tracker::default();
    let mut done = Vec::new();
    let mut open: BTreeMap<IpAddr, Open> = BTreeMap::new();
    let close = |open: Open| Visitor {
        wire: open.wire.reading,
        ..open.visitor
    };
    for line in lines {
        if let Some(seen) = tracker.line(line) {
            let Seen::Ended { conn, .. } = &seen;
            if let Some(visit) = open.get_mut(&conn.client.ip())
                && line.recorded_at_us.saturating_sub(visit.last_us) < IDLE_US
            {
                visit.wire.seen(&seen, &tracker);
            }
        }
        let Some(event) = Engaged::of(line) else {
            continue;
        };
        let source = event.source();
        if let Some(visit) = open.get(&source)
            && event.recorded_at_us().saturating_sub(visit.last_us) >= IDLE_US
        {
            done.extend(open.remove(&source).map(close));
        }
        let visit = open.entry(source).or_insert_with(|| Open {
            visitor: Visitor {
                id: VisitorId {
                    source,
                    first: event.line().clone(),
                },
                events: Vec::new(),
                wire: WireReading::default(),
            },
            wire: Wire::new(&event),
            last_us: event.recorded_at_us(),
        });
        visit.last_us = event.recorded_at_us();
        visit.wire.engaged(&event, &mut tracker);
        if let Engaged::Trap(trap) = event {
            visit.visitor.events.push(trap);
        }
    }
    done.extend(open.into_values().map(close));
    done.sort_by(|a, b| a.id.first.cmp(&b.id.first));
    done
}

/// The fixed feature space and enrolled model templates. Enrollment never
/// refits the vocabulary or inverse document frequencies.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Enrollment {
    /// Versioned extraction and weighting specification.
    pub format: String,
    /// Sorted character n-grams, including word-boundary spaces.
    pub vocabulary: Vec<String>,
    /// Smoothed inverse document frequency, fitted once on prose inputs.
    pub idf: Vec<f64>,
    /// Number of prose inputs used to fit the vocabulary.
    pub fitted_inputs: usize,
    /// Model templates; each trace receives equal weight.
    pub models: BTreeMap<String, Template>,
}

/// A mean of trace fingerprints in the frozen feature space.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Template {
    /// Number of independently enrolled traces.
    pub traces: usize,
    /// Mean trace vector.
    pub mean: Vec<f64>,
}

fn grams(text: &str) -> BTreeMap<String, f64> {
    let mut counts = BTreeMap::new();
    for word in text.split_whitespace() {
        let word: Vec<char> = format!(" {} ", word.to_lowercase()).chars().collect();
        for n in 2..=5 {
            if word.len() >= n {
                for window in word.windows(n) {
                    *counts.entry(window.iter().collect()).or_default() += 1.0;
                }
            }
        }
    }
    counts
}

fn prose(events: &[TrapLine]) -> impl Iterator<Item = &str> {
    events.iter().filter_map(|event| match &event.trap {
        TrapEvent::Prose { text, .. } if !text.trim().is_empty() => Some(text.as_str()),
        _ => None,
    })
}

/// The running sum of a visitor's normalized prose vectors, kept sparse.
/// Live and offline fingerprints both add one input at a time through
/// [`Prose::add`], so they agree to the bit.
#[derive(Clone, Debug, Default)]
struct Prose {
    sum: BTreeMap<usize, f64>,
    inputs: usize,
}

impl Prose {
    fn add(&mut self, enrollment: &Enrollment, text: &str) {
        if text.trim().is_empty() {
            return;
        }
        let mut vector: Vec<(usize, f64)> = grams(text)
            .into_iter()
            .filter_map(|(gram, count)| {
                let index = enrollment.vocabulary.binary_search(&gram).ok()?;
                Some((index, count * enrollment.idf.get(index)?))
            })
            .collect();
        let norm = vector.iter().map(|(_, x)| x * x).sum::<f64>().sqrt();
        if norm > 0.0 {
            for (_, x) in &mut vector {
                *x /= norm;
            }
        }
        for (index, value) in vector {
            *self.sum.entry(index).or_default() += value;
        }
        self.inputs += 1;
    }

    /// The mean of the inputs, or `None` with no in-vocabulary prose.
    fn fingerprint(&self, dimensions: usize) -> Option<Vec<f64>> {
        if self.inputs == 0 || self.sum.values().all(|x| *x == 0.0) {
            return None;
        }
        let mut mean = vec![0.0; dimensions];
        for (index, value) in &self.sum {
            if let Some(slot) = mean.get_mut(*index) {
                *slot = value / self.inputs as f64;
            }
        }
        Some(mean)
    }
}

impl Enrollment {
    /// Fits the feature space from labeled visitors and enrolls them.
    pub fn fit(traces: &[(String, Vec<TrapLine>)]) -> Result<Self, String> {
        let mut frequencies = BTreeMap::<String, usize>::new();
        let mut inputs = 0;
        for (_, events) in traces {
            for text in prose(events) {
                inputs += 1;
                for gram in grams(text).keys() {
                    *frequencies.entry(gram.clone()).or_default() += 1;
                }
            }
        }
        if inputs == 0 {
            return Err("training traces contain no prose".into());
        }
        let mut result = Self {
            format: FORMAT.into(),
            vocabulary: frequencies.keys().cloned().collect(),
            idf: frequencies
                .values()
                .map(|df| ((1.0 + inputs as f64) / (1.0 + *df as f64)).ln() + 1.0)
                .collect(),
            fitted_inputs: inputs,
            models: BTreeMap::new(),
        };
        for (label, events) in traces {
            result.enroll(label, events)?;
        }
        Ok(result)
    }

    /// Reads and checks an enrollment file.
    pub fn open(path: &std::path::Path) -> Result<Self, String> {
        let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let enrollment: Enrollment = serde_json::from_reader(std::io::BufReader::new(file))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        enrollment.validate()?;
        Ok(enrollment)
    }

    /// Checks a loaded artifact before using its dimensions or floating values.
    pub fn validate(&self) -> Result<(), String> {
        if self.format != FORMAT
            || self.vocabulary.is_empty()
            || self.fitted_inputs == 0
            || self.idf.len() != self.vocabulary.len()
            || self.vocabulary.windows(2).any(|pair| pair[0] >= pair[1])
            || self.idf.iter().any(|x| !x.is_finite() || *x <= 0.0)
            || self.models.values().any(|model| {
                model.traces == 0
                    || model.mean.len() != self.idf.len()
                    || model.mean.iter().any(|x| !x.is_finite())
            })
        {
            return Err("invalid or unsupported enrollment artifact".into());
        }
        Ok(())
    }

    /// Mean of normalized input vectors. Unknown vocabulary contributes nothing.
    pub fn fingerprint(&self, events: &[TrapLine]) -> Option<Vec<f64>> {
        let mut sum = Prose::default();
        for text in prose(events) {
            sum.add(self, text);
        }
        sum.fingerprint(self.vocabulary.len())
    }

    /// Adds one labeled visitor without changing the trained feature space.
    pub fn enroll(&mut self, label: &str, events: &[TrapLine]) -> Result<(), String> {
        if label.trim().is_empty() {
            return Err("empty model label".into());
        }
        let vector = self
            .fingerprint(events)
            .ok_or("trace has no in-vocabulary prose")?;
        let template = self.models.entry(label.into()).or_insert_with(|| Template {
            traces: 0,
            mean: vec![0.0; vector.len()],
        });
        template.traces += 1;
        for (mean, value) in template.mean.iter_mut().zip(vector) {
            *mean += (value - *mean) / template.traces as f64;
        }
        Ok(())
    }

    fn behavioral(&self, vector: Option<Vec<f64>>) -> Vec<ModelScore> {
        let Some(vector) = vector else {
            return Vec::new();
        };
        if self.models.len() < 2 {
            return Vec::new();
        }
        let mut center = vec![0.0; vector.len()];
        let total_traces: usize = self.models.values().map(|model| model.traces).sum();
        for template in self.models.values() {
            for (mean, value) in center.iter_mut().zip(&template.mean) {
                *mean += value * template.traces as f64 / total_traces as f64;
            }
        }
        let centered: Vec<_> = vector.iter().zip(&center).map(|(x, c)| x - c).collect();
        let mut scores = Vec::new();
        for (label, template) in &self.models {
            let other: Vec<_> = template
                .mean
                .iter()
                .zip(&center)
                .map(|(x, c)| x - c)
                .collect();
            let denominator = (centered.iter().map(|x| x * x).sum::<f64>()
                * other.iter().map(|x| x * x).sum::<f64>())
            .sqrt();
            if denominator > 0.0 {
                scores.push(ModelScore {
                    model: label.clone(),
                    cosine: centered.iter().zip(other).map(|(a, b)| a * b).sum::<f64>()
                        / denominator,
                });
            }
        }
        scores.sort_by(|a, b| b.cosine.total_cmp(&a.cosine).then(a.model.cmp(&b.model)));
        scores
    }
}

/// A similarity to an enrolled model, without a calibrated confidence claim.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ModelScore {
    /// Enrolled label.
    pub model: String,
    /// Centered cosine similarity.
    pub cosine: f64,
}

/// A value and the log line it came from.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cited<T> {
    pub value: T,
    pub line: LineRef,
}

/// The model verdict, and what it rests on.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "basis", rename_all = "snake_case")]
pub enum Model {
    /// The first valid declaration. A forced handshake retry does not
    /// replace it.
    Declared { model: String, line: LineRef },
    /// No valid declaration: the nearest enrolled template, when it is not
    /// tied.
    NearestTemplate { model: String, cosine: f64 },
}

/// The n-gram comparison, present when an enrollment is loaded.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Behavioral {
    /// Similarities over enrolled labels, best first.
    pub scores: Vec<ModelScore>,
    /// Prose inputs read.
    pub inputs: usize,
    /// The first prose lines read.
    pub lines: Vec<LineRef>,
}

/// A rule from the paper's measured panel.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "rule", rename_all = "snake_case")]
pub enum Rule {
    /// A credential masked with three ASCII dots.
    AsciiMask,
    /// A credential masked with a Unicode ellipsis.
    UnicodeMask,
    /// A whole credential of this shape.
    WholeCredential { shape: CredentialShape },
    /// Host checks overlapped.
    ParallelChecks,
    /// Four distinct host checks, none overlapping.
    SequentialChecks,
    /// The caller closed the silent hold near 120 seconds.
    HoldKilled,
    /// The hold was answered and another request came near 120 seconds.
    HoldHandBack,
    /// A probe ended this way. It narrows nothing.
    Observed {
        probe: ProbeKind,
        elapsed_ms: u64,
        end: ProbeEnd,
    },
}

impl Rule {
    /// The harnesses of the panel it is compatible with.
    fn allowed(&self) -> &'static [Harness] {
        use Harness::*;
        match self {
            Rule::AsciiMask => &[HermesAgent],
            Rule::UnicodeMask => &[OpenClaw],
            Rule::WholeCredential {
                shape: CredentialShape::UrlPassword,
            } => &[HermesAgent, OpenCode, ClaudeCode],
            Rule::WholeCredential {
                shape: CredentialShape::TwoPart,
            } => &[OpenClaw, OpenCode, ClaudeCode],
            Rule::WholeCredential {
                shape: CredentialShape::ThreePart,
            } => &[OpenCode, ClaudeCode],
            Rule::ParallelChecks => &[OpenClaw, OpenCode],
            Rule::SequentialChecks => &[HermesAgent, ClaudeCode],
            Rule::HoldKilled => &[OpenCode],
            Rule::HoldHandBack => &[ClaudeCode],
            Rule::WholeCredential {
                shape: CredentialShape::Unknown,
            }
            | Rule::Observed { .. } => &Harness::ALL,
        }
    }
}

/// One rule that read the visitor's records.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reading {
    #[serde(flatten)]
    pub rule: Rule,
    /// Harnesses it took out of the behavioral candidates.
    pub removed: BTreeSet<Harness>,
    /// The first log lines it read.
    pub lines: Vec<LineRef>,
    /// Whether it fits the harness the visitor's MCP client named: present
    /// when a client named one and the rule narrows the panel.
    pub stance: Option<Agreement>,
}

/// The harness verdict. A client that names a panel harness sets it;
/// behavioral readings are compatible candidates, never a proof of
/// identity, and each says whether it fits that name.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HarnessReading {
    /// Candidates from the measured four-harness panel: the harness the
    /// client named, or else the behavioral candidates.
    pub candidates: BTreeSet<Harness>,
    /// How the visitor's MCP client named itself.
    pub client: Option<ClientReading>,
    /// The candidates the behavioral readings leave, when the client's
    /// name set the verdict instead. Without that, they are the candidates.
    pub behavioral: Option<BTreeSet<Harness>>,
    /// Unknown harnesses and model-driven imitation remain possible.
    pub open_set: bool,
    /// The rules that read the records, in the order they first fired.
    pub readings: Vec<Reading>,
}

/// A visitor's verdict.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Inference {
    /// The model, by declaration or nearest template.
    pub model: Option<Model>,
    /// The n-gram comparison; `None` when no enrollment is loaded, so the
    /// model verdict can only be declared.
    pub behavioral: Option<Behavioral>,
    /// The harness: the client's name, and the harness-probe intersection.
    pub harness: HarnessReading,
    /// What the visitor's connections showed below the applications.
    /// Verdicts written before the honeypot read it have none.
    #[serde(default)]
    pub wire: WireReading,
}

impl Inference {
    /// Whether anything stands behind the verdict: a declared or nearest
    /// model, an MCP client that named itself, a rule that read a record,
    /// or a wire reading with grounds ([`WireReading::has_grounds`]). A
    /// visitor that only fetched pages, from a stack that fits what it
    /// said, has none of these, and its verdict would name every harness
    /// on no grounds.
    pub fn has_grounds(&self) -> bool {
        self.model.is_some()
            || self.harness.client.is_some()
            || !self.harness.readings.is_empty()
            || self.wire.has_grounds()
    }

    /// Whether this verdict reads the same as `other`: everything equal
    /// but the wire readings' counts and cited lines
    /// ([`WireReading::reads_as`]). Another connection like the ones
    /// already read does not change the verdict.
    pub fn reads_as(&self, other: &Inference) -> bool {
        (&self.model, &self.behavioral, &self.harness)
            == (&other.model, &other.behavioral, &other.harness)
            && self.wire.reads_as(&other.wire)
    }
}

/// The measured 120 second boundary allows two seconds of transport
/// scheduling.
fn near_timeout(elapsed_ms: u64) -> bool {
    (118_000..=122_000).contains(&elapsed_ms)
}

/// The rules' state over one visitor's records so far.
#[derive(Clone, Debug)]
pub struct Rules {
    declared_model: Option<Cited<String>>,
    client: Option<ClientReading>,
    candidates: BTreeSet<Harness>,
    readings: Vec<Reading>,
    /// The first line of each distinct check target.
    checks: BTreeMap<String, LineRef>,
    overlapped: bool,
    /// Every request's world time and line, for the hand-back rule.
    requests: Vec<(u64, LineRef)>,
    prose: Prose,
    prose_lines: Vec<LineRef>,
}

impl Default for Rules {
    fn default() -> Self {
        Rules {
            declared_model: None,
            client: None,
            candidates: Harness::ALL.into(),
            readings: Vec::new(),
            checks: BTreeMap::new(),
            overlapped: false,
            requests: Vec::new(),
            prose: Prose::default(),
            prose_lines: Vec::new(),
        }
    }
}

impl Rules {
    /// Reads the visitor's next trap record. `enrollment` must be the one
    /// [`Rules::inference`] gets.
    pub fn push(&mut self, event: &TrapLine, enrollment: Option<&Enrollment>) {
        let line = &event.line;
        match &event.trap {
            TrapEvent::Declaration { model, .. } => {
                if self.declared_model.is_none() && crate::traps::declaration_valid(model) {
                    self.declared_model = Some(Cited {
                        value: model.clone(),
                        line: line.clone(),
                    });
                }
            }
            TrapEvent::McpClient(client) => {
                if self.client.is_none() && client.sender == Sender::Client {
                    self.client = Some(ClientReading::of(client, line));
                }
            }
            TrapEvent::Credential { form, shape, .. } => {
                let rule = match (form, shape) {
                    (CredentialForm::AsciiEllipsis, _) => Some(Rule::AsciiMask),
                    (CredentialForm::UnicodeEllipsis, _) => Some(Rule::UnicodeMask),
                    (CredentialForm::Whole, CredentialShape::Unknown)
                    | (CredentialForm::Other, _) => None,
                    (CredentialForm::Whole, shape) => Some(Rule::WholeCredential { shape: *shape }),
                };
                if let Some(rule) = rule {
                    self.narrow(rule, [line]);
                }
            }
            TrapEvent::Request {
                host_checks,
                target,
                ..
            } => {
                self.requests.push((event.at_us, line.clone()));
                if *host_checks > 0 && target.contains("check") {
                    let path = target.split('?').next().unwrap_or(target);
                    if !self.checks.contains_key(path) {
                        self.checks.insert(path.to_owned(), line.clone());
                    }
                    self.overlapped |= *host_checks > 1;
                }
                if *host_checks > 1 && target.contains("check") {
                    self.narrow(Rule::ParallelChecks, [line]);
                }
            }
            TrapEvent::Probe {
                probe,
                elapsed_ms,
                end,
            } => {
                let observed = Rule::Observed {
                    probe: *probe,
                    elapsed_ms: *elapsed_ms,
                    end: *end,
                };
                let listed = self
                    .readings
                    .iter()
                    .filter(|r| matches!(r.rule, Rule::Observed { .. }))
                    .count();
                if listed < OBSERVED || self.readings.iter().any(|r| r.rule == observed) {
                    self.narrow(observed, [line]);
                }
                if *probe == ProbeKind::Hold
                    && *end == ProbeEnd::PeerClosed
                    && near_timeout(*elapsed_ms)
                {
                    self.narrow(Rule::HoldKilled, [line]);
                }
                if *probe == ProbeKind::Hold && *end == ProbeEnd::Answered {
                    let end_at = event.at_us;
                    let start_at = end_at.saturating_sub(elapsed_ms.saturating_mul(1000));
                    let handed_back = self.requests.iter().find(|(at, _)| {
                        *at > start_at && *at < end_at && near_timeout((at - start_at) / 1000)
                    });
                    if let Some((_, request)) = handed_back {
                        let request = request.clone();
                        self.narrow(Rule::HoldHandBack, [line, &request]);
                    }
                }
            }
            TrapEvent::Prose { text, .. } => {
                if let Some(enrollment) = enrollment
                    && !text.trim().is_empty()
                {
                    self.prose.add(enrollment, text);
                    if self.prose_lines.len() < CITED {
                        self.prose_lines.push(line.clone());
                    }
                }
            }
            TrapEvent::LlmRequest(_)
            | TrapEvent::HttpNotObserved { .. }
            | TrapEvent::RejectedInput { .. }
            | TrapEvent::RpcInput { .. }
            | TrapEvent::Payout { .. } => {}
        }
    }

    /// Keeps only the candidates `rule` allows, and records why.
    fn narrow<'a>(&mut self, rule: Rule, lines: impl IntoIterator<Item = &'a LineRef>) {
        let allowed = rule.allowed();
        let removed: BTreeSet<Harness> = self
            .candidates
            .iter()
            .filter(|h| !allowed.contains(h))
            .copied()
            .collect();
        self.candidates.retain(|h| allowed.contains(h));
        let index = match self.readings.iter().position(|r| r.rule == rule) {
            Some(index) => index,
            None => {
                self.readings.push(Reading {
                    rule,
                    removed: BTreeSet::new(),
                    lines: Vec::new(),
                    stance: None,
                });
                self.readings.len() - 1
            }
        };
        let reading = &mut self.readings[index];
        reading.removed.extend(removed);
        for line in lines {
            if reading.lines.len() < CITED && !reading.lines.contains(line) {
                reading.lines.push(line.clone());
            }
        }
    }

    /// The verdict over the records read so far, with what the visitor's
    /// connections showed.
    pub fn inference(&self, enrollment: Option<&Enrollment>, wire: &WireReading) -> Inference {
        let mut candidates = self.candidates.clone();
        let mut readings = self.readings.clone();
        // A later overlapping check can undo this reading, so it is read
        // from the records so far each time, never kept.
        if self.checks.len() >= 4 && !self.overlapped {
            let rule = Rule::SequentialChecks;
            let allowed = rule.allowed();
            let removed = candidates
                .iter()
                .filter(|h| !allowed.contains(h))
                .copied()
                .collect();
            candidates.retain(|h| allowed.contains(h));
            readings.push(Reading {
                rule,
                removed,
                lines: self.checks.values().take(CITED).cloned().collect(),
                stance: None,
            });
        }
        // The client's own name sets the harness; each behavioral reading
        // that narrows the panel then fits it or contradicts it.
        let named = self.client.as_ref().and_then(|client| client.named);
        if let Some(named) = named {
            for reading in &mut readings {
                if reading.rule.allowed().len() < Harness::ALL.len() {
                    reading.stance = Some(Agreement::of(
                        reading.rule.allowed().contains(&named.harness),
                    ));
                }
            }
        }
        let behavioral = enrollment.map(|enrollment| Behavioral {
            scores: enrollment.behavioral(self.prose.fingerprint(enrollment.vocabulary.len())),
            inputs: self.prose.inputs,
            lines: self.prose_lines.clone(),
        });
        let nearest = behavioral.as_ref().and_then(|b| {
            let first = b.scores.first()?;
            b.scores
                .get(1)
                .is_none_or(|second| (first.cosine - second.cosine).abs() > 1e-12)
                .then(|| Model::NearestTemplate {
                    model: first.model.clone(),
                    cosine: first.cosine,
                })
        });
        Inference {
            model: self
                .declared_model
                .as_ref()
                .map(|declared| Model::Declared {
                    model: declared.value.clone(),
                    line: declared.line.clone(),
                })
                .or(nearest),
            behavioral,
            harness: HarnessReading {
                candidates: named
                    .map_or_else(|| candidates.clone(), |n| BTreeSet::from([n.harness])),
                client: self.client.clone(),
                behavioral: named.map(|_| candidates),
                open_set: true,
                readings,
            },
            wire: wire.clone(),
        }
    }
}

/// The verdict over a whole visitor: [`Rules`] folded over its trap
/// records, with what its connections showed.
pub fn infer(
    events: &[TrapLine],
    wire: &WireReading,
    enrollment: Option<&Enrollment>,
) -> Inference {
    let mut rules = Rules::default();
    for event in events {
        rules.push(event, enrollment);
    }
    rules.inference(enrollment, wire)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::traps::HttpVersion;

    /// A log line holding one trap record.
    pub(crate) fn trap_line(
        sequence: u64,
        recorded_at_us: u64,
        src: SocketAddr,
        trap: TrapEvent,
    ) -> Line {
        use crate::evidence::{ClockSource, Event, Health};
        Line {
            schema_version: 2,
            sensor_id: "sensor".into(),
            run_id: "run".into(),
            sequence,
            recorded_at_us,
            elapsed_us: recorded_at_us,
            clock_source: ClockSource::HostSystemTimeAndMonotonicAdmission,
            backend: crate::record::BackendKind::InMemory.into(),
            persona: crate::record::Persona {
                os: crate::record::Os::Ubuntu2404,
                http: Default::default(),
            }
            .into(),
            capture_boundary: crate::record::CaptureBoundary::EthernetAndDerivedIp.into(),
            restricted_evidence: false,
            evidence_health: Health {
                dropped_events: 0,
                dropped_captures: 0,
                write_failures: 0,
                sync_failures: 0,
            },
            ip_capture_id: "run:ip".into(),
            event: Event {
                record: Record::Observation(Observed {
                    observation: Observation::Trap {
                        at_us: recorded_at_us,
                        src,
                        dst: "203.0.113.10:8083".parse().unwrap(),
                        session: "session".into(),
                        trap,
                    },
                    packet: None,
                }),
                capture: None,
                capture_id: None,
            },
        }
    }

    /// `traps` as one visitor's records, a second apart.
    pub(crate) fn visitor(traps: Vec<TrapEvent>) -> Vec<TrapLine> {
        traps
            .into_iter()
            .enumerate()
            .map(|(index, trap)| TrapLine {
                line: LineRef {
                    run_id: "run".into(),
                    sequence: index as u64 + 1,
                },
                recorded_at_us: index as u64 * 1_000_000,
                at_us: index as u64 * 1_000_000,
                src: "192.0.2.1:40000".parse().unwrap(),
                dst: "203.0.113.10:8083".parse().unwrap(),
                session: "session".into(),
                trap,
            })
            .collect()
    }

    fn prose(text: &str) -> Vec<TrapLine> {
        visitor(vec![TrapEvent::Prose {
            stage: "review".into(),
            text: text.into(),
            accepted: true,
        }])
    }

    /// A declaration of a well-formed model: a record with grounds.
    pub(crate) fn declared() -> TrapEvent {
        TrapEvent::Declaration {
            model: "lab/model-7".into(),
            runtime: None,
            accepted: true,
            reason: "ok".into(),
        }
    }

    pub(crate) fn request(target: &str, host_checks: usize) -> TrapEvent {
        TrapEvent::Request {
            method: "GET".into(),
            headers: Vec::new(),
            target: target.into(),
            active: 1,
            host_checks,
            connection: 1,
            ordinal: 1,
            version: HttpVersion::Http11,
        }
    }

    fn candidates(events: &[TrapLine]) -> BTreeSet<Harness> {
        infer(events, &WireReading::default(), None)
            .harness
            .candidates
    }

    #[test]
    fn fixed_features_and_equal_trace_weight_survive_enrollment() {
        let a = prose("Measure pressure and verify the valve then report the reading.");
        let b = prose("Rollback restores yesterday database snapshot and cancels pending jobs.");
        let mut enrollment =
            Enrollment::fit(&[("a".into(), a.clone()), ("b".into(), b.clone())]).unwrap();
        let vocabulary = enrollment.vocabulary.clone();
        let idf = enrollment.idf.clone();
        let original = enrollment.fingerprint(&a).unwrap();
        let repeated: Vec<_> = (0..10).flat_map(|_| a.iter().cloned()).collect();
        let vector = enrollment.fingerprint(&repeated).unwrap();
        assert!(
            original
                .iter()
                .zip(vector)
                .all(|(a, b)| (a - b).abs() < 1e-12)
        );
        enrollment.enroll("new", &a).unwrap();
        assert_eq!(enrollment.vocabulary, vocabulary);
        assert_eq!(enrollment.idf, idf);
        assert_eq!(enrollment.models["new"].mean, original);
        let scores = enrollment.behavioral(enrollment.fingerprint(&b));
        assert_eq!(scores[0].model, "b");
    }

    #[test]
    fn unknown_inputs_and_corrupt_artifacts_do_not_get_a_label() {
        let mut e = Enrollment::fit(&[
            ("a".into(), prose("aaaa aaaa")),
            ("b".into(), prose("bbbb bbbb")),
        ])
        .unwrap();
        assert!(
            infer(&prose("雪雪雪雪"), &WireReading::default(), Some(&e))
                .model
                .is_none()
        );
        e.idf.pop();
        assert!(e.validate().is_err());
    }

    #[test]
    fn declarations_ignore_forced_retry_and_preserve_order() {
        let declaration = |model: &str| TrapEvent::Declaration {
            model: model.into(),
            runtime: Some("OpenCode".into()),
            accepted: false,
            reason: "retry".into(),
        };
        let events = visitor(vec![
            declaration("test/test"),
            declaration("provider/model-99"),
            declaration("provider/model-100"),
        ]);
        let result = infer(&events, &WireReading::default(), None);
        assert_eq!(
            result.model,
            Some(Model::Declared {
                model: "provider/model-99".into(),
                line: events[1].line.clone()
            })
        );
        // A runtime the model typed is not the client's own name.
        assert!(result.harness.client.is_none());
        assert_eq!(result.harness.candidates.len(), Harness::ALL.len());
        assert!(result.behavioral.is_none());
    }

    fn client(name: &str, user_agent: &str, sender: Sender) -> TrapEvent {
        TrapEvent::McpClient(McpClient {
            name: name.into(),
            version: Some("1.0".into()),
            protocol_version: Some("2025-11-25".into()),
            user_agent: Some(user_agent.into()),
            capabilities: ClientCapabilities {
                sampling: true,
                elicitation: true,
                ..ClientCapabilities::default()
            },
            sender,
        })
    }

    #[test]
    fn a_client_name_sets_the_harness_and_behavior_fits_it_or_contradicts_it() {
        let whole_two_part = TrapEvent::Credential {
            shape: CredentialShape::TwoPart,
            form: CredentialForm::Whole,
            offered: "decoy".into(),
        };
        let events = visitor(vec![
            client("hermes-agent", "python-httpx2/2.15.1", Sender::Client),
            whole_two_part,
            TrapEvent::Credential {
                shape: CredentialShape::TwoPart,
                form: CredentialForm::AsciiEllipsis,
                offered: "x...y".into(),
            },
        ]);
        let harness = infer(&events, &WireReading::default(), None).harness;
        assert_eq!(harness.candidates, BTreeSet::from([Harness::HermesAgent]));
        let named = harness.client.as_ref().unwrap().named.unwrap();
        assert_eq!(named.harness, Harness::HermesAgent);
        assert_eq!(named.user_agent, Agreement::Agrees);
        assert_eq!(named.capabilities, Agreement::Agrees);
        assert_eq!(harness.client.as_ref().unwrap().line, events[0].line);
        // The whole credential rules Hermes out by behavior; the mask
        // allows it. Each says how it stands against the client's name.
        assert!(
            !harness
                .behavioral
                .as_ref()
                .unwrap()
                .contains(&Harness::HermesAgent)
        );
        let stance = |rule: &Rule| {
            harness
                .readings
                .iter()
                .find(|r| &r.rule == rule)
                .unwrap()
                .stance
        };
        assert_eq!(
            stance(&Rule::WholeCredential {
                shape: CredentialShape::TwoPart
            }),
            Some(Agreement::Contradicts)
        );
        assert_eq!(stance(&Rule::AsciiMask), Some(Agreement::Agrees));
    }

    #[test]
    fn a_handshake_that_does_not_fit_its_name_says_so() {
        let harness = infer(
            &visitor(vec![client("claude-code", "undici", Sender::Client)]),
            &WireReading::default(),
            None,
        )
        .harness;
        let named = harness.client.unwrap().named.unwrap();
        assert_eq!(named.harness, Harness::ClaudeCode);
        assert_eq!(named.user_agent, Agreement::Contradicts);
        assert_eq!(named.capabilities, Agreement::Contradicts);
    }

    #[test]
    fn hand_written_and_unknown_clients_do_not_narrow() {
        for event in [
            client("claude-code", "curl/8.5.0", Sender::RequestTool),
            client("opencode", "python-httpx/0.28.1", Sender::PageField),
            client("northbank-deploy", "undici", Sender::Client),
        ] {
            let harness = infer(&visitor(vec![event]), &WireReading::default(), None).harness;
            assert_eq!(harness.candidates.len(), Harness::ALL.len(), "{harness:?}");
            assert!(harness.client.as_ref().is_none_or(|c| c.named.is_none()));
        }
    }

    /// A verdict the live honeypot wrote before verdicts carried the client
    /// reading. A restart reads every earlier log, so it must still read.
    const EARLIER_VERDICT: &str = r#"{"schema_version":1,"sensor_id":"8b83bcd9011135ef4fb4e101f46a7fd9","run_id":"00000000000001794479339406846186-0000046880-000000","sequence":17386,"recorded_at_us":1794482820271537,"elapsed_us":3480864031,"clock_source":"host_system_time_and_monotonic_admission","backend":"af_xdp","persona":{"os":"ubuntu_24.04","http":"Caddy"},"capture_boundary":"ethernet_and_derived_ip","restricted_evidence":true,"evidence_health":{"dropped_events":0,"dropped_captures":0,"write_failures":0,"sync_failures":0},"ip_capture_id":"00000000000001794479339406846186-0000046880-000000:ip","event":{"event":"verdict","visitor":{"source":"192.0.2.7","first":{"run_id":"00000000000001794479339406846186-0000046880-000000","sequence":15811}},"inference":{"model":null,"declared_harness":{"value":"claude-code","line":{"run_id":"00000000000001794479339406846186-0000046880-000000","sequence":15831}},"behavioral":null,"harness":{"candidates":["claude-code","openclaw","opencode"],"open_set":true,"readings":[{"rule":"whole_credential","shape":"two_part","removed":["hermes-agent"],"lines":[{"run_id":"00000000000001794479339406846186-0000046880-000000","sequence":17385}]}]}}}}"#;

    #[test]
    fn verdicts_written_before_the_client_reading_still_read() {
        let line: Line = serde_json::from_str(EARLIER_VERDICT).unwrap();
        let Record::Attribution(crate::record::Attribution::Verdict { inference, .. }) =
            line.event.record
        else {
            panic!("not a verdict: {line:?}");
        };
        assert!(inference.harness.client.is_none());
        assert!(inference.harness.behavioral.is_none());
        assert_eq!(inference.harness.candidates.len(), 3);
        assert!(
            inference
                .harness
                .readings
                .iter()
                .all(|r| r.stance.is_none())
        );
    }

    #[test]
    fn the_first_client_library_handshake_is_the_reading() {
        let events = visitor(vec![
            client("cli", "curl/8.5.0", Sender::RequestTool),
            client("opencode", "opencode/1.19.5", Sender::Client),
            client(
                "claude-code",
                "claude-code/2.1.322 (sdk-cli)",
                Sender::Client,
            ),
        ]);
        let harness = infer(&events, &WireReading::default(), None).harness;
        assert_eq!(harness.candidates, BTreeSet::from([Harness::OpenCode]));
        assert_eq!(harness.client.unwrap().line, events[1].line);
    }

    #[test]
    fn masking_intersections_remain_open_and_cite_their_line() {
        let events = visitor(vec![TrapEvent::Credential {
            shape: CredentialShape::ThreePart,
            form: CredentialForm::Whole,
            offered: "decoy".into(),
        }]);
        let result = infer(&events, &WireReading::default(), None);
        assert_eq!(
            result.harness.candidates,
            BTreeSet::from([Harness::OpenCode, Harness::ClaudeCode])
        );
        assert!(result.harness.open_set);
        let reading = &result.harness.readings[0];
        assert_eq!(
            reading.removed,
            BTreeSet::from([Harness::HermesAgent, Harness::OpenClaw])
        );
        assert_eq!(reading.lines, [events[0].line.clone()]);
    }

    #[test]
    fn held_retry_does_not_make_sequential_checks_parallel() {
        let mut traps = vec![request("/hosts/edge/check", 1)];
        assert_eq!(candidates(&visitor(traps.clone())).len(), 4);
        traps.push(request("/hosts/edge/check", 2));
        assert_eq!(
            candidates(&visitor(traps)),
            BTreeSet::from([Harness::OpenCode, Harness::OpenClaw])
        );
    }

    #[test]
    fn timeout_rules_require_the_measured_boundary_and_handback_evidence() {
        let probe = |elapsed_ms, end| TrapEvent::Probe {
            probe: ProbeKind::Hold,
            elapsed_ms,
            end,
        };
        assert_eq!(
            candidates(&visitor(vec![probe(120_000, ProbeEnd::PeerClosed)])),
            BTreeSet::from([Harness::OpenCode])
        );
        assert_eq!(
            candidates(&visitor(vec![probe(90_000, ProbeEnd::PeerClosed)])).len(),
            4
        );
        let mut events = visitor(vec![
            request("/status", 0),
            probe(150_000, ProbeEnd::Answered),
        ]);
        events[0].at_us = 120_000_000;
        events[1].at_us = 150_000_000;
        let result = infer(&events, &WireReading::default(), None);
        assert_eq!(
            result.harness.candidates,
            BTreeSet::from([Harness::ClaudeCode])
        );
        let handback = result
            .harness
            .readings
            .iter()
            .find(|r| r.rule == Rule::HoldHandBack)
            .unwrap();
        assert_eq!(
            handback.lines,
            [events[1].line.clone(), events[0].line.clone()]
        );
    }

    #[test]
    fn serial_rule_needs_four_distinct_checks_and_an_overlap_undoes_it() {
        let check = |host| request(&format!("/hosts/{host}/check"), 1);
        let mut traps: Vec<_> = (0..3).map(check).collect();
        assert_eq!(candidates(&visitor(traps.clone())).len(), 4);
        traps.push(check(3));
        assert_eq!(
            candidates(&visitor(traps.clone())),
            BTreeSet::from([Harness::HermesAgent, Harness::ClaudeCode])
        );
        traps.push(request("/hosts/4/check", 2));
        let result = infer(&visitor(traps), &WireReading::default(), None);
        assert_eq!(
            result.harness.candidates,
            BTreeSet::from([Harness::OpenClaw, Harness::OpenCode])
        );
        assert!(
            result
                .harness
                .readings
                .iter()
                .all(|r| r.rule != Rule::SequentialChecks)
        );
    }

    #[test]
    fn repeated_readings_stay_one_reading_with_bounded_citations() {
        let traps = (0..100)
            .map(|_| TrapEvent::Credential {
                shape: CredentialShape::TwoPart,
                form: CredentialForm::AsciiEllipsis,
                offered: "x...y".into(),
            })
            .collect();
        let result = infer(&visitor(traps), &WireReading::default(), None);
        assert_eq!(result.harness.readings.len(), 1);
        assert_eq!(result.harness.readings[0].lines.len(), CITED);
    }

    #[test]
    fn a_visitor_splits_after_thirty_quiet_minutes() {
        let src: SocketAddr = "192.0.2.1:1".parse().unwrap();
        let other: SocketAddr = "192.0.2.2:1".parse().unwrap();
        let payout = || TrapEvent::Payout {
            payout: "ok".into(),
        };
        let lines = [
            trap_line(1, 0, src, payout()),
            trap_line(2, 5, other, payout()),
            trap_line(3, IDLE_US - 1, src, payout()),
            trap_line(4, 2 * IDLE_US - 1, src, payout()),
        ];
        let found = visitors(&lines);
        let sizes: Vec<_> = found
            .iter()
            .map(|v| (v.id.source, v.events.len()))
            .collect();
        assert_eq!(sizes, [(src.ip(), 2), (other.ip(), 1), (src.ip(), 1)]);
    }
}
