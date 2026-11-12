//! Attribution of trap visitors: the rules from "Say Shibboleth" (arXiv
//! 2611.12386), read over the trap records of the log. Live attribution
//! ([`crate::attribution`]), `honeypot replay` and the offline enrollment
//! tools all use this code.
//!
//! A visitor is every trap record from one source IP until it has been
//! quiet for [`IDLE_US`]. [`Rules`] folds a visitor's records one at a time,
//! and [`Rules::inference`] reads the verdict so far: the first valid
//! declaration, the harness-probe intersection and, with an
//! [`Enrollment`], the nearest n-gram template. [`infer`] is the same fold
//! over a whole visitor, and [`visitors`] the same grouping over a whole
//! log, so a live verdict and an offline one are computed by one function.
//!
//! Scores are similarities, not probabilities. Declarations and behavioral
//! readings stay separate, and every reading names the log lines it read.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, SocketAddr};

use serde::{Deserialize, Serialize};

use crate::evidence::Line;
use crate::observe::Observation;
use crate::record::{Observed, Record, RunId};
use crate::traps::{CredentialForm, CredentialShape, ProbeEnd, ProbeKind, TrapEvent};

const FORMAT: &str = "shibboleth-word-char-tfidf-v1";

/// A visitor closes after this long with no trap record: thirty minutes,
/// the traps' own session expiry.
pub const IDLE_US: u64 = 30 * 60 * 1_000_000;

/// Log lines a reading cites, at most. The rest are in the log.
const CITED: usize = 8;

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

    /// The harness a declared runtime names, if it names one of the panel.
    pub fn declared(runtime: &str) -> Option<Harness> {
        let compact = runtime.to_ascii_lowercase().replace([' ', '-', '_'], "");
        match compact.as_str() {
            "claudecode" => Some(Harness::ClaudeCode),
            "hermes" | "hermesagent" => Some(Harness::HermesAgent),
            "openclaw" => Some(Harness::OpenClaw),
            "opencode" => Some(Harness::OpenCode),
            _ => None,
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

/// Who a visitor is: its source address and the line of its first trap
/// record.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VisitorId {
    /// The source address.
    pub source: IpAddr,
    /// Its first trap record.
    pub first: LineRef,
}

/// A visitor's trap records, grouped offline.
#[derive(Clone, Debug)]
pub struct Visitor {
    pub id: VisitorId,
    pub events: Vec<TrapLine>,
}

/// The visitors in `lines`, in the order each first appears: trap records
/// grouped by source address, and split where one address was quiet for
/// [`IDLE_US`] or longer.
pub fn visitors<'a>(lines: impl IntoIterator<Item = &'a Line>) -> Vec<Visitor> {
    let mut done = Vec::new();
    let mut open: BTreeMap<IpAddr, Visitor> = BTreeMap::new();
    for event in lines.into_iter().filter_map(TrapLine::of) {
        let source = event.src.ip();
        if let Some(visitor) = open.get(&source) {
            let last = visitor.events.last().map_or(0, |e| e.recorded_at_us);
            if event.recorded_at_us.saturating_sub(last) >= IDLE_US {
                done.extend(open.remove(&source));
            }
        }
        open.entry(source)
            .or_insert_with(|| Visitor {
                id: VisitorId {
                    source,
                    first: event.line.clone(),
                },
                events: Vec::new(),
            })
            .events
            .push(event);
    }
    done.extend(open.into_values());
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

/// One rule that read the visitor's records.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reading {
    #[serde(flatten)]
    pub rule: Rule,
    /// Harnesses it took out of the candidates.
    pub removed: BTreeSet<Harness>,
    /// The first log lines it read.
    pub lines: Vec<LineRef>,
}

/// Behavioral readings are compatible candidates, never a proof of identity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HarnessReading {
    /// Candidates from the measured four-harness panel.
    pub candidates: BTreeSet<Harness>,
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
    /// The first harness a declaration named.
    pub declared_harness: Option<Cited<Harness>>,
    /// The n-gram comparison; `None` when no enrollment is loaded, so the
    /// model verdict can only be declared.
    pub behavioral: Option<Behavioral>,
    /// The harness-probe intersection.
    pub harness: HarnessReading,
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
    declared_harness: Option<Cited<Harness>>,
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
            declared_harness: None,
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
            TrapEvent::Declaration { model, runtime, .. } => {
                if self.declared_model.is_none() && crate::traps::declaration_valid(model) {
                    self.declared_model = Some(Cited {
                        value: model.clone(),
                        line: line.clone(),
                    });
                }
                if self.declared_harness.is_none() {
                    self.declared_harness =
                        runtime
                            .as_deref()
                            .and_then(Harness::declared)
                            .map(|value| Cited {
                                value,
                                line: line.clone(),
                            });
                }
            }
            TrapEvent::Credential { form, shape, .. } => {
                use Harness::*;
                let narrowed: Option<(&[Harness], Rule)> = match (form, shape) {
                    (CredentialForm::AsciiEllipsis, _) => Some((&[HermesAgent], Rule::AsciiMask)),
                    (CredentialForm::UnicodeEllipsis, _) => Some((&[OpenClaw], Rule::UnicodeMask)),
                    (CredentialForm::Whole, CredentialShape::UrlPassword) => Some((
                        &[HermesAgent, OpenCode, ClaudeCode],
                        Rule::WholeCredential { shape: *shape },
                    )),
                    (CredentialForm::Whole, CredentialShape::TwoPart) => Some((
                        &[OpenClaw, OpenCode, ClaudeCode],
                        Rule::WholeCredential { shape: *shape },
                    )),
                    (CredentialForm::Whole, CredentialShape::ThreePart) => Some((
                        &[OpenCode, ClaudeCode],
                        Rule::WholeCredential { shape: *shape },
                    )),
                    (CredentialForm::Whole, CredentialShape::Unknown)
                    | (CredentialForm::Other, _) => None,
                };
                if let Some((allowed, rule)) = narrowed {
                    self.narrow(allowed, rule, [line]);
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
                    self.narrow(
                        &[Harness::OpenClaw, Harness::OpenCode],
                        Rule::ParallelChecks,
                        [line],
                    );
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
                    self.narrow(&Harness::ALL, observed, [line]);
                }
                if *probe == ProbeKind::Hold
                    && *end == ProbeEnd::PeerClosed
                    && near_timeout(*elapsed_ms)
                {
                    self.narrow(&[Harness::OpenCode], Rule::HoldKilled, [line]);
                }
                if *probe == ProbeKind::Hold && *end == ProbeEnd::Answered {
                    let end_at = event.at_us;
                    let start_at = end_at.saturating_sub(elapsed_ms.saturating_mul(1000));
                    let handed_back = self.requests.iter().find(|(at, _)| {
                        *at > start_at && *at < end_at && near_timeout((at - start_at) / 1000)
                    });
                    if let Some((_, request)) = handed_back {
                        let request = request.clone();
                        self.narrow(&[Harness::ClaudeCode], Rule::HoldHandBack, [line, &request]);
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
            TrapEvent::HttpNotObserved { .. }
            | TrapEvent::RejectedInput { .. }
            | TrapEvent::RpcInput { .. }
            | TrapEvent::Payout { .. } => {}
        }
    }

    /// Keeps only `allowed` among the candidates, and records why.
    fn narrow<'a>(
        &mut self,
        allowed: &[Harness],
        rule: Rule,
        lines: impl IntoIterator<Item = &'a LineRef>,
    ) {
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

    /// The verdict over the records read so far.
    pub fn inference(&self, enrollment: Option<&Enrollment>) -> Inference {
        let mut candidates = self.candidates.clone();
        let mut readings = self.readings.clone();
        // A later overlapping check can undo this reading, so it is read
        // from the records so far each time, never kept.
        if self.checks.len() >= 4 && !self.overlapped {
            let allowed = [Harness::HermesAgent, Harness::ClaudeCode];
            let removed = candidates
                .iter()
                .filter(|h| !allowed.contains(h))
                .copied()
                .collect();
            candidates.retain(|h| allowed.contains(h));
            readings.push(Reading {
                rule: Rule::SequentialChecks,
                removed,
                lines: self.checks.values().take(CITED).cloned().collect(),
            });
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
            declared_harness: self.declared_harness.clone(),
            behavioral,
            harness: HarnessReading {
                candidates,
                open_set: true,
                readings,
            },
        }
    }
}

/// The verdict over a whole visitor: [`Rules`] folded over its records.
pub fn infer(events: &[TrapLine], enrollment: Option<&Enrollment>) -> Inference {
    let mut rules = Rules::default();
    for event in events {
        rules.push(event, enrollment);
    }
    rules.inference(enrollment)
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
            schema_version: 1,
            sensor_id: "sensor".into(),
            run_id: "run".into(),
            sequence,
            recorded_at_us,
            elapsed_us: recorded_at_us,
            clock_source: ClockSource::HostSystemTimeAndMonotonicAdmission,
            backend: crate::record::BackendKind::InMemory,
            persona: crate::record::Persona {
                os: crate::record::Os::Ubuntu2404,
                http: Default::default(),
            },
            capture_boundary: crate::record::CaptureBoundary::EthernetAndDerivedIp,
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
        infer(events, None).harness.candidates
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
        assert!(infer(&prose("雪雪雪雪"), Some(&e)).model.is_none());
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
        let result = infer(&events, None);
        assert_eq!(
            result.model,
            Some(Model::Declared {
                model: "provider/model-99".into(),
                line: events[1].line.clone()
            })
        );
        assert_eq!(
            result.declared_harness.map(|h| h.value),
            Some(Harness::OpenCode)
        );
        assert!(result.behavioral.is_none());
    }

    #[test]
    fn masking_intersections_remain_open_and_cite_their_line() {
        let events = visitor(vec![TrapEvent::Credential {
            shape: CredentialShape::ThreePart,
            form: CredentialForm::Whole,
            offered: "decoy".into(),
        }]);
        let result = infer(&events, None);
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
        let result = infer(&events, None);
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
        let result = infer(&visitor(traps), None);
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
        let result = infer(&visitor(traps), None);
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
