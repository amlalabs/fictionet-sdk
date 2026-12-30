//! Holds what a server answered to the readings that the RFC allows, and says
//! of two servers that differ which passage is behind it.

use std::cmp::Reverse;

use super::answers::{self, Answer, Bad};
use super::passage::{self as rfc, Level, Passage};
use super::reading::{Act, After, Reading, readings, trimmed};
use super::reply::Reply;
use super::run::Run;
use super::seen::{Fields, Seen};

/// What the harness got from a server for a run.
#[derive(Clone, Debug, Default)]
pub struct Heard {
    /// Everything the server sent.
    pub octets: Vec<u8>,
    /// Whether the server closed before its client did, when the client
    /// waited for that.
    pub closed_first: Option<bool>,
    /// The server stopped at a check of its own.
    pub panicked: bool,
}

/// A rule that a server broke.
#[derive(Clone, Debug)]
pub struct Finding {
    /// The passage.
    pub passage: Passage,
    /// The request it is about, counted from 0.
    pub request: usize,
    /// What the server did.
    pub what: String,
    /// It did what another reading asks for: served what is to be refused, or
    /// the other way round.
    other: bool,
}

impl Finding {
    /// The passage, and what the server did without the details.
    #[must_use]
    pub fn kind(&self) -> (Passage, &str) {
        let end = self.what.match_indices(' ').nth(2);
        (
            self.passage,
            end.map_or(&self.what, |(at, _)| &self.what[..at]),
        )
    }
}

/// One request and what the server made of it.
#[derive(Clone, Debug)]
pub struct Step {
    /// The reading that the answer fits.
    reading: Reading,
    answer: Option<Answer>,
    /// It kept fewer trailer fields than there were.
    dropped: bool,
    /// Why the server may read no further, if it did not.
    ended: Option<Passage>,
}

impl Step {
    /// A passage that lets servers read this request in several ways. Two
    /// others let them refuse one that has a single reading.
    #[must_use]
    pub fn loose(&self) -> Option<Passage> {
        let mut choices = self.reading.choices.iter().map(|(passage, _)| *passage);
        choices.find(|passage| ![rfc::NO_LENGTH, rfc::METHOD].contains(passage))
    }

    /// The request that the server served, as the octets have it, and the
    /// answer.
    #[must_use]
    pub fn served(&self) -> Option<(Seen, Answer)> {
        match &self.reading.act {
            Act::Serve(asked) => Some((asked.clone(), self.answer.clone()?)),
            _ => None,
        }
    }
}

/// What the judge says of one server.
#[derive(Clone, Debug)]
pub struct Verdict {
    /// The requests up to the end or the finding.
    pub steps: Vec<Step>,
    /// The first rule that the server broke.
    pub finding: Option<Finding>,
}

/// Judges what `heard` says to `run`. The server's application is not told of
/// the fields in `hidden`.
#[must_use]
pub fn judge(run: &Run, heard: &Heard, hidden: &[&str]) -> Verdict {
    let judge = Judge {
        octets: &run.octets(),
        waits: &run.waits(),
        heard,
        hidden,
    };
    if heard.panicked {
        let finding = Finding {
            passage: rfc::READING,
            request: 0,
            what: "panicked".into(),
            other: false,
        };
        return Verdict {
            steps: Vec::new(),
            finding: Some(finding),
        };
    }
    judge.follow(0, 0, Vec::new(), None)
}

struct Judge<'a> {
    octets: &'a [u8],
    waits: &'a [usize],
    heard: &'a Heard,
    hidden: &'a [&'a str],
}

/// What is wrong with an answer, by which passage, and [`Finding::other`].
type Wrong = (Passage, String, bool);

impl Judge<'_> {
    /// Judges from the request at `at` and the answer at `from` on. `ended`
    /// allows the server to have stopped here.
    fn follow(&self, at: usize, from: usize, steps: Vec<Step>, ended: Option<Passage>) -> Verdict {
        let silent = from == self.heard.octets.len();
        if at == self.octets.len() || (silent && ended.is_some()) {
            let finding = (!silent).then(|| Finding {
                passage: rfc::EXTRA,
                request: steps.len(),
                what: format!("sent more: {}", self.heard.octets[from..].escape_ascii()),
                other: false,
            });
            return Verdict { steps, finding };
        }
        // Where no reading fits, the one that fits longest is told, and of
        // those one that asks for what the server did, and least of it.
        let rank = |v: &Verdict| {
            let finding = v.finding.as_ref();
            finding.map(|f| {
                let level = f.passage.level;
                (f.request, !f.other, level != Level::May, Reverse(level))
            })
        };
        let mut best: Option<Verdict> = None;
        for reading in readings(&self.octets[at..]) {
            let verdict = self.step(reading, at, from, steps.clone());
            if verdict.finding.is_none() {
                return verdict;
            }
            if best.as_ref().is_none_or(|best| rank(&verdict) > rank(best)) {
                best = Some(verdict);
            }
        }
        best.unwrap_or(Verdict {
            steps,
            finding: None,
        })
    }

    fn step(&self, reading: Reading, at: usize, from: usize, mut steps: Vec<Step>) -> Verdict {
        let stop = |steps: Vec<Step>, (passage, what, other): Wrong| Verdict {
            finding: Some(Finding {
                passage,
                request: steps.len(),
                what,
                other,
            }),
            steps,
        };
        let rest = &self.heard.octets[from..];
        let answer = match answers::next(rest, reading.head, reading.old, true) {
            Ok(answer) => Some(answer),
            Err(Bad::Interim) => None,
            Err(Bad::Short) if rest.is_empty() => None,
            Err(Bad::Short) => {
                let what = format!("a response cut short: {}", rest.escape_ascii());
                return stop(steps, (rfc::READING, what, false));
            }
            Err(Bad::Wrong(passage, what)) => {
                let refuse = matches!(reading.act, Act::Refuse(_));
                let passage = if refuse { reading.why } else { passage };
                return stop(steps, (passage, what, false));
            }
        };
        let dropped = match self.fits(&reading, answer.as_ref(), at) {
            Ok(dropped) => dropped,
            Err(wrong) => return stop(steps, wrong),
        };
        let from = from + answer.as_ref().map_or(rest.len(), |answer| answer.length);
        let said = answer.as_ref().is_some_and(|answer| answer.closes);
        let closes = match self.closes(&reading, answer.as_ref(), from) {
            Ok(closes) => closes,
            Err(wrong) => return stop(steps, wrong),
        };
        let (next, after, head) = (reading.next, reading.after, reading.head);
        let refused = matches!(reading.act, Act::Refuse(_)).then_some(rfc::GRAMMAR);
        steps.push(Step {
            reading,
            answer,
            dropped,
            ended: said.then_some(rfc::MAY_CLOSE),
        });
        match (closes, next) {
            (None, Some(next)) => {
                let may = match after {
                    After::MayClose(passage) => Some(passage),
                    _ => refused,
                };
                self.follow(at + next, from, steps, may)
            }
            _ if from == self.heard.octets.len() => Verdict {
                steps,
                finding: None,
            },
            _ => {
                let rest = &self.heard.octets[from..];
                let content = head && !rest.starts_with(b"HTTP/");
                let passage = if content {
                    steps.pop();
                    rfc::HEAD
                } else {
                    closes.or(refused).unwrap_or(rfc::EXTRA)
                };
                let what = format!("went on: {}", rest.escape_ascii());
                stop(steps, (passage, what, false))
            }
        }
    }

    /// The passage by which the connection ends after a request, whose answer
    /// ends at `from` in the output.
    fn closes(
        &self,
        reading: &Reading,
        answer: Option<&Answer>,
        from: usize,
    ) -> Result<Option<Passage>, Wrong> {
        let said = answer.is_some_and(|answer| answer.closes);
        let closes = match (reading.after, said) {
            // The server was waiting for the rest.
            (After::MayClose(rfc::SHORT_BODY), _) => None,
            (After::Closes(passage), _) => Some(passage),
            (_, true) => Some(rfc::SAID_CLOSE),
            _ => None,
        };
        if let (Some(passage), Some(false)) = (closes, self.heard.closed_first) {
            return Err((passage, "left the connection open".into(), false));
        }
        let silent = answer.is_some() && !said && from == self.heard.octets.len();
        if silent && matches!(reading.after, After::Closes(_)) {
            return Err((rfc::SAY_CLOSE, "closes without saying so".into(), false));
        }
        Ok(closes)
    }

    /// Whether `answer` is one to the request at `at`, read as `reading`; and
    /// if so, whether trailer fields were dropped.
    fn fits(&self, reading: &Reading, answer: Option<&Answer>, at: usize) -> Result<bool, Wrong> {
        let why = reading.why;
        match (&reading.act, answer) {
            (Act::Nothing, None) => Ok(false),
            (Act::Nothing, Some(answer)) => {
                Err((why, format!("answered {} to nothing", answer.status), true))
            }
            (Act::Refuse(_), None) => Err((why, "no answer".into(), true)),
            (Act::Serve(_), None) => Err((rfc::SAY_CLOSE, "no answer".into(), false)),
            (Act::Refuse(codes), Some(answer)) => {
                if let Some(seen) = &answer.seen {
                    Err((why, format!("served {seen:?}"), true))
                } else if codes.contains(&answer.status)
                    || (codes.is_empty() && answer.status >= 400)
                {
                    Ok(false)
                } else {
                    Err(self.error(reading, answer.status, at))
                }
            }
            (Act::Serve(asked), Some(answer)) => {
                let Some(seen) = &answer.seen else {
                    return Err(self.error(reading, answer.status, at));
                };
                let folded = reading.choices.contains(&(rfc::OBS_FOLD, true));
                if let Some(what) = self.differs(folded, asked, seen) {
                    let passage = if folded {
                        rfc::OBS_FOLD
                    } else if seen.fields.values().any(|value| trimmed(value) != value) {
                        rfc::VALUE_SPACE
                    } else {
                        rfc::READING
                    };
                    return Err((passage, what, false));
                }
                if reading.expects && self.waits.contains(&at) && answer.interims.is_empty() {
                    return Err((
                        rfc::CONTINUE,
                        "no 100 for a client that waits".into(),
                        false,
                    ));
                }
                let reply = Reply::to(&asked.target);
                if answer.status != reply.status || answer.content != reply.content(reading.head) {
                    let what = format!("answered {answer:?} where {reply:?} was given");
                    return Err((rfc::READING, what, false));
                }
                Ok(self.visible(&seen.trailers, false) != self.visible(&asked.trailers, false))
            }
        }
    }

    /// What is wrong with an error `status` that does not fit `reading`.
    fn error(&self, reading: &Reading, status: u16, at: usize) -> Wrong {
        let next = reading.next.map(|next| at + next);
        // A server that errs about this request itself has a passage of its own.
        if reading.why == rfc::READING && self.refuses_later(next, status) {
            let what = format!("the {status} of a later request came first");
            return (rfc::ORDER, what, false);
        }
        let other = reading.why.level == Level::May || matches!(reading.act, Act::Serve(_));
        (reading.why, format!("answered {status}"), other)
    }

    /// Whether a request from `at` on may be refused with `status`.
    fn refuses_later(&self, mut at: Option<usize>, status: u16) -> bool {
        while let Some(start) = at.filter(|at| *at < self.octets.len()) {
            let readings = readings(&self.octets[start..]);
            if readings.iter().any(|reading| match reading.act {
                Act::Refuse(codes) => codes.is_empty() || codes.contains(&status),
                _ => false,
            }) {
                return true;
            }
            let next = readings.iter().find_map(|reading| reading.next);
            at = next.map(|next| start + next);
        }
        false
    }

    /// How `seen` is another request than `asked`.
    fn differs(&self, folded: bool, asked: &Seen, seen: &Seen) -> Option<String> {
        let default = asked.authority.is_empty();
        let parts = [
            ("method", &asked.method, &seen.method),
            ("target", &asked.target, &seen.target),
            ("version", &asked.version, &seen.version),
            ("content", &asked.content, &seen.content),
        ];
        let part = parts.into_iter().find(|(_, asked, seen)| asked != seen);
        if let Some((name, asked, seen)) = part {
            let (asked, seen) = (asked.escape_ascii(), seen.escape_ascii());
            return Some(format!("understood the {name} {asked} as {seen}"));
        }
        if !default && asked.authority != seen.authority {
            let (asked, seen) = (&asked.authority, &seen.authority);
            let (asked, seen) = (asked.escape_ascii(), seen.escape_ascii());
            return Some(format!("understood the authority {asked} as {seen}"));
        }
        // A server may take out a length that a coding overrides, and put one
        // for the same length twice (RFC 9112 6.3). The content shows its use.
        let length = &b"content-length"[..];
        let list = asked.fields.get(length).is_some_and(|v| v.contains(&b','));
        let repaired = list || asked.fields.contains_key(&b"transfer-encoding"[..]);
        let of = |fields| {
            let mut fields = self.visible(fields, folded);
            fields.retain(|name, _| !(repaired && name == length));
            fields
        };
        if of(&asked.fields) != of(&seen.fields) {
            return Some(format!("understood the fields of {asked:?} as {seen:?}"));
        }
        let trailers = of(&asked.trailers);
        let kept = of(&seen.trailers);
        let known = |(name, value): (&Vec<u8>, &Vec<u8>)| trailers.get(name) == Some(value);
        (!kept.iter().all(known))
            .then(|| format!("understood the trailers of {asked:?} as {seen:?}"))
    }

    /// The fields that the server's application is told of. A fold may have
    /// become any number of spaces, so with `folded` they count as one.
    fn visible(&self, fields: &Fields, folded: bool) -> Fields {
        let hidden = |name: &[u8]| self.hidden.iter().any(|h| h.as_bytes() == name);
        let squeeze = |value: &Vec<u8>| {
            let mut value = value.clone();
            if folded {
                value.dedup_by(|b, a| *a == b' ' && *b == b' ');
            }
            value
        };
        let told = fields.iter().filter(|(name, _)| !hidden(name));
        told.map(|(name, value)| (name.clone(), squeeze(value)))
            .collect()
    }
}

/// How two servers compare on a run on which neither broke a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Compared {
    /// They did the same.
    Same,
    /// They differ, as the passage allows.
    Allowed(Passage),
    /// They differ, and the judge knows of no passage about it.
    Unplaced,
}

/// Compares two servers on which the judge found nothing.
#[must_use]
pub fn compare(a: &Verdict, b: &Verdict) -> Compared {
    for (a, b) in a.steps.iter().zip(&b.steps) {
        if let Some(passage) = apart(a, b) {
            return passage.map_or(Compared::Unplaced, Compared::Allowed);
        }
    }
    if a.steps.len() == b.steps.len() {
        return Compared::Same;
    }
    let shorter = if a.steps.len() < b.steps.len() { a } else { b };
    let last = shorter.steps.last();
    let ended = last.and_then(|step| match step.reading.after {
        After::MayClose(passage) => Some(passage),
        _ => step.ended,
    });
    ended.map_or(Compared::Unplaced, Compared::Allowed)
}

/// The passage behind the difference between two servers' treatment of a
/// request, or none if they treated it alike.
#[allow(
    clippy::option_option,
    reason = "no difference, or one without a passage"
)]
fn apart(a: &Step, b: &Step) -> Option<Option<Passage>> {
    let does = |step: &Step| match &step.reading.act {
        Act::Serve(_) => (0, 200),
        Act::Refuse(_) => (1, step.answer.as_ref().map_or(0, |answer| answer.status)),
        Act::Nothing => (2, 0),
    };
    if does(a) != does(b) {
        let refuses = [a, b].into_iter().find(|step| does(step).0 == 1);
        return Some(refuses.map(|step| step.reading.why));
    }
    let chose = |step: &Step, choice: &(Passage, bool)| step.reading.choices.contains(choice);
    let choice = a.reading.choices.iter().find(|choice| !chose(b, choice));
    if let Some((passage, _)) = choice {
        return Some(Some(*passage));
    }
    if a.dropped != b.dropped {
        return Some(Some(rfc::TRAILERS));
    }
    let says = |step: &Step| step.answer.as_ref().map(|answer| answer.interims.clone());
    (says(a) != says(b)).then_some(Some(rfc::OMIT_CONTINUE))
}
