//! Holds one server's answers to the rules, without looking at another
//! server.

use std::collections::BTreeMap;

use super::passages::{self as p, Passage};
use super::rules::{Channel, Rule, State};
use super::script::{IDENTIFICATIONS, Script};
use super::step::Run;
use super::transcript::{Answer, End, Exit, Known, Stream, Transcript};

/// What a server did at one place of a script.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Answers(Vec<Answer>),
    Ends(End),
    /// What a channel gave: how much of each stream, whether that was what
    /// the program prints, and how it ended.
    Channel {
        right: bool,
        exit: Option<Exit>,
        eof: bool,
        closed: bool,
    },
    /// Something that no step makes right.
    Wrong(String),
}

pub struct Verdict {
    pub outcome: Outcome,
    pub passage: &'static Passage,
    /// Whether the passage allows it.
    pub fine: bool,
}

/// A place in a script.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    Identification,
    Step(usize),
    Channel(u32),
    /// Somewhere in the connection.
    Anywhere,
}

pub struct Judged {
    pub verdicts: BTreeMap<Place, Verdict>,
    /// The step after which no text says what the script means.
    pub lost: Option<usize>,
}

struct Judge<'a> {
    script: &'a Script,
    seen: &'a Transcript,
    state: State,
    judged: Judged,
}

pub fn judge(script: &Script, seen: &Transcript) -> Judged {
    let mut judge = Judge {
        script,
        seen,
        state: State::new(script.suite, script.may_be_strict()),
        judged: Judged {
            verdicts: BTreeMap::new(),
            lost: None,
        },
    };
    if judge.steps() {
        judge.channels();
    }
    for (passage, what) in &seen.wrong {
        let outcome = Outcome::Wrong(what.clone());
        judge.give(Place::Anywhere, outcome, passage, false);
    }
    judge.judged
}

impl Judge<'_> {
    fn give(&mut self, place: Place, outcome: Outcome, passage: &'static Passage, fine: bool) {
        let verdict = Verdict {
            outcome,
            passage,
            fine,
        };
        self.judged.verdicts.insert(place, verdict);
    }

    /// Judges every step; gives whether the script went through to its end.
    fn steps(&mut self) -> bool {
        let mut from = 0;
        for (&last, answers) in &self.seen.answers {
            let mut answers = &answers[..];
            if from == 0 {
                // The server's first KEXINIT waits for nothing.
                let begins = answers.first() == Some(&Answer::KexInit);
                answers = &answers[usize::from(begins)..];
                if !self.identification(begins, last, answers) {
                    return false;
                }
            }
            for at in from..=last {
                if !self.step(at, &mut answers, last) {
                    return false;
                }
            }
            from = last + 1;
        }
        if let Some(end) = self.seen.end {
            // It came while the client was closing its channels.
            self.give(Place::Anywhere, Outcome::Ends(end), p::CLOSE, false);
        }
        self.seen.finished
    }

    /// Judges the first exchange of lines; gives whether to go on. `answers`
    /// is what came up to the step `last`.
    fn identification(&mut self, begins: bool, last: usize, answers: &[Answer]) -> bool {
        let right = IDENTIFICATIONS.contains(&self.script.identification);
        let end = self.seen.end.filter(|_| self.seen.ended_at == Some(last));
        if let Some(end) = end.filter(|_| answers.is_empty() && !(right && begins)) {
            let fine = !right && end != End::Silence;
            let place = Place::Identification;
            self.give(place, Outcome::Ends(end), p::IDENTIFICATION, fine);
            return false;
        }
        let outcome = Outcome::Answers(Vec::new());
        self.give(Place::Identification, outcome, p::BOTH_KEXINIT, begins);
        begins
    }

    /// Judges the step `at` by the front of `answers`, which came up to the
    /// step `last`. Gives whether to go on.
    fn step(&mut self, at: usize, answers: &mut &[Answer], last: usize) -> bool {
        let (step, fault) = self.script.steps[at];
        let known = self.seen.known[at];
        let rule = self.state.rule(step, fault, known);
        let astray = self.state.astray(step, fault);
        let place = Place::Step(at);
        let unknown = self.seen.unimplemented.contains(&at);
        let ended = self.seen.ended_at == Some(last) && answers.is_empty() && !unknown;
        if let Some(end) = self
            .seen
            .end
            .filter(|_| ended && (rule.may_end || at == last))
        {
            let fine = rule.may_end && end != End::Silence;
            self.give(place, Outcome::Ends(end), rule.passage, fine);
            return false;
        }
        let count = if unknown {
            Some(0)
        } else {
            fits(&rule, answers, at == last && !astray)
        };
        let (mine, rest) = answers.split_at(count.unwrap_or(answers.len()));
        let mine = if unknown {
            &[Answer::Unimplemented]
        } else {
            mine
        };
        let fine = count.is_some() && rule.answers.iter().any(|allowed| allowed == mine);
        self.give(place, Outcome::Answers(mine.to_vec()), rule.passage, fine);
        if !fine {
            return false;
        }
        if astray {
            self.judged.lost = Some(at);
            return false;
        }
        self.state.apply(step, known, mine);
        *answers = rest;
        // The last login that a server lets fail may get its answer first.
        let ended = self.seen.ended_at == Some(at) && self.seen.end != Some(End::Silence);
        let last = mine == [Answer::AuthFailure] && self.state.may_refuse();
        !(ended && answers.is_empty() && last)
    }

    /// Judges what the programs printed, once every channel is closed.
    fn channels(&mut self) {
        for (&number, stream) in &self.seen.streams {
            let Some(channel) = self.state.channels.get(&number) else {
                continue;
            };
            let far = channel.far.and_then(|far| self.state.channels.get(&far));
            let right = match far {
                None => channel.unclear || prints(channel, stream),
                Some(far) => channel.unclear || far.unclear || carries(far, stream),
            };
            let outcome = Outcome::Channel {
                right,
                exit: stream.exit.clone(),
                eof: stream.eof,
                closed: stream.closed,
            };
            let fine = right && stream.closed;
            let passage = if far.is_some() {
                p::FORWARDED
            } else {
                p::PROGRAM_STREAMS
            };
            self.give(Place::Channel(number), outcome, passage, fine);
        }
    }
}

/// Whether `script` goes on after so many failed logins that every server has to
/// have ended the connection.
pub fn outlasts(script: &Script) -> bool {
    if !IDENTIFICATIONS.contains(&script.identification) {
        return false;
    }
    let mut state = State::new(script.suite, script.may_be_strict());
    for &(step, fault) in &script.steps {
        let rule = state.rule(step, fault, Known::default());
        if rule.passage == p::AUTH_ATTEMPTS && rule.answers.is_empty() {
            return true;
        }
        let Some(answers) = rule.answers.first() else {
            return false;
        };
        if state.astray(step, fault) {
            return false;
        }
        state.apply(step, Known::default(), answers);
    }
    false
}

/// How many of `answers` are the ones `rule` allows; all of them must be when
/// they are the step's alone.
fn fits(rule: &Rule, answers: &[Answer], all: bool) -> Option<usize> {
    let fitting = |allowed: &&Vec<Answer>| {
        answers.starts_with(allowed) && (!all || allowed.len() == answers.len())
    };
    rule.answers.iter().filter(fitting).map(Vec::len).max()
}

/// Whether `stream` is what the client put into the channel at the far end.
fn carries(far: &Channel, stream: &Stream) -> bool {
    stream.stdout == far.input && stream.stderr.is_empty() && stream.exit.is_none()
}

/// Whether `stream` is what the channel's program prints and how it ends.
fn prints(channel: &Channel, stream: &Stream) -> bool {
    let ends = |status| Some(Exit::Status(status));
    let (stdout, stderr, exit): (Vec<u8>, &[u8], _) = match channel.run {
        None => (Vec::new(), b"", None),
        Some(Run::Cat | Run::Subsystem | Run::NoSubsystem) => (channel.input.clone(), b"", ends(0)),
        Some(Run::Count) => (format!("{}\n", channel.input.len()).into(), b"", ends(0)),
        Some(Run::Zeros(count)) => (vec![0; count as usize], b"", ends(0)),
        Some(Run::Exit(status)) => (Vec::new(), b"", ends(status.into())),
        Some(Run::Stderr) => (b"out\n".to_vec(), b"err\n", ends(0)),
        Some(Run::Kill) => (Vec::new(), b"", Some(Exit::Signal("TERM".to_owned()))),
    };
    stream.stdout == stdout && stream.stderr == stderr && stream.exit == exit
}
