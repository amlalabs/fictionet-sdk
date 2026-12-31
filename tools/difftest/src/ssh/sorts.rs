//! The sorts of difference between servers that played the same script.

use std::collections::BTreeSet;
use std::fmt;

use super::judge::{Judged, Outcome, Place};
use super::passages::Passage;
use super::script::Script;
use super::step::Fault;
use super::transcript::{Answer, End, Transcript};

/// Who is wrong where the servers, or a server and an RFC, differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    OursWrong,
    /// Another server is.
    TheirsWrong,
    /// Fictionet's is, and another.
    BothWrong,
    /// The passage lets each do what it did.
    BothRight,
    /// The client had left the protocol, and no passage says who is right.
    NotPlaced,
}

/// What one server did at a step.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Voice {
    name: &'static str,
    /// Nothing, if the connection had ended before or no text goes that far.
    outcome: Option<Outcome>,
    wrong: bool,
    passage: Option<&'static Passage>,
}

/// One sort of difference: the step, and what each server did.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sort {
    pub class: Class,
    step: String,
    /// Fictionet's comes first.
    voices: Vec<Voice>,
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.class, self.step)?;
        for voice in &self.voices {
            write!(f, "\n    {:9} ", format!("{}:", voice.name))?;
            match &voice.outcome {
                Some(outcome) => write!(f, "{outcome:?}")?,
                None => write!(f, "nothing")?,
            }
            if voice.wrong {
                write!(f, ", wrong")?;
            }
        }
        let passages: BTreeSet<_> = self.voices.iter().filter_map(|v| v.passage).collect();
        passages
            .iter()
            .try_for_each(|passage| write!(f, "\n    {passage}"))
    }
}

/// What one server did in a whole script, and what the judge says to it.
pub struct Played {
    pub name: &'static str,
    pub seen: Transcript,
    pub judged: Judged,
}

/// Every difference between the servers of `played`, and every rule that one
/// of them broke.
pub fn sorts(script: &Script, played: &[Played]) -> Vec<Sort> {
    let places: BTreeSet<Place> = (played.iter())
        .flat_map(|one| one.judged.verdicts.keys().copied())
        .collect();
    let mut sorts = Vec::new();
    for place in places {
        let voice = |one: &Played| {
            let verdict = one.judged.verdicts.get(&place);
            Voice {
                name: one.name,
                outcome: verdict.map(|verdict| verdict.outcome.clone()),
                wrong: verdict.is_some_and(|verdict| !verdict.fine),
                passage: verdict.map(|verdict| verdict.passage),
            }
        };
        let voices: Vec<Voice> = played.iter().map(voice).collect();
        let class = match (voices[0].wrong, voices[1..].iter().any(|voice| voice.wrong)) {
            (true, false) => Class::OursWrong,
            (false, true) => Class::TheirsWrong,
            (true, true) => Class::BothWrong,
            (false, false) => Class::BothRight,
        };
        let outcomes: BTreeSet<_> = voices.iter().filter_map(|v| v.outcome.as_ref()).collect();
        if outcomes.len() > 1 || class != Class::BothRight {
            sorts.push(Sort {
                class,
                step: label(script, place),
                voices,
            });
        }
    }
    sorts.extend(not_placed(script, played));
    sorts
}

/// What a server did at the step `step`.
fn after(one: &Played, step: usize) -> (Option<&Vec<Answer>>, Option<End>) {
    let end = one.seen.end.filter(|_| one.seen.ended_at == Some(step));
    (one.seen.answers.get(&step), end)
}

/// The first difference after the client left the protocol, between the
/// servers that went there with it.
fn not_placed(script: &Script, played: &[Played]) -> Option<Sort> {
    let left_at = played[0].judged.lost?;
    let there: Vec<&Played> = (played.iter())
        .filter(|one| one.judged.lost.is_some())
        .collect();
    let from = there.iter().filter_map(|one| one.judged.lost).max()?;
    let differ = |&step: &usize| {
        let first = after(there[0], step);
        there.iter().any(|one| after(one, step) != first)
    };
    let step = (from..script.steps.len()).find(differ)?;
    let voice = |one: &&Played| Voice {
        name: one.name,
        outcome: match after(one, step) {
            (_, Some(end)) => Some(Outcome::Ends(end)),
            (answers, None) => answers.cloned().map(Outcome::Answers),
        },
        wrong: false,
        passage: Some(one.judged.verdicts[&Place::Step(left_at)].passage),
    };
    Some(Sort {
        class: Class::NotPlaced,
        step: format!(
            "{}, some time after {}",
            label(script, Place::Step(step)),
            label(script, Place::Step(left_at))
        ),
        voices: there.iter().map(voice).collect(),
    })
}

/// The name of a place, which is the same for every seed.
fn label(script: &Script, place: Place) -> String {
    let (step, fault) = match place {
        Place::Identification => return format!("identification {:?}", script.identification),
        Place::Channel(number) => return script.runs(number),
        Place::Anywhere => return "the connection".to_owned(),
        Place::Step(at) => script.steps[at],
    };
    match fault {
        Fault::None => format!("{:?}", step.kind()),
        Fault::Cut(_) => format!("{:?}, cut short", step.kind()),
        Fault::Longer(_) => format!("{:?}, too long", step.kind()),
    }
}
