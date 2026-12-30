//! What went over the connections of a client, held to what its application
//! asked for and what it got.

use super::answers::Answer;
use super::ask::{Ask, Got};
use super::judge::{Heard, Step, judge};
use super::passage as rfc;
use super::run::{Message, Run};
use super::seen::Seen;

/// The octets of one connection.
#[derive(Clone, Debug)]
pub struct Talk {
    /// What the client sent.
    pub sent: Vec<u8>,
    /// What the server sent.
    pub heard: Heard,
}

impl Talk {
    /// A connection with these octets.
    #[must_use]
    pub fn new(sent: Vec<u8>, heard: &[u8]) -> Self {
        let heard = Heard {
            octets: heard.to_vec(),
            ..Heard::default()
        };
        Self { sent, heard }
    }

    /// The octets as a run for the judge.
    fn run(&self) -> Run {
        let message = Message {
            head: vec![self.sent.clone()],
            ..Message::default()
        };
        Run {
            messages: vec![message],
            ..Run::default()
        }
    }
}

/// The fields that a client may add to a request.
const FRAMING: [&[u8]; 4] = [
    b"content-length",
    b"transfer-encoding",
    b"expect",
    b"connection",
];

/// What is wrong with the exchange, if something is. The judge reads the
/// octets of each connection by itself. The server is not told of the fields
/// in `hidden`.
#[must_use]
pub fn check(asks: &[Ask], talks: &[Talk], got: &[Got], hidden: &[&str]) -> Option<String> {
    let mut exchanges: Vec<(Seen, Answer)> = Vec::new();
    for talk in talks {
        let verdict = judge(&talk.run(), &talk.heard, hidden);
        if let Some(finding) = verdict.finding {
            return Some(format!("on the wire: {} {}", finding.what, finding.passage));
        }
        if let Some(passage) = verdict.steps.iter().find_map(Step::loose) {
            return Some(format!(
                "a request that servers may read differently: {passage}"
            ));
        }
        exchanges.extend(verdict.steps.iter().filter_map(Step::served));
    }
    let sent = exchanges.iter().map(|(seen, _)| {
        let mut seen = seen.clone();
        seen.fields.retain(|name, _| !FRAMING.contains(&&name[..]));
        seen
    });
    if !sent.eq(asks.iter().map(|ask| ask.seen.clone())) {
        let what = "the client sent something else than it was asked to";
        return Some(format!("{what}: {}", rfc::READING));
    }
    let answers = exchanges.into_iter().map(|(_, answer)| Got {
        status: answer.status,
        seen: answer.seen,
        content: answer.content,
    });
    let same = answers.eq(got.iter().cloned());
    (!same).then(|| format!("the client understood {got:?}: {}", rfc::READING))
}
