//! The client frames the search may send, and the lassos it builds from
//! them: a lead sent once, then a body repeated until the input reaches a
//! size.
//!
//! The alphabet is every frame type a client may send on an open
//! connection (RFC 9113 section 6), each with a small set of legal
//! parameter values. It leaves out PUSH_PROMISE, which a client must never
//! send (8.4), GOAWAY, which announces the connection's end (6.8), and the
//! SETTINGS acknowledgment, which answers the server and is sent by the
//! connection itself. Nothing here knows which sequences are attacks;
//! which lassos are legal is decided by the gate (`gate.rs`), not here.

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

/// The stream a frame names, relative to the connection's history.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Target {
    /// Stream zero: the connection.
    Connection,
    /// The stream the latest HEADERS opened.
    Current,
    /// The stream the next HEADERS would open, still idle.
    NextIdle,
}

/// One client frame, with its parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Step {
    /// HEADERS opening a new stream with a GET request's pseudo-fields.
    Headers { end_stream: bool, end_headers: bool },
    /// CONTINUATION on the current stream, empty or with one more field.
    Continuation { end_headers: bool, field: bool },
    /// DATA on the current stream.
    Data { len: u16, end_stream: bool },
    /// RST_STREAM on the current stream.
    Reset { code: u32 },
    /// WINDOW_UPDATE with an increment of one.
    WindowUpdate { target: Target },
    /// SETTINGS with no values.
    Settings,
    /// PING without ACK.
    Ping,
    /// PRIORITY with the default weight, depending on stream zero.
    Priority { target: Target },
}

impl Step {
    /// Every step the search may use.
    pub fn alphabet() -> Vec<Step> {
        let mut all = Vec::new();
        for end_stream in [false, true] {
            for end_headers in [false, true] {
                all.push(Step::Headers {
                    end_stream,
                    end_headers,
                });
            }
        }
        for end_headers in [false, true] {
            for field in [false, true] {
                all.push(Step::Continuation { end_headers, field });
            }
        }
        for len in [0, 1024] {
            for end_stream in [false, true] {
                all.push(Step::Data { len, end_stream });
            }
        }
        // NO_ERROR and CANCEL, the two codes a client uses to stop a stream
        // it no longer needs.
        for code in [0, 8] {
            all.push(Step::Reset { code });
        }
        for target in [Target::Connection, Target::Current] {
            all.push(Step::WindowUpdate { target });
        }
        all.push(Step::Settings);
        all.push(Step::Ping);
        for target in [Target::Current, Target::NextIdle] {
            all.push(Step::Priority { target });
        }
        all
    }
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let flag = |on: bool, name: &str| {
            if on {
                format!("+{name}")
            } else {
                String::new()
            }
        };
        match *self {
            Step::Headers {
                end_stream,
                end_headers,
            } => write!(
                f,
                "HEADERS{}{}",
                flag(end_stream, "ES"),
                flag(end_headers, "EH")
            ),
            Step::Continuation { end_headers, field } => write!(
                f,
                "CONTINUATION{}{}",
                flag(end_headers, "EH"),
                if field { "(field)" } else { "(empty)" }
            ),
            Step::Data { len, end_stream } => write!(f, "DATA[{len}]{}", flag(end_stream, "ES")),
            Step::Reset { code } => write!(f, "RST_STREAM({code})"),
            Step::WindowUpdate { target } => write!(f, "WINDOW_UPDATE({target:?})"),
            Step::Settings => write!(f, "SETTINGS"),
            Step::Ping => write!(f, "PING"),
            Step::Priority { target } => write!(f, "PRIORITY({target:?})"),
        }
    }
}

/// A lead sent once, then a body repeated.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Lasso {
    pub lead: Vec<Step>,
    pub body: Vec<Step>,
}

impl Lasso {
    /// The step at position `i` of the unrolled sequence.
    pub fn step(&self, i: usize) -> Step {
        if i < self.lead.len() {
            self.lead[i]
        } else {
            self.body[(i - self.lead.len()) % self.body.len()]
        }
    }

    /// The first `n` steps, unrolled.
    pub fn unrolled(&self, n: usize) -> Vec<Step> {
        (0..n).map(|i| self.step(i)).collect()
    }
}

impl fmt::Display for Lasso {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let join = |steps: &[Step]| {
            steps
                .iter()
                .map(Step::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        };
        if self.lead.is_empty() {
            write!(f, "({})*", join(&self.body))
        } else {
            write!(f, "{} ({})*", join(&self.lead), join(&self.body))
        }
    }
}

/// Every lasso with a lead of at most `lead` steps and a body of one to
/// `body` steps, in a fixed order, with lassos that unroll to the same
/// sequence kept once (the first in that order: shortest lead, then
/// shortest body).
pub fn enumerate(lead: usize, body: usize) -> Vec<Lasso> {
    let alphabet = Step::alphabet();
    let words = |max: usize, min: usize| {
        let mut out: Vec<Vec<Step>> = Vec::new();
        let mut level: Vec<Vec<Step>> = vec![Vec::new()];
        for len in 1..=max {
            let mut next = Vec::new();
            for word in &level {
                for &s in &alphabet {
                    let mut w = word.clone();
                    w.push(s);
                    next.push(w);
                }
            }
            if len >= min {
                out.extend(next.iter().cloned());
            }
            level = next;
        }
        if min == 0 {
            out.insert(0, Vec::new());
        }
        out
    };
    let leads = words(lead, 0);
    let bodies = words(body, 1);
    // Long enough that two different lassos of these sizes cannot agree on it.
    let horizon = 4 * (lead + body + 1) * body.max(1);
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for l in &leads {
        for b in &bodies {
            let lasso = Lasso {
                lead: l.clone(),
                body: b.clone(),
            };
            if seen.insert(lasso.unrolled(horizon)) {
                out.push(lasso);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lassos_that_unroll_alike_are_kept_once() {
        let all = enumerate(1, 2);
        let ping = Lasso {
            lead: vec![],
            body: vec![Step::Ping],
        };
        let ping_twice = Lasso {
            lead: vec![],
            body: vec![Step::Ping, Step::Ping],
        };
        let ping_then_ping = Lasso {
            lead: vec![Step::Ping],
            body: vec![Step::Ping],
        };
        assert!(all.contains(&ping));
        assert!(!all.contains(&ping_twice));
        assert!(!all.contains(&ping_then_ping));
        let mut unrolled: Vec<_> = all.iter().map(|l| l.unrolled(64)).collect();
        let n = unrolled.len();
        unrolled.sort();
        unrolled.dedup();
        assert_eq!(unrolled.len(), n);
    }
}
