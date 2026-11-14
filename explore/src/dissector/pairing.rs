//! Request and response schedules through the real HTTP readers.

use crate::{Model, StateKey};
use fictionet::stdlib::codec::{Decode, Step};
use fictionet::stdlib::dissect::Present;
pub use fictionet::stdlib::dissect::protocols::PairingMutation as Mutation;
use fictionet::stdlib::dissect::protocols::{Boundary, Http1, Http1Snapshot};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Method {
    Get,
    Head,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Request,
    Response(bool),
    MissRequests(usize),
    MissResponses(usize),
}

pub struct Pairing {
    pub requests: Vec<Method>,
    pub gaps: usize,
    pub prefill: usize,
    pub capacity: usize,
    pub mutation: Mutation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    FramedByItsRequest,
    PairedWithoutLoss,
    Progress,
}

pub struct State {
    readers: [Http1; 2],
    key: Environment,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Environment {
    request: usize,
    response: usize,
    gaps: usize,
    prefill: usize,
    missed: bool,
    full: bool,
    stopped: bool,
    failures: Vec<Violation>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    readers: [Http1Snapshot; 2],
    environment: Environment,
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();
    fn key(&self) -> Key {
        Key {
            readers: self.readers.each_ref().map(Http1::exploration_key),
            environment: self.key.clone(),
        }
    }
    fn clock(&self) {}
}

impl Environment {
    /// Records a broken property; it stays broken in every later state.
    fn fail(&mut self, violation: Violation) {
        if !self.failures.contains(&violation) {
            self.failures.push(violation);
        }
    }
}

fn request(reader: &mut Http1, method: Method) -> bool {
    let bytes: &[u8] = match method {
        Method::Get => b"GET / HTTP/1.1\r\n\r\n",
        Method::Head => b"HEAD / HTTP/1.1\r\n\r\n",
    };
    matches!(reader.decode(bytes, false).unwrap(), Step::Item(_, n) if n == bytes.len())
}

impl Model for Pairing {
    type State = State;
    type Choice = Choice;
    type Violation = Vec<Violation>;
    fn start(&self) -> State {
        let mut readers = Http1::explore_pair(self.capacity, self.mutation);
        for _ in 0..self.prefill {
            assert!(request(&mut readers[0], Method::Head));
        }
        State {
            readers,
            key: Environment {
                request: 0,
                response: 0,
                gaps: 0,
                prefill: self.prefill,
                missed: false,
                full: false,
                stopped: false,
                failures: Vec::new(),
            },
        }
    }
    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        let k = &s.key;
        if k.request < self.requests.len() {
            out.push(Choice::Request);
            if k.gaps < self.gaps {
                out.extend((k.request + 1..=self.requests.len()).map(Choice::MissRequests));
            }
        }
        if !k.stopped && k.response < k.request {
            out.extend([Choice::Response(false), Choice::Response(true)]);
            if k.gaps < self.gaps {
                out.extend((k.response + 1..=k.request).map(Choice::MissResponses));
            }
        }
    }
    fn apply(&self, s: &mut State, choice: Choice) {
        let k = &mut s.key;
        match choice {
            Choice::Request => {
                k.full |= k.prefill + k.request.saturating_sub(k.response) >= self.capacity;
                if !request(&mut s.readers[0], self.requests[k.request]) {
                    k.fail(Violation::Progress);
                }
                k.request += 1;
            }
            Choice::MissRequests(upto) => {
                s.readers[0].reset();
                k.request = upto;
                k.gaps += 1;
                k.missed = true;
            }
            Choice::MissResponses(upto) => {
                s.readers[1].reset();
                k.response = upto;
                k.prefill = 0;
                k.gaps += 1;
                k.missed = true;
            }
            Choice::Response(body) => {
                while k.prefill > 0 {
                    let _ = s.readers[1]
                        .decode(b"HTTP/1.1 304 Not Modified\r\n\r\n", false)
                        .unwrap();
                    k.prefill -= 1;
                }
                let head: &[u8] = if body {
                    b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n"
                } else {
                    b"HTTP/1.1 304 Not Modified\r\n\r\n"
                };
                if !matches!(s.readers[1].decode(head, false).unwrap(), Step::Item(_, n) if n == head.len())
                {
                    k.fail(Violation::Progress);
                }
                let paired = s.readers[1].paired_head();
                let expected_head = self.requests[k.response] == Method::Head;
                if paired.is_some_and(|head| head != expected_head) {
                    k.fail(Violation::FramedByItsRequest);
                }
                if !k.missed && !k.full && paired != Some(expected_head) {
                    k.fail(Violation::PairedWithoutLoss);
                }
                if body {
                    let boundary = s.readers[1].boundary();
                    k.stopped = boundary == Boundary::ToClose;
                    if boundary == Boundary::Body
                        && !matches!(s.readers[1].decode(b"x", false).unwrap(), Step::Item(_, 1))
                    {
                        k.fail(Violation::Progress);
                    }
                }
                k.response += 1;
            }
        }
    }
    fn check(&self, s: &State) -> Result<(), Vec<Violation>> {
        check(s)
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

/// Checks the response observations made by either driver, naming every
/// property broken so far.
pub fn check(state: &State) -> Result<(), Vec<Violation>> {
    match state.key.failures.is_empty() {
        true => Ok(()),
        false => Err(state.key.failures.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, Watch, explore};
    #[test]
    fn responses_follow_requests_or_remain_unpaired() {
        for (prefill, capacity) in [(0, 1), (0, 2), (0, 64), (63, 64)] {
            for mask in 0..16 {
                let requests = (0..4)
                    .map(|bit| {
                        if mask & (1 << bit) == 0 {
                            Method::Get
                        } else {
                            Method::Head
                        }
                    })
                    .collect();
                let report = explore(
                    &Pairing {
                        requests,
                        gaps: 2,
                        prefill,
                        capacity,
                        mutation: Mutation::Correct,
                    },
                    Bounds {
                        states: 100_000,
                        depth: 10,
                    },
                );
                println!("capacity {capacity}, prefill {prefill}, methods {mask:04b}: {report}");
                assert!(matches!(report.verdict, Verdict::Holds), "{report}");
            }
        }
    }
    #[test]
    fn disabled_pairing_rules_mispair_responses() {
        for mutation in [
            Mutation::MarkRequestGap,
            Mutation::ForgetOnResponseGap,
            Mutation::NoHeadForgets,
            Mutation::MarkFull,
            Mutation::Sticky,
            Mutation::PopEach,
        ] {
            let expected = if mutation == Mutation::PopEach {
                Violation::PairedWithoutLoss
            } else {
                Violation::FramedByItsRequest
            };
            let report = explore(
                &Watch {
                    model: &Pairing {
                        requests: vec![Method::Head, Method::Get, Method::Head],
                        gaps: 1,
                        prefill: 0,
                        capacity: if mutation == Mutation::MarkFull { 1 } else { 2 },
                        mutation,
                    },
                    property: expected,
                },
                Bounds {
                    states: 100_000,
                    depth: 8,
                },
            );
            println!("{mutation:?}: {report}");
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
    }
}
