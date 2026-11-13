//! Request and response schedules through the real HTTP readers.

use crate::{Model, StateKey};
use fictionet::stdlib::codec::{Decode, Step};
use fictionet::stdlib::dissect::Present;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    Correct,
    OmitRequestGap,
    OmitResponseGap,
}

pub struct Pairing {
    pub requests: Vec<Method>,
    pub gaps: usize,
    pub prefill: usize,
    pub adapter: Adapter,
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
    failure: Option<Violation>,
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
    type Violation = Violation;
    fn start(&self) -> State {
        let mut readers = Http1::pair();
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
                failure: None,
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
                k.full |= k.prefill + k.request.saturating_sub(k.response) >= 64;
                if !request(&mut s.readers[0], self.requests[k.request]) {
                    k.failure = Some(Violation::Progress);
                }
                k.request += 1;
            }
            Choice::MissRequests(upto) => {
                if self.adapter != Adapter::OmitRequestGap {
                    s.readers[0].reset();
                }
                k.request = upto;
                k.gaps += 1;
                k.missed = true;
            }
            Choice::MissResponses(upto) => {
                if self.adapter != Adapter::OmitResponseGap {
                    s.readers[1].reset();
                }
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
                    k.failure = Some(Violation::Progress);
                }
                if body {
                    let boundary = s.readers[1].boundary();
                    let expected = match self.requests[k.response] {
                        Method::Get => Boundary::Body,
                        Method::Head => Boundary::Head,
                    };
                    if boundary != expected && boundary != Boundary::ToClose {
                        k.failure = Some(Violation::FramedByItsRequest);
                    } else if !k.missed && !k.full && boundary != expected {
                        k.failure = Some(Violation::PairedWithoutLoss);
                    }
                    k.stopped = boundary == Boundary::ToClose;
                    if boundary == Boundary::Body
                        && !matches!(s.readers[1].decode(b"x", false).unwrap(), Step::Item(_, 1))
                    {
                        k.failure = Some(Violation::Progress);
                    }
                }
                k.response += 1;
            }
        }
    }
    fn check(&self, s: &State) -> Result<(), Violation> {
        s.key.failure.map_or(Ok(()), Err)
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};
    #[test]
    fn responses_follow_requests_or_remain_unpaired() {
        for prefill in [0, 63] {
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
                        adapter: Adapter::Correct,
                    },
                    Bounds {
                        states: 100_000,
                        depth: 10,
                    },
                );
                assert!(matches!(report.verdict, Verdict::Holds), "{report}");
            }
        }
    }
    #[test]
    fn suppressed_gap_notifications_mispair_responses() {
        for adapter in [Adapter::OmitRequestGap, Adapter::OmitResponseGap] {
            let report = explore(
                &Pairing {
                    requests: vec![Method::Head, Method::Get, Method::Head],
                    gaps: 1,
                    prefill: 0,
                    adapter,
                },
                Bounds {
                    states: 100_000,
                    depth: 8,
                },
            );
            assert!(
                matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Violation::FramedByItsRequest,
                        ..
                    }
                ),
                "{report}"
            );
        }
    }
}
