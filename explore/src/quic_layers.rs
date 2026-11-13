//! Datagram completion order through the production UDP layer.
//!
//! Three sends may be tracked or untracked, and may encode successfully or
//! retire as local drops. Every ordering of admission, lower handoff and
//! upper completion extraction is explored. No receive credit is granted.

use std::collections::VecDeque;
use std::net::SocketAddr;

use fictionet::stdlib::layer::{
    Admit, Budget, Child, Chunk, Datagram, DatagramCommand, DatagramEvent, Env, Layer,
    MessageCommand, MuxCommand, MuxEvent, Observations, PacketCommand, ScopeSource, Timetable,
};
use fictionet::stdlib::network::transport::{Request, UdpControl};
use fictionet::stdlib::network::udp::{CompletionState, UdpLayer};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};

use crate::{Model, StateKey};

/// A wrong upper adapter, using the same completion and handoff API.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompletionAdapter {
    Correct,
    AtAdmission,
    Repeat,
    BehindReceive,
}

/// A finite episode with at most three independently chosen sends.
pub struct DatagramCompletions {
    pub adapter: CompletionAdapter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Send { tracked: bool, valid: bool },
    Handoff,
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Attempt {
    payload: u8,
    tracked: bool,
    valid: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    AfterHandoff,
    OnceInOrder,
    Bounded,
    HandoffOrder,
}

pub struct State {
    udp: UdpLayer,
    child: Child,
    admitted: u8,
    queued: VecDeque<Attempt>,
    retired: Vec<u8>,
    notified: Vec<u8>,
    extracted: usize,
    repeated: Option<Vec<u8>>,
    early: Vec<u8>,
    checked_empty: bool,
    wrong_handoff: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    udp: CompletionState,
    admitted: u8,
    queued: VecDeque<Attempt>,
    retired: Vec<u8>,
    notified: Vec<u8>,
    extracted: usize,
    repeated: Option<Vec<u8>>,
    early: Vec<u8>,
    checked_empty: bool,
    wrong_handoff: bool,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            udp: self.udp.completion_state(),
            admitted: self.admitted,
            queued: self.queued.clone(),
            retired: self.retired.clone(),
            notified: self.notified.clone(),
            extracted: self.extracted,
            repeated: self.repeated.clone(),
            early: self.early.clone(),
            checked_empty: self.checked_empty,
            wrong_handoff: self.wrong_handoff,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

impl Model for DatagramCompletions {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let entropy = SeededEntropy::new(Seed::from_u64(11));
        let budget = Budget::unlimited();
        let mut reports = Observations::new(0);
        // The UDP layer has no timers.
        let mut timers = Timetable::new();
        let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut reports, &mut timers);
        let mut udp = UdpLayer::new(
            &ScopeSource::default(),
            "192.0.2.1".parse().unwrap(),
            &entropy,
        );
        assert!(matches!(
            udp.on_command(
                &mut env,
                MuxCommand::control(MessageCommand::Send(UdpControl::Bind {
                    request: Request(0),
                    port: 4444,
                }))
            ),
            Ok(Admit::Taken)
        ));
        let Some(MuxEvent::Opened(child, _, _)) = udp.take_event() else {
            panic!("binding must open a socket")
        };
        assert!(matches!(udp.take_event(), Some(MuxEvent::Credit(_, _))));
        State {
            udp,
            child,
            admitted: 0,
            queued: VecDeque::new(),
            retired: Vec::new(),
            notified: Vec::new(),
            extracted: 0,
            repeated: None,
            early: Vec::new(),
            checked_empty: false,
            wrong_handoff: false,
        }
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.admitted < 3 {
            for tracked in [false, true] {
                for valid in [false, true] {
                    out.push(Choice::Send { tracked, valid });
                }
            }
        }
        if !s.queued.is_empty() {
            out.push(Choice::Handoff);
        }
        if !s.checked_empty {
            out.push(Choice::Complete);
        }
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        let entropy = SeededEntropy::new(Seed::from_u64(11));
        let budget = Budget::unlimited();
        let mut reports = Observations::new(0);
        // The UDP layer has no timers.
        let mut timers = Timetable::new();
        let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut reports, &mut timers);
        match choice {
            Choice::Send { tracked, valid } => {
                let peer: SocketAddr = if valid {
                    "192.0.2.2:4433"
                } else {
                    "[::1]:4433"
                }
                .parse()
                .unwrap();
                let mut datagram = Datagram::new(Chunk::unpaid(vec![s.admitted]), peer);
                if tracked {
                    datagram = datagram.with_completion();
                }
                assert!(matches!(
                    s.udp
                        .on_command(&mut env, s.child.send(DatagramCommand::Send(datagram))),
                    Ok(Admit::Taken)
                ));
                s.admitted += 1;
                // Untracked local drops retire inline and occupy no lower slot.
                if valid || tracked {
                    s.queued.push_back(Attempt {
                        payload: s.admitted - 1,
                        tracked,
                        valid,
                    });
                }
                if tracked && self.adapter == CompletionAdapter::AtAdmission {
                    s.early.push(s.admitted - 1);
                }
                s.checked_empty = false;
            }
            Choice::Handoff => {
                let mut payload = None;
                while let Some(attempt) = s.queued.pop_front() {
                    if attempt.tracked {
                        s.retired.push(attempt.payload);
                    }
                    if attempt.valid {
                        payload = Some(attempt.payload);
                        break;
                    }
                }
                let actual = match s.udp.take_command(&mut env) {
                    Some(PacketCommand::Send(packet)) => {
                        let header =
                            fictionet::stdlib::network::ip::Header::parse_whole(&packet).unwrap();
                        let datagram = fictionet::stdlib::network::udp::Datagram::parse(
                            header.payload(&packet),
                        )
                        .unwrap();
                        Some(datagram.payload().to_vec())
                    }
                    None => None,
                    _ => unreachable!("send-only UDP has no lower end"),
                };
                s.wrong_handoff |= actual != payload.map(|byte| vec![byte]);
                s.checked_empty = false;
            }
            Choice::Complete => {
                let batch = if self.adapter == CompletionAdapter::BehindReceive {
                    // This adapter waits for receive credit before polling
                    // completions. The episode grants no receive credit.
                    None
                } else if !s.early.is_empty() {
                    Some(std::mem::take(&mut s.early))
                } else if s.repeated.is_some() {
                    s.repeated.take()
                } else {
                    match s.udp.take_urgent() {
                        Some(MuxEvent::Child(id, DatagramEvent::Sent(count))) => {
                            assert_eq!(id, s.child.id());
                            // The carrier reports counts, so its consumer
                            // associates them with outstanding sends in order.
                            let batch: Vec<u8> = (0..count)
                                .map(|_| {
                                    let id = s.retired.get(s.extracted).copied().unwrap_or(u8::MAX);
                                    s.extracted += 1;
                                    id
                                })
                                .collect();
                            if self.adapter == CompletionAdapter::Repeat {
                                s.repeated = Some(batch.clone());
                            }
                            if self.adapter == CompletionAdapter::AtAdmission {
                                // This wrong adapter already reported these
                                // sends when admitted. Retirement consumes the
                                // real completion without reporting them twice.
                                None
                            } else {
                                Some(batch)
                            }
                        }
                        None => None,
                        _ => panic!("urgent UDP events are send completions"),
                    }
                };
                if let Some(batch) = batch {
                    s.notified.extend(batch);
                } else {
                    s.checked_empty = true;
                }
            }
        }
    }

    fn check(&self, s: &State) -> Result<(), Violation> {
        if s.wrong_handoff {
            return Err(Violation::HandoffOrder);
        }
        if s.notified.iter().any(|id| !s.retired.contains(id)) {
            return Err(Violation::AfterHandoff);
        }
        if !s.retired.starts_with(&s.notified) {
            return Err(Violation::OnceInOrder);
        }
        if s.queued.len() + s.retired.len() - s.notified.len() > 3 {
            return Err(Violation::Bounded);
        }
        Ok(())
    }

    fn settled(&self, s: &State) -> bool {
        s.notified == s.retired
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn completions_follow_retirement_once_without_receive_credit() {
        for adapter in [
            CompletionAdapter::Correct,
            CompletionAdapter::AtAdmission,
            CompletionAdapter::Repeat,
            CompletionAdapter::BehindReceive,
        ] {
            let report = explore(
                &DatagramCompletions { adapter },
                Bounds {
                    states: 100_000,
                    depth: 100,
                },
            );
            let expected = match adapter {
                CompletionAdapter::Correct => matches!(report.verdict, Verdict::Holds),
                CompletionAdapter::AtAdmission => matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Violation::AfterHandoff,
                        ..
                    }
                ),
                CompletionAdapter::Repeat => matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Violation::OnceInOrder,
                        ..
                    }
                ),
                CompletionAdapter::BehindReceive => {
                    matches!(report.verdict, Verdict::Deadlock { .. })
                }
            };
            assert!(expected, "{adapter:?}: {report}");
        }
    }
}
