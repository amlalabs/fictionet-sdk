//! The production QUIC datagram receiver at wire and storage boundaries.
//! A peer sends up to three frames with any chosen header width. Reads can
//! intervene anywhere, and the ring key keeps allocation and queue state.

use quinn_proto::receive_exploration::{Receiver, Snapshot};

use crate::{Model, StateKey};

const WINDOW: usize = 2 * Receiver::METADATA + 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Adapter {
    Correct,
    PayloadLength,
    StorageLimit,
}

pub struct DatagramReceive {
    pub adapter: Adapter,
    pub no_delivery: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Receive { payload: usize, header: usize },
    Read,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    WireAdmission,
    WithinWindow,
    EvictionOrder,
    NoDelivery,
}

pub struct State {
    receiver: Receiver,
    left: u8,
    closed: bool,
    last_wire: usize,
    expected: Vec<Vec<u8>>,
    wrong_read: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    receiver: Snapshot,
    left: u8,
    closed: bool,
    last_wire: usize,
    expected: Vec<Vec<u8>>,
    wrong_read: bool,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            receiver: self.receiver.snapshot(),
            left: self.left,
            closed: self.closed,
            last_wire: self.last_wire,
            expected: self.expected.clone(),
            wrong_read: self.wrong_read,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

fn held(queue: &[Vec<u8>]) -> usize {
    queue
        .iter()
        .map(|bytes| bytes.len() + Receiver::METADATA)
        .sum()
}

impl Model for DatagramReceive {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            receiver: Receiver::default(),
            left: 3,
            closed: false,
            last_wire: 0,
            expected: Vec::new(),
            wrong_read: false,
        }
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.left > 0 && !s.closed {
            for payload in (0..=5).chain(WINDOW - 3..=WINDOW + 1) {
                for header in 1..=3 {
                    out.push(Choice::Receive { payload, header });
                }
            }
        }
        if !s.receiver.messages().is_empty() {
            out.push(Choice::Read);
        }
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        match choice {
            Choice::Receive { payload, header } => {
                let data = vec![s.left; payload];
                s.left -= 1;
                s.last_wire = payload + header;
                let encoded = if self.adapter == Adapter::PayloadLength {
                    payload
                } else {
                    s.last_wire
                };
                let window = if self.adapter == Adapter::StorageLimit
                    && payload + Receiver::METADATA > WINDOW
                {
                    None
                } else {
                    Some(WINDOW)
                };
                s.closed = !s.receiver.receive(&data, encoded, window);
                if s.last_wire <= WINDOW && payload + Receiver::METADATA <= WINDOW {
                    while held(&s.expected) + payload + Receiver::METADATA > WINDOW {
                        s.expected.remove(0);
                    }
                    s.expected.push(data);
                }
            }
            Choice::Read => {
                let expected = if s.expected.is_empty() {
                    None
                } else {
                    Some(s.expected.remove(0))
                };
                s.wrong_read |= s.receiver.read() != expected;
            }
        }
    }

    fn check(&self, s: &State) -> Result<(), Violation> {
        if s.closed != (s.last_wire > WINDOW) {
            return Err(Violation::WireAdmission);
        }
        let actual = s.receiver.messages();
        if held(&actual) > WINDOW {
            return Err(Violation::WithinWindow);
        }
        if s.wrong_read || actual != s.expected {
            return Err(Violation::EvictionOrder);
        }
        if self.no_delivery && !actual.is_empty() {
            return Err(Violation::NoDelivery);
        }
        Ok(())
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
    fn datagram_wire_admission_is_independent_of_storage() {
        for adapter in [
            Adapter::Correct,
            Adapter::PayloadLength,
            Adapter::StorageLimit,
        ] {
            let report = explore(
                &DatagramReceive {
                    adapter,
                    no_delivery: false,
                },
                Bounds {
                    states: 100_000,
                    depth: 100,
                },
            );
            assert!(
                match adapter {
                    Adapter::Correct => matches!(report.verdict, Verdict::Holds),
                    _ => matches!(
                        report.verdict,
                        Verdict::Violated {
                            violation: Violation::WireAdmission,
                            ..
                        }
                    ),
                },
                "{adapter:?}: {report}"
            );
        }
        let report = explore(
            &DatagramReceive {
                adapter: Adapter::Correct,
                no_delivery: true,
            },
            Bounds {
                states: 100_000,
                depth: 100,
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: Violation::NoDelivery,
                    ..
                }
            ),
            "{report}"
        );
    }
}
