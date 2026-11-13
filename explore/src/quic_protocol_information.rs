//! The production transport parameter parser against hostile version lists.
//!
//! Input includes every list of up to two entries from zero, both standardized
//! versions and an unknown version, malformed lengths, and duplicate parameters.
//! The state retains the exact input, parser outcome and any storage owned by a
//! copying caller. The parser's transient allocation bound remains checked by
//! the existing Kani counting harness.

use quinn_proto::{Side, transport_parameters::TransportParameters};

use crate::{Model, StateKey};

const VERSIONS: [u32; 4] = [0, 1, 0x6b33_43cf, 0x1234_5678];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Policy {
    Production,
    WithoutConnection,
    CopyInput,
}

pub struct Information {
    pub policy: Policy,
    pub require_no_acceptance: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Choice {
    connection: u32,
    server: bool,
    chosen: u32,
    available: Vec<u32>,
    length: usize,
    duplicate: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Decision {
    Accepted,
    Parameters,
    Version,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Violation {
    Decision,
    PaidStorage,
    NoAcceptance,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct State {
    input: Option<Choice>,
    wire: Vec<u8>,
    copied: Vec<u8>,
    copied_capacity: usize,
    decision: Option<Decision>,
}

impl StateKey for State {
    type Key = Self;
    type Clock = ();

    fn key(&self) -> Self {
        self.clone()
    }

    fn clock(&self) {}
}

impl Model for Information {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            input: None,
            wire: Vec::new(),
            copied: Vec::new(),
            copied_capacity: 0,
            decision: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.input.is_some() {
            return;
        }
        let mut lists = vec![Vec::new()];
        for a in VERSIONS {
            lists.push(vec![a]);
            for b in VERSIONS {
                lists.push(vec![a, b]);
            }
        }
        for connection in [1, 0x6b33_43cf] {
            for server in [false, true] {
                for chosen in VERSIONS {
                    for available in &lists {
                        let full = 4 * (1 + available.len());
                        for length in [full, full - 1, 0] {
                            for duplicate in [false, true] {
                                out.push(Choice {
                                    connection,
                                    server,
                                    chosen,
                                    available: available.clone(),
                                    length,
                                    duplicate,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let mut body = choice.chosen.to_be_bytes().to_vec();
        for version in &choice.available {
            body.extend(version.to_be_bytes());
        }
        body.truncate(choice.length);
        state.wire.extend([0x11, choice.length as u8]);
        state.wire.extend(body);
        if choice.duplicate {
            state.wire.extend_from_within(..);
        }
        if self.policy == Policy::CopyInput {
            state.copied = state.wire.clone();
            state.copied_capacity = state.copied.capacity();
        }
        let mut wire = if self.policy == Policy::CopyInput {
            state.copied.as_slice()
        } else {
            state.wire.as_slice()
        };
        let side = if choice.server {
            Side::Server
        } else {
            Side::Client
        };
        let parsed = if self.policy == Policy::WithoutConnection {
            TransportParameters::read(side, &mut wire)
        } else {
            TransportParameters::read_for_version(side, choice.connection, &mut wire)
        };
        state.decision = Some(match parsed {
            Ok(_) => Decision::Accepted,
            Err(quinn_proto::transport_parameters::Error::VersionMismatch) => Decision::Version,
            Err(_) => Decision::Parameters,
        });
        state.input = Some(choice);
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(input) = &state.input else {
            return Ok(());
        };
        let valid = input.length == 4 * (1 + input.available.len())
            && input.chosen != 0
            && input.available.iter().all(|&v| v != 0)
            && (!input.server || input.available.contains(&input.chosen));
        let expected = if !valid {
            Decision::Parameters
        } else if input.chosen != input.connection {
            Decision::Version
        } else if input.duplicate {
            Decision::Parameters
        } else {
            Decision::Accepted
        };
        if state.decision != Some(expected) {
            return Err(Violation::Decision);
        }
        // The caller's storage allowance is zero: borrowing must not retain
        // a copy of a peer's list. Kani also checks transient parser storage.
        if state.copied_capacity != 0 {
            return Err(Violation::PaidStorage);
        }
        if self.require_no_acceptance && state.decision == Some(Decision::Accepted) {
            return Err(Violation::NoAcceptance);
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
    fn version_information_and_wrong_callers() {
        for (policy, require_no_acceptance, expected) in [
            (Policy::Production, false, None),
            (Policy::Production, true, Some(Violation::NoAcceptance)),
            (Policy::WithoutConnection, false, Some(Violation::Decision)),
            (Policy::CopyInput, false, Some(Violation::PaidStorage)),
        ] {
            let report = explore(
                &Information {
                    policy,
                    require_no_acceptance,
                },
                Bounds {
                    states: 10_000,
                    depth: 2,
                },
            );
            match expected {
                None => assert!(matches!(report.verdict, Verdict::Holds), "{report}"),
                Some(expected) => assert!(
                    matches!(report.verdict,
                    Verdict::Violated { violation, .. } if violation == expected),
                    "{report}"
                ),
            }
        }
    }
}
