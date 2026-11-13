//! Exhaustive version selection and downgrade decisions on the production API.
//!
//! These checks cover the pure decisions used by negotiation, not the packet
//! state machine, TLS transcript binding or Initial key retirement. The latter
//! claims remain with the existing negotiation model until a packet exploration
//! replaces them. Every stored input and result is included in the state key.

use quinn_proto::version::{
    QUIC_V1, QUIC_V2, VersionInformation, VersionList, negotiation_was_genuine, select_compatible,
};

use crate::{Model, StateKey};

const VERSIONS: [u32; 3] = [QUIC_V1, QUIC_V2, 0xff00_001d];

/// Final size consistency through the real stream receiver.
pub mod final_size {
    use quinn_proto::final_size_exploration::{Receiver, Snapshot};

    use crate::{Model, StateKey};

    pub struct FinalSize {
        pub require_no_final: bool,
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
    pub enum Choice {
        Stream { end: u32, fin: bool },
        Reset(u32),
        Stop,
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
    pub enum Violation {
        WithinFinal,
        Refines,
        NoFinal,
        RejectedInputChangedState,
    }

    pub struct State {
        receiver: Receiver,
        now: u64,
        closed: bool,
        declared: Option<u64>,
        violation: Option<Violation>,
    }

    #[derive(Clone, Debug, Eq, PartialEq, Hash)]
    pub struct Key {
        receiver: Snapshot,
        closed: bool,
        declared: Option<u64>,
        violation: Option<Violation>,
    }

    impl StateKey for State {
        type Key = Key;
        type Clock = u64;

        fn key(&self) -> Key {
            Key {
                receiver: self.receiver.snapshot(),
                closed: self.closed,
                declared: self.declared,
                violation: self.violation,
            }
        }

        fn clock(&self) -> u64 {
            self.now
        }
    }

    impl Model for FinalSize {
        type State = State;
        type Choice = Choice;
        type Violation = Violation;

        fn start(&self) -> State {
            State {
                receiver: Receiver::new(4),
                now: 0,
                closed: false,
                declared: None,
                violation: None,
            }
        }

        fn choices(&self, state: &State, out: &mut Vec<Choice>) {
            if state.closed {
                return;
            }
            for end in 0..=4 {
                out.push(Choice::Stream { end, fin: false });
                out.push(Choice::Stream { end, fin: true });
                out.push(Choice::Reset(end));
            }
            out.push(Choice::Stop);
        }

        fn apply(&self, state: &mut State, choice: Choice) {
            // Each external packet or application call arrives at a later tick.
            // The receiver has no timers; only its protocol state is merged.
            state.now += 1;
            let before = state.receiver.snapshot();
            let (end, declares) = match choice {
                Choice::Stream { end, fin } => (u64::from(end), fin),
                Choice::Reset(end) => (u64::from(end), true),
                Choice::Stop => {
                    state.receiver.stop();
                    return;
                }
            };
            let high = before.end.max(state.declared.unwrap_or(0));
            let allowed = (!declares || end >= high)
                && state
                    .declared
                    .is_none_or(|size| end <= size && (!declares || end == size));
            let result = match choice {
                Choice::Stream { fin, .. } => state.receiver.receive(end, fin),
                Choice::Reset(end) => state.receiver.reset(end).map(|_| false),
                Choice::Stop => unreachable!(),
            };
            if result.is_ok() != allowed {
                state.violation = Some(Violation::Refines);
                return;
            }
            match result {
                Err(error) => {
                    if u64::from(error.code) != 6 {
                        state.violation = Some(Violation::Refines);
                    } else if state.receiver.snapshot() != before {
                        state.violation = Some(Violation::RejectedInputChangedState);
                    }
                }
                Ok(closed) => {
                    state.closed = closed;
                    if declares {
                        state.declared = Some(end);
                    }
                    let after = state.receiver.snapshot();
                    let expected_end = match choice {
                        Choice::Stream { .. } => before.end.max(end),
                        Choice::Reset(_) => before.end,
                        Choice::Stop => unreachable!(),
                    };
                    if after.end != expected_end || (!closed && after.final_size != state.declared)
                    {
                        state.violation = Some(Violation::Refines);
                    }
                }
            }
        }

        fn check(&self, state: &State) -> Result<(), Violation> {
            if let Some(violation) = state.violation {
                return Err(violation);
            }
            let snapshot = state.receiver.snapshot();
            if state.declared.is_some_and(|size| snapshot.end > size) {
                return Err(Violation::WithinFinal);
            }
            if self.require_no_final && state.declared.is_some() {
                return Err(Violation::NoFinal);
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
        fn final_sizes_hold_and_declarations_are_reached() {
            for require_no_final in [false, true] {
                let report = explore(
                    &FinalSize { require_no_final },
                    Bounds {
                        states: 10_000,
                        depth: 100,
                    },
                );
                if require_no_final {
                    assert!(
                        matches!(
                            report.verdict,
                            Verdict::Violated {
                                violation: Violation::NoFinal,
                                ..
                            }
                        ),
                        "{report}"
                    );
                } else {
                    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
                }
            }
        }
    }
}

/// A caller's choice of production decision or deliberately wrong usage.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Policy {
    Production,
    IgnoreOffer,
    IgnoreDowngrade,
    JudgeNegotiated,
}

/// A finite domain containing every preference order on three versions.
pub struct Versions {
    pub policy: Policy,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Choice {
    preference: Vec<u32>,
    server: Vec<u32>,
    offered: Vec<u32>,
    attempted: u32,
    unknown_available: bool,
}

/// The production values and their decision results, without hidden state.
pub struct State {
    input: Option<Choice>,
    preference: VersionList,
    server: VersionInformation,
    offered: VersionList,
    selected: u32,
    genuine: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Key {
    input: Option<Choice>,
    preference: VersionList,
    server: VersionInformation,
    offered: VersionList,
    selected: u32,
    genuine: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Violation {
    ServerChoosesOffered,
    NoDowngrade,
    NoFalseRefusal,
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();

    fn key(&self) -> Key {
        Key {
            input: self.input.clone(),
            preference: self.preference,
            server: self.server,
            offered: self.offered,
            selected: self.selected,
            genuine: self.genuine,
        }
    }

    fn clock(&self) {}
}

fn lists() -> Vec<Vec<u32>> {
    let mut lists = vec![Vec::new()];
    for first in VERSIONS {
        lists.push(vec![first]);
        for second in VERSIONS {
            if first == second {
                continue;
            }
            lists.push(vec![first, second]);
            for third in VERSIONS {
                if third != first && third != second {
                    lists.push(vec![first, second, third]);
                }
            }
        }
    }
    lists
}

fn converts(from: u32, to: u32) -> bool {
    from == to || (from != VERSIONS[2] && to != VERSIONS[2])
}

impl Model for Versions {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            input: None,
            preference: VersionList::EMPTY,
            server: VersionInformation {
                chosen: 0,
                available: VersionList::EMPTY,
                unknown_available: false,
            },
            offered: VersionList::EMPTY,
            selected: 0,
            genuine: false,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.input.is_some() {
            return;
        }
        let lists = lists();
        for preference in &lists {
            for &attempted in preference {
                for server in &lists {
                    for mask in 0..8 {
                        let offered = VERSIONS
                            .iter()
                            .enumerate()
                            .filter_map(|(i, &v)| (mask & (1 << i) != 0).then_some(v))
                            .collect::<Vec<_>>();
                        for unknown_available in [false, true] {
                            out.push(Choice {
                                preference: preference.clone(),
                                server: server.clone(),
                                offered: offered.clone(),
                                attempted,
                                unknown_available,
                            });
                        }
                    }
                }
            }
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.preference = VersionList::new(&choice.preference).unwrap();
        state.offered = VersionList::new(&choice.offered).unwrap();
        let offer = if self.policy == Policy::IgnoreOffer {
            VersionList::new(&VERSIONS).unwrap()
        } else {
            state.offered
        };
        state.selected = select_compatible(choice.attempted, &choice.server, &offer);
        state.server = VersionInformation {
            chosen: state.selected,
            available: VersionList::new(&choice.server).unwrap(),
            unknown_available: choice.unknown_available,
        };
        state.genuine = self.policy == Policy::IgnoreDowngrade
            || negotiation_was_genuine(
                &state.preference,
                &state.server,
                choice.attempted,
                state.selected,
            );
        if self.policy == Policy::JudgeNegotiated {
            // This wrong caller also judges the negotiated version, rejecting
            // genuine upgrades. Keeping the attempt check means this control
            // cannot accidentally admit a downgrade instead.
            state.genuine &= negotiation_was_genuine(
                &state.preference,
                &state.server,
                state.selected,
                state.selected,
            );
        }
        state.input = Some(choice);
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(input) = &state.input else {
            return Ok(());
        };
        let acceptable =
            |version: u32| input.offered.contains(&version) && converts(input.attempted, version);
        let selection = input
            .server
            .iter()
            .copied()
            .find(|&v| acceptable(v))
            .unwrap_or(input.attempted);
        if state.selected != selection {
            return Err(Violation::ServerChoosesOffered);
        }
        // RFC 9368 judges the attempted version against the authenticated
        // server list, including the negotiated version, in client order.
        let first = input
            .preference
            .iter()
            .find(|&&v| v == selection || input.server.contains(&v));
        let genuine = (!input.server.is_empty() || input.unknown_available)
            && first == Some(&input.attempted);
        if state.genuine && !genuine {
            return Err(Violation::NoDowngrade);
        }
        if !state.genuine && genuine {
            return Err(Violation::NoFalseRefusal);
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
    fn production_version_decisions_and_wrong_callers() {
        for (policy, expected) in [
            (Policy::Production, None),
            (Policy::IgnoreOffer, Some(Violation::ServerChoosesOffered)),
            (Policy::IgnoreDowngrade, Some(Violation::NoDowngrade)),
            (Policy::JudgeNegotiated, Some(Violation::NoFalseRefusal)),
        ] {
            let report = explore(
                &Versions { policy },
                Bounds {
                    states: 20_000,
                    depth: 2,
                },
            );
            match expected {
                None => assert!(matches!(report.verdict, Verdict::Holds), "{report}"),
                Some(expected) => assert!(
                    matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                    "{report}"
                ),
            }
        }
    }
}
