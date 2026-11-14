//! Every interleaving of channel input, child release and window adjustment.
//!
//! One unit is one KiB packet. The channel has no timers; the key contains its
//! complete production state and all caller state. The schedule is finite
//! because each input consumes part of the configured transfer.

use crate::{Model, StateKey};
use fictionet::stdlib::services::ssh::channel_explore;

const UNIT: u32 = 1024;

/// The policy selecting when to publish returned credit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Policy {
    /// The production policy amortizes adjustments over half windows.
    HalfWindow,
    /// A control publishes every returned packet's credit immediately.
    EveryRelease,
}

/// The assertion made about the number of advertisements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Claim {
    /// The logarithmic upper bound is never exceeded.
    AtMost,
    /// A coverage claim expected to fail when the upper bound is reached.
    Below,
}

/// A finite transfer over the real channel's receive accounting.
pub struct Adjust {
    /// Initial receive backing and advertised window, in packets.
    pub window: u32,
    /// Packets the peer sends across the complete schedule.
    pub transfer: u32,
    /// Swappable advertisement policy.
    pub policy: Policy,
    /// Whether to check the upper bound or its attainability.
    pub claim: Claim,
}

/// The production state and the complete state of the caller.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct State {
    channel: channel_explore::State,
    consumed: u32,
    held: u32,
    adjustments: u32,
}

impl StateKey for State {
    type Key = Self;
    type Clock = u8;
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// One independently scheduled action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The peer sends one packet.
    Consume,
    /// The child returns the backing for one packet.
    Release,
    /// The connection publishes the selected policy's adjustment.
    Advertise,
}

/// A receive accounting or advertisement property failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// The peer was promised backing the channel does not hold.
    WithinCredit,
    /// Receive backing and the child's retained bytes do not balance.
    Conservation,
    /// The peer is dry while returned backing cannot be advertised.
    NeverDry,
    /// Too many adjustment messages were emitted.
    Few,
    /// A schedule attained the logarithmic bound.
    BoundReached,
}

impl Adjust {
    fn due(&self, state: &State) -> Option<u32> {
        match self.policy {
            Policy::HalfWindow => state.channel.adjustment(),
            Policy::EveryRelease => {
                let owed = state.channel.receive() - u64::from(state.channel.advertised());
                (owed > 0).then_some(owed as u32)
            }
        }
    }
}

impl Model for Adjust {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        assert!(self.window > 0 && self.transfer <= self.window);
        State {
            channel: channel_explore::State::confirmed(self.window.checked_mul(UNIT).unwrap()),
            consumed: 0,
            held: 0,
            adjustments: 0,
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.consumed < self.transfer && state.channel.advertised() > 0 {
            out.push(Choice::Consume);
        }
        if state.held > 0 {
            out.push(Choice::Release);
        }
        if self.due(state).is_some() {
            out.push(Choice::Advertise);
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Consume => {
                state.channel.consume(UNIT as usize).unwrap();
                state.consumed += 1;
                state.held += 1;
            }
            Choice::Release => {
                state.channel.release(u64::from(UNIT)).unwrap();
                state.held -= 1;
            }
            Choice::Advertise => {
                state.channel.advertise(self.due(state).unwrap());
                state.adjustments += 1;
            }
        }
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        if u64::from(state.channel.advertised()) > state.channel.receive() {
            return Err(Violation::WithinCredit);
        }
        if state.channel.receive() + u64::from(state.held) * u64::from(UNIT)
            != u64::from(self.window) * u64::from(UNIT)
        {
            return Err(Violation::Conservation);
        }
        if state.channel.advertised() == 0 && state.held < self.window && self.due(state).is_none()
        {
            return Err(Violation::NeverDry);
        }
        let bound = u32::BITS - self.window.leading_zeros();
        if state.adjustments > bound {
            return Err(Violation::Few);
        }
        if self.claim == Claim::Below && state.adjustments == bound {
            return Err(Violation::BoundReached);
        }
        Ok(())
    }
    // These are safety and reachability claims; a paused caller is allowed.
    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn full_window_interleavings_bound_adjustments_and_reach_the_bound() {
        let bounds = Bounds {
            states: 1_000_000,
            depth: 256,
        };
        for (policy, claim, expected) in [
            (Policy::HalfWindow, Claim::AtMost, None),
            (
                Policy::HalfWindow,
                Claim::Below,
                Some(Violation::BoundReached),
            ),
            (Policy::EveryRelease, Claim::AtMost, Some(Violation::Few)),
        ] {
            let model = Adjust {
                window: 64,
                transfer: 64,
                policy,
                claim,
            };
            let report = explore(&model, bounds);
            match (report.verdict, expected) {
                (Verdict::Holds, None) => (),
                (Verdict::Violated { path, violation }, Some(expected)) => {
                    assert_eq!(violation, expected);
                    assert_eq!(model.check(&replay(&model, &path)), Err(expected));
                }
                (verdict, _) => panic!("unexpected exploration: {verdict:?}"),
            }
        }
    }
}
