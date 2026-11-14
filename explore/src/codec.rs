//! Bounded owner sequences against the production demultiplexer.

use crate::{Model, Report, StateKey, audit_to_depth, explore_to_depth};
pub use fictionet::stdlib::codec::DemuxControl as Control;
use fictionet::stdlib::codec::{Decode, Demux, DemuxKey, Fail, Step};
use std::{
    cell::Cell,
    hash::{Hash, Hasher},
    rc::Rc,
};

/// How a supplied decoder answers its next input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reply {
    Item,
    Need,
    End,
    Error,
}

/// A small decoder whose retained state can change through mutable access.
#[derive(Debug, PartialEq, Eq)]
pub struct Decoder {
    held: usize,
    response: Rc<Cell<(Reply, usize)>>,
}

impl Clone for Decoder {
    fn clone(&self) -> Self {
        Self {
            held: self.held,
            response: Rc::new(Cell::new(self.response.get())),
        }
    }
}

impl Hash for Decoder {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.held.hash(state);
        self.response.get().hash(state);
    }
}

/// The supplied decoder's terminal error.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Error;
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("decoder stopped")
    }
}
impl std::error::Error for Error {}

impl Decode for Decoder {
    type Item = u8;
    type Error = Error;
    const NAME: &'static str = "exploration";
    fn capacity(&self) -> usize {
        2
    }
    fn held(&self) -> usize {
        self.held
    }
    fn decode(&mut self, input: &[u8], _: bool) -> Result<Step<u8>, Error> {
        let (reply, held) = self.response.get();
        Ok(match reply {
            Reply::Item if !input.is_empty() => {
                self.held = held;
                Step::Item(input[0], 1)
            }
            Reply::Item => Step::Need,
            Reply::Need => {
                self.held = self.held.min(held);
                Step::Need
            }
            Reply::End => {
                self.held = held;
                Step::End
            }
            Reply::Error => {
                self.held = held;
                return Err(Error);
            }
        })
    }
}

type Factory = Box<dyn FnMut(&u8) -> Decoder>;

/// The owner's state and the last transition failure. How many calls
/// led here is not part of it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    demux: DemuxKey<u8, Decoder, Error>,
    failure: Option<Violation>,
}

/// The real owner; snapshots never settle its escaped stream.
pub struct State {
    demux: Demux<u8, Decoder, Factory>,
    opening: Rc<Cell<usize>>,
    response: Rc<Cell<(Reply, usize)>>,
    calls: u64,
    failure: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u64;
    fn key(&self) -> Key {
        Key {
            demux: self.demux.exploration_key(),
            failure: self.failure,
        }
    }
    /// Each owner call is a step of its caller.
    fn clock(&self) -> u64 {
        self.calls
    }
}

/// One owner call, or one escaped decoder change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Push {
        key: u8,
        bytes: u8,
        growth: u8,
        held: u8,
    },
    End(u8),
    Remove(u8),
    Borrow(u8),
    Mutate {
        key: u8,
        held: u8,
    },
    PushEscaped(u8),
    ShrinkEscaped(u8),
    Shrink,
    Visit {
        reply: Reply,
        held: u8,
    },
    Total,
}

/// The accounting and scheduling contracts, named independently of the implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    Charged,
    BudgetKept,
    ExcessLive,
    PendingVisited,
    ReadyHasEntry,
    ExcessReleasedFirst,
}

/// The owner calls each exploration explores every order of: the depth at
/// which the former model's graph closed.
pub const CALLS: usize = 11;

/// Every order of owner calls with three keys, two slots and a shared
/// budget of three bytes.
pub struct DemuxModel {
    pub control: Control,
}

/// Explores every order of [`CALLS`] owner calls, each state from its
/// shortest distance.
pub fn run(control: Control) -> Report<Choice, Violation> {
    explore_to_depth(&DemuxModel { control }, 20_000_000, CALLS)
}

/// [`run`] with the key audited ([`audit_to_depth`]): the same states,
/// breadth first to [`CALLS`], with every merge checked to step alike.
pub fn audit(control: Control) -> Report<Choice, Violation> {
    audit_to_depth(&DemuxModel { control }, 20_000_000, CALLS)
}

impl Model for DemuxModel {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let opening = Rc::new(Cell::new(0));
        let response = Rc::new(Cell::new((Reply::Need, 0)));
        let factory_opening = Rc::clone(&opening);
        let factory_response = Rc::clone(&response);
        let mut demux = Demux::new(
            2,
            3,
            Box::new(move |_: &u8| Decoder {
                held: factory_opening.get(),
                response: Rc::clone(&factory_response),
            }) as Factory,
        );
        demux.exploration_control(self.control);
        State {
            demux,
            opening,
            response,
            calls: 0,
            failure: None,
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let before = state.demux.exploration_key();
        out.extend([Choice::Shrink, Choice::Total]);
        for reply in [Reply::Item, Reply::Need, Reply::End, Reply::Error] {
            for held in 0..=2 {
                out.push(Choice::Visit { reply, held });
            }
        }
        for key in 0..3 {
            let opening = !before.entries.iter().any(|entry| entry.key == key);
            for bytes in 0..=2 {
                for growth in 0..=3 {
                    for held in 0..=if opening { 2 } else { 0 } {
                        out.push(Choice::Push {
                            key,
                            bytes,
                            growth,
                            held,
                        });
                    }
                }
            }
            out.extend([Choice::End(key), Choice::Remove(key), Choice::Borrow(key)]);
            if let Some(stream) = before
                .entries
                .iter()
                .find(|entry| entry.key == key)
                .and_then(|entry| entry.stream.as_ref())
            {
                let charge: usize = before
                    .entries
                    .iter()
                    .filter_map(|entry| entry.stream.as_ref())
                    .map(|stream| stream.buffer.capacity + stream.decoder.held)
                    .sum();
                out.push(Choice::ShrinkEscaped(key));
                if before.excess.is_none() && charge <= 3 {
                    out.push(Choice::PushEscaped(key));
                }
                for held in [0, 1, 2, 4] {
                    // Like the former model, allow one escaped excess at a time.
                    if before.excess.is_none() && charge <= 3
                        || charge - stream.decoder.held + usize::from(held) <= 3
                    {
                        out.push(Choice::Mutate { key, held });
                    }
                }
            }
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        state.calls += 1;
        match choice {
            Choice::Push {
                key,
                bytes,
                growth,
                held,
            } => {
                state.opening.set(usize::from(held));
                let _ = state.demux.push_with_budget(
                    &key,
                    &[0, 0][..usize::from(bytes)],
                    usize::from(growth),
                );
            }
            Choice::End(key) => state.demux.end(&key),
            Choice::Remove(key) => {
                state.demux.remove(&key);
            }
            Choice::Borrow(key) => {
                state.demux.get_mut(&key);
            }
            Choice::Mutate { key, held } => {
                if let Some(stream) = state.demux.get_mut(&key) {
                    stream.decoder().held = usize::from(held);
                }
            }
            Choice::PushEscaped(key) => {
                if let Some(stream) = state.demux.get_mut(&key) {
                    let _ = stream.push(&[0, 0]);
                }
            }
            Choice::ShrinkEscaped(key) => {
                if let Some(stream) = state.demux.get_mut(&key) {
                    stream.shrink();
                }
            }
            Choice::Shrink => state.demux.shrink(),
            Choice::Total => {
                state.demux.total();
            }
            Choice::Visit { reply, held } => {
                state.response.set((reply, usize::from(held)));
                state.demux.total();
                let before = state.demux.exploration_key();
                let result = state.demux.next();
                if let Some(excess) = before.excess.filter(|_| before.total > 3) {
                    let after = state.demux.exploration_key();
                    if !matches!(result, Some((key, Err(Fail::Refused { .. }))) if key == excess)
                        || after
                            .entries
                            .iter()
                            .any(|entry| entry.key == excess && entry.stream.is_some())
                        || before
                            .entries
                            .iter()
                            .filter(|entry| entry.key != excess)
                            .any(|entry| !after.entries.contains(entry))
                    {
                        state.failure = Some(Violation::ExcessReleasedFirst);
                    }
                }
            }
        }
        // Inputs are chosen afresh on the next call; snapshots retain no mutable alias.
        state.opening.set(0);
        state.response.set((Reply::Need, 0));
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        check(state)
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

/// Checks accounting and scheduling after an owner operation.
pub fn check(state: &State) -> Result<(), Violation> {
    if let Some(failure) = state.failure {
        return Err(failure);
    }
    let DemuxKey {
        entries,
        ready,
        total,
        dirty,
        excess,
        max_streams: slots,
        max_bytes: budget,
        ..
    } = state.demux.exploration_key();
    let charge: usize = entries
        .iter()
        .filter_map(|entry| entry.stream.as_ref())
        .map(|stream| stream.buffer.capacity + stream.decoder.held)
        .sum();
    if dirty.is_none() && total != charge {
        return Err(Violation::Charged);
    }
    if dirty.is_none() && excess.is_none() && total > budget {
        return Err(Violation::BudgetKept);
    }
    if excess.is_some_and(|key| {
        !entries
            .iter()
            .any(|entry| entry.key == key && entry.stream.is_some())
    }) {
        return Err(Violation::ExcessLive);
    }
    if entries.iter().any(|entry| {
        entry.error.is_some() && (entry.stream.is_some() || !ready.contains(&entry.key))
    }) {
        return Err(Violation::PendingVisited);
    }
    if entries.len() > slots
        || ready
            .iter()
            .any(|key| !entries.iter().any(|entry| entry.key == *key))
    {
        return Err(Violation::ReadyHasEntry);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Verdict;

    #[test]
    fn accounting_mutations_break_the_shared_budget() {
        for control in [
            Control::AdmitUnchargedFactory,
            Control::ForgetExcess,
            Control::BlameUnchanged,
        ] {
            let report = run(control);
            println!("{control:?}: {report}");
            assert!(
                matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Violation::BudgetKept,
                        ..
                    }
                ),
                "{report}"
            );
        }
    }

    #[test]
    fn shared_budget_and_scheduling_hold_for_short_owner_sequences() {
        // `cargo xtask explore codec` runs the full depth; this one is quick.
        let model = DemuxModel {
            control: Control::Correct,
        };
        let report = explore_to_depth(&model, 2_000_000, 5);
        println!("{report}");
        assert!(
            matches!(report.verdict, Verdict::HoldsToDepth { depth: 5 }),
            "{report}"
        );
    }

    #[test]
    fn unchanged_stream_does_not_steal_the_excess() {
        let model = DemuxModel {
            control: Control::Correct,
        };
        let mut state = model.start();
        for choice in [
            Choice::Push {
                key: 0,
                bytes: 0,
                growth: 3,
                held: 1,
            },
            Choice::Push {
                key: 1,
                bytes: 0,
                growth: 3,
                held: 1,
            },
            Choice::Mutate { key: 1, held: 4 },
            Choice::Borrow(0),
            Choice::Remove(0),
            Choice::Visit {
                reply: Reply::Item,
                held: 2,
            },
        ] {
            model.apply(&mut state, choice);
            assert_eq!(model.check(&state), Ok(()));
        }
        assert!(
            state
                .demux
                .exploration_key()
                .entries
                .iter()
                .all(|entry| entry.stream.is_none())
        );
    }

    #[test]
    fn an_item_precedes_the_refusal_that_releases_its_decoder() {
        let model = DemuxModel {
            control: Control::Correct,
        };
        let mut state = model.start();
        assert_eq!(state.demux.push(&0, &[7, 8]), 2);
        state.response.set((Reply::Item, 2));
        assert_eq!(state.demux.next(), Some((0, Ok(7))));
        assert_eq!(model.check(&state), Ok(()));
        assert!(matches!(
            state.demux.next(),
            Some((0, Err(Fail::Refused { limit: 3, .. })))
        ));
        assert_eq!(state.demux.next(), None);
        assert_eq!(state.demux.total(), 0);
    }
}
