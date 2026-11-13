//! Bounded owner sequences against the production demultiplexer.

use crate::{Model, StateKey};
use fictionet::stdlib::codec::{Decode, Demux, DemuxKey, Fail, Step};

/// How a supplied decoder answers its next input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reply {
    Item,
    Need,
    End,
    Error,
}

/// A small decoder whose retained state can change through mutable access.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Decoder {
    held: usize,
    reply: Reply,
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
        Ok(match self.reply {
            Reply::Item if !input.is_empty() => {
                self.held = 2;
                Step::Item(input[0], 1)
            }
            Reply::Item | Reply::Need => Step::Need,
            Reply::End => {
                self.held = 2;
                Step::End
            }
            Reply::Error => {
                self.held = 2;
                return Err(Error);
            }
        })
    }
}

type Factory = Box<dyn FnMut(&u8) -> Decoder>;

/// A complete key includes the finite input allowance and the last transition failure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    demux: DemuxKey<u8, Decoder, Error>,
    remaining: u8,
    failure: Option<Violation>,
}

/// The real owner; snapshots never settle its escaped stream.
pub struct State {
    demux: Demux<u8, Decoder, Factory>,
    remaining: u8,
    failure: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();
    fn key(&self) -> Key {
        Key {
            demux: self.demux.exploration_key(),
            remaining: self.remaining,
            failure: self.failure,
        }
    }
    fn clock(&self) {}
}

/// One owner call, or one escaped decoder change.
#[derive(Clone, Copy, Debug)]
pub enum Choice {
    Push { key: u8, bytes: u8, growth: u8 },
    End(u8),
    Remove(u8),
    Borrow(u8),
    Mutate { key: u8, held: u8 },
    PushEscaped(u8),
    ShrinkEscaped(u8),
    Shrink,
    Visit,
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

/// Finite sequences with three keys, two slots and a shared budget of three bytes.
pub struct DemuxModel {
    pub steps: u8,
    pub initial_held: usize,
    pub reply: Reply,
}

impl Model for DemuxModel {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let (held, reply) = (self.initial_held, self.reply);
        State {
            demux: Demux::new(2, 3, Box::new(move |_| Decoder { held, reply })),
            remaining: self.steps,
            failure: None,
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.remaining == 0 {
            return;
        }
        let before = state.demux.exploration_key();
        out.extend([Choice::Shrink, Choice::Visit, Choice::Total]);
        for key in 0..3 {
            for bytes in 0..=2 {
                for growth in 0..=3 {
                    out.push(Choice::Push { key, bytes, growth });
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
        state.remaining -= 1;
        match choice {
            Choice::Push { key, bytes, growth } => {
                let _ = state.demux.push_with_budget(
                    &key,
                    &[0, 1][..usize::from(bytes)],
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
                    let _ = stream.push(&[0, 1]);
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
            Choice::Visit => {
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
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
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
    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn shared_budget_and_scheduling_hold_for_owner_sequences() {
        for initial_held in 0..=2 {
            for reply in [Reply::Item, Reply::Need, Reply::End, Reply::Error] {
                let model = DemuxModel {
                    steps: 4,
                    initial_held,
                    reply,
                };
                let report = explore(
                    &model,
                    Bounds {
                        states: 500_000,
                        depth: 4,
                    },
                );
                println!("held {initial_held}, reply {reply:?}: {report}");
                assert!(matches!(report.verdict, Verdict::Holds), "{report}");
            }
        }
    }

    #[test]
    fn unchanged_stream_does_not_steal_the_excess() {
        let model = DemuxModel {
            steps: 8,
            initial_held: 1,
            reply: Reply::Item,
        };
        let mut state = model.start();
        for choice in [
            Choice::Push {
                key: 0,
                bytes: 0,
                growth: 3,
            },
            Choice::Push {
                key: 1,
                bytes: 0,
                growth: 3,
            },
            Choice::Mutate { key: 1, held: 4 },
            Choice::Borrow(0),
            Choice::Remove(0),
            Choice::Visit,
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
            steps: 4,
            initial_held: 0,
            reply: Reply::Item,
        };
        let mut state = model.start();
        assert_eq!(state.demux.push(&0, &[7, 8]), 2);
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
