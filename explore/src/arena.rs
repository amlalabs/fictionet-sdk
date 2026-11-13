//! The arena under every order of a few calls.
//!
//! The real [`Arena`] from `fictionet-buf`, from empty, through every order
//! of up to [`ArenaCalls::calls`] calls, each an insert or a remove of the
//! id any earlier insert returned, whether its value is still there or not.
//! The value put in at the `n`th insert is `n`. Beside the arena runs a
//! plain list of what each slot should hold, filled lowest index first, as
//! the arena promises.
//!
//! On every state reached, three things must hold, read through the
//! arena's own calls:
//!
//! - a removed id resolves to nothing;
//! - an id whose value is still there resolves to that value, and to no
//!   other;
//! - the count is the number of values put in and not taken out, and the
//!   values come out of [`Arena::iter`] in the order of the list's slots,
//!   so each insert took the lowest free slot.
//!
//! A remove also hands back the value its id names, or nothing for an id
//! whose value is gone.
//!
//! A state is the arena itself together with what the caller knows, so
//! two orders of calls that leave the arena in different states are both
//! explored, even when the caller cannot tell them apart.
//!
//! This is where the claims about orderings live. The Kani harnesses over
//! the arena check one call at a time, on any state the calls can reach.

use fictionet_buf::{Arena, Fork, Id};

use crate::{Model, StateKey};

/// The arena from empty, through every order of up to `calls` calls.
pub struct ArenaCalls {
    /// The most calls a path makes.
    pub calls: u8,
}

/// One call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Call {
    /// An insert of the next value.
    Insert,
    /// A remove through the id the `n`th insert returned.
    Remove(u32),
}

/// What went wrong.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// The id of a removed value still resolves, to `found`.
    RemovedIdResolved { value: u32, found: u32 },
    /// The id of a value that is still there resolves to `found` instead.
    WrongValue { value: u32, found: Option<u32> },
    /// A remove handed back `got` where `expected` was due.
    WrongRemove {
        value: u32,
        expected: Option<u32>,
        got: Option<u32>,
    },
    /// The count is not the number of values that are there.
    WrongCount { counted: usize, there: usize },
    /// The values do not come out in the order lowest-first placement
    /// puts them in.
    WrongOrder { seen: Vec<u32>, placed: Vec<u32> },
}

/// The arena, what its caller knows, and what each slot should hold.
pub struct State {
    arena: Arena<u32>,
    /// The id each insert returned, by its value.
    given: Vec<Id<u32>>,
    /// Whether each value has been taken out.
    gone: Vec<bool>,
    /// The value each slot should hold, or none.
    placed: Vec<Option<u32>>,
    /// How many calls have been made.
    made: u8,
    /// What a remove got wrong, if anything.
    fault: Option<Violation>,
}

/// The key: the arena itself, its slots, generations, free list and count,
/// with everything the caller knows and how many calls are left. Two
/// paths that end in the same caller's knowledge can leave the arena in
/// different states, as removes in two orders do with a free list kept in
/// the wrong order, so the arena is part of the key.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Key {
    arena: Arena<u32>,
    made: u8,
    given: Vec<Id<u32>>,
    gone: Vec<bool>,
    placed: Vec<Option<u32>>,
    fault: Option<Violation>,
}

/// A key is copied with the arena's fork, which is a copy of its state.
impl Clone for Key {
    fn clone(&self) -> Key {
        Key {
            arena: self.arena.fork(),
            made: self.made,
            given: self.given.clone(),
            gone: self.gone.clone(),
            placed: self.placed.clone(),
            fault: self.fault.clone(),
        }
    }
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            arena: self.arena.fork(),
            made: self.made,
            given: self.given.clone(),
            gone: self.gone.clone(),
            placed: self.placed.clone(),
            fault: self.fault.clone(),
        }
    }

    /// The calls made: every call moves it, so no path comes back round.
    fn clock(&self) -> u8 {
        self.made
    }
}

impl Model for ArenaCalls {
    type State = State;
    type Choice = Call;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            arena: Arena::new(),
            given: Vec::new(),
            gone: Vec::new(),
            placed: Vec::new(),
            made: 0,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Call>) {
        if state.made < self.calls && state.fault.is_none() {
            out.push(Call::Insert);
            out.extend((0..state.given.len() as u32).map(Call::Remove));
        }
    }

    fn apply(&self, state: &mut State, call: Call) {
        state.made += 1;
        match call {
            Call::Insert => {
                let value = state.given.len() as u32;
                state.given.push(state.arena.insert(value));
                state.gone.push(false);
                match state.placed.iter().position(Option::is_none) {
                    Some(slot) => state.placed[slot] = Some(value),
                    None => state.placed.push(Some(value)),
                }
            }
            Call::Remove(value) => {
                let at = value as usize;
                let got = state.arena.remove(state.given[at]);
                let expected = (!state.gone[at]).then_some(value);
                if got != expected {
                    state.fault = Some(Violation::WrongRemove {
                        value,
                        expected,
                        got,
                    });
                }
                if !state.gone[at] {
                    state.gone[at] = true;
                    if let Some(slot) = state.placed.iter().position(|&v| v == Some(value)) {
                        state.placed[slot] = None;
                    }
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if let Some(fault) = &state.fault {
            return Err(fault.clone());
        }
        for (value, (&id, &gone)) in state.given.iter().zip(&state.gone).enumerate() {
            let value = value as u32;
            let found = state.arena.get(id).copied();
            match (gone, found) {
                (true, Some(found)) => return Err(Violation::RemovedIdResolved { value, found }),
                (false, found) if found != Some(value) => {
                    return Err(Violation::WrongValue { value, found });
                }
                _ => {}
            }
        }
        let there = state.gone.iter().filter(|gone| !**gone).count();
        if state.arena.len() != there {
            return Err(Violation::WrongCount {
                counted: state.arena.len(),
                there,
            });
        }
        let seen: Vec<u32> = state.arena.iter().map(|(_, &value)| value).collect();
        let placed: Vec<u32> = state.placed.iter().flatten().copied().collect();
        if seen != placed {
            return Err(Violation::WrongOrder { seen, placed });
        }
        Ok(())
    }

    /// An arena at rest is always a fine place to stop.
    fn settled(&self, _: &State) -> bool {
        true
    }
}
