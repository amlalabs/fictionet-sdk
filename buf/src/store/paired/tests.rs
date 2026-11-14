//! The paired arena against an indexed arena of whole values: every
//! sequence of a bounded number of calls gives the same answers from both.

use super::super::tests::every_sequence;
use super::super::{IndexedArena, Keys};
use super::PairedArena;
use crate::{Fork, Id};

/// A keyed part that names up to two keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
struct Named {
    names: [Option<u8>; 2],
}

impl Keys for Named {
    type Key = u8;
    type Keys = [Option<u8>; 2];

    fn keys(&self) -> Self::Keys {
        self.names
    }
}

/// A whole value, for the model: the keyed part and the rest together,
/// found by the keyed part's keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
struct Whole {
    named: Named,
    rest: u32,
}

impl Keys for Whole {
    type Key = u8;
    type Keys = [Option<u8>; 2];

    fn keys(&self) -> Self::Keys {
        self.named.names
    }
}

/// The names a call gives a keyed part.
fn names(kind: u32) -> Named {
    Named {
        names: match kind % 3 {
            0 => [None, None],
            1 => [Some(1), None],
            _ => [Some(0), Some(1)],
        },
    }
}

/// Every sequence of five calls gives the same answers from the paired
/// arena and the model. A call puts in a value, takes out the first or
/// last value put in, changes the rest of every value put in, replaces
/// the keyed part of every value put in, renumbers, changes the rest of
/// every value under one key where it is found, or forks. After each
/// call: the length, both parts of every value, the values in order, and
/// the values under each key.
#[test]
fn a_paired_arena_answers_as_an_arena_of_whole_values() {
    const N: usize = 3;
    every_sequence(10, 5, |calls| {
        let mut paired = PairedArena::<Named, u32, N>::new();
        let mut model = IndexedArena::<Whole, N>::new();
        let mut put: Vec<Id<Named>> = Vec::new();
        let mut whole: Vec<Id<Whole>> = Vec::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0..=2 if paired.len() < N => {
                    let named = names(call);
                    let rest = step as u32;
                    let id = paired.insert(named, rest);
                    let other = model.insert(Whole { named, rest });
                    assert_eq!(
                        (id.index(), id.generation()),
                        (other.index(), other.generation())
                    );
                    put.push(id);
                    whole.push(other);
                }
                0..=2 => {}
                3 | 4 => {
                    let at = if call == 3 {
                        0
                    } else {
                        put.len().saturating_sub(1)
                    };
                    if let (Some(&id), Some(&other)) = (put.get(at), whole.get(at)) {
                        let taken = paired.remove(id);
                        let expected = model.remove(other).map(|value| (value.named, value.rest));
                        assert_eq!(taken, expected);
                    }
                }
                5 => {
                    for (&id, &other) in put.iter().zip(&whole) {
                        if let Some(rest) = paired.rest_mut(id) {
                            *rest += 1;
                        }
                        if let Some(&value) = model.get(other) {
                            model.replace(
                                other,
                                Whole {
                                    rest: value.rest + 1,
                                    ..value
                                },
                            );
                        }
                    }
                }
                6 => {
                    for (&id, &other) in put.iter().zip(&whole) {
                        let named = names(step as u32 + 1);
                        let replaced = paired.replace(id, named);
                        let expected = model.get(other).copied().map(|value| value.named);
                        if let Some(&value) = model.get(other) {
                            model.replace(other, Whole { named, ..value });
                        }
                        assert_eq!(replaced, expected);
                    }
                }
                7 => {
                    paired.renumber();
                    model.renumber();
                    for id in &mut put {
                        *id = id.renumbered(0);
                    }
                    for id in &mut whole {
                        *id = id.renumbered(0);
                    }
                }
                8 => {
                    let visited = std::cell::RefCell::new(Vec::new());
                    paired.change_matching(1, |id, named, rest| {
                        assert!(named.names.contains(&Some(1)));
                        visited.borrow_mut().push((id.index(), id.generation()));
                        *rest += 10;
                    });
                    let found: Vec<_> = model.matching(1).map(|(id, _)| id).collect();
                    assert_eq!(
                        visited.into_inner(),
                        found
                            .iter()
                            .map(|id| (id.index(), id.generation()))
                            .collect::<Vec<_>>()
                    );
                    for other in found {
                        if let Some(&value) = model.get(other) {
                            model.replace(
                                other,
                                Whole {
                                    rest: value.rest + 10,
                                    ..value
                                },
                            );
                        }
                    }
                }
                _ => {
                    let fork = paired.fork();
                    assert!(fork == paired);
                    paired = fork;
                    model = model.fork();
                }
            }
            assert_eq!(
                (paired.len(), paired.is_empty()),
                (model.len(), model.is_empty())
            );
            for (&id, &other) in put.iter().zip(&whole) {
                let parts = paired.get(id).copied().zip(paired.rest(id).copied());
                let expected = model.get(other).map(|value| (value.named, value.rest));
                assert_eq!(parts, expected);
                assert_eq!(
                    paired.live_generation(id.index()),
                    model.live_generation(other.index())
                );
            }
            let values: Vec<_> = paired
                .iter()
                .map(|(id, named, rest)| (id.index(), id.generation(), *named, *rest))
                .collect();
            let expected: Vec<_> = model
                .iter()
                .map(|(id, value)| (id.index(), id.generation(), value.named, value.rest))
                .collect();
            assert_eq!(values, expected);
            for key in 0..=2 {
                let found: Vec<_> = paired.matching(key).map(|(id, _)| id.index()).collect();
                let expected: Vec<_> = model.matching(key).map(|(id, _)| id.index()).collect();
                assert_eq!(found, expected);
            }
        }
    });
}
