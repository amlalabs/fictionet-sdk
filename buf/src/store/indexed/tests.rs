//! The tree form of each indexed container against its scan form, the
//! one proofs read: every sequence of a bounded number of calls gives the
//! same answers from both, at the default proof size and at a smaller
//! one. Both run over the same store, whose array form is checked against
//! the standard one in `store/tests.rs`, so these check the lookups.

use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash};
use std::ops::Bound::{self, Excluded, Included, Unbounded};

use super::super::FIXED_PLACES;
use super::super::tests::{SMALL, every_sequence};
use super::super::{fixed, grown};
use super::Keys;
use crate::Fork;

/// A value that names up to three keys, with repeats, and a payload that
/// names none.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Named {
    names: [Option<u8>; 3],
    payload: u32,
}

impl Keys for Named {
    type Key = u8;
    type Keys = [Option<u8>; 3];

    fn keys(&self) -> Self::Keys {
        self.names
    }
}

/// The names a call gives a value: none, one, three apart, and one twice.
fn names(kind: u32) -> [Option<u8>; 3] {
    match kind % 4 {
        0 => [None, None, None],
        1 => [Some(1), None, None],
        2 => [Some(2), Some(0), Some(1)],
        _ => [Some(1), Some(1), Some(0)],
    }
}

/// The keys the calls name, and one past them.
const KEYS: std::ops::RangeInclusive<u8> = 0..=3;

/// Every pair of bounds over the keys, empty ones included.
fn bounds() -> Vec<(Bound<u8>, Bound<u8>)> {
    let mut all = vec![(Unbounded, Unbounded)];
    for low in KEYS {
        all.push((Included(low), Unbounded));
        all.push((Excluded(low), Unbounded));
        all.push((Unbounded, Included(low)));
        all.push((Unbounded, Excluded(low)));
        for high in KEYS {
            for from in [Included(low), Excluded(low)] {
                for to in [Included(high), Excluded(high)] {
                    if !matches!((from, to), (Excluded(a), Excluded(b)) if a == b) {
                        all.push((from, to));
                    }
                }
            }
        }
    }
    all
}

fn hash(value: &impl Hash) -> u64 {
    BuildHasherDefault::<DefaultHasher>::default().hash_one(value)
}

/// Every sequence of five calls gives the same answers from both forms of
/// the arena. A call puts in a value with each kind of names, takes out
/// the first or last value put in, replaces every value put in with one
/// that names other keys or none, renumbers, or forks. After each call: the length, whether it is full,
/// every value and generation, the values in order, the first pair, every
/// key's values, and every range of keys.
#[test]
fn the_indexed_arena_answers_as_its_scan_does() {
    arenas_agree::<FIXED_PLACES>();
    arenas_agree::<SMALL>();
}

fn arenas_agree<const N: usize>() {
    every_sequence(10, 5, |calls| {
        let mut tree = grown::IndexedArena::<Named, N>::new();
        let mut scan = fixed::IndexedArena::<Named, N>::new();
        let mut put = Vec::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0..=3 if tree.len() < N => {
                    let value = Named {
                        names: names(call),
                        payload: step as u32,
                    };
                    let id = tree.insert(value.fork());
                    assert_eq!(id, scan.insert(value));
                    put.push(id);
                }
                0..=3 => {}
                4 | 5 => {
                    let id = if call == 4 { put.first() } else { put.last() };
                    if let Some(&id) = id {
                        assert_eq!(tree.remove(id), scan.remove(id));
                    }
                }
                6 | 7 => {
                    for &id in &put {
                        let payload = tree.get(id).map_or(0, |value| value.payload + 1);
                        let changed = || Named {
                            names: names(call - 4),
                            payload,
                        };
                        assert_eq!(tree.replace(id, changed()), scan.replace(id, changed()));
                    }
                }
                8 => {
                    tree.renumber();
                    scan.renumber();
                    for id in &mut put {
                        *id = id.renumbered(0);
                    }
                }
                _ => {
                    let (tree_fork, scan_fork) = (tree.fork(), scan.fork());
                    assert!(tree == tree_fork && scan == scan_fork);
                    assert_eq!(hash(&tree), hash(&tree_fork));
                    tree = tree_fork;
                    scan = scan_fork;
                }
            }
            assert_eq!(
                (tree.len(), tree.is_empty(), tree.is_full()),
                (scan.len(), scan.is_empty(), scan.is_full())
            );
            assert!(tree.iter().eq(scan.iter()));
            assert_eq!(tree.first(), scan.first());
            assert_eq!(hash(&tree), hash(&scan));
            for &id in &put {
                assert_eq!(tree.get(id), scan.get(id));
            }
            for index in 0..=N {
                assert_eq!(tree.live_generation(index), scan.live_generation(index));
            }
            for key in KEYS {
                assert!(tree.matching(key).eq(scan.matching(key)));
            }
            for range in bounds() {
                assert!(tree.range(range).eq(scan.range(range)));
            }
        }
    });
}

/// Every sequence of five calls gives the same answers from both forms of
/// the table. A call puts a value with each kind of names under one of two
/// keys, replacing what was there, takes out the value under either key or
/// the lowest, replaces the value under each key with one that names other keys, or
/// forks. After each call: the length, the entries in order, the first,
/// and every key's values.
#[test]
fn the_indexed_table_answers_as_its_scan_does() {
    tables_agree::<FIXED_PLACES>();
    tables_agree::<SMALL>();
}

fn tables_agree<const N: usize>() {
    every_sequence(13, 5, |calls| {
        let mut tree = grown::IndexedTable::<u8, Named, N>::new();
        let mut scan = fixed::IndexedTable::<u8, Named, N>::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0..=7 => {
                    let at = (call / 4) as u8;
                    if tree.len() < N || tree.get(&at).is_some() {
                        let value = Named {
                            names: names(call),
                            payload: step as u32,
                        };
                        assert_eq!(tree.insert(at, value.fork()), scan.insert(at, value));
                    }
                }
                8 | 9 => {
                    let at = (call - 8) as u8;
                    assert_eq!(tree.remove(&at), scan.remove(&at));
                }
                10 => assert_eq!(tree.pop_first(), scan.pop_first()),
                11 => {
                    for at in 0..2 {
                        let payload = tree.get(&at).map_or(0, |value| value.payload + 1);
                        let changed = || Named {
                            names: names(payload),
                            payload,
                        };
                        assert_eq!(tree.replace(&at, changed()), scan.replace(&at, changed()));
                    }
                }
                _ => {
                    let (tree_fork, scan_fork) = (tree.fork(), scan.fork());
                    assert!(tree == tree_fork && scan == scan_fork);
                    assert_eq!(hash(&tree), hash(&tree_fork));
                    tree = tree_fork;
                    scan = scan_fork;
                }
            }
            assert_eq!((tree.len(), tree.is_empty()), (scan.len(), scan.is_empty()));
            assert!(tree.iter().eq(scan.iter()));
            assert_eq!(tree.first(), scan.first());
            for at in 0..2 {
                assert_eq!(tree.get(&at), scan.get(&at));
            }
            assert!(tree.range(1..).eq(scan.range(1..)));
            assert_eq!(hash(&tree), hash(&scan));
            for key in KEYS {
                assert!(tree.matching(key).eq(scan.matching(key)));
            }
        }
    });
}

/// A replaced value is found under the keys it names after the change,
/// and a fork taken before keeps its own pairs.
#[test]
fn a_replaced_value_is_found_under_its_new_keys_and_a_fork_keeps_the_old() {
    let mut tree = grown::IndexedArena::<Named, FIXED_PLACES>::new();
    let id = tree.insert(Named {
        names: [Some(0), Some(0), None],
        payload: 7,
    });
    let original = tree.fork();
    let replaced = tree.replace(
        id,
        Named {
            names: [Some(2), Some(1), None],
            payload: 7,
        },
    );
    assert_eq!(
        replaced.map(|value| value.names),
        Some([Some(0), Some(0), None])
    );
    assert!(tree.matching(0).next().is_none());
    assert_eq!(tree.matching(1).map(|(at, _)| at).collect::<Vec<_>>(), [id]);
    assert_eq!(tree.matching(2).map(|(at, _)| at).collect::<Vec<_>>(), [id]);
    assert_eq!(
        original.matching(0).map(|(at, _)| at).collect::<Vec<_>>(),
        [id]
    );
    assert!(original.matching(1).next().is_none());
}

/// An id whose value is gone finds nothing, and its slot's next value is
/// found by its own id, before and after renumbering.
#[test]
fn a_gone_value_is_found_by_no_key() {
    let mut tree = grown::IndexedArena::<Named, FIXED_PLACES>::new();
    let gone = tree.insert(Named {
        names: [Some(1), None, None],
        payload: 0,
    });
    assert!(tree.remove(gone).is_some());
    assert!(tree.first().is_none());
    let next = tree.insert(Named {
        names: [Some(1), None, None],
        payload: 1,
    });
    assert_eq!(next.index(), gone.index());
    let stale = Named {
        names: [Some(0), None, None],
        payload: 9,
    };
    assert!(tree.replace(gone, stale).is_none() && tree.remove(gone).is_none());
    assert_eq!(tree.get(next).map(|value| value.payload), Some(1));
    assert!(tree.matching(0).next().is_none());
    assert_eq!(tree.first().map(|(_, at, _)| at), Some(next));
    tree.renumber();
    assert_eq!(tree.first().map(|(_, at, _)| at), Some(next.renumbered(0)));
}
