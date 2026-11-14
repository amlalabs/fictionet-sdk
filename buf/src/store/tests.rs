//! Each array form against the standard form it stands in for: every
//! sequence of a bounded number of calls gives the same answers from both,
//! while the array form has room. Each comparison runs at the default
//! proof size and at a smaller one, two places.

use super::{FIXED_PLACES, fixed, grown};
use crate::{Audit, Budget, Charge, Fork, Held};

/// The smaller proof size the comparisons also run at.
pub(super) const SMALL: usize = 2;

/// Calls `run` with every sequence of `steps` numbers below `kinds`.
pub(super) fn every_sequence(kinds: u32, steps: u32, mut run: impl FnMut(&[u32])) -> u32 {
    let mut calls = vec![0; steps as usize];
    let mut count = 0;
    for code in 0..kinds.pow(steps) {
        let mut rest = code;
        for call in calls.iter_mut() {
            *call = rest % kinds;
            rest /= kinds;
        }
        run(&calls);
        count += 1;
    }
    count
}

/// Every sequence of six calls gives the same answers from both
/// sequences. A call is a push, a pop, an insert at any index from the
/// front to the end (one past the last item), or a change through
/// `get_mut` at every index, past the end included. The answers are what
/// each call returns, and after it the length, every index, the items in
/// order, and, while the items are in order, where each value would go.
#[test]
fn the_array_sequence_answers_as_a_vec_does() {
    sequences_agree::<FIXED_PLACES>();
    sequences_agree::<SMALL>();
}

fn sequences_agree<const N: usize>() {
    // Push, pop, an insert at each index up to the places, and a change
    // at every index.
    let kinds = 3 + N as u32 + 1;
    let runs = every_sequence(kinds, 6, |calls| {
        let mut std = grown::Seq::<u32, N>::new();
        let mut fixed = fixed::Seq::<u32, N>::new();
        for (step, &call) in calls.iter().enumerate() {
            let value = step as u32 * 10;
            let room = std.len() < N;
            match call {
                0 => {
                    if room {
                        std.push(value);
                        fixed.push(value);
                    }
                }
                1 => assert_eq!(std.pop(), fixed.pop()),
                2 => {
                    for index in 0..=N {
                        match (std.get_mut(index), fixed.get_mut(index)) {
                            (Some(a), Some(b)) => {
                                *a += 1;
                                *b += 1;
                            }
                            (a, b) => assert_eq!(a, b),
                        }
                    }
                }
                insert => {
                    let index = (insert - 3) as usize;
                    if room && index <= std.len() {
                        std.insert(index, value);
                        fixed.insert(index, value);
                    }
                }
            }
            assert_eq!(std.len(), fixed.len());
            assert_eq!(std.is_empty(), fixed.is_empty());
            for index in 0..=N {
                assert_eq!(std.get(index), fixed.get(index));
            }
            assert!(std.iter().eq(fixed.iter()));
            let items: Vec<u32> = std.iter().copied().collect();
            if items.is_sorted() {
                for bound in 0..=60 {
                    assert_eq!(
                        std.partition_point(|&item| item < bound),
                        fixed.partition_point(|&item| item < bound)
                    );
                }
            }
        }
    });
    assert_eq!(runs, kinds.pow(6));
}

/// Retaining gives the same sequence from both forms: at every length up
/// to the places, for every choice of items to keep, the kept items in
/// their order, the length, every index, and room to push again where the
/// array has it.
#[test]
fn the_array_sequence_retains_as_a_vec_does() {
    sequences_retain_alike::<FIXED_PLACES>();
    sequences_retain_alike::<SMALL>();
}

fn sequences_retain_alike<const N: usize>() {
    for len in 0..=N {
        for kept in 0..1u32 << len {
            let mut std = grown::Seq::<usize, N>::new();
            let mut fixed = fixed::Seq::<usize, N>::new();
            for item in 0..len {
                std.push(item);
                fixed.push(item);
            }
            let keep = |&item: &usize| kept & (1 << item) != 0;
            std.retain(keep);
            fixed.retain(keep);
            assert_eq!(std.len(), fixed.len());
            for index in 0..=N {
                assert_eq!(std.get(index), fixed.get(index));
            }
            assert!(std.iter().eq(fixed.iter()));
            if fixed.len() < N {
                std.push(N);
                fixed.push(N);
                assert!(std.iter().eq(fixed.iter()));
            }
        }
    }
}

/// A child's wake keeps its visits in a sequence, built as
/// `ChildWake::within` builds it: its own first, then those of the wake
/// around it. Built so to every depth up to the places, the array sequence
/// holds the same items in the same order as a `Vec`: at the wake's own
/// proof size, and at [`MAX_DEPTH`], the deepest a composition goes.
///
/// [`MAX_DEPTH`]: crate::MAX_DEPTH
#[test]
fn a_child_wakes_visits_are_the_same_in_both_forms_to_its_full_depth() {
    child_visits_agree::<{ crate::wake::VISIT_PLACES }>();
    child_visits_agree::<{ crate::MAX_DEPTH }>();
}

fn child_visits_agree<const N: usize>() {
    let mut std = grown::Seq::<usize, N>::with_capacity(1);
    let mut fixed = fixed::Seq::<usize, N>::with_capacity(1);
    std.push(0);
    fixed.push(0);
    for depth in 1..N {
        let mut std_within = grown::Seq::<usize, N>::with_capacity(std.len() + 1);
        let mut fixed_within = fixed::Seq::<usize, N>::with_capacity(fixed.len() + 1);
        std_within.push(depth);
        fixed_within.push(depth);
        for &outer in std.iter() {
            std_within.push(outer);
        }
        for &outer in fixed.iter() {
            fixed_within.push(outer);
        }
        (std, fixed) = (std_within, fixed_within);
        assert_eq!(std.len(), depth + 1);
        assert_eq!(fixed.len(), std.len());
        assert!(std.iter().eq(fixed.iter()));
    }
}

/// Every sequence of twelve calls of push and pop gives the same answers
/// from both queues: what each call returns, and after it the length, the
/// front and the items in order. Twelve calls take the array's ring past
/// its end and round again, from every start.
#[test]
fn the_array_queue_answers_as_a_vec_deque_does() {
    queues_agree::<FIXED_PLACES>();
    queues_agree::<SMALL>();
}

fn queues_agree<const N: usize>() {
    let runs = every_sequence(2, 12, |calls| {
        let mut std = grown::Fifo::<usize, N>::new();
        let mut fixed = fixed::Fifo::<usize, N>::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0 if std.len() < N => {
                    std.push_back(step);
                    fixed.push_back(step);
                }
                1 => assert_eq!(std.pop_front(), fixed.pop_front()),
                _ => {}
            }
            assert_eq!(std.len(), fixed.len());
            assert_eq!(std.is_empty(), fixed.is_empty());
            assert_eq!(std.front(), fixed.front());
            assert!(std.iter().eq(fixed.iter()));
        }
    });
    assert_eq!(runs, 2u32.pow(12));
}

/// Two queues are equal, and hash alike, when they hold the same items in
/// the same order, wherever the array form's ring starts, as two
/// `VecDeque`s are. Every sequence of twelve pushes and pops is compared
/// with a queue filled afresh with the items it ends with, and with that
/// queue once more item is pushed.
#[test]
fn the_array_queue_compares_as_a_vec_deque_does() {
    queues_compare::<FIXED_PLACES>();
    queues_compare::<SMALL>();
}

fn queues_compare<const N: usize>() {
    fn hash(value: &impl std::hash::Hash) -> u64 {
        use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
        BuildHasherDefault::<DefaultHasher>::default().hash_one(value)
    }
    let runs = every_sequence(2, 12, |calls| {
        let mut std = grown::Fifo::<usize, N>::new();
        let mut fixed = fixed::Fifo::<usize, N>::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0 if std.len() < N => {
                    std.push_back(step);
                    fixed.push_back(step);
                }
                1 => {
                    std.pop_front();
                    fixed.pop_front();
                }
                _ => {}
            }
        }
        let (mut std_afresh, mut fixed_afresh) = (
            grown::Fifo::<usize, N>::new(),
            fixed::Fifo::<usize, N>::new(),
        );
        for &item in std.iter() {
            std_afresh.push_back(item);
            fixed_afresh.push_back(item);
        }
        assert!(std == std_afresh && fixed == fixed_afresh);
        assert_eq!(hash(&fixed), hash(&fixed_afresh));
        if fixed.len() < N {
            std_afresh.push_back(usize::MAX);
            fixed_afresh.push_back(usize::MAX);
            assert!(std != std_afresh && fixed != fixed_afresh);
        }
    });
    assert_eq!(runs, 2u32.pow(12));
}

/// Every sequence of five calls gives the same answers from both tables.
/// A call is an insert under any of six keys, a remove of any of the six,
/// so of an entry at any position, the last included, a remove of a key
/// that is never there, taking the first entry, empty or not, or a change
/// through `get_mut` under every key. The answers are what each call
/// returns, and after it the length, the value under every key, the first
/// entry and the entries in key order, and after the last call the entries in
/// every range of keys.
#[test]
fn the_array_table_answers_as_a_btree_map_does() {
    tables_agree::<FIXED_PLACES>();
    tables_agree::<SMALL>();
}

#[test]
fn a_zero_capacity_table_has_no_first_entry() {
    let mut table = fixed::Table::<u32, u32, 0>::new();
    assert_eq!(table.len(), 0);
    assert!(table.is_empty());
    assert_eq!(table.first(), None);
    assert_eq!(table.pop_first(), None);
    assert_eq!(table.first(), None);
    assert_eq!(table.len(), 0);
    assert!(table.is_empty());
}

#[test]
fn a_zero_capacity_table_answers_as_an_empty_btree_map_does() {
    let mut table = fixed::Table::<u32, u32, 0>::new();
    assert_eq!(table.len(), 0);
    assert!(table.is_empty());
    assert_eq!(table.get(&1), None);
    assert_eq!(table.get_mut(&1), None);
    assert_eq!(table.first(), None);
    assert_eq!(table.pop_first(), None);
    assert_eq!(table.remove(&1), None);
    assert_eq!(table.iter().next(), None);
}

fn tables_agree<const N: usize>() {
    const KEYS: u32 = 6;
    // An insert under each key, a remove of each, a remove of a key never
    // there, taking the first, and a change under every key.
    const KINDS: u32 = 2 * KEYS + 3;
    let runs = every_sequence(KINDS, 5, |calls| {
        let mut std = grown::Table::<u32, u32, N>::new();
        let mut fixed = fixed::Table::<u32, u32, N>::new();
        for (step, &call) in calls.iter().enumerate() {
            let value = step as u32 * 10;
            match call {
                key @ 0..KEYS => {
                    if std.get(&key).is_some() || std.len() < N {
                        assert_eq!(std.insert(key, value), fixed.insert(key, value));
                    }
                }
                remove if remove < 2 * KEYS => {
                    let key = remove - KEYS;
                    assert_eq!(std.remove(&key), fixed.remove(&key));
                }
                absent if absent == 2 * KEYS => {
                    assert_eq!(std.remove(&99), fixed.remove(&99));
                }
                first if first == 2 * KEYS + 1 => {
                    assert_eq!(std.pop_first(), fixed.pop_first());
                }
                _ => {
                    for key in 0..=KEYS {
                        match (std.get_mut(&key), fixed.get_mut(&key)) {
                            (Some(a), Some(b)) => {
                                *a += 1;
                                *b += 1;
                            }
                            (a, b) => assert_eq!(a, b),
                        }
                    }
                }
            }
            assert_eq!(std.len(), fixed.len());
            assert_eq!(std.is_empty(), fixed.is_empty());
            for key in 0..=KEYS {
                assert_eq!(std.get(&key), fixed.get(&key));
            }
            assert_eq!(std.first(), fixed.first());
            assert!(std.iter().eq(fixed.iter()));
        }
        // After the last call, every range of keys, empty ones included.
        for low in 0..=KEYS + 1 {
            for high in low..=KEYS + 1 {
                assert!(std.range(low..high).eq(fixed.range(low..high)));
                assert!(std.range(low..=high).eq(fixed.range(low..=high)));
            }
            assert!(std.range(low..).eq(fixed.range(low..)));
        }
    });
    assert_eq!(runs, KINDS.pow(5));
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_sequence_refuses_one_more() {
    let mut seq = fixed::Seq::<_>::new();
    for item in 0..=FIXED_PLACES {
        seq.push(item);
    }
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_queue_refuses_one_more() {
    let mut queue = fixed::Fifo::<_>::new();
    for item in 0..=FIXED_PLACES {
        queue.push_back(item);
    }
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_table_refuses_a_new_key() {
    let mut table = fixed::Table::<_, _>::new();
    for key in 0..=FIXED_PLACES {
        table.insert(key, ());
    }
}

/// The array sequence's room is its places, whatever room was asked for,
/// and it takes that many items.
#[test]
fn the_array_sequence_holds_its_places_whatever_was_asked() {
    for asked in [0, 1, FIXED_PLACES + 3] {
        let mut seq = fixed::Seq::<_>::with_capacity(asked);
        for item in 0..seq.capacity() {
            seq.push(item);
        }
        assert_eq!(seq.len(), FIXED_PLACES);
    }
}

/// A full array table still takes a value under a key it holds.
#[test]
fn a_full_array_table_still_takes_a_known_key() {
    let mut table = fixed::Table::<_, _>::new();
    for key in 0..FIXED_PLACES {
        table.insert(key, key);
    }
    assert_eq!(table.insert(0, 7), Some(0));
    assert_eq!(table.get(&0), Some(&7));
}

/// A fork of each container, in either form, answers as its original and
/// is changed apart from it.
#[test]
fn forks_of_the_containers_are_their_own() {
    let mut seq = grown::Seq::<_>::with_capacity(16);
    seq.push(vec![1u8]);
    let mut fork = seq.fork();
    assert_eq!(fork.capacity(), seq.capacity());
    fork.get_mut(0).unwrap().push(2);
    assert_eq!(seq.get(0), Some(&vec![1]));

    let mut seq = fixed::Seq::<_>::new();
    seq.push(vec![1u8]);
    let mut fork = seq.fork();
    fork.get_mut(0).unwrap().push(2);
    assert_eq!(seq.get(0), Some(&vec![1]));

    let mut queue = grown::Fifo::<_>::new();
    queue.push_back(1u8);
    let mut fork = queue.fork();
    fork.push_back(2);
    assert!(queue.iter().eq([1].iter()));
    let mut queue = fixed::Fifo::<_>::new();
    queue.push_back(1u8);
    queue.pop_front();
    queue.push_back(3);
    let mut fork = queue.fork();
    assert!(fork.iter().eq(queue.iter()));
    fork.push_back(4);
    assert!(queue.iter().eq([3].iter()));

    let mut table = grown::Table::<_, _>::new();
    table.insert(1u8, String::from("a"));
    let mut fork = table.fork();
    fork.get_mut(&1).unwrap().push('b');
    assert_eq!(table.get(&1).map(String::as_str), Some("a"));
    let mut table = fixed::Table::<_, _>::new();
    table.insert(1u8, String::from("a"));
    let mut fork = table.fork();
    fork.get_mut(&1).unwrap().push('b');
    assert_eq!(table.get(&1).map(String::as_str), Some("a"));
}

/// The audit finds the charges each container holds, in either form.
#[test]
fn the_audit_finds_what_the_containers_hold() {
    let budget = Budget::new(1000);
    let charge = |bytes| -> Charge { budget.charge(bytes).unwrap() };

    let mut seq = grown::Seq::<_>::new();
    seq.push(charge(1));
    let mut fixed_seq = fixed::Seq::<_>::new();
    fixed_seq.push(charge(2));
    let mut queue = grown::Fifo::<_>::new();
    queue.push_back(charge(4));
    let mut fixed_queue = fixed::Fifo::<_>::new();
    fixed_queue.push_back(charge(8));
    let mut table = grown::Table::<_, _>::new();
    table.insert(0u8, charge(16));
    let mut fixed_table = fixed::Table::<_, _>::new();
    fixed_table.insert(0u8, charge(32));

    let mut held = Held::new();
    seq.audit(&mut held);
    fixed_seq.audit(&mut held);
    queue.audit(&mut held);
    fixed_queue.audit(&mut held);
    table.audit(&mut held);
    fixed_table.audit(&mut held);
    assert_eq!(held.accounts_for(&budget), Ok(()));
    assert!(held.of(&budget) > 0);
}
