//! Each array form against the standard form it stands in for: every
//! sequence of a bounded number of calls gives the same answers from both,
//! while the array form has room.

use super::{FIXED_PLACES, fixed, grown};
use crate::{Audit, Budget, Charge, Fork, Held};

/// Calls `run` with every sequence of `steps` numbers below `kinds`.
fn every_sequence(kinds: u32, steps: u32, mut run: impl FnMut(&[u32])) -> u32 {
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

/// Every sequence of six calls (push, pop, insert in the middle, insert at
/// the front, change the middle item) gives the same answers from both
/// sequences: what each call returns, and after it the length, every
/// index, the items in order, and, while the items are in order, where
/// each value would go.
#[test]
fn the_array_sequence_answers_as_a_vec_does() {
    let runs = every_sequence(5, 6, |calls| {
        let mut std = grown::Seq::new();
        let mut fixed = fixed::Seq::new();
        for (step, &call) in calls.iter().enumerate() {
            let value = step as u32 * 10;
            let room = std.len() < FIXED_PLACES;
            match call {
                0 if room => {
                    std.push(value);
                    fixed.push(value);
                }
                1 => assert_eq!(std.pop(), fixed.pop()),
                2 if room => {
                    std.insert(std.len() / 2, value);
                    fixed.insert(fixed.len() / 2, value);
                }
                3 if room => {
                    std.insert(0, value);
                    fixed.insert(0, value);
                }
                4 => {
                    let middle = std.len() / 2;
                    if let Some(item) = std.get_mut(middle) {
                        *item += 1;
                    }
                    if let Some(item) = fixed.get_mut(middle) {
                        *item += 1;
                    }
                }
                _ => {}
            }
            assert_eq!(std.len(), fixed.len());
            assert_eq!(std.is_empty(), fixed.is_empty());
            for index in 0..=FIXED_PLACES {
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
    assert_eq!(runs, 5u32.pow(6));
}

/// Every sequence of ten calls of push and pop gives the same answers from
/// both queues: what each call returns, and after it the length, the
/// front and the items in order. Ten calls take the array's ring past its
/// end and round again.
#[test]
fn the_array_queue_answers_as_a_vec_deque_does() {
    let runs = every_sequence(2, 10, |calls| {
        let mut std = grown::Fifo::new();
        let mut fixed = fixed::Fifo::new();
        for (step, &call) in calls.iter().enumerate() {
            match call {
                0 if std.len() < FIXED_PLACES => {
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
    assert_eq!(runs, 2u32.pow(10));
}

/// Every sequence of five calls (an insert under each of six keys, a
/// remove of a key that may be there and of one that never is, taking
/// the first entry, and changing the first entry's value) gives the same
/// answers from both tables: what each call returns, and after it the
/// length, the value under every key, the first entry and the entries in
/// key order.
#[test]
fn the_array_table_answers_as_a_btree_map_does() {
    const KEYS: u32 = 6;
    let runs = every_sequence(10, 5, |calls| {
        let mut std = grown::Table::new();
        let mut fixed = fixed::Table::new();
        for (step, &call) in calls.iter().enumerate() {
            let value = step as u32 * 10;
            match call {
                key @ 0..KEYS => {
                    if std.get(&key).is_some() || std.len() < FIXED_PLACES {
                        assert_eq!(std.insert(key, value), fixed.insert(key, value));
                    }
                }
                6 => assert_eq!(std.remove(&2), fixed.remove(&2)),
                7 => assert_eq!(std.remove(&99), fixed.remove(&99)),
                8 => assert_eq!(std.pop_first(), fixed.pop_first()),
                _ => {
                    let first = std.first().map(|(key, _)| *key);
                    if let Some(key) = first {
                        *std.get_mut(&key).unwrap() += 1;
                        *fixed.get_mut(&key).unwrap() += 1;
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
    });
    assert_eq!(runs, 10u32.pow(5));
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_sequence_refuses_one_more() {
    let mut seq = fixed::Seq::new();
    for item in 0..=FIXED_PLACES {
        seq.push(item);
    }
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_queue_refuses_one_more() {
    let mut queue = fixed::Fifo::new();
    for item in 0..=FIXED_PLACES {
        queue.push_back(item);
    }
}

#[test]
#[should_panic(expected = "full")]
fn a_full_array_table_refuses_a_new_key() {
    let mut table = fixed::Table::new();
    for key in 0..=FIXED_PLACES {
        table.insert(key, ());
    }
}

/// The array sequence's room is its places, whatever room was asked for,
/// and it takes that many items.
#[test]
fn the_array_sequence_holds_its_places_whatever_was_asked() {
    for asked in [0, 1, FIXED_PLACES + 3] {
        let mut seq = fixed::Seq::with_capacity(asked);
        for item in 0..seq.capacity() {
            seq.push(item);
        }
        assert_eq!(seq.len(), FIXED_PLACES);
    }
}

/// A full array table still takes a value under a key it holds.
#[test]
fn a_full_array_table_still_takes_a_known_key() {
    let mut table = fixed::Table::new();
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
    let mut seq = grown::Seq::with_capacity(16);
    seq.push(vec![1u8]);
    let mut fork = seq.fork();
    assert_eq!(fork.capacity(), seq.capacity());
    fork.get_mut(0).unwrap().push(2);
    assert_eq!(seq.get(0), Some(&vec![1]));

    let mut seq = fixed::Seq::new();
    seq.push(vec![1u8]);
    let mut fork = seq.fork();
    fork.get_mut(0).unwrap().push(2);
    assert_eq!(seq.get(0), Some(&vec![1]));

    let mut queue = grown::Fifo::new();
    queue.push_back(1u8);
    let mut fork = queue.fork();
    fork.push_back(2);
    assert!(queue.iter().eq([1].iter()));
    let mut queue = fixed::Fifo::new();
    queue.push_back(1u8);
    queue.pop_front();
    queue.push_back(3);
    let mut fork = queue.fork();
    assert!(fork.iter().eq(queue.iter()));
    fork.push_back(4);
    assert!(queue.iter().eq([3].iter()));

    let mut table = grown::Table::new();
    table.insert(1u8, String::from("a"));
    let mut fork = table.fork();
    fork.get_mut(&1).unwrap().push('b');
    assert_eq!(table.get(&1).map(String::as_str), Some("a"));
    let mut table = fixed::Table::new();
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

    let mut seq = grown::Seq::new();
    seq.push(charge(1));
    let mut fixed_seq = fixed::Seq::new();
    fixed_seq.push(charge(2));
    let mut queue = grown::Fifo::new();
    queue.push_back(charge(4));
    let mut fixed_queue = fixed::Fifo::new();
    fixed_queue.push_back(charge(8));
    let mut table = grown::Table::new();
    table.insert(0u8, charge(16));
    let mut fixed_table = fixed::Table::new();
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
