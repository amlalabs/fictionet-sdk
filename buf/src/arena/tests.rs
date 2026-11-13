use std::collections::BTreeSet;

use super::{Arena, Id};
use crate::{Audit, Budget, Charge, Fork, Held};

/// Removing values frees their slots, and new values take the free slot
/// with the lowest index first, whatever order the slots were freed in.
#[test]
fn free_slots_are_reused_lowest_index_first() {
    let mut arena = Arena::<_>::new();
    let ids: Vec<Id<u32>> = (0..6).map(|n| arena.insert(n)).collect();
    for &i in &[4, 1, 3] {
        assert_eq!(arena.remove(ids[i]), Some(i as u32));
    }
    let reused: Vec<Id<u32>> = (10..14).map(|n| arena.insert(n)).collect();
    let indices: Vec<u32> = reused.iter().map(|id| id.index).collect();
    assert_eq!(indices, [1, 3, 4, 6]);
    // A reused slot names its new value with a new generation.
    assert_ne!(reused[0], ids[1]);
    assert_eq!(arena.get(reused[0]), Some(&10));
}

/// Two arenas given the same calls give the same ids.
#[test]
fn the_same_calls_give_the_same_ids() {
    fn run() -> Vec<Id<u32>> {
        let mut arena = Arena::<_>::new();
        let mut ids = Vec::new();
        for n in 0..40u32 {
            if n % 3 == 2 {
                let gone = ids[(n as usize * 7) % ids.len()];
                arena.remove(gone);
            }
            ids.push(arena.insert(n));
        }
        ids
    }
    assert_eq!(run(), run());
}

/// After a value is removed, its id resolves to nothing: not to the value,
/// and not to the next value put in its slot. `get_mut` and `remove`
/// through it change nothing.
#[test]
fn a_stale_id_resolves_to_nothing() {
    let mut arena = Arena::<_>::new();
    let old = arena.insert(String::from("old"));
    assert_eq!(arena.remove(old).as_deref(), Some("old"));
    assert_eq!(arena.get(old), None);
    assert_eq!(arena.remove(old), None);

    let new = arena.insert(String::from("new"));
    assert_eq!(new.index, old.index);
    assert_eq!(arena.get(old), None);
    assert_eq!(arena.get_mut(old), None);
    assert_eq!(arena.remove(old), None);
    assert_eq!(arena.get(new).map(String::as_str), Some("new"));
    assert_eq!(arena.len(), 1);
}

/// An id that was never given out, for a slot past the end or a
/// generation a slot has not reached, resolves to nothing.
#[test]
fn an_id_never_given_out_resolves_to_nothing() {
    let mut arena = Arena::<_>::new();
    let id = arena.insert(1u8);
    let past_the_end = Id::<u8>::new(5, 0);
    let ahead = Id::<u8>::new(id.index, id.generation + 1);
    for forged in [past_the_end, ahead] {
        assert_eq!(arena.get(forged), None);
        assert_eq!(arena.get_mut(forged), None);
        assert_eq!(arena.remove(forged), None);
    }
    assert_eq!(arena.get(id), Some(&1));
    assert_eq!(arena.len(), 1);
}

/// `get_mut` changes the value its id names, and only that one.
#[test]
fn get_mut_changes_the_value_its_id_names() {
    let mut arena = Arena::<_>::new();
    let a = arena.insert(vec![1u8]);
    let b = arena.insert(vec![2u8]);
    arena.get_mut(a).unwrap().push(9);
    assert_eq!(arena.get(a), Some(&vec![1, 9]));
    assert_eq!(arena.get(b), Some(&vec![2]));
}

/// `iter` goes in index order and gives each value with the id that
/// resolves to it.
#[test]
fn iteration_is_in_index_order_with_each_values_id() {
    let mut arena = Arena::<_>::new();
    let ids: Vec<Id<char>> = "abcde".chars().map(|c| arena.insert(c)).collect();
    arena.remove(ids[1]);
    arena.remove(ids[3]);
    let z = arena.insert('z');
    let seen: Vec<(Id<char>, char)> = arena.iter().map(|(id, c)| (id, *c)).collect();
    let indices: Vec<u32> = seen.iter().map(|(id, _)| id.index).collect();
    assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
    let values: String = seen.iter().map(|(_, c)| c).collect();
    assert_eq!(values, "azce");
    for (id, c) in &seen {
        assert_eq!(arena.get(*id), Some(c));
    }
    assert!(seen.contains(&(z, 'z')));
}

/// The count of values goes up with each insert and down with each
/// remove that took something, and a remove through a stale id leaves it.
#[test]
fn the_live_count_follows_inserts_and_removes() {
    let mut arena = Arena::<_>::new();
    assert!(arena.is_empty());
    let a = arena.insert(());
    let b = arena.insert(());
    assert_eq!(arena.len(), 2);
    arena.remove(a);
    assert_eq!(arena.len(), 1);
    arena.remove(a);
    assert_eq!(arena.len(), 1);
    arena.remove(b);
    assert!(arena.is_empty());
    assert_eq!(arena.iter().count(), 0);
}

/// A slot whose generation has run out is not used again: the next value
/// goes to a new slot, so the last id the slot gave never resolves again.
#[test]
fn a_slot_whose_generations_ran_out_is_not_reused() {
    let mut arena = Arena::<_>::new();
    let first = arena.insert(1u8);
    arena.remove(first);
    // Bring the freed slot to its last generation, as 2^32 - 1 reuses
    // would.
    arena
        .slots
        .get_mut(first.index as usize)
        .unwrap()
        .generation = u32::MAX;
    let last = arena.insert(2u8);
    assert_eq!((last.index, last.generation), (first.index, u32::MAX));
    assert_eq!(arena.remove(last), Some(2));
    let next = arena.insert(3u8);
    assert_ne!(next.index, last.index);
    assert_eq!(arena.get(last), None);
    assert_eq!(arena.get(next), Some(&3));
}

/// Ids are Copy, Eq, Ord, Hash and Debug for any `T`, even one that is
/// none of these.
#[test]
fn ids_are_plain_data_for_any_type() {
    struct Opaque;
    let mut arena = Arena::<_>::new();
    let a = arena.insert(Opaque);
    let b = arena.insert(Opaque);
    let copy = a;
    assert_eq!(a, copy);
    assert!(a < b);
    let set: BTreeSet<Id<Opaque>> = [b, a, copy].into_iter().collect();
    assert_eq!(set.len(), 2);
    let hashed: std::collections::HashSet<Id<Opaque>> = [a, b, copy].into_iter().collect();
    assert_eq!(hashed.len(), 2);
    assert_eq!(format!("{a:?}"), format!("{copy:?}"));
    assert_ne!(format!("{a:?}"), format!("{b:?}"));
}

/// A forked arena resolves every id as the original does, to a value of
/// its own, and gives its next value the id the original would.
#[test]
fn a_forked_arena_resolves_the_same_ids_to_its_own_values() {
    let mut arena = Arena::<_>::new();
    let a = arena.insert(vec![1u8]);
    let b = arena.insert(vec![2u8]);
    let c = arena.insert(vec![3u8]);
    arena.remove(b);
    let mut fork = arena.fork();
    assert_eq!(fork.get(a), arena.get(a));
    assert_eq!(fork.get(b), None);
    assert_eq!(fork.len(), arena.len());

    fork.get_mut(a).unwrap().push(7);
    arena.get_mut(c).unwrap().push(8);
    assert_eq!(arena.get(a), Some(&vec![1]));
    assert_eq!(fork.get(a), Some(&vec![1, 7]));
    assert_eq!(fork.get(c), Some(&vec![3]));

    assert_eq!(fork.insert(vec![]), arena.insert(vec![]));
    fork.remove(a);
    assert_eq!(arena.get(a), Some(&vec![1]));
}

/// An arena holds what its values hold, and an id holds nothing.
#[test]
fn an_arena_holds_what_its_values_hold() {
    let budget = Budget::new(100);
    let mut arena: Arena<Charge> = Arena::<_>::new();
    let a = arena.insert(budget.charge(10).unwrap());
    arena.insert(budget.charge(20).unwrap());
    drop(arena.remove(a));
    let mut held = Held::new();
    arena.audit(&mut held);
    a.audit(&mut held);
    assert_eq!(held.of(&budget), 20);
    assert_eq!(held.accounts_for(&budget), Ok(()));
}

/// A small deterministic stream of choices, so a failing order repeats.
struct Choices(u64);

impl Choices {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// In long mixed runs of inserts and removes, every insert takes the
/// lowest slot that is free at that moment, whatever order the slots were
/// freed in.
#[test]
fn the_lowest_free_slot_comes_out_first_in_any_order() {
    for seed in 1..=32u64 {
        let mut choose = Choices(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut arena = Arena::<_>::new();
        let mut live: Vec<Id<u32>> = Vec::new();
        let mut free: BTreeSet<u32> = BTreeSet::new();
        let mut slots = 0u32;
        for step in 0..2_000u32 {
            if live.is_empty() || choose.below(5) < 2 {
                let id = arena.insert(step);
                let expected = free.pop_first().unwrap_or_else(|| {
                    slots += 1;
                    slots - 1
                });
                assert_eq!(id.index, expected, "seed {seed}, step {step}");
                live.push(id);
            } else {
                let id = live.swap_remove(choose.below(live.len()));
                assert!(arena.remove(id).is_some());
                free.insert(id.index);
            }
        }
    }
}

/// An arena made with room for some values takes that many without
/// allocating again.
#[test]
fn an_arena_with_room_takes_that_many_without_growing() {
    let mut arena = Arena::<_>::with_capacity(10);
    let room = arena.slots.capacity();
    assert!(room >= 10);
    for n in 0..room {
        arena.insert(n);
    }
    assert_eq!(arena.slots.capacity(), room);
    assert_eq!(arena.len(), room);
}

/// Ids of one slot order by generation: a later value in a slot has a
/// greater id than an earlier one.
#[test]
fn ids_of_one_slot_order_by_generation() {
    let mut arena = Arena::<_>::new();
    let first = arena.insert('a');
    arena.remove(first);
    let second = arena.insert('b');
    arena.remove(second);
    let third = arena.insert('c');
    assert_eq!((first.index, second.index), (third.index, third.index));
    assert!(first < second && second < third);
}

/// A forked arena has the room its original has, in its slots and its
/// free list, and the same calls make the two allocate again at the same
/// calls.
#[test]
fn a_forked_arena_keeps_its_room_and_grows_when_it_would() {
    let mut arena = Arena::<_>::with_capacity(16);
    let ids: Vec<Id<u32>> = (0..12).map(|n| arena.insert(n)).collect();
    for &i in &[3, 7, 1, 9, 5] {
        arena.remove(ids[i]);
    }
    let mut fork = arena.fork();
    assert_eq!(fork.slots.capacity(), arena.slots.capacity());
    assert_eq!(fork.free.capacity(), arena.free.capacity());

    fn grow(arena: &mut Arena<u32>, steps: u32) -> Vec<(bool, bool)> {
        let mut seen = Vec::new();
        let mut kept = Vec::new();
        for step in 0..steps {
            let before = (arena.slots.capacity(), arena.free.capacity());
            if step % 4 == 3 {
                if let Some(id) = kept.pop() {
                    arena.remove(id);
                }
            } else {
                kept.push(arena.insert(step));
            }
            let after = (arena.slots.capacity(), arena.free.capacity());
            seen.push((after.0 != before.0, after.1 != before.1));
        }
        seen
    }
    let straight = grow(&mut arena, 200);
    assert!(straight.iter().any(|&(slots, _)| slots));
    assert_eq!(grow(&mut fork, 200), straight);
}
