use std::collections::BTreeSet;

use super::{Arena, Id};
use crate::{Audit, Budget, Charge, Fork, Held};

/// Removing values frees their slots, and new values take the free slot
/// with the lowest index first, whatever order the slots were freed in.
#[test]
fn free_slots_are_reused_lowest_index_first() {
    let mut arena = Arena::new();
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
        let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
    let first = arena.insert(1u8);
    arena.remove(first);
    // Bring the slot to its last generation, as 2^32 - 1 reuses would.
    arena.slots[first.index as usize].generation = u32::MAX;
    arena.free.clear();
    arena.free.push(first.index);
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
    let mut arena = Arena::new();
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
    let mut arena = Arena::new();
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
    let mut arena: Arena<Charge> = Arena::new();
    let a = arena.insert(budget.charge(10).unwrap());
    arena.insert(budget.charge(20).unwrap());
    drop(arena.remove(a));
    let mut held = Held::new();
    arena.audit(&mut held);
    a.audit(&mut held);
    assert_eq!(held.of(&budget), 20);
    assert_eq!(held.accounts_for(&budget), Ok(()));
}
