//! Kani proofs over `Arena`. Compiled only under `cargo kani -p
//! fictionet-buf`, as a child module of `buf/src/arena.rs`, so every
//! harness calls the production arena through its API and can read its
//! slots to check what the API says about them.
//!
//! Each harness runs every sequence of up to `STEPS` calls. A call is an
//! insert, a remove of a value that is in the arena, or a remove through
//! an id that resolves to nothing: one whose value was removed, or one the
//! arena never gave out. Which value is removed, and which id is tried,
//! are symbolic. The value put in at the `n`th insert is `n`, so a value
//! says which insert put it there.
//!
//! The kinds of call are run in every order, one order after another,
//! and the choices inside them are left to the solver. That keeps the
//! length of every vector in a run fixed: an earlier version chose the
//! kind of each call symbolically, the lengths of the arena's vectors
//! became symbolic, and the solver ran out of memory at its 12 GiB cap
//! on their growth, as the layer proofs over `Slots` did. Three calls are
//! enough for a slot to be freed and reused, which is what the generation
//! guards. Four calls, 81 orders in one formula, also ran out of memory.
//!
//! The claims are checked after the last call. A get changes nothing, and
//! neither does a remove through an id that resolves to nothing, so the
//! orders that end in such calls cover the states fewer calls reach, and
//! gets need no turn of their own.

use super::*;

/// How many calls a run makes.
const STEPS: usize = 3;

/// The kinds of call: an insert, a remove of a value that is here, and a
/// remove through an id that resolves to nothing.
const KINDS: usize = 3;

/// An arena and what its callers know: the id each insert returned, by
/// the value it put in, and whether that value has been taken out.
struct Run {
    arena: Arena<u32>,
    given: [Id<u32>; STEPS],
    gone: [bool; STEPS],
    inserts: usize,
    removes: usize,
}

impl Run {
    /// Runs the calls of order `order`, the kind of the `n`th call being
    /// its `n`th digit in base `KINDS`. `None` if the order removes a
    /// value when none is here.
    fn of(order: usize) -> Option<Run> {
        let mut run = Run {
            arena: Arena::with_capacity(STEPS),
            given: [Id::new(0, 0); STEPS],
            gone: [false; STEPS],
            inserts: 0,
            removes: 0,
        };
        let mut digits = order;
        for _ in 0..STEPS {
            match digits % KINDS {
                0 => {
                    let value = run.inserts as u32;
                    run.given[run.inserts] = run.arena.insert(value);
                    run.inserts += 1;
                }
                1 => {
                    if run.inserts == run.removes {
                        return None;
                    }
                    let value = run.any_kept();
                    assert_eq!(run.arena.remove(run.given[value]), Some(value as u32));
                    run.gone[value] = true;
                    run.removes += 1;
                }
                _ => {
                    let id = run.any_id();
                    kani::assume(run.arena.get(id).is_none());
                    assert!(run.arena.remove(id).is_none());
                }
            }
            digits /= KINDS;
        }
        Some(run)
    }

    /// A value put in and not taken out, by the insert that put it in.
    fn any_kept(&self) -> usize {
        let value: usize = kani::any();
        kani::assume(value < self.inserts && !self.gone[value]);
        value
    }

    /// An id the arena gave out, or one it did not. A run makes at most
    /// `STEPS` slots, and every index past the last slot resolves to
    /// nothing in the same way, so an id that was not given out has any
    /// index up to `STEPS` and any generation.
    fn any_id(&self) -> Id<u32> {
        if self.inserts > 0 && kani::any() {
            let pick: usize = kani::any();
            kani::assume(pick < self.inserts);
            self.given[pick]
        } else {
            let index: u32 = kani::any();
            kani::assume(index as usize <= STEPS);
            Id::new(index, kani::any())
        }
    }
}

/// How many orders of `STEPS` calls there are: `KINDS` to the `STEPS`.
const ORDERS: usize = KINDS.pow(STEPS as u32);

/// Once a value is removed, the id it was given resolves to nothing:
/// `get`, `get_mut` and `remove` through it all find nothing, whatever
/// calls came after, including inserts that reuse its slot.
///
/// Control: without the generation bump in `remove`, the next insert into
/// the slot makes the old id resolve to the new value, and the first
/// assertion fails.
#[kani::proof]
#[kani::unwind(28)]
fn a_removed_id_never_resolves() {
    for order in 0..ORDERS {
        let Some(mut run) = Run::of(order) else {
            continue;
        };
        if run.removes == 0 {
            continue;
        }
        let removed: usize = kani::any();
        kani::assume(removed < run.inserts && run.gone[removed]);
        let id = run.given[removed];
        let reused = run.arena.slots[id.index as usize].value.is_some();
        kani::cover!(reused, "a removed id's slot holds a later value");
        assert!(run.arena.get(id).is_none(), "a removed id resolved");
        assert!(run.arena.get_mut(id).is_none());
        assert!(run.arena.remove(id).is_none());
    }
}

/// An id, given out or not, resolves only to the value whose insert
/// returned that very id, and only while it is in the arena; and each
/// value in the arena is reached by its own id.
#[kani::proof]
#[kani::unwind(28)]
fn an_id_never_resolves_to_another_values_slot() {
    for order in 0..ORDERS {
        let Some(mut run) = Run::of(order) else {
            continue;
        };
        let id = run.any_id();
        if let Some(&value) = run.arena.get(id) {
            assert_eq!(run.given[value as usize], id);
            assert!(!run.gone[value as usize]);
        }
        if let Some(&mut value) = run.arena.get_mut(id) {
            assert_eq!(run.given[value as usize], id);
        }
        if run.inserts > run.removes {
            let kept = run.any_kept();
            assert_eq!(run.arena.get(run.given[kept]), Some(&(kept as u32)));
        }
    }
}

/// The arena's count of values is the number of slots that hold one, and
/// the number of values put in and not taken out.
#[kani::proof]
#[kani::unwind(28)]
fn live_matches_the_slots_in_use() {
    for order in 0..ORDERS {
        let Some(run) = Run::of(order) else {
            continue;
        };
        let in_use = run
            .arena
            .slots
            .iter()
            .filter(|slot| slot.value.is_some())
            .count();
        assert_eq!(run.arena.live as usize, in_use);
        assert_eq!(run.arena.len(), run.inserts - run.removes);
    }
}
