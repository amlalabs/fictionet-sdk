//! Typed ids into arenas: how one part of a world names another without
//! holding it.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use crate::{Audit, FIXED_PLACES, Fork, Held, Seq};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;

/// The covariant marker owns no value and imposes no thread-safety bounds.
/// Its function pointer type is opaque to Verus.
#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external_body)]
#[cfg_attr(
    all(verus_keep_ghost, verus_arena),
    verifier::accept_recursive_types(T)
)]
struct IdType<T>(PhantomData<fn() -> T>);

impl<T> Clone for IdType<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for IdType<T> {}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<T> IdType<T> {
    /// Constructs only the zero-sized marker, with no identifier semantics.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external_body)]
    const fn new() -> Self {
        IdType(PhantomData)
    }
}

/// The name of a value in an [`Arena`]: the slot it sits in, and which of
/// the values that slot has held.
///
/// An id is plain data. It is `Copy` whatever `T` is, and it holds nothing
/// of the value it names, so a part can keep ids of values another part
/// owns. Once the value is removed the id resolves to nothing, even after
/// the slot holds another value.
///
/// Ids order by slot and then by generation, the order an arena iterates
/// in.
#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
pub struct Id<T> {
    index: u32,
    generation: u32,
    _of: IdType<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<T> Id<T> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.index == index, result.generation == generation
    ))]
    const fn new(index: u32, generation: u32) -> Id<T> {
        Id {
            index,
            generation,
            _of: IdType::new(),
        }
    }

    /// The slot the id names. Ids of values that sat in the same slot,
    /// one after another, have the same index, and an arena's slots are
    /// numbered from zero with no gaps, so a value kept beside an arena
    /// can sit at its id's index in a sequence.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == self.slot_index()
    ))]
    pub const fn index(self) -> usize {
        self.index as usize
    }

    /// Which of the values its slot has held the id names: the slot's
    /// generation when the value was put in.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == self.slot_generation()
    ))]
    pub const fn generation(self) -> u32 {
        self.generation
    }

    /// The id of the same slot at `generation`. For a checker that
    /// renumbers the generations in a state it keys, through
    /// [`Arena::renumber`]; an id made this way names whatever the slot
    /// holds at that generation, which is no value an arena gave it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.slot_index() == self.slot_index(), result.slot_generation() == generation
    ))]
    pub const fn renumbered(self, generation: u32) -> Id<T> {
        Id::new(self.index, generation)
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Id<T> {
        *self
    }
}

impl<T> Copy for Id<T> {}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<T> PartialEq for Id<T> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == (self.slot_index() == other.slot_index()
            && self.slot_generation() == other.slot_generation())
    ))]
    fn eq(&self, other: &Id<T>) -> bool {
        (self.index, self.generation) == (other.index, other.generation)
    }
}

impl<T> Eq for Id<T> {}

impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Id<T>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Id<T>) -> Ordering {
        (self.index, self.generation).cmp(&(other.index, other.generation))
    }
}

impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state);
        self.generation.hash(state);
    }
}

impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id")
            .field("index", &self.index)
            .field("generation", &self.generation)
            .finish()
    }
}

/// An id forks to itself: it names the forked value in the forked arena.
impl<T> Fork for Id<T> {
    fn fork(&self) -> Id<T> {
        *self
    }
}

/// An id holds nothing of what it names.
impl<T> Audit for Id<T> {
    fn audit(&self, _: &mut Held) {}
}

/// Values reached by [`Id`]s: a list of slots, each holding a value or
/// free, with a generation that moves on every time its value is removed.
///
/// Everything an arena does follows from its calls alone, so two runs
/// that make the same calls get the same ids. A new value takes the free
/// slot with the lowest index, or a new slot after the last one when none
/// is free. [`iter`](Self::iter) goes in index order.
///
/// To reuse the lowest index first, the free indices are kept sorted,
/// highest first, so `insert` takes the lowest from the end at no extra
/// cost. `remove` finds its index's place by binary search and moves the
/// free indices lower than it up by one place, so it costs one move for
/// each free slot with a lower index.
///
/// A slot whose generation has reached `u32::MAX` is not used again once
/// its value is removed: a generation never repeats, so an id taken from
/// a slot never resolves again after its value has gone.
///
/// The slots and the free list are [`Seq`]s of proof size `N`, so under
/// Kani an arena holds at most `N` slots, [`FIXED_PLACES`] unless its
/// declaration says otherwise, and panics past that.
///
/// Two arenas are equal when they hold the same values in the same slots,
/// at the same generations, with the same free slots in the same order.
/// Equal arenas answer every call the same way, which is what lets a
/// search over arenas tell two states apart.
#[derive(PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
pub struct Arena<T, const N: usize = FIXED_PLACES> {
    slots: Seq<Slot<T>, N>,
    free: Seq<u32, N>,
    live: u32,
}

/// One place in an arena: the value it holds, if any, and the generation
/// of the id that names it.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
struct Slot<T> {
    generation: u32,
    value: Option<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
struct ArenaIter<'a, T, const N: usize> {
    arena: &'a Arena<T, N>,
    at: usize,
    marker: IdType<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<'a, T, const N: usize> Iterator for ArenaIter<'a, T, N> {
    type Item = (Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(
            invariant
                self.arena == old(self).arena,
                self.marker == old(self).marker,
                self.at >= old(self).at,
                old(self).at <= self.arena.slots@.len() ==> self.at <= self.arena.slots@.len(),
                entries(self.arena.slots@.as_ref(), self.at as int, self.marker)
                    == entries(old(self).arena.slots@.as_ref(), old(self).at as int, old(self).marker),
            decreases self.arena.slots@.len() - self.at
        ))]
        while self.at < self.arena.slots.len() {
            let index = self.at;
            let slot = self.arena.slots.get(index).expect("within the slots");
            self.at += 1;
            if let Some(value) = slot.value.as_ref() {
                return Some((
                    Id {
                        index: index as u32,
                        generation: slot.generation,
                        _of: self.marker,
                    },
                    value,
                ));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            if self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX {
                self.arena.entries_valid(self.at as int, self.marker);
            }
        }
        let length = self.arena.slots.len();
        (0, Some(length.saturating_sub(self.at)))
    }
}

#[cfg(all(verus_keep_ghost, verus_arena))]
vstd::prelude::verus! {
    spec fn slot_values<T>(slots: vstd::seq::Seq<Slot<T>>) -> Map<(usize, u32), T>
        decreases slots.len(),
    {
        if slots.len() == 0 { Map::empty() }
        else if slots.last().value.is_some() {
            slot_values(slots.drop_last()).insert(
                ((slots.len() - 1) as usize, slots.last().generation),
                slots.last().value.unwrap())
        } else { slot_values(slots.drop_last()) }
    }

    proof fn slot_values_facts<T>(slots: vstd::seq::Seq<Slot<T>>)
        requires slots.len() <= u32::MAX,
        ensures
            slot_values(slots).len() == slots.filter(|s: Slot<T>| s.value.is_some()).len(),
            forall|key: (usize, u32)| #[trigger] slot_values(slots).contains_key(key)
                <==> key.0 < slots.len() && slots[key.0 as int].generation == key.1
                    && slots[key.0 as int].value.is_some(),
            forall|key: (usize, u32)| #[trigger] slot_values(slots).contains_key(key) ==>
                slot_values(slots)[key] == slots[key.0 as int].value.unwrap(),
        decreases slots.len(),
    {
        broadcast use vstd::set::group_set_lemmas;
        if slots.len() > 0 {
            let prefix = slots.drop_last();
            slot_values_facts(prefix);
            assert(slots =~= prefix.push(slots.last()));
            prefix.lemma_filter_len_push(|s: Slot<T>| s.value.is_some(), slots.last());
        }
    }

    proof fn occupied_projection<T>(slots: vstd::seq::Seq<Slot<T>>)
        ensures slots.filter(|s: Slot<T>| s.value.is_some()).len()
            == slots.map_values(|s: Slot<T>| (s.generation, s.value))
                .filter(|s: (u32, Option<T>)| s.1.is_some()).len(),
        decreases slots.len(),
    {
        if slots.len() > 0 {
            let prefix = slots.drop_last();
            occupied_projection(prefix);
            assert(slots =~= prefix.push(slots.last()));
            prefix.lemma_filter_len_push(|s: Slot<T>| s.value.is_some(), slots.last());
            let projected = prefix.map_values(|s: Slot<T>| (s.generation, s.value));
            projected.lemma_filter_len_push(|s: (u32, Option<T>)| s.1.is_some(),
                (slots.last().generation, slots.last().value));
            assert(slots.map_values(|s: Slot<T>| (s.generation, s.value)) =~=
                projected.push((slots.last().generation, slots.last().value)));
        }
    }

    proof fn slot_value_updated<T>(slots: vstd::seq::Seq<Slot<T>>, at: int, value: T)
        requires 0 <= at < slots.len() <= u32::MAX, slots[at].value.is_some(),
        ensures slot_values(slots.update(at, Slot { generation: slots[at].generation, value: Some(value) }))
            == slot_values(slots).insert((at as usize, slots[at].generation), value),
    {
        let after = slots.update(at, Slot { generation: slots[at].generation, value: Some(value) });
        let expected = slot_values(slots).insert((at as usize, slots[at].generation), value);
        slot_values_facts(slots);
        slot_values_facts(after);
        assert forall|key: (usize, u32)| slot_values(after).contains_key(key) == expected.contains_key(key) by {
            assert(slot_values(slots).contains_key(key) <==> key.0 < slots.len()
                && slots[key.0 as int].generation == key.1 && slots[key.0 as int].value.is_some());
        }
        assert forall|key: (usize, u32)| slot_values(after).contains_key(key) implies slot_values(after)[key] == expected[key] by {
            if key != (at as usize, slots[at].generation) { assert(slot_values(slots).contains_key(key)); }
        }
        assert(slot_values(after) =~= expected);
    }

    spec fn entries<'a, T>(slots: vstd::seq::Seq<&'a Slot<T>>, at: int, marker: IdType<T>)
        -> vstd::seq::Seq<(Id<T>, &'a T)>
        decreases slots.len() - at,
    {
        if at < 0 || at >= slots.len() { vstd::seq::Seq::empty() }
        else if slots[at].value.is_some() {
            seq![(Id { index: at as u32, generation: slots[at].generation, _of: marker },
                &slots[at].value.unwrap())] + entries(slots, at + 1, marker)
        } else { entries(slots, at + 1, marker) }
    }

    impl<'a, T, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for ArenaIter<'a, T, N> {
        closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
            self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX
        }
        closed spec fn remaining(&self) -> vstd::seq::Seq<Self::Item> {
            entries(self.arena.slots@.as_ref(), self.at as int, self.marker)
        }
        closed spec fn produces(&self) -> vstd::seq::Seq<bool> {
            vstd::seq::Seq::new(entries(self.arena.slots@.as_ref(), self.at as int, self.marker).len(), |i: int| true)
        }
        closed spec fn decrease(&self) -> Option<nat> { Some(entries(self.arena.slots@.as_ref(), self.at as int, self.marker).len()) }
        closed spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = entries(self.arena.slots@.as_ref(), self.at as int, self.marker);
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    impl<T> vstd::std_specs::cmp::PartialEqSpecImpl for Id<T> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool {
            self.slot_index() == other.slot_index()
                && self.slot_generation() == other.slot_generation()
        }
    }

    proof fn occupied_update<T>(slots: vstd::seq::Seq<Slot<T>>, at: int, value: Slot<T>)
        requires 0 <= at < slots.len(),
        ensures slots.update(at, value).filter(|s: Slot<T>| s.value.is_some()).len() as int
            == slots.filter(|s: Slot<T>| s.value.is_some()).len() as int
                - (if slots[at].value.is_some() { 1int } else { 0int })
                + (if value.value.is_some() { 1int } else { 0int }),
        decreases slots.len(),
    {
        let pred = |s: Slot<T>| s.value.is_some();
        let prefix = slots.drop_last();
        assert(slots =~= prefix.push(slots.last()));
        prefix.lemma_filter_len_push(pred, slots.last());
        if at == slots.len() - 1 {
            assert(slots.update(at, value) =~= prefix.push(value));
            prefix.lemma_filter_len_push(pred, value);
        } else {
            occupied_update(prefix, at, value);
            assert(slots.update(at, value) =~= prefix.update(at, value).push(slots.last()));
            prefix.update(at, value).lemma_filter_len_push(pred, slots.last());
        }
    }

    impl<T> Id<T> {
        pub closed spec fn slot_index(&self) -> usize { self.index as usize }
        pub closed spec fn slot_generation(&self) -> u32 { self.generation }
    }

    impl<T, const N: usize> Arena<T, N> {
        /// The finite map of all currently live semantic identities.
        pub closed spec fn values(&self) -> Map<(usize, u32), T> {
            slot_values(self.slots@)
        }

        pub proof fn values_facts(&self, id: Id<T>)
            requires self.valid(),
            ensures self.values().len() == self.stored_live(),
                self.resolve(id).is_some() == self.values().contains_key((id.slot_index(), id.slot_generation())),
                self.resolve(id).is_some() ==> self.resolve(id).unwrap()
                    == self.values()[(id.slot_index(), id.slot_generation())],
                self.stored_live() == self.slot_view().filter(|slot: (u32, Option<T>)| slot.1.is_some()).len(),
        {
            slot_values_facts(self.slots@);
            occupied_projection(self.slots@);
        }

        pub proof fn values_slots(&self)
            requires self.valid(),
            ensures self.values().len() == self.stored_live(),
                forall|key: (usize, u32)| #[trigger] self.values().contains_key(key) <==>
                    key.0 < self.slot_view().len() && self.slot_view()[key.0 as int].0 == key.1
                    && self.slot_view()[key.0 as int].1.is_some(),
                forall|key: (usize, u32)| #[trigger] self.values().contains_key(key) ==>
                    self.values()[key] == self.slot_view()[key.0 as int].1.unwrap(),
        {
            slot_values_facts(self.slots@);
        }

        /// Every live map key has an identifier with the same semantic identity.
        pub proof fn values_id(&self, key: (usize, u32))
            requires self.valid(), self.values().contains_key(key),
            ensures exists|id: Id<T>| id.slot_index() == key.0
                && id.slot_generation() == key.1
                && self.resolve(id) == Some(self.values()[key]),
        {
            slot_values_facts(self.slots@);
            let id = Id { index: key.0 as u32, generation: key.1, _of: arbitrary() };
            assert(id.slot_index() == key.0 && id.slot_generation() == key.1
                && self.resolve(id) == Some(self.values()[key]));
        }

        proof fn removal_map(&self, after: Self, id: Id<T>, result: Option<T>)
            requires self.valid(), self.removed(after, id, result),
            ensures after.values() == self.values().remove((id.slot_index(), id.slot_generation())),
        {
            slot_values_facts(self.slots@);
            slot_values_facts(after.slots@);
            let expected = self.values().remove((id.slot_index(), id.slot_generation()));
            assert forall|key: (usize, u32)| after.values().contains_key(key) == expected.contains_key(key) by {
                assert(self.values().contains_key(key) <==> key.0 < self.slots@.len()
                    && self.slots@[key.0 as int].generation == key.1 && self.slots@[key.0 as int].value.is_some());
            }
            assert forall|key: (usize, u32)| after.values().contains_key(key) implies after.values()[key] == expected[key] by {
                assert(self.values().contains_key(key));
            }
            assert(after.values() =~= expected);
        }

        pub open spec fn iteration_from(&self, items: vstd::seq::Seq<(Id<T>, &T)>, at: int) -> bool {
            &&& forall|k: int| 0 <= k < items.len() ==>
                at <= items[k].0.slot_index() < self.slot_view().len()
                && self.resolve(items[k].0) == Some(*items[k].1)
            &&& forall|i: int, j: int| 0 <= i < j < items.len() ==>
                items[i].0.slot_index() < items[j].0.slot_index()
            &&& forall|i: int| at <= i < self.slot_view().len() && self.slot_view()[i].1.is_some() ==>
                exists|k: int| 0 <= k < items.len() && items[k].0.slot_index() == i
        }

        proof fn entries_valid(&self, at: int, marker: IdType<T>)
            requires 0 <= at <= self.slots@.len(), self.slots@.len() <= u32::MAX,
            ensures self.iteration_from(entries(self.slots@.as_ref(), at, marker), at),
                entries(self.slots@.as_ref(), at, marker).len() <= self.slots@.len() - at,
            decreases self.slots@.len() - at,
        {
            if at < self.slots@.len() {
                self.entries_valid(at + 1, marker);
                let items = entries(self.slots@.as_ref(), at, marker);
                let tail = entries(self.slots@.as_ref(), at + 1, marker);
                assert forall|i: int| at <= i < self.slot_view().len()
                    && self.slot_view()[i].1.is_some() implies
                    exists|k: int| 0 <= k < items.len() && items[k].0.slot_index() == i by {
                    if i == at {
                        assert(items[0].0.slot_index() == i);
                    } else {
                        let k = choose|k: int| 0 <= k < tail.len() && tail[k].0.slot_index() == i;
                        if self.slots@[at].value.is_some() {
                            assert(items[k + 1].0.slot_index() == i);
                        } else {
                            assert(items[k].0.slot_index() == i);
                        }
                    }
                }
            }
        }

        /// Slot identity and occupancy are exposed without the storage wrapper.
        pub closed spec fn slot_view(&self) -> vstd::seq::Seq<(u32, Option<T>)> {
            self.slots@.map_values(|s: Slot<T>| (s.generation, s.value))
        }
        pub proof fn resolve_slot(&self, id: Id<T>)
            ensures self.resolve(id) == (if id.slot_index() < self.slot_view().len()
                && self.slot_view()[id.slot_index() as int].0 == id.slot_generation() {
                self.slot_view()[id.slot_index() as int].1
            } else { None }),
        {}
        pub closed spec fn stored_live(&self) -> nat { self.live as nat }
        pub closed spec fn occupied(&self) -> nat {
            self.slots@.filter(|slot: Slot<T>| slot.value.is_some()).len()
        }
        pub closed spec fn empty_storage(&self) -> bool {
            self.slots@.len() == 0 && self.free@.len() == 0 && self.live == 0
        }
        pub closed spec fn generation_at(&self, index: usize) -> Option<u32> {
            if index < self.slots@.len() && self.slots@[index as int].value.is_some() {
                Some(self.slots@[index as int].generation)
            } else { None }
        }
        pub closed spec fn has_room(&self) -> bool {
            self.free@.len() > 0 || self.slots@.len() < u32::MAX
        }
        pub closed spec fn value_updated(&self, after: Self, id: Id<T>, value: T) -> bool {
            &&& after.live == self.live
            &&& after.free@ == self.free@
            &&& after.slots@ == self.slots@.update(id.index as int,
                Slot { generation: id.generation, value: Some(value) })
        }
        pub closed spec fn same_contents(&self, after: Self) -> bool {
            self.live == after.live && self.slots@ =~= after.slots@ && self.free@ =~= after.free@
        }
        pub closed spec fn inserted(&self, after: Self, id: Id<T>, value: T) -> bool {
            &&& after.live as int == self.live as int + 1
            &&& if self.free@.len() > 0 {
                &&& id.index == self.free@.last()
                &&& id.generation == self.slots@[id.index as int].generation
                &&& after.free@ == self.free@.drop_last()
                &&& after.slots@ =~= self.slots@.update(id.index as int,
                    Slot { generation: id.generation, value: Some(value) })
                &&& forall|i: int| 0 <= i < self.free@.len() ==> id.index <= self.free@[i]
            } else {
                &&& id.index == self.slots@.len()
                &&& id.generation == 0
                &&& after.free@ == self.free@
                &&& after.slots@ =~= self.slots@.push(Slot { generation: 0, value: Some(value) })
            }
        }
        pub closed spec fn removed(&self, after: Self, id: Id<T>, result: Option<T>) -> bool {
            &&& result == self.resolve(id)
            &&& forall|i: int, j: int| 0 <= i < j < after.free@.len() ==> after.free@[i] > after.free@[j]
            &&& if result.is_some() {
                &&& after.live as int == self.live as int - 1
                &&& after.slots@ == self.slots@.update(id.index as int,
                    Slot { generation: if id.generation < u32::MAX {
                        (id.generation + 1) as u32
                    } else { id.generation }, value: None })
                &&& if id.generation < u32::MAX {
                    exists|at: int| 0 <= at <= self.free@.len()
                        && after.free@ == self.free@.insert(at, id.index)
                } else { after.free@ == self.free@ }
                &&& after.resolve(id).is_none()
            } else { self.same_contents(after) }
        }

        proof fn removal_valid(&self, after: Self, id: Id<T>, result: Option<T>)
            requires self.valid(), self.removed(after, id, result),
            ensures after.valid(),
        {
            if result.is_some() {
                let replacement = Slot { generation: if id.generation < u32::MAX {
                    (id.generation + 1) as u32
                } else { id.generation }, value: None };
                occupied_update(self.slots@, id.index as int, replacement);
                if id.generation < u32::MAX {
                    let at = choose|at: int| 0 <= at <= self.free@.len()
                        && after.free@ == self.free@.insert(at, id.index);
                    assert(after.free@[at] == id.index);
                    assert forall|i: int| 0 <= i < self.free@.len() implies
                        after.free@.contains(self.free@[i]) by {
                        if i < at { assert(after.free@[i] == self.free@[i]); }
                        else { assert(after.free@[i + 1] == self.free@[i]); }
                    }
                    assert forall|i: int| 0 <= i < after.slots@.len()
                        && after.slots@[i].value.is_none()
                        && after.slots@[i].generation < u32::MAX implies
                        after.free@.contains(i as u32) by {
                        if i != id.index {
                            assert(self.free@.contains(i as u32));
                            let source = choose|source: int| 0 <= source < self.free@.len() && self.free@[source] == i as u32;
                            assert(after.free@.contains(self.free@[source]));
                        }
                    }
                }
            }
        }
        /// Resolution reads only the named slot at the named generation.
        pub closed spec fn resolve(&self, id: Id<T>) -> Option<T> {
            if id.index < self.slots@.len()
                && self.slots@[id.index as int].generation == id.generation {
                self.slots@[id.index as int].value
            } else {
                None
            }
        }

        /// Removal permanently retires this identity until explicit renumbering.
        pub closed spec fn retired(&self, id: Id<T>) -> bool {
            id.index < self.slots@.len() && (
                self.slots@[id.index as int].generation > id.generation
                || self.slots@[id.index as int].generation == id.generation
                    && self.slots@[id.index as int].value.is_none()
                    && !self.free@.contains(id.index))
        }

        pub proof fn retired_does_not_resolve(&self, id: Id<T>)
            requires self.retired(id),
            ensures self.resolve(id).is_none(),
        {}

        /// The stored live count equals the number of occupied slots.
        pub closed spec fn occupancy(&self) -> bool {
            self.live == self.slots@.filter(|slot: Slot<T>| slot.value.is_some()).len()
        }

        /// Free indices are distinct, descending, and name empty slots.
        pub closed spec fn valid(&self) -> bool {
            &&& self.slots@.len() <= u32::MAX
            &&& self.occupancy()
            &&& self.live as int + self.free@.len() <= self.slots@.len()
            &&& forall|i: int| 0 <= i < self.free@.len() ==>
                self.free@[i] < self.slots@.len()
                && self.slots@[self.free@[i] as int].value.is_none()
            &&& forall|i: int, j: int| 0 <= i < j < self.free@.len() ==>
                self.free@[i] > self.free@[j]
            &&& forall|i: int| 0 <= i < self.slots@.len()
                && self.slots@[i].value.is_none()
                && self.slots@[i].generation < u32::MAX ==>
                self.free@.contains(i as u32)
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<T, const N: usize> Arena<T, N> {
    /// An arena with nothing in it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.empty_storage(), result.valid(), result.has_room(),
            result.stored_live() == 0, result.slot_view().len() == 0
    ))]
    pub const fn new() -> Arena<T, N> {
        Arena {
            slots: Seq::new(),
            free: Seq::new(),
            live: 0,
        }
    }

    /// An arena with nothing in it and room for `capacity` values before
    /// it allocates again.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.empty_storage(), result.valid(), result.has_room(),
            result.stored_live() == 0, result.slot_view().len() == 0
    ))]
    pub fn with_capacity(capacity: usize) -> Arena<T, N> {
        Arena {
            slots: Seq::with_capacity(capacity),
            free: Seq::with_capacity(capacity),
            live: 0,
        }
    }

    /// Puts `value` in the free slot with the lowest index, or in a new
    /// slot, and returns its id.
    ///
    /// # Panics
    ///
    /// If every one of the `u32::MAX` slots an arena can have is in use or
    /// used up.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        requires old(self).valid(), old(self).has_room(),
        ensures old(self).inserted(*final(self), result, value), final(self).valid(),
            final(self).values() == old(self).values().insert((result.slot_index(), result.slot_generation()), value),
            final(self).slot_view() =~= (if result.slot_index() < old(self).slot_view().len() {
                old(self).slot_view().update(result.slot_index() as int, (result.slot_generation(), Some(value)))
            } else { old(self).slot_view().push((result.slot_generation(), Some(value))) }),
            final(self).resolve(result) == Some(value),
            final(self).stored_live() == old(self).stored_live() + 1,
            forall|id: Id<T>| old(self).retired(id) ==> final(self).retired(id),
            forall|id: Id<T>| old(self).resolve(id).is_some() ==>
                id.slot_index() != result.slot_index()
                && final(self).resolve(id) == old(self).resolve(id),
            forall|id: Id<T>| id.slot_index() != result.slot_index() ==>
                final(self).resolve(id) == old(self).resolve(id)
    ))]
    pub fn insert(&mut self, value: T) -> Id<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let before = verus_exec_expr!(Ghost(*self));
        let index = match self.free.pop() {
            Some(index) => index,
            None => {
                let length = self.slots.len();
                assert!(
                    length < u32::MAX as usize,
                    "an arena has at most u32::MAX slots"
                );
                let index = length as u32;
                self.slots.push(Slot {
                    generation: 0,
                    value: None,
                });
                index
            }
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            occupied_update(self.slots@, index as int,
                Slot { generation: self.slots@[index as int].generation, value: Some(value) });
            before@.slots@.lemma_filter_len_push(|s: Slot<T>| s.value.is_some(), Slot { generation: 0, value: None });
        }
        let slot = self
            .slots
            .get_mut(index as usize)
            .expect("a free index or a new one names a slot");
        slot.value = Some(value);
        let generation = slot.generation;
        self.live += 1;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            assert(self.slots@.len() <= u32::MAX);
            assert(self.occupancy());
            assert(self.live as int + self.free@.len() <= self.slots@.len());
            assert forall|i: int| 0 <= i < self.free@.len() implies
                self.free@[i] < self.slots@.len()
                && self.slots@[self.free@[i] as int].value.is_none() by {}
            assert forall|i: int| 0 <= i < self.slots@.len()
                && self.slots@[i].value.is_none()
                && self.slots@[i].generation < u32::MAX implies
                self.free@.contains(i as u32) by {
                assert(before@.free@.contains(i as u32));
                let at = choose|at: int| 0 <= at < before@.free@.len() && before@.free@[at] == i as u32;
                assert(self.free@[at] == i as u32);
            }
            slot_values_facts(before@.slots@);
            slot_values_facts(self.slots@);
            assert forall|key: (usize, u32)| self.values().contains_key(key)
                == before@.values().insert((index as usize, generation), value).contains_key(key) by {
                assert(before@.values().contains_key(key) <==> key.0 < before@.slots@.len()
                    && before@.slots@[key.0 as int].generation == key.1 && before@.slots@[key.0 as int].value.is_some());
            }
            assert forall|key: (usize, u32)| self.values().contains_key(key) implies
                self.values()[key] == before@.values().insert((index as usize, generation), value)[key] by {
                if key != (index as usize, generation) { assert(before@.values().contains_key(key)); }
            }
            assert(self.values() =~= before@.values().insert((index as usize, generation), value));
        }
        Id::new(index, generation)
    }

    /// The value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.is_some() == self.resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == self.resolve(id).unwrap()
    ))]
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        let slot = self.slots.get(id.index as usize)?;
        if slot.generation == id.generation {
            slot.value.as_ref()
        } else {
            None
        }
    }

    /// The value `id` names, if it is still here, to change.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.is_some() == old(self).resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == old(self).resolve(id).unwrap()
                && old(self).value_updated(*final(self), id, *final(result.unwrap())),
            result.is_some() ==> final(self).resolve(id) == Some(*final(result.unwrap())),
            result.is_some() ==> final(self).slot_view() =~= old(self).slot_view().update(
                id.slot_index() as int, (id.slot_generation(), Some(*final(result.unwrap())))),
            result.is_none() ==> final(self).slot_view() == old(self).slot_view(),
            old(self).valid() && result.is_some() ==> final(self).values() == old(self).values().insert(
                (id.slot_index(), id.slot_generation()), *final(result.unwrap())),
            result.is_none() ==> final(self).values() == old(self).values(),
            result.is_none() ==> old(self).same_contents(*final(self)),
            old(self).valid() ==> final(self).valid(),
            final(self).stored_live() == old(self).stored_live(),
            forall|other: Id<T>| old(self).retired(other) ==> final(self).retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).resolve(other) == old(self).resolve(other)
    ))]
    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        let slot = self.slots.get(id.index as usize)?;
        if slot.generation != id.generation || slot.value.is_none() {
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            assert forall|after: Self, value: T|
                self.valid() && self.resolve(id).is_some()
                && self.value_updated(after, id, value) implies after.valid() by {
                occupied_update(self.slots@, id.index as int,
                    Slot { generation: id.generation, value: Some(value) });
            }
            if id.index < self.slots@.len() && self.slots@[id.index as int].value.is_some() {
                if self.valid() {
                    assert forall|value: T| slot_values(self.slots@.update(id.index as int,
                        Slot { generation: id.generation, value: Some(value) }))
                        == self.values().insert((id.slot_index(), id.slot_generation()), value) by {
                        slot_value_updated(self.slots@, id.index as int, value);
                    }
                }
                assert forall|value: T|
                    self.slots@.update(id.index as int, Slot { generation: id.generation, value: Some(value) })
                        .filter(|s: Slot<T>| s.value.is_some()).len()
                    == self.slots@.filter(|s: Slot<T>| s.value.is_some()).len() by {
                    occupied_update(self.slots@, id.index as int,
                        Slot { generation: id.generation, value: Some(value) });
                }
            }
        }
        let slot = self
            .slots
            .get_mut(id.index as usize)
            .expect("the live id names a slot");
        slot.value.as_mut()
    }

    /// Takes out the value `id` names, if it is still here. The slot's
    /// generation moves on, so `id` and every copy of it resolve to
    /// nothing from now on, and the slot is free for the next value.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        requires old(self).valid(),
        ensures old(self).removed(*final(self), id, result), final(self).valid(),
            final(self).values() == old(self).values().remove((id.slot_index(), id.slot_generation())),
            final(self).slot_view() =~= (if result.is_some() {
                old(self).slot_view().update(id.slot_index() as int,
                    (if id.slot_generation() < u32::MAX { (id.slot_generation() + 1) as u32 }
                        else { id.slot_generation() }, None))
            } else { old(self).slot_view() }),
            result == old(self).resolve(id), final(self).resolve(id).is_none(),
            result.is_some() ==> final(self).stored_live() + 1 == old(self).stored_live(),
            result.is_none() ==> final(self).stored_live() == old(self).stored_live(),
            result.is_some() ==> final(self).retired(id),
            forall|other: Id<T>| old(self).retired(other) ==> final(self).retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).resolve(other) == old(self).resolve(other)
    ))]
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            slot_values_facts(self.slots@);
            if id.index < self.slots@.len() && self.slots@[id.index as int].value.is_some() {
                self.slots@.lemma_filter_contains(|slot: Slot<T>| slot.value.is_some(), id.index as int);
                occupied_update(self.slots@, id.index as int, Slot {
                    generation: if id.generation < u32::MAX { (id.generation + 1) as u32 } else { id.generation },
                    value: None,
                });
            }
        }
        let slot = self.slots.get_mut(id.index as usize)?;
        if slot.generation != id.generation {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! {
                assert(self.slots@ =~= before@.slots@);
            }
            return None;
        }
        let value = match slot.value.take() {
            Some(value) => value,
            None => {
                #[cfg(all(verus_keep_ghost, verus_arena))]
                proof! {
                    assert(self.slots@ =~= before@.slots@);
                }
                return None;
            }
        };
        self.live -= 1;
        if let Some(next) = slot.generation.checked_add(1) {
            slot.generation = next;
            let mut low = 0;
            let mut high = self.free.len();
            #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(
                invariant low <= high <= self.free@.len(),
                    forall|i: int, j: int| 0 <= i < j < self.free@.len() ==> self.free@[i] > self.free@[j],
                    forall|i: int| 0 <= i < low ==> self.free@[i] > id.index,
                    forall|i: int| high <= i < self.free@.len() ==> self.free@[i] <= id.index,
                decreases high - low
            ))]
            while low < high {
                let middle = low + (high - low) / 2;
                if *self.free.get(middle).expect("within the free list") > id.index {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            self.free.insert(low, id.index);
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            before@.removal_valid(*self, id, Some(value));
            before@.removal_map(*self, id, Some(value));
        }
        Some(value)
    }

    /// Every value here, with its id, in index order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        requires self.valid(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            self.iteration_from(vstd::std_specs::iter::IteratorSpec::remaining(&result), 0)
    ))]
    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        let marker = IdType::new();
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.entries_valid(0, marker); }
        ArenaIter {
            arena: self,
            at: 0,
            marker,
        }
    }

    /// How many values are here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == self.stored_live(),
            self.occupancy() ==> result == self.occupied(),
            self.valid() ==> result == self.occupied()
    ))]
    pub fn len(&self) -> usize {
        self.live as usize
    }

    /// Whether no value is here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == (self.stored_live() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    /// The generation of the value in slot `index`, if a value is there:
    /// an id names it when its generation is this one.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result == self.generation_at(index)
    ))]
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        let slot = self.slots.get(index)?;
        if slot.value.is_some() {
            Some(slot.generation)
        } else {
            None
        }
    }

    /// Sets every slot's generation to zero, so that two arenas that hold
    /// the same values in the same slots are equal whatever they held
    /// before. For a checker that keys states on what they hold: it
    /// renumbers every id into the arena with it, the ids of values here
    /// to generation zero, through [`Id::renumbered`]. After it, ids taken
    /// before no longer name what they named, and a slot's generations
    /// may repeat, so it is not an arena to go on with.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(
        ensures final(self).stored_live() == old(self).stored_live(),
            final(self).slot_view() =~= old(self).slot_view().map_values(|slot: (u32, Option<T>)| (0u32, slot.1))
    ))]
    pub fn renumber(&mut self) {
        let mut at = 0;
        #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(
            invariant at <= self.slots@.len(),
                self.slots@.len() == old(self).slots@.len(),
                self.live == old(self).live,
                self.free@ == old(self).free@,
                forall|i: int| 0 <= i < self.slots@.len() ==>
                    self.slots@[i].value == old(self).slots@[i].value,
                forall|i: int| 0 <= i < at ==> self.slots@[i].generation == 0,
            decreases self.slots@.len() - at
        ))]
        while at < self.slots.len() {
            self.slots
                .get_mut(at)
                .expect("within the length")
                .generation = 0;
            at += 1;
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_verify)]
impl<T, const N: usize> Default for Arena<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), vstd::prelude::verus_spec(result =>
        ensures result.valid(), result.has_room(), result.stored_live() == 0,
            result.slot_view().len() == 0
    ))]
    fn default() -> Arena<T, N> {
        Arena::new()
    }
}

impl<T: fmt::Debug, const N: usize> fmt::Debug for Arena<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// A fork has every value forked into the same slot, under the same
/// generation, with the same slots free and the same room for more: every
/// id resolves in the fork as it does here, the fork gives the next value
/// the id this arena would, and it allocates again when this arena would.
impl<T: Fork, const N: usize> Fork for Arena<T, N> {
    fn fork(&self) -> Arena<T, N> {
        Arena {
            slots: self.slots.fork(),
            free: self.free.fork(),
            live: self.live,
        }
    }
}

/// An arena holds what its values hold.
impl<T: Audit, const N: usize> Audit for Arena<T, N> {
    fn audit(&self, held: &mut Held) {
        for (_, value) in self.iter() {
            value.audit(held);
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../verification/buf/kani/arena.rs"]
mod proofs;
