//! Verus specifications, invariants and lemmas for the arena. The
//! contracts and loop invariants sit on the methods in `buf/src/arena.rs`;
//! each proof step there calls a lemma here.

use vstd::prelude::*;

use super::{Arena, ArenaIter, Id, IdType, Slot};

verus! {
    pub(super) open spec fn slot_values<T>(slots: vstd::seq::Seq<Slot<T>>) -> Map<(usize, u32), T>
        decreases slots.len(),
    {
        if slots.len() == 0 { Map::empty() }
        else if slots.last().value.is_some() {
            slot_values(slots.drop_last()).insert(
                ((slots.len() - 1) as usize, slots.last().generation),
                slots.last().value.unwrap())
        } else { slot_values(slots.drop_last()) }
    }

    pub(super) proof fn slot_values_facts<T>(slots: vstd::seq::Seq<Slot<T>>)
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

    pub(super) proof fn occupied_projection<T>(slots: vstd::seq::Seq<Slot<T>>)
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

    pub(super) proof fn slot_value_updated<T>(slots: vstd::seq::Seq<Slot<T>>, at: int, value: T)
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

    pub(super) open spec fn entries<'a, T>(slots: vstd::seq::Seq<&'a Slot<T>>, at: int, marker: IdType<T>)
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
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX
        }
        open(super) spec fn remaining(&self) -> vstd::seq::Seq<Self::Item> {
            entries(self.arena.slots@.as_ref(), self.at as int, self.marker)
        }
        open(super) spec fn produces(&self) -> vstd::seq::Seq<bool> {
            vstd::seq::Seq::new(entries(self.arena.slots@.as_ref(), self.at as int, self.marker).len(), |i: int| true)
        }
        open(super) spec fn decrease(&self) -> Option<nat> { Some(entries(self.arena.slots@.as_ref(), self.at as int, self.marker).len()) }
        open(super) spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = entries(self.arena.slots@.as_ref(), self.at as int, self.marker);
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    impl<'a, T, const N: usize> ArenaIter<'a, T, N> {
        /// The scan has moved on from `start` over empty slots only, so
        /// the same entries remain.
        pub(super) open spec fn scanned_from(&self, start: Self) -> bool {
            &&& self.arena == start.arena
            &&& self.marker == start.marker
            &&& self.at >= start.at
            &&& start.at <= self.arena.slots@.len() ==> self.at <= self.arena.slots@.len()
            &&& entries(self.arena.slots@.as_ref(), self.at as int, self.marker)
                == entries(start.arena.slots@.as_ref(), start.at as int, start.marker)
        }

        /// The entries the iteration has still to give, read from its
        /// position: what `remaining` is, for a container that keeps one.
        pub(crate) open(super) spec fn entries_left(&self) -> vstd::seq::Seq<(Id<T>, &'a T)> {
            entries(self.arena.slots@.as_ref(), self.at as int, self.marker)
        }

        /// The iteration's laws hold, read from its position.
        pub(crate) open(super) spec fn in_bounds(&self) -> bool {
            self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX
        }

        /// From `before`, one step gave `result`: the front entry, with the
        /// rest left, or nothing when none was left. The position stays in
        /// bounds exactly when it was.
        pub(crate) open spec fn moved_on(&self, before: Self, result: Option<(Id<T>, &'a T)>) -> bool {
            &&& self.in_bounds() == before.in_bounds()
            &&& match result {
                Some(item) => before.entries_left().len() > 0 && item == before.entries_left()[0]
                    && self.entries_left() == before.entries_left().drop_first(),
                None => before.entries_left().len() == 0 && self.entries_left().len() == 0,
            }
        }

        /// The step found a value in slot `index`, the first occupied slot
        /// from where it began, and moved past it.
        pub(super) proof fn took(&self, after: Self, index: int)
            requires after.arena == self.arena, after.marker == self.marker,
                self.at <= index < self.arena.slots@.len(), after.at == index + 1,
                entries(self.arena.slots@.as_ref(), index, self.marker) == self.entries_left(),
                self.arena.slots@[index].value.is_some(),
            ensures after.moved_on(*self, Some((
                Id { index: index as u32, generation: self.arena.slots@[index].generation, _of: self.marker },
                &self.arena.slots@[index].value.unwrap(),
            ))),
        {
            let slots = self.arena.slots@.as_ref();
            assert(entries(slots, index, self.marker).drop_first() =~= entries(slots, index + 1, self.marker));
        }

        /// The step found no value from where it began to the last slot.
        pub(super) proof fn ran_out(&self, after: Self)
            requires after.scanned_from(*self), after.at >= after.arena.slots@.len(),
            ensures after.moved_on(*self, None),
        {
        }

        /// The entries left, the laws and the decrease are those the
        /// iterator specification gives.
        pub(crate) proof fn entries_are_remaining(&self)
            ensures self.entries_left() == vstd::std_specs::iter::IteratorSpec::remaining(self),
                self.in_bounds() == vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(self),
                vstd::std_specs::iter::IteratorSpec::decrease(self) == Some(self.entries_left().len()),
        {
        }

        /// The entries left are no more than the slots left.
        pub(super) proof fn remaining_fit(&self)
            ensures self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX ==>
                entries(self.arena.slots@.as_ref(), self.at as int, self.marker).len()
                    <= self.arena.slots@.len() - self.at,
        {
            if self.at <= self.arena.slots@.len() && self.arena.slots@.len() <= u32::MAX {
                self.arena.entries_valid(self.at as int, self.marker);
            }
        }
    }

    impl<T> vstd::std_specs::cmp::PartialEqSpecImpl for Id<T> {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool {
            self.slot_index() == other.slot_index()
                && self.slot_generation() == other.slot_generation()
        }
    }

    impl<T> vstd::std_specs::cmp::PartialOrdSpecImpl for Id<T> {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
            Some(id_order(*self, *other))
        }
    }

    impl<T> vstd::std_specs::cmp::OrdSpecImpl for Id<T> {
        open spec fn obeys_cmp_spec() -> bool { true }
        open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
            id_order(*self, *other)
        }
    }

    /// Ids order by slot and then by generation.
    pub open spec fn id_order<T>(first: Id<T>, second: Id<T>) -> core::cmp::Ordering {
        if first.slot_index() < second.slot_index() {
            core::cmp::Ordering::Less
        } else if first.slot_index() > second.slot_index() {
            core::cmp::Ordering::Greater
        } else if first.slot_generation() < second.slot_generation() {
            core::cmp::Ordering::Less
        } else if first.slot_generation() > second.slot_generation() {
            core::cmp::Ordering::Greater
        } else {
            core::cmp::Ordering::Equal
        }
    }

    /// This trusted fact says the marker of an id has one value. The marker
    /// is zero-sized, which `IdType::new` asserts at compile time; Verus
    /// rejects the function-pointer type inside it, so it is an opaque type
    /// to Verus and Verus cannot see this itself.
    pub(super) axiom fn one_marker<T>(first: IdType<T>, second: IdType<T>)
        ensures first == second;

    /// Comparing the slot and generation pairs of two ids orders the ids.
    pub(super) proof fn pair_order<T>(first: Id<T>, second: Id<T>, ordering: core::cmp::Ordering)
        requires ordering == vstd::std_specs::cmp::OrdSpec::cmp_spec(
            &(first.index, first.generation), &(second.index, second.generation)),
        ensures ordering == id_order(first, second),
    {
        assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(&first.index, &second.index)
            == vstd::std_specs::cmp::OrdSpec::cmp_spec(&(first.index as usize), &(second.index as usize)));
    }

    /// The id of a slot and generation.
    pub closed spec fn id_of<T>(slot: (usize, u32)) -> Id<T> {
        Id { index: slot.0 as u32, generation: slot.1, _of: arbitrary() }
    }

    /// The id of a slot and generation names them, and every id is the id
    /// of its own slot and generation.
    pub broadcast proof fn id_of_names<T>(slot: (usize, u32), id: Id<T>)
        ensures slot.0 <= u32::MAX ==> (#[trigger] id_of::<T>(slot)).slot_index() == slot.0
                && id_of::<T>(slot).slot_generation() == slot.1,
            #[trigger] id_of::<T>((id.slot_index(), id.slot_generation())) == id,
    {
        let named = id_of::<T>((id.slot_index(), id.slot_generation()));
        one_marker(named._of, id._of);
    }

    /// A valid arena's slots fit the ids' index.
    pub broadcast proof fn valid_fits<T, const N: usize>(arena: Arena<T, N>)
        ensures #[trigger] arena.valid() ==> arena.fits(),
    {
    }

    /// Two ids are the same value exactly when their slots and generations
    /// are the same.
    pub proof fn ids_concrete<T>()
        ensures vstd::laws_eq::obeys_concrete_eq::<Id<T>>(),
    {
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert forall|x: Id<T>, y: Id<T>|
            vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
            if x.index == y.index && x.generation == y.generation {
                one_marker(x._of, y._of);
            }
        }
    }

    /// Ids obey the comparison laws: their order is that of their slot and
    /// generation pairs.
    pub proof fn ids_ordered<T>()
        ensures vstd::laws_cmp::obeys_cmp::<Id<T>>(),
    {
        reveal(vstd::laws_eq::obeys_eq_spec_properties);
        reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
    }

    pub(super) proof fn occupied_update<T>(slots: vstd::seq::Seq<Slot<T>>, at: int, value: Slot<T>)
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
        pub open(super) spec fn slot_index(&self) -> usize { self.index as usize }
        pub open(super) spec fn slot_generation(&self) -> u32 { self.generation }
    }

    impl<T, const N: usize> Arena<T, N> {
        /// The finite map of all currently live semantic identities.
        pub open(super) spec fn values(&self) -> Map<(usize, u32), T> {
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

        /// The slots fit the ids' 32-bit index.
        pub open spec fn fits(&self) -> bool {
            self.slot_view().len() <= u32::MAX
        }

        /// An id resolves exactly when the map has its slot and
        /// generation, to the map's value there.
        pub proof fn values_resolve(&self, id: Id<T>)
            requires self.fits(),
            ensures self.resolve(id).is_some() == self.values().contains_key((id.slot_index(), id.slot_generation())),
                self.resolve(id).is_some() ==> self.resolve(id).unwrap()
                    == self.values()[(id.slot_index(), id.slot_generation())],
        {
            slot_values_facts(self.slots@);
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
            requires self.fits(), self.values().contains_key(key),
            ensures key.0 <= u32::MAX,
                exists|id: Id<T>| id.slot_index() == key.0
                && id.slot_generation() == key.1
                && self.resolve(id) == Some(self.values()[key]),
        {
            slot_values_facts(self.slots@);
            let id = Id { index: key.0 as u32, generation: key.1, _of: arbitrary() };
            assert(id.slot_index() == key.0 && id.slot_generation() == key.1
                && self.resolve(id) == Some(self.values()[key]));
        }

        pub(super) proof fn removal_map(&self, after: Self, id: Id<T>, result: Option<T>)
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

        pub(super) proof fn entries_valid(&self, at: int, marker: IdType<T>)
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
        pub open(super) spec fn slot_view(&self) -> vstd::seq::Seq<(u32, Option<T>)> {
            self.slots@.map_values(|s: Slot<T>| (s.generation, s.value))
        }
        pub proof fn resolve_slot(&self, id: Id<T>)
            ensures self.resolve(id) == (if id.slot_index() < self.slot_view().len()
                && self.slot_view()[id.slot_index() as int].0 == id.slot_generation() {
                self.slot_view()[id.slot_index() as int].1
            } else { None }),
        {}
        pub open(super) spec fn stored_live(&self) -> nat { self.live as nat }
        pub open(super) spec fn occupied(&self) -> nat {
            self.slots@.filter(|slot: Slot<T>| slot.value.is_some()).len()
        }
        pub open(super) spec fn empty_storage(&self) -> bool {
            self.slots@.len() == 0 && self.free@.len() == 0 && self.live == 0
        }
        pub open(super) spec fn generation_at(&self, index: usize) -> Option<u32> {
            if index < self.slots@.len() && self.slots@[index as int].value.is_some() {
                Some(self.slots@[index as int].generation)
            } else { None }
        }
        pub open(super) spec fn has_room(&self) -> bool {
            self.free@.len() > 0 || self.slots@.len() < u32::MAX
        }
        pub open(super) spec fn value_updated(&self, after: Self, id: Id<T>, value: T) -> bool {
            &&& after.live == self.live
            &&& after.free@ == self.free@
            &&& after.slots@ == self.slots@.update(id.index as int,
                Slot { generation: id.generation, value: Some(value) })
        }
        pub open(super) spec fn same_contents(&self, after: Self) -> bool {
            self.live == after.live && self.slots@ =~= after.slots@ && self.free@ =~= after.free@
        }
        pub open(super) spec fn inserted(&self, after: Self, id: Id<T>, value: T) -> bool {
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
        pub open(super) spec fn removed(&self, after: Self, id: Id<T>, result: Option<T>) -> bool {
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

        /// What `insert` leaves: a valid arena whose map has the new value.
        pub(super) proof fn insert_valid(&self, after: Self, index: u32, generation: u32, value: T)
            requires
                self.valid(), self.has_room(), after.live == self.live + 1,
                if self.free@.len() > 0 {
                    &&& index == self.free@.last() && after.free@ == self.free@.drop_last()
                    &&& generation == self.slots@[index as int].generation
                    &&& after.slots@ == self.slots@.update(index as int, Slot { generation, value: Some(value) })
                } else {
                    &&& index == self.slots@.len() && generation == 0 && after.free@ == self.free@
                    &&& after.slots@ == self.slots@.push(Slot { generation: 0, value: None })
                        .update(index as int, Slot { generation, value: Some(value) })
                },
            ensures after.valid(), after.values() == self.values().insert((index as usize, generation), value),
        {
            let middle = if self.free@.len() > 0 {
                self.slots@
            } else {
                self.slots@.push(Slot { generation: 0, value: None })
            };
            occupied_update(middle, index as int, Slot { generation, value: Some(value) });
            self.slots@.lemma_filter_len_push(|s: Slot<T>| s.value.is_some(), Slot { generation: 0, value: None });
            assert(after.slots@.len() <= u32::MAX);
            assert(after.occupancy());
            assert(after.live as int + after.free@.len() <= after.slots@.len());
            assert forall|i: int| 0 <= i < after.free@.len() implies
                after.free@[i] < after.slots@.len()
                && after.slots@[after.free@[i] as int].value.is_none() by {}
            assert forall|i: int| 0 <= i < after.slots@.len()
                && after.slots@[i].value.is_none()
                && after.slots@[i].generation < u32::MAX implies
                after.free@.contains(i as u32) by {
                assert(self.free@.contains(i as u32));
                let at = choose|at: int| 0 <= at < self.free@.len() && self.free@[at] == i as u32;
                assert(after.free@[at] == i as u32);
            }
            slot_values_facts(self.slots@);
            slot_values_facts(after.slots@);
            assert forall|key: (usize, u32)| after.values().contains_key(key)
                == self.values().insert((index as usize, generation), value).contains_key(key) by {
                assert(self.values().contains_key(key) <==> key.0 < self.slots@.len()
                    && self.slots@[key.0 as int].generation == key.1 && self.slots@[key.0 as int].value.is_some());
            }
            assert forall|key: (usize, u32)| after.values().contains_key(key) implies
                after.values()[key] == self.values().insert((index as usize, generation), value)[key] by {
                if key != (index as usize, generation) { assert(self.values().contains_key(key)); }
            }
            assert(after.values() =~= self.values().insert((index as usize, generation), value));
        }

        /// What `get_mut` hands out for a live id: any value written
        /// through it keeps the arena valid and changes one map entry.
        pub(super) proof fn value_changeable(&self, id: Id<T>)
            requires self.resolve(id).is_some(),
            ensures
                forall|after: Self, value: T|
                    self.valid() && self.value_updated(after, id, value) ==> after.valid(),
                self.valid() ==> forall|value: T| slot_values(self.slots@.update(id.index as int,
                    Slot { generation: id.generation, value: Some(value) }))
                    == self.values().insert((id.slot_index(), id.slot_generation()), value),
                forall|value: T|
                    self.slots@.update(id.index as int, Slot { generation: id.generation, value: Some(value) })
                        .filter(|s: Slot<T>| s.value.is_some()).len()
                    == self.slots@.filter(|s: Slot<T>| s.value.is_some()).len(),
        {
            assert forall|after: Self, value: T|
                self.valid() && self.value_updated(after, id, value) implies after.valid() by {
                occupied_update(self.slots@, id.index as int,
                    Slot { generation: id.generation, value: Some(value) });
            }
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

        /// What `remove` starts from: an occupied slot is counted, so one
        /// can come off the count, and an id that names nothing has no
        /// entry in the map.
        pub(super) proof fn removable(&self, id: Id<T>)
            requires self.valid(),
            ensures
                id.index < self.slots@.len() && self.slots@[id.index as int].value.is_some() ==> self.live > 0,
                self.resolve(id).is_none() ==>
                    self.values().remove((id.slot_index(), id.slot_generation())) == self.values(),
        {
            slot_values_facts(self.slots@);
            if id.index < self.slots@.len() && self.slots@[id.index as int].value.is_some() {
                self.slots@.lemma_filter_contains(|slot: Slot<T>| slot.value.is_some(), id.index as int);
            }
            if self.resolve(id).is_none() {
                assert(self.values().remove((id.slot_index(), id.slot_generation())) =~= self.values());
            }
        }

        /// `remove` of an id that names nothing puts its slot back unchanged.
        pub(super) proof fn nothing_removed(&self, after: Self, id: Id<T>)
            requires
                self.valid(), self.resolve(id).is_none(), id.index < self.slots@.len(),
                after.live == self.live, after.free@ == self.free@,
                after.slots@ == self.slots@.update(id.index as int, self.slots@[id.index as int]),
            ensures
                self.same_contents(after), after.valid(),
                after.values() == self.values().remove((id.slot_index(), id.slot_generation())),
        {
            assert(after.slots@ =~= self.slots@);
            slot_values_facts(self.slots@);
            assert(self.values().remove((id.slot_index(), id.slot_generation())) =~= self.values());
        }

        pub(super) proof fn removal_valid(&self, after: Self, id: Id<T>, result: Option<T>)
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
        pub open(super) spec fn resolve(&self, id: Id<T>) -> Option<T> {
            if id.index < self.slots@.len()
                && self.slots@[id.index as int].generation == id.generation {
                self.slots@[id.index as int].value
            } else {
                None
            }
        }

        /// Removal permanently retires this identity until explicit renumbering.
        pub open(super) spec fn retired(&self, id: Id<T>) -> bool {
            id.index < self.slots@.len() && (
                self.slots@[id.index as int].generation > id.generation
                || self.slots@[id.index as int].generation == id.generation
                    && self.slots@[id.index as int].value.is_none()
                    && !self.free@.contains(id.index))
        }

        /// An id resolves exactly when its slot holds a value at its
        /// generation, and only slots below the last hold one.
        pub proof fn generation_resolves(&self, id: Id<T>)
            ensures self.resolve(id) is Some <==> self.generation_at(id.slot_index()) == Some(id.slot_generation()),
                forall|index: usize| #[trigger] self.generation_at(index) is Some ==> index < self.slot_view().len(),
                self.valid() ==> self.slot_view().len() <= u32::MAX,
        {
        }

        pub proof fn retired_does_not_resolve(&self, id: Id<T>)
            requires self.retired(id),
            ensures self.resolve(id).is_none(),
        {}

        /// The stored live count equals the number of occupied slots.
        pub open(super) spec fn occupancy(&self) -> bool {
            self.live == self.slots@.filter(|slot: Slot<T>| slot.value.is_some()).len()
        }

        /// Free indices are distinct, descending, and name empty slots.
        pub open(super) spec fn valid(&self) -> bool {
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

        /// This arena and `other` have the same shape: as many slots, each
        /// at the same generation and full or empty alike, and the same
        /// free list. Two arenas of the same shape put a value in at the same
        /// id, which is what a paired arena rests on.
        pub closed spec fn shaped_alike<U>(&self, other: Arena<U, N>) -> bool {
            &&& self.free@ == other.free@
            &&& self.slots@.len() == other.slots@.len()
            &&& forall|i: int| 0 <= i < self.slots@.len() ==>
                self.slots@[i].generation == other.slots@[i].generation
                && self.slots@[i].value.is_some() == other.slots@[i].value.is_some()
        }

        /// Being shaped alike goes both ways.
        pub proof fn alike_flip<U>(&self, other: Arena<U, N>)
            ensures self.shaped_alike(other) == other.shaped_alike(*self),
        {}

        /// Two empty arenas are shaped alike.
        pub proof fn empty_alike<U>(&self, other: Arena<U, N>)
            requires self.empty_storage(), other.empty_storage(),
            ensures self.shaped_alike(other),
        {
            assert(self.free@ =~= other.free@);
        }

        /// In arenas shaped alike, the ids of one slot and generation
        /// resolve to a value in both or in neither.
        pub proof fn resolves_alike<U>(&self, other: Arena<U, N>, id: Id<T>, at: Id<U>)
            requires self.shaped_alike(other),
                id.slot_index() == at.slot_index(), id.slot_generation() == at.slot_generation(),
            ensures self.resolve(id).is_some() == other.resolve(at).is_some(),
        {
            self.resolve_slot(id);
            other.resolve_slot(at);
        }

        /// Arenas shaped alike have room for a value alike.
        pub proof fn room_alike<U>(&self, other: Arena<U, N>)
            requires self.shaped_alike(other),
            ensures self.has_room() == other.has_room(),
        {}

        /// An arena that takes out nothing stays shaped alike.
        pub proof fn removed_nothing_alike<U>(&self, after: Self, id: Id<T>, other: Arena<U, N>)
            requires self.shaped_alike(other), self.removed(after, id, None),
            ensures after.shaped_alike(other),
        {}

        /// Arenas shaped alike put a value in at the same slot and
        /// generation, and stay shaped alike.
        pub proof fn inserted_alike<U>(
            &self, after: Self, id: Id<T>, value: T,
            other: Arena<U, N>, other_after: Arena<U, N>, other_id: Id<U>, other_value: U,
        )
            requires self.valid(), self.shaped_alike(other), self.inserted(after, id, value),
                other.inserted(other_after, other_id, other_value),
            ensures id.slot_index() == other_id.slot_index(),
                id.slot_generation() == other_id.slot_generation(),
                after.shaped_alike(other_after),
        {
            if self.free@.len() > 0 {
                assert(self.free@.last() == self.free@[self.free@.len() - 1]);
                assert(self.free@.last() < self.slots@.len());
            }
        }

        /// Arenas shaped alike that each take out the value at one slot and
        /// generation stay shaped alike: each puts the slot in the same
        /// place in its descending free list.
        pub proof fn removed_alike<U>(
            &self, after: Self, id: Id<T>, value: T,
            other: Arena<U, N>, other_after: Arena<U, N>, other_id: Id<U>, other_value: U,
        )
            requires self.shaped_alike(other),
                id.slot_index() == other_id.slot_index(),
                id.slot_generation() == other_id.slot_generation(),
                self.removed(after, id, Some(value)),
                other.removed(other_after, other_id, Some(other_value)),
            ensures after.shaped_alike(other_after),
        {
            if id.generation < u32::MAX {
                let a = choose|a: int| 0 <= a <= self.free@.len()
                    && after.free@ == self.free@.insert(a, id.index);
                let b = choose|b: int| 0 <= b <= other.free@.len()
                    && other_after.free@ == other.free@.insert(b, other_id.index);
                descending_insert_unique(self.free@, id.index, a, b);
            }
        }
    }

    /// An arena whose live value changes in place stays shaped alike with
    /// any arena it was shaped alike with.
    pub broadcast proof fn updated_alike<T, U, const N: usize>(
        arena: Arena<T, N>, after: Arena<T, N>, id: Id<T>, value: T, other: Arena<U, N>,
    )
        requires #[trigger] arena.shaped_alike(other), #[trigger] arena.value_updated(after, id, value),
            arena.resolve(id).is_some(),
        ensures after.shaped_alike(other),
    {
        arena.resolve_slot(id);
    }

    /// An id's index is a 32-bit number.
    pub broadcast proof fn id_fits<T>(id: Id<T>)
        ensures (#[trigger] id.slot_index()) <= u32::MAX,
    {}

    /// The detached id (`Id::detached`), whose slot index is `u32::MAX`,
    /// resolves to nothing in any arena that fits, and so in every valid
    /// arena: each has at most `u32::MAX` slots, numbered from zero.
    /// `insert` never gives it out, as its contract says.
    pub proof fn detached_never_resolves<T, const N: usize>(arena: Arena<T, N>, id: Id<T>)
        requires arena.fits(), id.slot_index() == u32::MAX,
        ensures arena.resolve(id).is_none(),
    {
        arena.resolve_slot(id);
    }

    /// An arena whose contents stay the same stays shaped alike.
    pub broadcast proof fn same_alike<T, U, const N: usize>(
        arena: Arena<T, N>, after: Arena<T, N>, other: Arena<U, N>,
    )
        requires #[trigger] arena.shaped_alike(other), #[trigger] arena.same_contents(after),
        ensures after.shaped_alike(other),
    {}

    /// The same, with the arena that stays the same second.
    pub broadcast proof fn same_alike_second<T, U, const N: usize>(
        other: Arena<U, N>, arena: Arena<T, N>, after: Arena<T, N>,
    )
        requires #[trigger] other.shaped_alike(arena), #[trigger] arena.same_contents(after),
        ensures other.shaped_alike(after),
    {}

    /// The same, with the changed arena second.
    pub broadcast proof fn updated_alike_second<T, U, const N: usize>(
        other: Arena<U, N>, arena: Arena<T, N>, after: Arena<T, N>, id: Id<T>, value: T,
    )
        requires #[trigger] other.shaped_alike(arena), #[trigger] arena.value_updated(after, id, value),
            arena.resolve(id).is_some(),
        ensures other.shaped_alike(after),
    {
        arena.resolve_slot(id);
    }

    /// A value put into a strictly descending list in two places gives the
    /// same list, when both results are strictly descending.
    pub(super) proof fn descending_insert_unique(s: vstd::seq::Seq<u32>, x: u32, a: int, b: int)
        requires 0 <= a <= s.len(), 0 <= b <= s.len(),
            forall|i: int, j: int| 0 <= i < j < s.len() + 1 ==> s.insert(a, x)[i] > s.insert(a, x)[j],
            forall|i: int, j: int| 0 <= i < j < s.len() + 1 ==> s.insert(b, x)[i] > s.insert(b, x)[j],
        ensures s.insert(a, x) == s.insert(b, x),
    {
        if a < b {
            assert(s.insert(a, x)[a] > s.insert(a, x)[a + 1]);
            assert(s.insert(b, x)[a] > s.insert(b, x)[b]);
        } else if b < a {
            assert(s.insert(b, x)[b] > s.insert(b, x)[b + 1]);
            assert(s.insert(a, x)[b] > s.insert(a, x)[a]);
        }
    }
}
