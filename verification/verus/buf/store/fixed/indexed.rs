//! The Verus view of the scan form of `IndexedArena`, the form Verus sees:
//! its values, as the arena that holds them, and what `matching` yields,
//! the values that name a key, in id order. The contracts sit on the
//! methods in `buf/src/store/fixed/indexed.rs`.

use core::cmp::Ordering;
use core::ops::Bound;

use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};

use super::super::super::indexed::verus_proofs::{
    below, compares, found_ids, found_keys, found_pairs, here, here_all, here_front, increasing,
    kept, kept_all, kept_front, keyed, keyed_contains, keyed_within, keys_and_ids_ordered,
    least_unique, listed_here, named, named_ids, named_keys, named_next, naming, order_laws,
    ordered, pairs_of, pairs_of_contains, resolved, resolved_found, sorted, sorted_lists,
    sorted_unique, stored, within,
};
pub(super) use super::super::super::indexed::verus_proofs::{least_of, least_with};
use super::super::super::indexed::{Keys, Places};
use super::{IndexedArena, IndexedTable, Matched, Matching, Range};
use crate::arena::{id_of, id_of_names};
use crate::{Arena, Id};

verus! {
    broadcast use crate::arena::valid_fits;

    /// Keys of type `K` compare equal as their equality specification says.
    pub open spec fn equal_keys<K: PartialEq>() -> bool {
        <K as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec()
    }

    /// Place `place` of `keys` holds a key equal to `key`.
    pub open spec fn names_at<K: PartialEq, P: Places<K>>(keys: P, key: K, place: int) -> bool {
        &&& 0 <= place < keys.spec_count()
        &&& keys.spec_place(place).is_some()
        &&& vstd::std_specs::cmp::PartialEqSpec::eq_spec(&keys.spec_place(place).unwrap(), &key)
    }

    /// One of `keys` places holds a key equal to `key`.
    pub open spec fn names_key<K: PartialEq, P: Places<K>>(keys: P, key: K) -> bool {
        exists|place: int| names_at(keys, key, place)
    }

    /// The entries of `items` whose value names `key`, in their order.
    pub open spec fn named_in<'a, T: Keys>(items: Seq<(Id<T>, &'a T)>, key: T::Key) -> Seq<(Id<T>, &'a T)>
        decreases items.len(),
    {
        if items.len() == 0 {
            items
        } else {
            let rest = named_in(items.drop_first(), key);
            if names_key(items[0].1.spec_keys(), key) { seq![items[0]] + rest } else { rest }
        }
    }

    impl<T: Keys, const N: usize> IndexedArena<T, N> {
        /// The values, held as an arena.
        pub open(super) spec fn arena(&self) -> Arena<T, N> {
            self.values
        }
    }

    impl<'a, T: Keys, const N: usize> Matching<'a, T, N> {
        /// The key the pass looks for.
        pub open(super) spec fn key(&self) -> T::Key {
            self.key
        }

        /// The pass over the arena keeps its iteration laws.
        pub open(super) spec fn inner_laws(&self) -> bool {
            self.values.in_bounds()
        }

        /// The entries of the arena the pass has still to look at.
        pub open(super) spec fn scanned(&self) -> Seq<(Id<T>, &'a T)> {
            self.values.entries_left()
        }

        /// How many entries the pass has still to look at.
        pub open(super) spec fn left(&self) -> nat {
            self.scanned().len()
        }

        /// Since `start`, the pass has looked only at entries that do not
        /// name the key, so the same matches remain.
        pub open(super) spec fn passed_over(&self, start: Self) -> bool {
            &&& self.key() == start.key()
            &&& self.inner_laws() == start.inner_laws()
            &&& equal_keys::<T::Key>() ==>
                named_in(self.scanned(), self.key()) == named_in(start.scanned(), start.key())
        }

        /// What the pass has still to look at is what its iteration over
        /// the arena has still to give.
        pub(super) proof fn inner_is_remaining(&self)
            ensures self.scanned() == vstd::std_specs::iter::IteratorSpec::remaining(&self.values),
                self.inner_laws() == vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&self.values),
        {
            self.values.entries_are_remaining();
        }

        /// The pass took `item` off the front of the entries and it names
        /// the key: it is the first match, and the rest follow.
        pub(super) proof fn found_first(&self, after: Self, item: (Id<T>, &'a T))
            requires after.values.moved_on(self.values, Some(item)), after.key == self.key,
            ensures equal_keys::<T::Key>() && names_key(item.1.spec_keys(), self.key()) ==>
                named_in(self.scanned(), self.key())
                    == seq![item] + named_in(after.scanned(), after.key()),
        {
        }

        /// The pass took `item` off the front and it does not name the
        /// key: the matches are as they were.
        pub(super) proof fn skipped(&self, after: Self, item: (Id<T>, &'a T))
            requires after.values.moved_on(self.values, Some(item)), after.key == self.key,
            ensures equal_keys::<T::Key>() && !names_key(item.1.spec_keys(), self.key()) ==>
                named_in(self.scanned(), self.key()) == named_in(after.scanned(), after.key()),
        {
        }

        /// The pass has looked at nothing that names the key and has
        /// nothing left: there was no match.
        pub proof fn ran_out(&self)
            ensures self.scanned().len() == 0 ==> named_in(self.scanned(), self.key()).len() == 0,
        {
        }
    }

    impl<'a, T: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Matching<'a, T, N> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool {
            self.inner_laws() && equal_keys::<T::Key>()
        }

        open spec fn remaining(&self) -> Seq<Self::Item> {
            named_in(self.scanned(), self.key())
        }

        open spec fn produces(&self) -> Seq<bool> {
            Seq::new(named_in(self.scanned(), self.key()).len(), |i: int| true)
        }

        open spec fn decrease(&self) -> Option<nat> {
            Some(self.left())
        }

        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = named_in(self.scanned(), self.key());
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    /// The pairs of `set` after `last`, or all of them when none was given
    /// yet.
    pub open spec fn after<K: Ord, I: Ord>(set: Set<(K, I)>, last: Option<(K, I)>) -> Set<(K, I)> {
        match last {
            Some(last) => set.filter(|pair: (K, I)| below(last, pair)),
            None => set,
        }
    }

    impl<'a, T: Keys, const N: usize> Range<'a, T, N> {
        /// The pairs the values name within the bounds, after the last one
        /// given: what the walk has still to give.
        pub open(super) spec fn left_pairs(&self) -> Set<(T::Key, Id<T>)> {
            after(keyed_within(pairs_of(*self.values), self.low, self.high), self.last)
        }

        /// Those pairs, in order.
        pub open(super) spec fn listed(&self) -> Seq<(T::Key, Id<T>)> {
            sorted(self.left_pairs())
        }

        /// The arena is valid and keys obey their order laws.
        pub open(super) spec fn laws(&self) -> bool {
            self.values.valid() && ordered::<T::Key>()
        }

        /// The pairs left whose id is in a slot below `index`.
        pub open(super) spec fn before_slot(&self, index: int) -> Set<(T::Key, Id<T>)> {
            self.left_pairs().filter(|pair: (T::Key, Id<T>)| pair.1.slot_index() < index)
        }

        /// The pairs left a scan has looked at: those in slots below
        /// `index`, and those of `id`, in slot `index`, from the first
        /// `place` places of its keys.
        pub open(super) spec fn seen(&self, index: int, id: Id<T>, keys: T::Keys, place: int) -> Set<(T::Key, Id<T>)> {
            self.before_slot(index) + self.left_pairs().intersect(keyed(keys, id, place))
        }

        /// Under the laws, pairs and the exec comparisons of pairs obey
        /// their order.
        pub(super) proof fn orders(&self)
            ensures self.laws() ==> ordered::<(T::Key, Id<T>)>() && ordered::<Id<T>>(),
                self.laws() ==> <(T::Key, Id<T>) as PartialOrdSpec>::obeys_partial_cmp_spec()
                    && <T::Key as PartialOrdSpec>::obeys_partial_cmp_spec(),
                self.laws() ==> forall|a: (T::Key, Id<T>), b: (T::Key, Id<T>)|
                    #[trigger] a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)),
                self.laws() ==> forall|a: T::Key, b: T::Key| #[trigger] a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)),
                self.laws() ==> forall|a: (T::Key, Id<T>), b: (T::Key, Id<T>)| #[trigger] a.cmp_spec(&b) == Ordering::Less
                    <==> b.cmp_spec(&a) == Ordering::Greater,
                self.laws() ==> forall|a: (T::Key, Id<T>), b: (T::Key, Id<T>)| #[trigger] a.cmp_spec(&b) == Ordering::Equal
                    <==> a == b,
        {
            if self.laws() {
                keys_and_ids_ordered::<T>();
                compares::<(T::Key, Id<T>)>();
                compares::<T::Key>();
                order_laws::<(T::Key, Id<T>)>();
            }
        }

        /// `pair` is within the bounds, after the last pair given, and
        /// before `least`.
        pub open(super) spec fn beats(&self, pair: (T::Key, Id<T>), least: Option<(T::Key, Id<T>)>) -> bool {
            &&& within(self.low, self.high, pair.0)
            &&& match self.last { Some(last) => below(last, pair), None => true }
            &&& match least { Some(best) => below(pair, best), None => true }
        }

        /// Before the first slot, the scan has seen nothing.
        pub(super) proof fn nothing_before(&self)
            ensures least_of(None, self.before_slot(0)),
        {
            assert(self.before_slot(0) =~= Set::empty());
        }

        /// A slot not yet looked at adds nothing before its first place.
        pub(super) proof fn slot_start(&self, index: int, id: Id<T>, keys: T::Keys)
            ensures self.seen(index, id, keys, 0) == self.before_slot(index),
        {
            broadcast use keyed_contains;
            assert(self.seen(index, id, keys, 0) =~= self.before_slot(index));
        }

        /// Place `place` of the keys of `id`'s value adds its pair when the
        /// pair is left: when its key is within the bounds and it comes
        /// after the last pair given.
        pub(super) proof fn place_step(&self, index: int, id: Id<T>, value: T, place: int)
            requires self.laws(), self.values.resolve(id) == Some(value), 0 <= place < value.spec_keys().spec_count(),
            ensures ({
                let keys = value.spec_keys();
                match keys.spec_place(place) {
                    None => self.seen(index, id, keys, place + 1) == self.seen(index, id, keys, place),
                    Some(key) => {
                        &&& self.left_pairs().contains((key, id)) == (within(self.low, self.high, key)
                            && match self.last { Some(last) => below(last, (key, id)), None => true })
                        &&& self.seen(index, id, keys, place + 1) == if self.left_pairs().contains((key, id)) {
                            self.seen(index, id, keys, place).insert((key, id))
                        } else {
                            self.seen(index, id, keys, place)
                        }
                    },
                }
            }),
        {
            broadcast use keyed_contains;
            let keys = value.spec_keys();
            assert forall|pair: (T::Key, Id<T>)| keyed(keys, id, place + 1).contains(pair) <==>
                keyed(keys, id, place).contains(pair) || (pair.1 == id && keys.spec_place(place) == Some(pair.0)) by {
                named_next(keys, pair.0, place);
            }
            if let Some(key) = keys.spec_place(place) {
                pairs_of_contains(*self.values, (key, id));
                assert(named(keys, key, keys.spec_count() as int));
                assert(self.seen(index, id, keys, place + 1) =~= if self.left_pairs().contains((key, id)) {
                    self.seen(index, id, keys, place).insert((key, id))
                } else {
                    self.seen(index, id, keys, place)
                });
            } else {
                assert(self.seen(index, id, keys, place + 1) =~= self.seen(index, id, keys, place));
            }
        }

        /// Once every place of the value in slot `index` is looked at, the
        /// scan has seen every pair left below the next slot.
        pub(super) proof fn slot_done(&self, index: int, id: Id<T>, value: T)
            requires self.laws(), self.values.resolve(id) == Some(value), id.slot_index() == index,
            ensures self.seen(index, id, value.spec_keys(), value.spec_keys().spec_count() as int)
                == self.before_slot(index + 1),
        {
            broadcast use keyed_contains, id_of_names;
            let keys = value.spec_keys();
            let all = keyed(keys, id, keys.spec_count() as int);
            self.values.generation_resolves(id);
            assert forall|pair: (T::Key, Id<T>)| self.left_pairs().contains(pair) && pair.1.slot_index() == index
                implies all.contains(pair) by {
                pairs_of_contains(*self.values, pair);
                self.values.generation_resolves(pair.1);
                assert(id_of::<T>((pair.1.slot_index(), pair.1.slot_generation())) == pair.1);
                assert(id_of::<T>((id.slot_index(), id.slot_generation())) == id);
            }
            assert(self.seen(index, id, keys, keys.spec_count() as int) =~= self.before_slot(index + 1));
        }

        /// A slot that holds no value adds no pair.
        pub(super) proof fn slot_empty(&self, index: usize)
            requires self.laws(), self.values.generation_at(index) is None,
            ensures self.before_slot(index + 1) == self.before_slot(index as int),
        {
            assert forall|pair: (T::Key, Id<T>)| self.left_pairs().contains(pair) implies pair.1.slot_index() != index by {
                pairs_of_contains(*self.values, pair);
                self.values.generation_resolves(pair.1);
            }
            assert(self.before_slot(index + 1) =~= self.before_slot(index as int));
        }

        /// Every pair left is in a slot below the last.
        pub(super) proof fn scanned_all(&self)
            requires self.laws(),
            ensures self.before_slot(self.values.slot_view().len() as int) == self.left_pairs(),
        {
            assert forall|pair: (T::Key, Id<T>)| self.left_pairs().contains(pair)
                implies pair.1.slot_index() < self.values.slot_view().len() by {
                pairs_of_contains(*self.values, pair);
                self.values.generation_resolves(pair.1);
            }
            assert(self.before_slot(self.values.slot_view().len() as int) =~= self.left_pairs());
        }

        /// No pair is left: the walk gives nothing more.
        pub(super) proof fn none_left(&self)
            requires least_of(None, self.left_pairs()),
            ensures here(self.values, self.listed()).len() == 0,
        {
            assert(self.listed() == Seq::<(T::Key, Id<T>)>::empty());
        }

        /// The least pair left is the next the walk gives, with its value,
        /// and once it is the last pair given the rest are left.
        pub(super) proof fn took_least(&self, after: Self, least: (T::Key, Id<T>))
            requires self.laws(), least_of(Some(least), self.left_pairs()),
                after.values == self.values, after.low == self.low, after.high == self.high,
                after.last == Some(least),
            ensures (*self.values).resolve(least.1) is Some,
                here(self.values, self.listed()).len() > 0,
                here(self.values, self.listed())[0]
                    == (least.0, least.1, &(*self.values).resolve(least.1)->Some_0),
                here(after.values, after.listed()) == here(self.values, self.listed()).drop_first(),
                after.listed().len() < self.listed().len(),
        {
            let left = self.left_pairs();
            self.orders();
            order_laws::<(T::Key, Id<T>)>();
            least_unique(left, least);
            assert(after.left_pairs() =~= left.remove(least)) by {
                assert forall|pair: (T::Key, Id<T>)| after.left_pairs().contains(pair) implies left.contains(pair) by {
                    if let Some(last) = self.last {
                        assert(below(last, least));
                    }
                }
            }
            assert(self.listed() == seq![least] + sorted(left.remove(least)));
            assert(self.listed().drop_first() =~= after.listed());
            pairs_of_contains(*self.values, least);
            here_front(self.values, self.listed());
        }
    }

    impl<'a, T: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Range<'a, T, N> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            self.laws()
        }

        open(super) spec fn remaining(&self) -> Seq<Self::Item> {
            here(self.values, self.listed())
        }

        open(super) spec fn produces(&self) -> Seq<bool> {
            Seq::new(here(self.values, self.listed()).len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(self.listed().len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = here(self.values, self.listed());
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    /// A walk that has given nothing yet lists every pair the values name
    /// within its bounds, each with its value.
    pub(super) proof fn range_lists<'a, T: Keys, const N: usize>(range: Range<'a, T, N>)
        requires range.laws(), range.last is None,
        ensures found_pairs(here(range.values, range.listed()))
                == sorted(keyed_within(pairs_of(*range.values), range.low, range.high)),
            resolved_found(*range.values, here(range.values, range.listed())),
    {
        keys_and_ids_ordered::<T>();
        listed_here(*range.values, range.low, range.high);
        here_all(range.values, range.listed());
    }

    /// The pairs of `key` with each id of `items`, in their order.
    pub open spec fn keyed_ids<'a, T: Keys>(items: Seq<(Id<T>, &'a T)>, key: T::Key) -> Seq<(T::Key, Id<T>)> {
        items.map_values(|item: (Id<T>, &'a T)| (key, item.0))
    }

    /// Over entries in increasing slot order, each the value its id names,
    /// the entries whose value names `key` give pairs of `key` and id in
    /// order, each the value its id names, and the pairs are those of the
    /// entries that name the key.
    pub(super) proof fn named_in_listed<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, items: Seq<(Id<T>, &'a T)>, key: T::Key,
    )
        requires ordered::<T::Key>(),
            forall|k: int| 0 <= k < items.len() ==> arena.resolve((#[trigger] items[k]).0) == Some(*items[k].1),
            forall|i: int, j: int| 0 <= i < j < items.len() ==> items[i].0.slot_index() < items[j].0.slot_index(),
        ensures ({
            let found = named_in(items, key);
            &&& increasing(keyed_ids(found, key))
            &&& resolved(arena, found)
            &&& forall|k: int| 0 <= k < found.len() ==>
                exists|j: int| 0 <= j < items.len() && (#[trigger] found[k]).0 == items[j].0
            &&& forall|pair: (T::Key, Id<T>)| keyed_ids(found, key).to_set().contains(pair) <==>
                pair.0 == key && exists|j: int| 0 <= j < items.len() && items[j].0 == pair.1
                    && names_key(items[j].1.spec_keys(), key)
        }),
        decreases items.len(),
    {
        let found = named_in(items, key);
        let pairs = keyed_ids(found, key);
        keys_and_ids_ordered::<T>();
        order_laws::<T::Key>();
        if items.len() == 0 {
            assert(pairs.to_set() =~= Set::empty());
        } else {
            let rest = items.drop_first();
            named_in_listed(arena, rest, key);
            let after = named_in(rest, key);
            let named_first = names_key(items[0].1.spec_keys(), key);
            assert(found == if named_first { seq![items[0]] + after } else { after });
            assert forall|k: int| 0 <= k < after.len() implies
                (#[trigger] after[k]).0.slot_index() > items[0].0.slot_index() by {
                let j = choose|j: int| 0 <= j < rest.len() && after[k].0 == rest[j].0;
                assert(rest[j] == items[j + 1]);
            }
            if named_first {
                assert forall|i: int, j: int| 0 <= i < j < pairs.len() implies below(pairs[i], pairs[j]) by {
                    if i > 0 {
                        assert(pairs[i] == keyed_ids(after, key)[i - 1]);
                        assert(pairs[j] == keyed_ids(after, key)[j - 1]);
                    } else {
                        assert(pairs[j] == (key, after[j - 1].0));
                        assert(key.cmp_spec(&key) == Ordering::Equal);
                    }
                }
                assert forall|k: int| 0 <= k < found.len() implies
                    exists|j: int| 0 <= j < items.len() && (#[trigger] found[k]).0 == items[j].0 by {
                    if k > 0 {
                        let j = choose|j: int| 0 <= j < rest.len() && after[k - 1].0 == rest[j].0;
                        assert(found[k].0 == items[j + 1].0);
                    } else {
                        assert(found[0].0 == items[0].0);
                    }
                }
                assert forall|k: int| 0 <= k < found.len() implies
                    arena.resolve((#[trigger] found[k]).0) == Some(*found[k].1) by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                    }
                }
            } else {
                assert(pairs == keyed_ids(after, key));
                assert forall|k: int| 0 <= k < found.len() implies
                    exists|j: int| 0 <= j < items.len() && (#[trigger] found[k]).0 == items[j].0 by {
                    let j = choose|j: int| 0 <= j < rest.len() && after[k].0 == rest[j].0;
                    assert(found[k].0 == items[j + 1].0);
                }
            }
            assert forall|pair: (T::Key, Id<T>)| pairs.to_set().contains(pair) <==>
                pair.0 == key && exists|j: int| 0 <= j < items.len() && items[j].0 == pair.1
                    && names_key(items[j].1.spec_keys(), key) by {
                if pairs.to_set().contains(pair) {
                    let k = choose|k: int| 0 <= k < pairs.len() && pairs[k] == pair;
                    if named_first && k == 0 {
                        assert(items[0].0 == pair.1);
                    } else {
                        let at = if named_first { k - 1 } else { k };
                        assert(keyed_ids(after, key)[at] == pair);
                        assert(keyed_ids(after, key).to_set().contains(pair));
                        let j = choose|j: int| 0 <= j < rest.len() && rest[j].0 == pair.1
                            && names_key(rest[j].1.spec_keys(), key);
                        assert(items[j + 1] == rest[j]);
                    }
                }
                if pair.0 == key && exists|j: int| 0 <= j < items.len() && items[j].0 == pair.1
                    && names_key(items[j].1.spec_keys(), key) {
                    let j = choose|j: int| 0 <= j < items.len() && items[j].0 == pair.1
                        && names_key(items[j].1.spec_keys(), key);
                    if j == 0 {
                        assert(pairs[0] == pair);
                    } else {
                        assert(rest[j - 1] == items[j]);
                        assert(keyed_ids(after, key).to_set().contains(pair));
                        let k = choose|k: int| 0 <= k < keyed_ids(after, key).len() && keyed_ids(after, key)[k] == pair;
                        if named_first {
                            assert(pairs[k + 1] == pair);
                        } else {
                            assert(pairs[k] == pair);
                        }
                    }
                    assert(pairs.contains(pair));
                }
            }
        }
    }

    /// Over keys whose equality is the same value, a key equal to `key`
    /// in a place is `key` there.
    pub(super) proof fn names_key_named<K: PartialEq, P: Places<K>>(keys: P, key: K)
        requires vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures names_key(keys, key) == named(keys, key, keys.spec_count() as int), equal_keys::<K>(),
    {
        reveal(vstd::laws_eq::obeys_concrete_eq);
        if names_key(keys, key) {
            let place = choose|place: int| names_at(keys, key, place);
            assert(keys.spec_place(place) == Some(key));
        }
        if named(keys, key, keys.spec_count() as int) {
            let place = choose|place: int| 0 <= place < keys.spec_count() && keys.spec_place(place) == Some(key);
            assert(names_at(keys, key, place));
        }
    }

    impl<K: Ord + Copy, V: Keys, const N: usize> IndexedTable<K, V, N> {
        /// The entries, as a map from key to value.
        pub open(super) spec fn table(&self) -> Map<K, V> {
            self.entries@
        }
    }

    /// The keys of `keys` after `last`, or all of them when none was given
    /// yet.
    pub open spec fn keys_after<K: Ord>(keys: Set<K>, last: Option<K>) -> Set<K> {
        match last {
            Some(last) => keys.filter(|at: K| below(last, at)),
            None => keys,
        }
    }

    /// The key of an entry, if there is one.
    pub open spec fn entry_key<'a, K, V>(entry: Option<(K, &'a V)>) -> Option<K> {
        match entry {
            Some(entry) => Some(entry.0),
            None => None,
        }
    }

    /// `least` has the least key of `keys`, with the value `map` holds under
    /// it, or is none when `keys` is empty.
    pub open spec fn least_entry<'a, K: Ord, V>(least: Option<(K, &'a V)>, keys: Set<K>, map: Map<K, V>) -> bool {
        &&& least_of(entry_key(least), keys)
        &&& match least {
            Some(entry) => map.contains_key(entry.0) && map[entry.0] == *entry.1,
            None => true,
        }
    }

    /// The keys of the first `upto` entries of a walk of a table.
    pub open spec fn firsts<'a, K, V>(entries: Seq<(&'a K, &'a V)>, upto: int) -> Set<K> {
        entries.take(upto).map_values(|entry: (&'a K, &'a V)| *entry.0).to_set()
    }

    /// One more entry adds its key.
    pub proof fn firsts_next<'a, K, V>(entries: Seq<(&'a K, &'a V)>, upto: int)
        requires 0 <= upto < entries.len(),
        ensures firsts(entries, upto + 1) == firsts(entries, upto).insert(*entries[upto].0),
    {
        let more = entries.take(upto + 1).map_values(|entry: (&'a K, &'a V)| *entry.0);
        let less = entries.take(upto).map_values(|entry: (&'a K, &'a V)| *entry.0);
        assert forall|at: K| more.to_set().contains(at) <==> less.to_set().insert(*entries[upto].0).contains(at) by {
            if more.contains(at) {
                let i = choose|i: int| 0 <= i < more.len() && more[i] == at;
                if i < upto {
                    assert(less[i] == at);
                    assert(less.contains(at));
                }
            }
            if less.contains(at) {
                let i = choose|i: int| 0 <= i < less.len() && less[i] == at;
                assert(more[i] == at);
                assert(more.contains(at));
            }
            if at == *entries[upto].0 {
                assert(more[upto] == at);
                assert(more.contains(at));
            }
        }
        assert(more.to_set() =~= less.to_set().insert(*entries[upto].0));
    }

    impl<'a, K: Ord + Copy, V: Keys, const N: usize> Matched<'a, K, V, N> {
        /// The keys and the keys values name obey their order laws.
        #[verifier::type_invariant]
        pub(super) open(super) spec fn laws(&self) -> bool {
            ordered::<K>() && ordered::<V::Key>()
        }

        /// The keys whose value names the key, after the last one given:
        /// what the walk has still to give.
        pub open(super) spec fn left_keys(&self) -> Set<K> {
            keys_after(naming((*self.entries)@, self.key), self.last)
        }

        /// Those keys, in order.
        pub open(super) spec fn listed(&self) -> Seq<K> {
            sorted(self.left_keys())
        }

        /// The keys left among the first `upto` entries of a walk of the
        /// table.
        pub open(super) spec fn seen(&self, entries: Seq<(&'a K, &'a V)>, upto: int) -> Set<K> {
            self.left_keys().intersect(firsts(entries, upto))
        }

        /// `at` is after the last key given and before the key of `least`.
        pub open(super) spec fn beats(&self, at: K, least: Option<(K, &'a V)>) -> bool {
            &&& match self.last { Some(last) => below(last, at), None => true }
            &&& match least { Some(best) => below(at, best.0), None => true }
        }

        /// Under the laws, keys and their exec comparisons obey the order,
        /// and equal keys that values name are the same key.
        pub(super) proof fn orders(&self)
            requires self.laws(),
            ensures <K as PartialOrdSpec>::obeys_partial_cmp_spec(),
                forall|a: K, b: K| #[trigger] a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)),
                forall|a: K, b: K| #[trigger] a.cmp_spec(&b) == Ordering::Less <==> b.cmp_spec(&a) == Ordering::Greater,
                equal_keys::<V::Key>(),
        {
            compares::<K>();
            order_laws::<K>();
            reveal(vstd::laws_eq::obeys_concrete_eq);
        }

        /// `entries` is a walk of the table: each entry is one the table
        /// holds, and it holds no other.
        pub(super) closed spec fn lists(&self, entries: Seq<(&'a K, &'a V)>) -> bool {
            &&& forall|i: int| 0 <= i < entries.len() ==>
                (*self.entries)@.contains_key(*(#[trigger] entries[i]).0)
                && (*self.entries)@[*entries[i].0] == *entries[i].1
            &&& forall|at: K| #[trigger] (*self.entries)@.contains_key(at) ==>
                entries.contains((&at, &(*self.entries)@[at]))
        }

        /// What `Table::iter` says of its walk makes it a walk of the table.
        pub(super) proof fn listed_by(&self, entries: Seq<(&'a K, &'a V)>)
            requires
                forall|i: int| 0 <= i < entries.len() ==>
                    (*self.entries)@.contains_key(*(#[trigger] entries[i]).0)
                    && (*self.entries)@[*entries[i].0] == *entries[i].1,
                forall|at: K| #[trigger] (*self.entries)@.contains_key(at) ==>
                    entries.contains((&at, &(*self.entries)@[at])),
            ensures self.lists(entries),
        {
        }

        /// Before the first entry, the scan has seen nothing.
        pub(super) proof fn nothing_seen(&self)
            ensures forall|entries: Seq<(&'a K, &'a V)>|
                least_entry(None, #[trigger] self.seen(entries, 0), (*self.entries)@),
        {
            assert forall|entries: Seq<(&'a K, &'a V)>|
                least_entry(None, #[trigger] self.seen(entries, 0), (*self.entries)@) by {
                assert(firsts(entries, 0) =~= Set::empty());
                assert(self.seen(entries, 0) =~= Set::empty());
            }
        }

        /// One step of the scan: the entry at `upto` becomes the least
        /// when its key is left and comes before the least so far.
        pub(super) proof fn saw(
            &self, entries: Seq<(&'a K, &'a V)>, upto: int, before: Option<(K, &'a V)>, after: Option<(K, &'a V)>,
        )
            requires self.laws(), 0 <= upto < entries.len(), self.lists(entries),
                least_entry(before, self.seen(entries, upto), (*self.entries)@),
                after == if self.beats(*entries[upto].0, before)
                    && names_key((*entries[upto].1).spec_keys(), self.key) {
                    Some((*entries[upto].0, entries[upto].1))
                } else {
                    before
                },
            ensures least_entry(after, self.seen(entries, upto + 1), (*self.entries)@),
                upto + 1 == entries.len() ==> least_entry(after, self.left_keys(), (*self.entries)@),
        {
            assert((*self.entries)@.contains_key(*entries[upto].0));
            let at = *entries[upto].0;
            let keys = (*entries[upto].1).spec_keys();
            firsts_next(entries, upto);
            names_key_named(keys, self.key);
            let seen = self.seen(entries, upto);
            if self.left_keys().contains(at) {
                assert(self.seen(entries, upto + 1) =~= seen.insert(at));
                least_with(entry_key(before), seen, at);
            } else {
                assert(self.seen(entries, upto + 1) =~= seen);
            }
            self.covered(entries, upto + 1, after);
        }

        /// Once a walk that holds every entry of the table is looked at to
        /// its end, the scan has seen every key left.
        pub(super) proof fn covered(&self, entries: Seq<(&'a K, &'a V)>, upto: int, least: Option<(K, &'a V)>)
            ensures upto == entries.len() && self.lists(entries)
                && least_entry(least, self.seen(entries, upto), (*self.entries)@)
                ==> least_entry(least, self.left_keys(), (*self.entries)@),
        {
            if upto == entries.len() && self.lists(entries) {
                assert(entries.take(entries.len() as int) =~= entries);
                assert forall|at: K| self.left_keys().contains(at) implies
                    firsts(entries, entries.len() as int).contains(at) by {
                    let firsts_of = entries.map_values(|entry: (&'a K, &'a V)| *entry.0);
                    assert((*self.entries)@.contains_key(at));
                    assert(entries.contains((&at, &(*self.entries)@[at])));
                    let i = choose|i: int| 0 <= i < entries.len() && entries[i] == (&at, &(*self.entries)@[at]);
                    assert(firsts_of[i] == at);
                    assert(firsts_of.contains(at));
                }
                assert(self.seen(entries, entries.len() as int) =~= self.left_keys());
            }
        }

        /// With no key left, the walk gives nothing more.
        pub(super) proof fn none_left(&self, least: Option<(K, &'a V)>)
            requires least_entry(least, self.left_keys(), (*self.entries)@),
            ensures least is None ==> kept(self.entries, self.listed()).len() == 0,
        {
            if least is None {
                assert(self.listed() =~= Seq::<K>::empty());
            }
        }

        /// The least key left is the next the walk gives, with its value,
        /// and once it is the last key given the rest are left.
        pub(super) proof fn took_least(&self, after: Self, at: K)
            requires self.laws(), least_of(Some(at), self.left_keys()),
                after.entries == self.entries, after.key == self.key, after.last == Some(at),
            ensures kept(self.entries, self.listed()).len() > 0,
                kept(self.entries, self.listed())[0] == (at, &(*self.entries)@[at]),
                kept(after.entries, after.listed()) == kept(self.entries, self.listed()).drop_first(),
                after.listed().len() < self.listed().len(),
        {
            let left = self.left_keys();
            order_laws::<K>();
            least_unique(left, at);
            assert(after.left_keys() =~= left.remove(at)) by {
                assert forall|other: K| after.left_keys().contains(other) implies left.contains(other) by {
                    if let Some(last) = self.last {
                        assert(below(last, at));
                    }
                }
            }
            assert(self.listed() == seq![at] + sorted(left.remove(at)));
            assert(self.listed().drop_first() =~= after.listed());
            kept_front(self.entries, self.listed());
        }

        /// A walk that has given nothing yet lists the keys of every value
        /// that names the key, in order, each with its value.
        pub(super) proof fn lists_all(&self)
            requires self.laws(), self.last is None,
            ensures found_keys(kept(self.entries, self.listed())) == named_keys((*self.entries)@, self.key),
                stored((*self.entries)@, kept(self.entries, self.listed())),
        {
            let named_set = naming((*self.entries)@, self.key);
            sorted_lists(named_set);
            assert forall|k: int| 0 <= k < self.listed().len() implies
                (*self.entries)@.contains_key(#[trigger] self.listed()[k]) by {
                assert(self.listed().to_set().contains(self.listed()[k]));
            }
            kept_all(self.entries, self.listed());
        }
    }

    impl<'a, K: Ord + Copy, V: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Matched<'a, K, V, N> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }

        open(super) spec fn remaining(&self) -> Seq<Self::Item> {
            kept(self.entries, self.listed())
        }

        open(super) spec fn produces(&self) -> Seq<bool> {
            Seq::new(kept(self.entries, self.listed()).len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(self.listed().len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = kept(self.entries, self.listed());
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    /// The values that `matching`'s pass gives are those the tree form's
    /// `matching` gives: the ids of the values that name the key, in id
    /// order, each with its value.
    pub(super) proof fn named_in_ids<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, items: Seq<(Id<T>, &'a T)>, key: T::Key,
    )
        requires arena.valid(), ordered::<T::Key>(), arena.iteration_from(items, 0),
        ensures found_ids(named_in(items, key)) == named_ids(arena, key),
            resolved(arena, named_in(items, key)),
            equal_keys::<T::Key>(),
    {
        broadcast use keyed_contains, id_of_names;
        keys_and_ids_ordered::<T>();
        order_laws::<T::Key>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        named_in_listed(arena, items, key);
        let found = named_in(items, key);
        let pairs = keyed_ids(found, key);
        let wanted = keyed_within(pairs_of(arena), Bound::Included(key), Bound::Included(key));
        assert forall|pair: (T::Key, Id<T>)| pairs.to_set().contains(pair) <==> wanted.contains(pair) by {
            pairs_of_contains(arena, pair);
            arena.generation_resolves(pair.1);
            let id = pair.1;
            if let Some(value) = arena.resolve(id) {
                let keys = value.spec_keys();
                assert(names_key(keys, key) <==> named(keys, key, keys.spec_count() as int)) by {
                    if names_key(keys, key) {
                        let place = choose|place: int| names_at(keys, key, place);
                        assert(keys.spec_place(place) == Some(key));
                    }
                    if named(keys, key, keys.spec_count() as int) {
                        let place = choose|place: int| 0 <= place < keys.spec_count() && keys.spec_place(place) == Some(key);
                        assert(names_at(keys, key, place));
                    }
                }
                arena.resolve_slot(id);
                assert(id.slot_index() < arena.slot_view().len());
                let k = choose|k: int| 0 <= k < items.len() && items[k].0.slot_index() == id.slot_index();
                arena.generation_resolves(items[k].0);
                assert(id_of::<T>((id.slot_index(), id.slot_generation())) == id);
                assert(id_of::<T>((items[k].0.slot_index(), items[k].0.slot_generation())) == items[k].0);
                assert(items[k].0 == id);
                assert forall|j: int| 0 <= j < items.len() && items[j].0 == id implies j == k by {
                    if j < k {
                        assert(items[j].0.slot_index() < items[k].0.slot_index());
                    } else if j > k {
                        assert(items[k].0.slot_index() < items[j].0.slot_index());
                    }
                }
            } else {
                assert forall|j: int| 0 <= j < items.len() implies items[j].0 != id by {}
            }
        }
        assert(pairs.to_set() =~= wanted);
        sorted_unique(wanted, pairs);
        assert(found_ids(found) =~= named_ids(arena, key));
    }
}
