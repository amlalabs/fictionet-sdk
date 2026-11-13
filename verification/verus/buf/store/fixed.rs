//! Verus views, invariants and lemmas for the array containers. The
//! contracts and loop invariants sit on the methods in
//! `buf/src/store/fixed.rs`; each proof step there calls a lemma here.

use vstd::laws_cmp::obeys_cmp;
use vstd::laws_eq::obeys_concrete_eq;
use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;

use super::{Fifo, Seq, Table};

verus! {
    broadcast use {
        vstd::arithmetic::div_mod::group_mod_basics,
        vstd::arithmetic::div_mod::lemma_add_mod_noop,
    };

    /// Where an item moving down from the end sits when `remaining`
    /// places are left to pass, for an item bound for `index` in a
    /// container of `length` items.
    pub(super) open spec fn insertion_place(index: int, length: int, remaining: int) -> int {
        if remaining < index { index }
        else if remaining > length { length }
        else { remaining }
    }

    impl<T, const N: usize> Seq<T, N> {
        pub open(super) spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& forall|i: int| 0 <= i < N ==>
                self.items@[i].is_some() == (i < self.len)
        }

        /// One turn of the loop in `insert`: the new item moves down a place,
        /// or stays where it is once it has reached `index`.
        pub(super) proof fn moved_down(
            original: vstd::seq::Seq<T>, before: Self, after: Self,
            index: int, place: int, step: int, value: T,
        )
            requires
                before.well_formed(),
                0 <= index <= original.len() < N,
                1 <= place < N, place == N - 1 - step,
                before@ == original.insert(insertion_place(index, original.len() as int, place), value),
                if index < place && place < before.len {
                    after.len == before.len && after.items@ == before.items@
                        .update(place - 1, before.items@[place]).update(place, before.items@[place - 1])
                } else {
                    after == before
                },
            ensures
                after.well_formed(),
                after@ == original.insert(
                    insertion_place(index, original.len() as int, N - 2 - step), value),
        {
            original.insert_ensures(insertion_place(index, original.len() as int, place), value);
            original.insert_ensures(insertion_place(index, original.len() as int, place - 1), value);
            if index < place && place < before.len {
                assert(after@ =~= before@.update(place - 1, before@[place])
                    .update(place, before@[place - 1]));
            }
            assert(after@ =~= original.insert(
                insertion_place(index, original.len() as int, place - 1), value));
        }
    }

    impl<T, const N: usize> View for Seq<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            vstd::seq::Seq::new(self.len as nat, |i: int| self.items@[i].unwrap())
        }
    }

    impl<T, const N: usize> Fifo<T, N> {
        /// The occupied ring has a valid head and fits in the array.
        pub open(super) spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& if N == 0 { self.head == 0 } else { self.head < N }
            &&& forall|i: int| 0 <= i < self.len ==>
                #[trigger] self.occupied(i)
        }

        /// Whether a logical place in the ring holds an item.
        pub open(super) spec fn occupied(&self, index: int) -> bool {
            self.items@[(self.head as int + index) % (N as int)].is_some()
        }

        /// The physical places, including currently empty ones.
        pub open(super) spec fn places(&self) -> vstd::seq::Seq<Option<T>> {
            self.items@
        }

        /// The number of occupied places.
        pub open(super) spec fn count(&self) -> nat {
            self.len as nat
        }

        /// The physical index at the front of the ring.
        pub open(super) spec fn head(&self) -> nat {
            self.head as nat
        }

        /// The place at the head holds the first item.
        pub(super) proof fn front_place(&self)
            requires self.well_formed(), self.len > 0,
            ensures self.items@[self.head as int] == Some(self@[0]),
        {
            vstd::arithmetic::div_mod::lemma_small_mod(self.head as nat, N as nat);
            assert(self.occupied(0));
        }

        /// `push_back` fills the place after the last item and keeps every other.
        pub(super) proof fn pushed_back(before: Self, after: Self, value: T)
            requires
                before.well_formed(), before.len < N,
                after.head == before.head, after.len == before.len + 1,
                after.items@ == before.items@.update(
                    ((before.head + before.len) % (N as int)) as int, Some(value)),
            ensures after.well_formed(), after@ == before@.push(value),
        {
            assert forall|i: int| #![trigger (before.head as int + i) % (N as int)] 0 <= i < before.len implies
                (before.head as int + i) % (N as int) != (before.head as int + before.len as int) % (N as int)
                && before.occupied(i) by {
                vstd::arithmetic::div_mod::lemma_mod_equivalence(
                    before.head as int + before.len as int, before.head as int + i, N as int);
                vstd::arithmetic::div_mod::lemma_small_mod((before.len as int - i) as nat, N as nat);
            }
            assert(after@ =~= before@.push(value));
        }

        /// `pop_front` empties the head place and moves the head on by one.
        pub(super) proof fn popped_front(before: Self, after: Self)
            requires
                before.well_formed(), before.len > 0,
                after.items@ == before.items@.update(before.head as int, None),
                after.head == (before.head + 1) % (N as int), after.len == before.len - 1,
            ensures
                before.items@[before.head as int] == Some(before@[0]),
                after.well_formed(), after@ == before@.subrange(1, before@.len() as int),
        {
            before.front_place();
            assert forall|i: int| #![trigger ((before.head as int + 1) % (N as int) + i) % (N as int)] 0 <= i < before.len - 1 implies
                ((before.head as int + 1) % (N as int) + i) % (N as int)
                    == (before.head as int + 1 + i) % (N as int)
                && (before.head as int + 1 + i) % (N as int) != before.head
                && before.occupied(i + 1) by {
                vstd::arithmetic::div_mod::lemma_add_mod_noop(before.head as int + 1, i, N as int);
                vstd::arithmetic::div_mod::lemma_mod_equivalence(before.head as int + 1 + i, before.head as int, N as int);
                vstd::arithmetic::div_mod::lemma_small_mod((1 + i) as nat, N as nat);
                assert(before.occupied(i + 1));
            }
            assert(after@ =~= before@.subrange(1, before@.len() as int));
        }
    }

    impl<T, const N: usize> View for Fifo<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            vstd::seq::Seq::new(self.len as nat, |i: int|
                self.items@[(self.head as int + i) % (N as int)].unwrap())
        }
    }

    impl<K, V, const N: usize> Table<K, V, N> {
        /// The entry stored at a logical position.
        pub open(super) spec fn entry(&self, index: int) -> (K, V) {
            self.entries@[index].unwrap()
        }

        /// The physical entries, including empty places.
        pub open(super) spec fn places(&self) -> vstd::seq::Seq<Option<(K, V)>> {
            self.entries@
        }

        /// The number of occupied places.
        pub open(super) spec fn count(&self) -> nat {
            self.len as nat
        }
    }

    /// This trusted standard library contract exchanges a value with its destination.
    #[verifier::external_fn_specification]
    pub fn replace_value<T>(destination: &mut T, value: T) -> (previous: T)
        ensures previous == *old(destination), *final(destination) == value,
    {
        std::mem::replace(destination, value)
    }

    impl<K: Ord, V, const N: usize> Table<K, V, N> {
        /// The ordered prefix has one map binding for each live place.
        pub(super) proof fn map_size(&self)
            requires self.well_formed(),
            ensures self@.len() == self.len,
        {
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            assert forall|i: int, j: int| 0 <= i < j < keys.len() implies keys[i] != keys[j] by {
                assert(self.entry(i).0 != self.entry(j).0);
            }
            assert(keys.no_duplicates());
            keys.unique_seq_to_set();
        }

        /// Comparison equality identifies the same raw key under concrete equality.
        proof fn comparison_equal(left: K, right: K)
            requires obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
            ensures (left.cmp_spec(&right) is Equal) <==> left == right,
        {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }

        /// What `find` learns at place `at`, having passed every key below it:
        /// the comparison it makes, and where the key is not when it stops.
        pub(super) proof fn compared(&self, at: int, key: K)
            requires
                self.well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(), 0 <= at < N, at <= self.len,
                forall|i: int| 0 <= i < at ==>
                    ((#[trigger] self.entry(i)).0.cmp_spec(&key) is Less) && self.entry(i).0 != key,
            ensures
                K::obeys_cmp_spec(),
                self.entries@[at] is None ==> at == self.len && !self@.contains_key(key),
                self.entries@[at] is Some ==> at < self.len && {
                    let here = self.entry(at).0;
                    &&& (here.cmp_spec(&key) is Equal) == (here == key)
                    &&& here.cmp_spec(&key) is Less ==> here != key
                    &&& here.cmp_spec(&key) is Greater ==> !self@.contains_key(key)
                        && forall|i: int| at <= i < self.len ==>
                            key.cmp_spec(&(#[trigger] self.entry(i)).0) is Less
                },
        {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            keys.to_set_ensures();
            if self.entries@[at] is None {
                assert(at == self.len);
                if self@.contains_key(key) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
                    assert(self.entry(i).0 != key);
                }
            } else {
                let here = self.entry(at).0;
                Self::comparison_equal(here, key);
                if here.cmp_spec(&key) is Greater {
                    assert forall|i: int| 0 <= i < self.len implies (#[trigger] self.entry(i)).0 != key by {
                        if i > at {
                            assert(here.cmp_spec(&self.entry(i).0) is Less);
                        } else if i == at {
                            assert(self.entry(i).0 == here);
                        }
                    }
                    assert forall|i: int| at <= i < self.len implies
                        key.cmp_spec(&(#[trigger] self.entry(i)).0) is Less by {
                        if i > at {
                            assert(here.cmp_spec(&self.entry(i).0) is Less);
                        }
                    }
                }
            }
        }

        /// Live entries form a strictly ordered prefix without duplicate keys.
        pub open(super) spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& forall|i: int| 0 <= i < N ==>
                (#[trigger] self.entries@[i]).is_some() == (i < self.len)
            &&& forall|i: int, j: int| 0 <= i < j < self.len ==>
                (#[trigger] self.entry(i)).0 != (#[trigger] self.entry(j)).0
                && self.entry(i).0.cmp_spec(&self.entry(j).0) is Less
        }

        /// Each live array entry is represented by exactly its value in the map.
        pub(super) proof fn entry_in_map(&self, index: int)
            requires self.well_formed(), 0 <= index < self.len,
            ensures self@.contains_key(self.entry(index).0),
                self@[self.entry(index).0] == self.entry(index).1,
        {
            assert(self.entries@[index] == Some(self.entry(index)));
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            keys.to_set_ensures();
            assert(keys[index] == self.entry(index).0);
            assert(exists|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == self.entry(index).0);
            let selected = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == self.entry(index).0;
            assert(selected == index);
        }

        /// The least key is at the first place.
        pub(super) proof fn first_least(&self)
            requires self.well_formed(), self.len > 0,
            ensures
                self@.contains_key(self.entry(0).0), self@[self.entry(0).0] == self.entry(0).1,
                forall|other: K| #[trigger] self@.contains_key(other) && other != self.entry(0).0 ==>
                    self.entry(0).0.cmp_spec(&other) is Less,
        {
            self.entry_in_map(0);
            assert forall|other: K| #[trigger] self@.contains_key(other) && other != self.entry(0).0 implies
                self.entry(0).0.cmp_spec(&other) is Less by {
                let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == other;
                assert(i > 0);
            }
        }

        /// Changing one value preserves all keys and every other map entry.
        pub(super) proof fn value_changed(&self, after: Self, index: int)
            requires self.well_formed(), 0 <= index < self.len,
                after.len == self.len,
                after.places() == self.places().update(index, Some((self.entry(index).0, after.entry(index).1))),
            ensures after.well_formed(),
                after@ == self@.insert(self.entry(index).0, after.entry(index).1),
        {
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            let after_keys = vstd::seq::Seq::new(after.len as nat, |i: int| after.entry(i).0);
            assert(keys =~= after_keys);
            assert forall|i: int| 0 <= i < N implies
                (#[trigger] after.entries@[i]).is_some() == (i < after.len) by {
                assert(self.entries@[i].is_some() == (i < self.len));
            }
            assert forall|i: int, j: int| 0 <= i < j < after.len implies
                (#[trigger] after.entry(i)).0 != (#[trigger] after.entry(j)).0
                && after.entry(i).0.cmp_spec(&after.entry(j).0) is Less by {
                assert(after.entry(i).0 == self.entry(i).0);
                assert(after.entry(j).0 == self.entry(j).0);
            }
            assert(after.well_formed());
            keys.to_set_ensures();
            self.entry_in_map(index);
            vstd::map::assert_maps_equal!(after@, self@.insert(self.entry(index).0, after.entry(index).1), key => {
                if self@.contains_key(key) {
                    let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == key;
                    self.entry_in_map(i);
                    after.entry_in_map(i);
                    if i != index {
                        assert(self.entry(i).0 != self.entry(index).0);
                    }
                }
            });
        }

        /// What `get_mut` hands out at a found place: any value written
        /// through it keeps the table well formed and changes one binding.
        pub(super) proof fn value_changeable(&self, at: int, key: K)
            requires self.well_formed(), 0 <= at < self.len, self.entry(at).0 == key,
            ensures
                self@.contains_key(key), self@[key] == self.entry(at).1,
                forall|after: Self| #![trigger after.well_formed()] #![trigger after.view()]
                    after.len == self.len
                    && after.places() == self.places().update(at, Some((key, after.entry(at).1)))
                    ==> after.well_formed() && after@ == self@.insert(key, after.entry(at).1),
        {
            self.entry_in_map(at);
            assert forall|after: Self| #![trigger after.well_formed()] #![trigger after.view()]
                after.len == self.len
                && after.places() == self.places().update(at, Some((key, after.entry(at).1)))
                implies after.well_formed() && after@ == self@.insert(key, after.entry(at).1) by {
                self.value_changed(after, at);
            }
        }

        /// Removing a live place shifts later entries and removes exactly its key.
        pub(super) proof fn entry_removed(&self, after: Self, index: int)
            requires self.well_formed(), 0 <= index < self.len,
                after.len + 1 == self.len,
                after.places() == self.places().remove(index).insert(self.len as int - 1, None),
            ensures after.well_formed(), after@ == self@.remove(self.entry(index).0),
        {
            self.places().remove_ensures(index);
            self.places().remove(index).insert_ensures(self.len as int - 1, None);
            assert forall|i: int| 0 <= i < N implies
                (#[trigger] after.entries@[i]).is_some() == (i < after.len) by {
                if i < index { assert(self.entries@[i].is_some() == (i < self.len)); }
                else if i < after.len { assert(self.entries@[i + 1].is_some()); }
                else if i >= self.len { assert(self.entries@[i].is_none()); }
            }
            assert forall|i: int, j: int| 0 <= i < j < after.len implies
                (#[trigger] after.entry(i)).0 != (#[trigger] after.entry(j)).0
                && after.entry(i).0.cmp_spec(&after.entry(j).0) is Less by {
                let left = if i < index { i } else { i + 1 };
                let right = if j < index { j } else { j + 1 };
                assert(after.entry(i) == self.entry(left));
                assert(after.entry(j) == self.entry(right));
            }
            assert(after.well_formed());
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            let after_keys = vstd::seq::Seq::new(after.len as nat, |i: int| after.entry(i).0);
            keys.to_set_ensures();
            after_keys.to_set_ensures();
            self.entry_in_map(index);
            vstd::map::assert_maps_equal!(after@, self@.remove(self.entry(index).0), key => {
                if after@.contains_key(key) {
                    let i = choose|i: int| 0 <= i < after.len && (#[trigger] after.entry(i)).0 == key;
                    let before_i = if i < index { i } else { i + 1 };
                    assert(after.entry(i) == self.entry(before_i));
                    self.entry_in_map(before_i);
                    after.entry_in_map(i);
                    assert(self.entry(before_i).0 != self.entry(index).0);
                }
                if self@.contains_key(key) && key != self.entry(index).0 {
                    let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == key;
                    let after_i = if i < index { i } else { i - 1 };
                    assert(i != index);
                    assert(after.entry(after_i) == self.entry(i));
                    after.entry_in_map(after_i);
                }
            });
        }

        /// Inserting at the ordered position preserves the table and adds one binding.
        pub(super) proof fn entry_inserted(&self, after: Self, index: int, key: K, value: V)
            requires self.well_formed(), 0 <= index <= self.len < N,
                !self@.contains_key(key),
                after.len == self.len + 1,
                after.places() == self.places().insert(index, Some((key, value))).drop_last(),
                forall|i: int| 0 <= i < index ==>
                    (#[trigger] self.entry(i)).0.cmp_spec(&key) is Less,
                forall|i: int| index <= i < self.len ==>
                    key.cmp_spec(&(#[trigger] self.entry(i)).0) is Less,
            ensures after.well_formed(), after@ == self@.insert(key, value),
        {
            self.places().insert_ensures(index, Some((key, value)));
            assert forall|i: int| 0 <= i < N implies
                (#[trigger] after.entries@[i]).is_some() == (i < after.len) by {
                if i < index { assert(self.entries@[i].is_some()); }
                else if i > index { assert(self.entries@[i - 1].is_some() == (i - 1 < self.len)); }
            }
            assert forall|i: int, j: int| 0 <= i < j < after.len implies
                (#[trigger] after.entry(i)).0 != (#[trigger] after.entry(j)).0
                && after.entry(i).0.cmp_spec(&after.entry(j).0) is Less by {
                if i == index {
                    assert(after.entry(j) == self.entry(j - 1));
                    self.entry_in_map(j - 1);
                } else if j == index {
                    assert(after.entry(i) == self.entry(i));
                    self.entry_in_map(i);
                } else {
                    let left = if i < index { i } else { i - 1 };
                    let right = if j < index { j } else { j - 1 };
                    assert(after.entry(i) == self.entry(left));
                    assert(after.entry(j) == self.entry(right));
                }
            }
            assert(after.well_formed());
            let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
            let after_keys = vstd::seq::Seq::new(after.len as nat, |i: int| after.entry(i).0);
            keys.to_set_ensures();
            after_keys.to_set_ensures();
            after.entry_in_map(index);
            vstd::map::assert_maps_equal!(after@, self@.insert(key, value), candidate => {
                if candidate != key && after@.contains_key(candidate) {
                    let i = choose|i: int| 0 <= i < after.len && (#[trigger] after.entry(i)).0 == candidate;
                    assert(i != index);
                    let before_i = if i < index { i } else { i - 1 };
                    assert(after.entry(i) == self.entry(before_i));
                    self.entry_in_map(before_i);
                    after.entry_in_map(i);
                }
                if self@.contains_key(candidate) {
                    let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == candidate;
                    let after_i = if i < index { i } else { i + 1 };
                    assert(after.entry(after_i) == self.entry(i));
                    after.entry_in_map(after_i);
                }
            });
        }

        /// Writing a new entry after the last one is inserting it there.
        pub(super) proof fn appended(before: Self, after: Self, entry: (K, V))
            requires
                before.well_formed(), before.len < N, after.len == before.len + 1,
                after.places() == before.places().update(before.len as int, Some(entry)),
            ensures after.places() == before.places().insert(before.len as int, Some(entry)).drop_last(),
        {
            before.places().insert_ensures(before.len as int, Some(entry));
            assert(after.places() =~= before.places().insert(before.len as int, Some(entry)).drop_last());
        }

        /// One turn of the loop in `insert`: the new entry moves down a
        /// place, or stays where it is once it has reached `at`.
        pub(super) proof fn entry_moved_down(
            original: vstd::seq::Seq<Option<(K, V)>>, before: Self, after: Self,
            at: int, length: int, place: int, step: int, entry: (K, V),
        )
            requires
                1 <= place < N, place == N - 1 - step, 0 <= at <= length < N, original.len() == N, before.len == length + 1,
                before.places() == original.insert(
                    insertion_place(at, length, place), Some(entry)).drop_last(),
                if at < place && place < before.len {
                    after.len == before.len && after.entries@ == before.entries@
                        .update(place - 1, before.entries@[place]).update(place, before.entries@[place - 1])
                } else {
                    after == before
                },
            ensures
                after.len == before.len,
                after.places() == original.insert(
                    insertion_place(at, length, N - 2 - step), Some(entry)).drop_last(),
        {
            original.insert_ensures(insertion_place(at, length, place), Some(entry));
            original.insert_ensures(insertion_place(at, length, place - 1), Some(entry));
            assert(after.places() =~= original.insert(
                insertion_place(at, length, place - 1), Some(entry)).drop_last());
        }

        /// Taking an empty place leaves the table as it was.
        pub(super) proof fn nothing_taken(before: Self, after: Self, at: int)
            requires
                0 <= at < N, before.entries@[at] is None,
                after.len == before.len, after.entries@ == before.entries@.update(at, None),
            ensures after == before,
        {
            assert(after.entries@ =~= before.entries@);
            assert(after.entries =~= before.entries);
        }

        /// Emptying place `at` is removing its entry and putting a gap there.
        pub(super) proof fn emptied(before: Self, after: Self, at: int)
            requires
                0 <= at < N, after.len == before.len,
                after.entries@ == before.entries@.update(at, None),
            ensures after.places() == before.places().remove(at).insert(at, None),
        {
            before.places().remove_ensures(at);
            before.places().remove(at).insert_ensures(at, None);
            assert(after.places() =~= before.places().remove(at).insert(at, None));
        }

        /// One turn of the loop in `take`: the gap moves up a place, or
        /// stays where it is once it has passed the last entry.
        pub(super) proof fn gap_moved_up(
            original: vstd::seq::Seq<Option<(K, V)>>, before: Self, after: Self,
            at: int, length: int, place: int,
        )
            requires
                0 <= place, place + 1 < N, 0 <= at <= length < N, original.len() == N, before.len == length + 1,
                before.places() == original.remove(at).insert(
                    insertion_place(at, length, place), None),
                if at <= place && place + 1 < before.len {
                    after.len == before.len && after.entries@ == before.entries@
                        .update(place, before.entries@[place + 1]).update(place + 1, before.entries@[place])
                } else {
                    after == before
                },
            ensures
                after.len == before.len,
                after.places() == original.remove(at).insert(
                    insertion_place(at, length, place + 1), None),
        {
            original.remove(at).insert_ensures(insertion_place(at, length, place), None);
            original.remove(at).insert_ensures(insertion_place(at, length, place + 1), None);
            assert(after.places() =~= original.remove(at).insert(
                insertion_place(at, length, place + 1), None));
        }
    }

    impl<K, V, const N: usize> View for Table<K, V, N> {
        type V = vstd::map::Map<K, V>;

        open(super) spec fn view(&self) -> Self::V {
            vstd::map::Map::new(
                vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0).to_set(),
                |key: K| self.entry(choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == key).1,
            )
        }
    }
}
