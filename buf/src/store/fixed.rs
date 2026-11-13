//! The containers as arrays of `N` places with a length, for Kani, where
//! `N` is the container's proof size, [`FIXED_PLACES`] unless its
//! declaration says otherwise. Each call is a plain scan of the array, and
//! nothing is allocated. Each panics when it is full.
//!
//! Every loop, iterators included, counts over the place numbers `0..N`,
//! so none runs more than `N` times, and a place past the length is passed
//! over by a test on the length. A loop that stops at the length instead
//! was tried and cost more: Kani often cannot see what the length is,
//! unrolls such a loop to the harness's bound, and keeps every turn. Over
//! the arena's harnesses it doubled the formula of a one-call harness and
//! took one that had passed past the 12 GiB cap. A harness over these
//! containers keeps its bound a little above the largest proof size it
//! reaches.
//!
//! In each, the places below the length hold an item and the places from
//! the length on are empty.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

use super::FIXED_PLACES;
use crate::{Audit, Fork};

#[cfg(all(verus_keep_ghost, verus_fixed))]
use vstd::prelude::*;

/// A sequence of items, added and taken at the end.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_verify)]
pub struct Seq<T, const N: usize = FIXED_PLACES> {
    items: [Option<T>; N],
    len: usize,
}

#[cfg(all(verus_keep_ghost, verus_fixed))]
vstd::prelude::verus! {
    spec fn insertion_place(index: int, length: int, remaining: int) -> int {
        if remaining < index { index }
        else if remaining > length { length }
        else { remaining }
    }

    impl<T, const N: usize> Seq<T, N> {
        pub closed spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& forall|i: int| 0 <= i < N ==>
                self.items@[i].is_some() == (i < self.len)
        }
    }

    impl<T, const N: usize> vstd::view::View for Seq<T, N> {
        type V = vstd::seq::Seq<T>;

        closed spec fn view(&self) -> Self::V {
            vstd::seq::Seq::new(self.len as nat, |i: int| self.items@[i].unwrap())
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_verify)]
impl<T, const N: usize> Seq<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub const fn new() -> Seq<T, N> {
        Seq {
            items: [const { None }; N],
            len: 0,
        }
    }

    /// Room is fixed in this form, so `capacity` is not used.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn with_capacity(capacity: usize) -> Seq<T, N> {
        let _ = capacity;
        Seq::new()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        ensures result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        ensures result == (self@.len() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        ensures result == N
    ))]
    pub fn capacity(&self) -> usize {
        N
    }

    /// # Panics
    ///
    /// When all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(
        requires old(self).well_formed(), old(self)@.len() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.push(value)
    ))]
    pub fn push(&mut self, value: T) {
        assert!(self.len < N, "a fixed sequence is full");
        self.items[self.len] = Some(value);
        self.len += 1;
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            old(self)@.len() == 0 ==> result == None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> result == Some(old(self)@.last())
                && final(self)@ == old(self)@.drop_last()
    ))]
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        self.items[self.len].take()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(),
        ensures
            index < self@.len() ==> result == Some(&self@[index as int]),
            index >= self@.len() ==> result == None
    ))]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index < self.len {
            self.items[index].as_ref()
        } else {
            None
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            index < old(self)@.len() ==> result.is_some()
                && *result.unwrap() == old(self)@[index as int]
                && final(self)@ == old(self)@.update(index as int, *final(result.unwrap())),
            index >= old(self)@.len() ==> result.is_none() && final(self)@ == old(self)@
    ))]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index < self.len {
            self.items[index].as_mut()
        } else {
            None
        }
    }

    /// # Panics
    ///
    /// If `index` is past the end, or all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(
        requires old(self).well_formed(), index <= old(self)@.len(), old(self)@.len() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.insert(index as int, value)
    ))]
    pub fn insert(&mut self, index: usize, value: T) {
        assert!(index <= self.len, "an insert past the end of a sequence");
        self.push(value);
        // The new item is at the end; move it down to `index`.
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(progress =>
            invariant
                old(self).well_formed(),
                index <= old(self)@.len() < N,
                self.well_formed(),
                self@ == old(self)@.insert(
                    insertion_place(index as int, old(self)@.len() as int,
                        N as int - 1 - progress.index@), value),
        ))]
        for place in (1..N).rev() {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                assert(place as int == N as int - 1 - progress.index@);
                old(self)@.insert_ensures(
                    insertion_place(index as int, old(self)@.len() as int, place as int), value);
            }
            if index < place && place < self.len {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                let before = verus_exec_expr!(Ghost(self@));
                self.items.swap(place - 1, place);
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                vstd::prelude::proof! {
                    assert(self@ =~= before@.update(place as int - 1, before@[place as int])
                        .update(place as int, before@[place as int - 1]));
                }
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self)@.insert_ensures(
                    insertion_place(index as int, old(self)@.len() as int, place as int - 1), value);
                assert(self@ =~= old(self)@.insert(
                    insertion_place(index as int, old(self)@.len() as int,
                        N as int - 2 - progress.index@), value));
            }
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn partition_point(&self, mut pred: impl FnMut(&T) -> bool) -> usize {
        for index in 0..N {
            match self.get(index) {
                Some(item) if pred(item) => {}
                _ => return index.min(self.len),
            }
        }
        self.len
    }

    /// The items are the places up to the first empty one. Each step of
    /// the iterator looks at one place, with no loop of its own, so a
    /// loop over a sequence unrolls once per place and not once per
    /// place for each place.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.items.iter().map_while(Option::as_ref)
    }
}

impl<T, const N: usize> Default for Seq<T, N> {
    fn default() -> Seq<T, N> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front. The items
/// sit in a ring that starts at `head`.
#[derive(Fork, Audit)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_verify)]
pub struct Fifo<T, const N: usize = FIXED_PLACES> {
    items: [Option<T>; N],
    head: usize,
    len: usize,
}

#[cfg(all(verus_keep_ghost, verus_fixed))]
vstd::prelude::verus! {
    broadcast use {
        vstd::arithmetic::div_mod::group_mod_basics,
        vstd::arithmetic::div_mod::lemma_add_mod_noop,
    };

    impl<T, const N: usize> Fifo<T, N> {
        /// The occupied ring has a valid head and fits in the array.
        pub closed spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& if N == 0 { self.head == 0 } else { self.head < N }
            &&& forall|i: int| 0 <= i < self.len ==>
                #[trigger] self.occupied(i)
        }

        /// Whether a logical place in the ring holds an item.
        pub closed spec fn occupied(&self, index: int) -> bool {
            self.items@[(self.head as int + index) % (N as int)].is_some()
        }

        /// The physical places, including currently empty ones.
        pub closed spec fn places(&self) -> vstd::seq::Seq<Option<T>> {
            self.items@
        }

        /// The number of occupied places.
        pub closed spec fn count(&self) -> nat {
            self.len as nat
        }

        /// The physical index at the front of the ring.
        pub closed spec fn head(&self) -> nat {
            self.head as nat
        }
    }

    impl<T, const N: usize> vstd::view::View for Fifo<T, N> {
        type V = vstd::seq::Seq<T>;

        closed spec fn view(&self) -> Self::V {
            vstd::seq::Seq::new(self.len as nat, |i: int|
                self.items@[(self.head as int + i) % (N as int)].unwrap())
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_verify)]
impl<T, const N: usize> Fifo<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub const fn new() -> Fifo<T, N> {
        Fifo {
            items: [const { None }; N],
            head: 0,
            len: 0,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        ensures result == self.count()
    ))]
    pub fn len(&self) -> usize {
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        ensures result == (self.count() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// # Panics
    ///
    /// When all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(
        requires old(self).well_formed(), old(self).count() < N,
            old(self).head() + old(self).count() <= usize::MAX,
        ensures final(self).well_formed(), final(self).count() == old(self).count() + 1,
            final(self)@ == old(self)@.push(value),
            final(self).head() == old(self).head(),
            final(self).places() == old(self).places().update(
                ((old(self).head() + old(self).count()) % (N as nat)) as int, Some(value))
    ))]
    pub fn push_back(&mut self, value: T) {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        let before = verus_exec_expr!(Ghost(self@));
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            assert forall|i: int| #![trigger (self.head as int + i) % (N as int)] 0 <= i < self.len implies
                (self.head as int + i) % (N as int) != (self.head as int + self.len as int) % (N as int)
                && self.occupied(i) by {
                vstd::arithmetic::div_mod::lemma_mod_equivalence(
                    self.head as int + self.len as int, self.head as int + i, N as int);
                vstd::arithmetic::div_mod::lemma_small_mod((self.len as int - i) as nat, N as nat);
            }
        }
        assert!(self.len < N, "a fixed queue is full");
        self.items[(self.head + self.len) % N] = Some(value);
        self.len += 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            assert(self@ =~= before@.push(value));
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(),
        ensures final(self).well_formed(),
            old(self).count() == 0 ==> final(self)@ == old(self)@,
            old(self).count() > 0 ==> result == Some(old(self)@[0])
                && final(self)@ == old(self)@.subrange(1, old(self)@.len() as int),
            old(self).count() == 0 ==> result == None && final(self).places() == old(self).places()
                && final(self).count() == old(self).count() && final(self).head() == old(self).head(),
            old(self).count() > 0 ==> result == old(self).places()[old(self).head() as int]
                && final(self).places() == old(self).places().update(old(self).head() as int, None)
                && final(self).count() + 1 == old(self).count()
                && final(self).head() == (old(self).head() + 1) % (N as nat)
    ))]
    pub fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        let before = verus_exec_expr!(Ghost(self@));
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            vstd::arithmetic::div_mod::lemma_small_mod(self.head as nat, N as nat);
            assert(self.occupied(0));
            assert(self.items@[self.head as int].is_some());
            assert forall|i: int| #![trigger ((self.head as int + 1) % (N as int) + i) % (N as int)] 0 <= i < self.len - 1 implies
                ((self.head as int + 1) % (N as int) + i) % (N as int)
                    == (self.head as int + 1 + i) % (N as int)
                && (self.head as int + 1 + i) % (N as int) != self.head
                && self.occupied(i + 1) by {
                vstd::arithmetic::div_mod::lemma_add_mod_noop(self.head as int + 1, i, N as int);
                vstd::arithmetic::div_mod::lemma_mod_equivalence(self.head as int + 1 + i, self.head as int, N as int);
                vstd::arithmetic::div_mod::lemma_small_mod((1 + i) as nat, N as nat);
                assert(self.occupied(i + 1));
            }
        }
        let value = self.items[self.head].take();
        self.head = (self.head + 1) % N;
        self.len -= 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            assert(self@ =~= before@.subrange(1, before@.len() as int));
        }
        value
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(),
        ensures result == if self@.len() == 0 { None } else { Some(&self@[0]) },
        match result {
            Some(value) => self.count() > 0 && self.places()[self.head() as int] == Some(*value),
            None => self.count() == 0 || self.places()[self.head() as int] == None,
        }
    ))]
    pub fn front(&self) -> Option<&T> {
        if self.len == 0 {
            None
        } else {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                vstd::arithmetic::div_mod::lemma_small_mod(self.head as nat, N as nat);
                assert(self.occupied(0));
                assert(self.items@[self.head as int].is_some());
            }
            self.items[self.head].as_ref()
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..N)
            .filter(|&at| at < self.len)
            .filter_map(|at| self.items[(self.head + at) % N].as_ref())
    }
}

impl<T, const N: usize> Default for Fifo<T, N> {
    fn default() -> Fifo<T, N> {
        Fifo::new()
    }
}

/// Two queues are equal when they hold equal items in the same order,
/// wherever in the array each ring starts, as two `VecDeque`s are.
impl<T: PartialEq, const N: usize> PartialEq for Fifo<T, N> {
    fn eq(&self, other: &Fifo<T, N>) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq, const N: usize> Eq for Fifo<T, N> {}

/// Hashes the length and the items in order, so equal queues hash alike.
impl<T: Hash, const N: usize> Hash for Fifo<T, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len.hash(state);
        for item in self.iter() {
            item.hash(state);
        }
    }
}

/// Values by key. The entries are kept in key order in the places below
/// the length.
#[derive(Fork, Audit)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_verify)]
pub struct Table<K, V, const N: usize = FIXED_PLACES> {
    entries: [Option<(K, V)>; N],
    len: usize,
}

#[cfg(all(verus_keep_ghost, verus_fixed))]
vstd::prelude::verus! {
    impl<K, V, const N: usize> Table<K, V, N> {
        /// The entry stored at a logical position.
        pub closed spec fn entry(&self, index: int) -> (K, V) {
            self.entries@[index].unwrap()
        }

        /// The physical entries, including empty places.
        pub closed spec fn places(&self) -> vstd::seq::Seq<Option<(K, V)>> {
            self.entries@
        }

        /// The number of occupied places.
        pub closed spec fn count(&self) -> nat {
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
        proof fn map_size(&self)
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
            requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
            ensures (vstd::std_specs::cmp::OrdSpec::cmp_spec(&left, &right) is Equal) <==> left == right,
        {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }

        /// Live entries form a strictly ordered prefix without duplicate keys.
        pub closed spec fn well_formed(&self) -> bool {
            &&& self.len <= N
            &&& forall|i: int| 0 <= i < N ==>
                (#[trigger] self.entries@[i]).is_some() == (i < self.len)
            &&& forall|i: int, j: int| 0 <= i < j < self.len ==>
                (#[trigger] self.entry(i)).0 != (#[trigger] self.entry(j)).0
                && vstd::std_specs::cmp::OrdSpec::cmp_spec(&self.entry(i).0, &self.entry(j).0) is Less
        }

        /// Each live array entry is represented by exactly its value in the map.
        proof fn entry_in_map(&self, index: int)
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

        /// Changing one value preserves all keys and every other map entry.
        proof fn value_changed(&self, after: Self, index: int)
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
                && vstd::std_specs::cmp::OrdSpec::cmp_spec(&after.entry(i).0, &after.entry(j).0) is Less by {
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

        /// Removing a live place shifts later entries and removes exactly its key.
        proof fn entry_removed(&self, after: Self, index: int)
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
                && vstd::std_specs::cmp::OrdSpec::cmp_spec(&after.entry(i).0, &after.entry(j).0) is Less by {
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
        proof fn entry_inserted(&self, after: Self, index: int, key: K, value: V)
            requires self.well_formed(), 0 <= index <= self.len < N,
                !self@.contains_key(key),
                after.len == self.len + 1,
                after.places() == self.places().insert(index, Some((key, value))).drop_last(),
                forall|i: int| 0 <= i < index ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&(#[trigger] self.entry(i)).0, &key) is Less,
                forall|i: int| index <= i < self.len ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &(#[trigger] self.entry(i)).0) is Less,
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
                && vstd::std_specs::cmp::OrdSpec::cmp_spec(&after.entry(i).0, &after.entry(j).0) is Less by {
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
    }

    impl<K, V, const N: usize> vstd::view::View for Table<K, V, N> {
        type V = vstd::map::Map<K, V>;

        closed spec fn view(&self) -> Self::V {
            vstd::map::Map::new(
                vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0).to_set(),
                |key: K| self.entry(choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == key).1,
            )
        }
    }
}

impl<K: Ord, V, const N: usize> Table<K, V, N> {
    pub const fn new() -> Table<K, V, N> {
        Table {
            entries: [const { None }; N],
            len: 0,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(),
        ensures result == self.count(), result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            self.map_size();
        }
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(),
        ensures result == (self.count() == 0), result == self@.is_empty()
    ))]
    pub fn is_empty(&self) -> bool {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            self.map_size();
        }
        self.len == 0
    }

    /// Where `key` is, or where it would go, and whether it is there.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(), vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures result.0 <= self.count(),
            result.1 ==> result.0 < self.count() && self.entry(result.0 as int).0 == *key,
            !result.1 ==> !self@.contains_key(*key),
            forall|i: int| 0 <= i < result.0 ==>
                vstd::std_specs::cmp::OrdSpec::cmp_spec(&(#[trigger] self.entry(i)).0, key) is Less,
            !result.1 ==> forall|i: int| result.0 <= i < self.count() ==>
                vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &(#[trigger] self.entry(i)).0) is Less
    ))]
    fn find(&self, key: &K) -> (usize, bool) {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
        }
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(
            invariant
                self.well_formed(),
                vstd::laws_cmp::obeys_cmp::<K>(),
                vstd::laws_eq::obeys_concrete_eq::<K>(),
                at <= self.len,
                forall|i: int| 0 <= i < at ==>
                    (vstd::std_specs::cmp::OrdSpec::cmp_spec(&(#[trigger] self.entry(i)).0, key) is Less)
                    && self.entry(i).0 != *key,
        ))]
        for at in 0..N {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                reveal(vstd::laws_eq::obeys_concrete_eq);
                reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
                reveal(vstd::laws_cmp::obeys_cmp_ord);
                reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
                let keys = vstd::seq::Seq::new(self.len as nat, |i: int| self.entry(i).0);
                keys.to_set_ensures();
            }
            let Some((here, _)) = &self.entries[at] else {
                return (at, false);
            };
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                assert(self.entry(at as int).0 == *here);
                Self::comparison_equal(*here, *key);
            }
            match here.cmp(key) {
                Ordering::Less => {}
                Ordering::Equal => return (at, true),
                Ordering::Greater => {
                    #[cfg(all(verus_keep_ghost, verus_fixed))]
                    vstd::prelude::proof! {
                        assert forall|i: int| 0 <= i < self.len implies (#[trigger] self.entry(i)).0 != *key by {
                            if i > at {
                                assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(here, &self.entry(i).0) is Less);
                            } else if i == at {
                                assert(self.entry(i).0 == *here);
                            }
                        }
                        assert forall|i: int| at <= i < self.len implies
                            vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &(#[trigger] self.entry(i)).0) is Less by {
                            if i > at {
                                assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(here, &self.entry(i).0) is Less);
                            }
                        }
                    }
                    return (at, false);
                }
            }
        }
        (N, false)
    }

    /// # Panics
    ///
    /// When `key` is new and all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(), vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_eq::obeys_concrete_eq::<K>(),
            old(self)@.contains_key(key) || old(self).count() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.insert(key, value),
            result == if old(self)@.contains_key(key) { Some(old(self)@[key]) } else { None }
    ))]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let (at, found) = self.find(&key);
        if found {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                self.entry_in_map(at as int);
            }
            let (_, stored) = self.entries[at].as_mut()?;
            let previous = std::mem::replace(stored, value);
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self).value_changed(*self, at as int);
            }
            return Some(previous);
        }
        assert!(self.len < N, "a fixed table is full");
        self.entries[self.len] = Some((key, value));
        self.len += 1;
        // The new entry is at the end; move it down to its place.
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            old(self).places().insert_ensures(old(self).len as int, Some((key, value)));
            assert(self.places() =~= old(self).places().insert(old(self).len as int, Some((key, value))).drop_last());
        }
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(progress =>
            invariant
                old(self).well_formed(), at <= old(self).count() < N,
                !old(self)@.contains_key(key), self.len == old(self).len + 1,
                forall|i: int| 0 <= i < at ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&(#[trigger] old(self).entry(i)).0, &key) is Less,
                forall|i: int| at <= i < old(self).len ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &(#[trigger] old(self).entry(i)).0) is Less,
                self.places() == old(self).places().insert(
                    insertion_place(at as int, old(self).len as int, N as int - 1 - progress.index@),
                    Some((key, value))).drop_last(),
        ))]
        for place in (1..N).rev() {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self).places().insert_ensures(
                    insertion_place(at as int, old(self).len as int, place as int), Some((key, value)));
            }
            if at < place && place < self.len {
                self.entries.swap(place - 1, place);
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self).places().insert_ensures(
                    insertion_place(at as int, old(self).len as int, place as int - 1), Some((key, value)));
                assert(self.places() =~= old(self).places().insert(
                    insertion_place(at as int, old(self).len as int, place as int - 1), Some((key, value))).drop_last());
            }
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            old(self).entry_inserted(*self, at as int, key, value);
        }
        None
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(), vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures result == if self@.contains_key(*key) { Some(&self@[*key]) } else { None }
    ))]
    pub fn get(&self, key: &K) -> Option<&V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                vstd::prelude::proof! {
                    self.entry_in_map(at as int);
                }
                match &self.entries[at] {
                    Some((_, value)) => Some(value),
                    None => None,
                }
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(), vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures final(self).well_formed(), match result {
            Some(value) => old(self)@.contains_key(*key) && *value == old(self)@[*key]
                && final(self)@ == old(self)@.insert(*key, *final(value)),
            None => !old(self)@.contains_key(*key) && final(self)@ == old(self)@,
        }
    ))]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                vstd::prelude::proof! {
                    self.entry_in_map(at as int);
                    assert forall|after: Self| #![trigger after.well_formed()] #![trigger after.view()]
                        after.len == self.len
                        && after.places() == self.places().update(at as int, Some((*key, after.entry(at as int).1)))
                        implies after.well_formed() && after@ == self@.insert(*key, after.entry(at as int).1) by {
                        self.value_changed(after, at as int);
                    }
                }
                match self.entries[at].as_mut() {
                    Some((_, value)) => Some(value),
                    None => None,
                }
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(), vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures final(self).well_formed(), final(self)@ == old(self)@.remove(*key),
            result == if old(self)@.contains_key(*key) { Some(old(self)@[*key]) } else { None }
    ))]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                vstd::prelude::proof! {
                    self.entry_in_map(at as int);
                }
                Some(self.take(at)?.1)
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires self.well_formed(),
        ensures match result {
            Some((key, value)) => self.places()[0] == Some((*key, *value))
                && self@.contains_key(*key) && self@[*key] == *value
                && forall|other: K| #[trigger] self@.contains_key(other) && other != *key ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Less,
            None => (N > 0 ==> self.places()[0] == None) && self@.is_empty(),
        }
    ))]
    pub fn first(&self) -> Option<(&K, &V)> {
        if self.len == 0 {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                self.map_size();
            }
            return None;
        }
        match &self.entries[0] {
            Some((key, value)) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                vstd::prelude::proof! {
                    self.entry_in_map(0);
                    assert forall|other: K| #[trigger] self@.contains_key(other) && other != *key implies
                        vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Less by {
                        let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == other;
                        assert(i > 0);
                    }
                }
                Some((key, value))
            }
            None => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(),
        ensures final(self).well_formed(), match result {
            Some((key, value)) => old(self)@.contains_key(key) && old(self)@[key] == value
                && final(self)@ == old(self)@.remove(key)
                && forall|other: K| #[trigger] old(self)@.contains_key(other) && other != key ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Less,
            None => old(self)@.is_empty() && final(self)@ == old(self)@,
        }
    ))]
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if self.len == 0 {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                self.map_size();
            }
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            if self.len > 0 {
                self.entry_in_map(0);
                assert forall|other: K| #[trigger] self@.contains_key(other) && other != self.entry(0).0 implies
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(&self.entry(0).0, &other) is Less by {
                    let i = choose|i: int| 0 <= i < self.len && (#[trigger] self.entry(i)).0 == other;
                    assert(i > 0);
                }
            }
        }
        self.take(0)
    }

    /// Takes the entry at `at` out, and moves the entries after it down
    /// by one.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(result =>
        requires old(self).well_formed(), at < N,
        ensures final(self).well_formed(),
            at >= old(self).count() ==> result == None && final(self)@ == old(self)@,
            at < old(self).count() ==> result == Some(old(self).entry(at as int))
                && final(self)@ == old(self)@.remove(old(self).entry(at as int).0)
                && final(self).count() + 1 == old(self).count()
    ))]
    fn take(&mut self, at: usize) -> Option<(K, V)> {
        let Some(entry) = self.entries[at].take() else {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                assert(self.places() =~= old(self).places());
                assert(self.entries =~= old(self).entries);
                assert(*self == *old(self));
            }
            return None;
        };
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            old(self).places().remove_ensures(at as int);
            old(self).places().remove(at as int).insert_ensures(at as int, None);
            assert(self.places() =~= old(self).places().remove(at as int).insert(at as int, None));
        }
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), vstd::prelude::verus_spec(
            invariant
                old(self).well_formed(), at < old(self).count(),
                self.len == old(self).len, entry == old(self).entry(at as int),
                self.places() == old(self).places().remove(at as int).insert(
                    insertion_place(at as int, old(self).len as int - 1, place as int), None),
        ))]
        for place in 0..N.saturating_sub(1) {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self).places().remove(at as int).insert_ensures(
                    insertion_place(at as int, old(self).len as int - 1, place as int), None);
            }
            if at <= place && place + 1 < self.len {
                self.entries.swap(place, place + 1);
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            vstd::prelude::proof! {
                old(self).places().remove(at as int).insert_ensures(
                    insertion_place(at as int, old(self).len as int - 1, place as int + 1), None);
                assert(self.places() =~= old(self).places().remove(at as int).insert(
                    insertion_place(at as int, old(self).len as int - 1, place as int + 1), None));
            }
        }
        self.len -= 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        vstd::prelude::proof! {
            old(self).entry_removed(*self, at as int);
        }
        Some(entry)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        (0..N)
            .filter(|&at| at < self.len)
            .filter_map(|at| self.entries[at].as_ref().map(|(key, value)| (key, value)))
    }
}

impl<K: Ord, V, const N: usize> Default for Table<K, V, N> {
    fn default() -> Table<K, V, N> {
        Table::new()
    }
}
