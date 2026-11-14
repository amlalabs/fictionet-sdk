//! Verus views of the growing containers, and the standard-library
//! contracts their proofs trust. The contracts themselves sit on the
//! methods in `buf/src/store/grown.rs`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::{Bound, RangeBounds};

use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;
use vstd::std_specs::range::RangeBoundsSpec;

use super::{Fifo, Seq, Table, Within};

verus! {
    /// This trusted standard library contract exchanges a value with its destination.
    #[verifier::external_fn_specification]
    pub fn replace_value<T>(destination: &mut T, value: T) -> (previous: T)
        ensures previous == *old(destination), *final(destination) == value,
    {
        std::mem::replace(destination, value)
    }

    /// The standard vector's allocated capacity is an exact observation.
    pub uninterp spec fn vec_capacity<T, A: std::alloc::Allocator>(vec: Vec<T, A>) -> usize;

    #[verifier::external_fn_specification]
    pub fn std_vec_capacity<T, A: std::alloc::Allocator>(vec: &Vec<T, A>) -> (result: usize)
        ensures result == vec_capacity(*vec), result >= vec@.len(),
    {
        vec.capacity()
    }

    impl<T, const N: usize> Seq<T, N> {
        pub open(super) spec fn capacity_spec(&self) -> usize {
            vec_capacity(self.0)
        }
    }

    impl<T, const N: usize> View for Seq<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    impl<T, const N: usize> View for Fifo<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract relates emptiness to the sequence view.
    #[verifier::external_fn_specification]
    pub fn deque_is_empty<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: bool)
        ensures result == (queue@.len() == 0)
    {
        queue.is_empty()
    }

    /// This trusted standard library contract identifies the first item, when one exists.
    #[verifier::external_fn_specification]
    pub fn deque_front<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: Option<&T>)
        ensures result == if queue@.len() == 0 { None } else { Some(&queue@[0]) }
    {
        queue.front()
    }

    impl<K, V, const N: usize> View for Table<K, V, N> {
        type V = vstd::map::Map<K, V>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract identifies the least key and its value.
    #[verifier::external_fn_specification]
    pub fn map_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &BTreeMap<K, V, A>,
    ) -> (result: Option<(&K, &V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => table@.contains_key(*key) && table@[*key] == *value
                && forall|other: K| #[trigger] table@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Greater),
            None => table@.is_empty(),
        }
    {
        table.first_key_value()
    }

    /// The iteration `BTreeSet::range` returns, as an opaque type.
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::accept_recursive_types(T)]
    pub struct SetRange<'a, T: 'a>(std::collections::btree_set::Range<'a, T>);

    /// The elements a range of a set has still to give, in the order it
    /// gives them. The two contracts below say what they are.
    pub uninterp spec fn range_left<'a, T>(range: std::collections::btree_set::Range<'a, T>) -> vstd::seq::Seq<T>;

    /// The bounds `BTreeSet::range` panics on: a start after the end, or
    /// a start equal to the end when both are excluded.
    pub open spec fn bounds_cross<K: Ord + ?Sized>(start: Bound<&K>, end: Bound<&K>) -> bool {
        match (start, end) {
            (Bound::Included(start), Bound::Included(end)) =>
                start.cmp_spec(end) == core::cmp::Ordering::Greater,
            (Bound::Included(start), Bound::Excluded(end)) =>
                start.cmp_spec(end) == core::cmp::Ordering::Greater,
            (Bound::Excluded(start), Bound::Included(end)) =>
                start.cmp_spec(end) == core::cmp::Ordering::Greater,
            (Bound::Excluded(start), Bound::Excluded(end)) =>
                start.cmp_spec(end) != core::cmp::Ordering::Less,
            _ => false,
        }
    }

    /// This trusted standard library contract, with the next one, gives
    /// the set's elements within the bounds, each once, in order: the range
    /// starts with exactly those elements left, in increasing order.
    #[verifier::external_fn_specification]
    pub fn set_range<'a, T: Ord + std::borrow::Borrow<K>, A: std::alloc::Allocator + Clone, K: Ord + ?Sized, R: RangeBounds<K>>(
        set: &'a BTreeSet<T, A>,
        range: R,
    ) -> (result: std::collections::btree_set::Range<'a, T>)
        requires !bounds_cross(range.spec_start_bound(), range.spec_end_bound()),
        ensures vstd::laws_cmp::obeys_cmp::<T>() && vstd::std_specs::btree::borrowed_key_ordering_matches::<T, K>() ==> {
            &&& range_left(result).to_set() == set@.filter(|item: T|
                !vstd::std_specs::btree::before_lower_bound(item, range.spec_start_bound())
                && vstd::std_specs::btree::before_upper_bound(item, range.spec_end_bound()))
            &&& vstd::std_specs::btree::increasing_seq(range_left(result))
        },
    {
        set.range(range)
    }

    /// This trusted standard library contract is the second half of the
    /// range's: each step gives the first element left and leaves the
    /// rest, and gives nothing once none is left.
    #[verifier::external_fn_specification]
    pub fn set_range_next<'a, T>(range: &mut std::collections::btree_set::Range<'a, T>) -> (result: Option<&'a T>)
        ensures if range_left(*old(range)).len() > 0 {
            &&& result == Some(&range_left(*old(range))[0])
            &&& range_left(*final(range)) == range_left(*old(range)).drop_first()
        } else {
            &&& result.is_none()
            &&& range_left(*final(range)) == range_left(*old(range))
        },
    {
        <std::collections::btree_set::Range<'a, T> as Iterator>::next(range)
    }

    /// The iteration `BTreeMap::range` returns, as an opaque type.
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::accept_recursive_types(K)]
    #[verifier::accept_recursive_types(V)]
    pub struct MapRange<'a, K, V>(std::collections::btree_map::Range<'a, K, V>);

    /// The entries a range of a map has still to give, in the order it
    /// gives them. The two contracts below say what they are.
    pub uninterp spec fn map_range_left<'a, K, V>(range: std::collections::btree_map::Range<'a, K, V>) -> vstd::seq::Seq<(&'a K, &'a V)>;

    /// Whether `key` is within the bounds of a range.
    pub open spec fn within_bounds<K, Q: ?Sized>(key: K, start: Bound<&Q>, end: Bound<&Q>) -> bool {
        !vstd::std_specs::btree::before_lower_bound(key, start)
            && vstd::std_specs::btree::before_upper_bound(key, end)
    }

    /// The keys of a walk of entries.
    pub open spec fn entry_keys<'a, K, V>(entries: vstd::seq::Seq<(&'a K, &'a V)>) -> vstd::seq::Seq<K> {
        entries.map_values(|entry: (&'a K, &'a V)| *entry.0)
    }

    /// A walk of entries gives exactly the map's entries whose keys are
    /// within the bounds, each with the map's value, in increasing order
    /// of key, so each once.
    pub open spec fn entries_within<'a, K, V, Q: ?Sized>(
        map: vstd::map::Map<K, V>,
        entries: vstd::seq::Seq<(&'a K, &'a V)>,
        start: Bound<&Q>,
        end: Bound<&Q>,
    ) -> bool {
        &&& entry_keys(entries).to_set() == map.dom().filter(|key: K| within_bounds(key, start, end))
        &&& forall|i: int| 0 <= i < entries.len() ==> map[*(#[trigger] entries[i]).0] == *entries[i].1
        &&& vstd::std_specs::btree::increasing_seq(entry_keys(entries))
    }

    /// This trusted standard library contract, with the next one, gives
    /// the map's entries whose keys are within the bounds, each once, in
    /// order of key: the range starts with exactly those entries left, each
    /// with the map's value, in increasing order of key. It says nothing of
    /// any other entry.
    #[verifier::external_fn_specification]
    pub fn map_range<'a, K: Ord + std::borrow::Borrow<Q>, V, A: std::alloc::Allocator + Clone, Q: Ord + ?Sized, R: RangeBounds<Q>>(
        map: &'a BTreeMap<K, V, A>,
        range: R,
    ) -> (result: std::collections::btree_map::Range<'a, K, V>)
        requires !bounds_cross(range.spec_start_bound(), range.spec_end_bound()),
        ensures vstd::laws_cmp::obeys_cmp::<K>() && vstd::std_specs::btree::borrowed_key_ordering_matches::<K, Q>() ==>
            entries_within(map@, map_range_left(result), range.spec_start_bound(), range.spec_end_bound()),
    {
        map.range(range)
    }

    /// This trusted standard library contract is the second half of the
    /// map range's: each step gives the first entry left and leaves the
    /// rest, and gives nothing once none is left.
    #[verifier::external_fn_specification]
    pub fn map_range_next<'a, K, V>(range: &mut std::collections::btree_map::Range<'a, K, V>) -> (result: Option<(&'a K, &'a V)>)
        ensures if map_range_left(*old(range)).len() > 0 {
            &&& result == Some(map_range_left(*old(range))[0])
            &&& map_range_left(*final(range)) == map_range_left(*old(range)).drop_first()
        } else {
            &&& result.is_none()
            &&& map_range_left(*final(range)) == map_range_left(*old(range))
        },
    {
        <std::collections::btree_map::Range<'a, K, V> as Iterator>::next(range)
    }

    impl<'a, K, V> vstd::std_specs::iter::IteratorSpecImpl for Within<'a, K, V> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }

        open(super) spec fn remaining(&self) -> vstd::seq::Seq<(&'a K, &'a V)> {
            map_range_left(self.0)
        }

        open(super) spec fn produces(&self) -> vstd::seq::Seq<bool> {
            vstd::seq::Seq::new(map_range_left(self.0).len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(map_range_left(self.0).len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<(&'a K, &'a V)> {
            if 0 <= index < map_range_left(self.0).len() { Some(map_range_left(self.0)[index]) } else { None }
        }
    }

    /// This trusted standard library contract removes exactly the least key and returns its entry.
    #[verifier::external_fn_specification]
    pub fn map_pop_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &mut BTreeMap<K, V, A>,
    ) -> (result: Option<(K, V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => old(table)@.contains_key(key) && old(table)@[key] == value
                && final(table)@ == old(table)@.remove(key)
                && forall|other: K| #[trigger] old(table)@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Greater),
            None => old(table)@.is_empty() && final(table)@ == old(table)@,
        }
    {
        table.pop_first()
    }
}
