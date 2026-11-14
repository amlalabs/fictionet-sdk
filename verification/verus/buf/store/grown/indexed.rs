//! The Verus view of the tree form of the indexed containers: the set of
//! pairs of key and id it keeps beside its values, what each change to the
//! set does to the pairs it holds, and that the set holds exactly the
//! pairs of key and id its values name. The contracts sit on the methods
//! in `buf/src/store/grown/indexed.rs`.

use core::cmp::Ordering;
use core::ops::Bound;

use vstd::prelude::*;
use vstd::std_specs::btree::{before_lower_bound, before_upper_bound};
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};

use super::super::super::indexed::Keys;
use super::super::super::indexed::Places;
use super::super::super::indexed::verus_proofs::{
    below, crossed, first_of, increasing, keyed_within, least, least_is_least, listing_starts,
    nothing_within, order_laws, ordered, owned, sorted, sorted_lists, sorted_unique, within,
};
use super::super::verus_proofs::bounds_cross;
pub(super) use super::super::verus_proofs::range_left;
use super::{Edge, Found, Index, IndexedArena, Matching, Pairs};
use crate::arena::{id_of, id_of_names, ids_concrete, ids_ordered};
use crate::{Arena, Id};

verus! {
    impl<I: PartialEq> vstd::std_specs::cmp::PartialEqSpecImpl for Edge<I> {
        open(super) spec fn obeys_eq_spec() -> bool {
            I::obeys_eq_spec()
        }

        open(super) spec fn eq_spec(&self, other: &Edge<I>) -> bool {
            match (*self, *other) {
                (Edge::Low, Edge::Low) => true,
                (Edge::High, Edge::High) => true,
                (Edge::At(this), Edge::At(that)) => this.eq_spec(&that),
                _ => false,
            }
        }
    }

    impl<I: Ord> vstd::std_specs::cmp::PartialOrdSpecImpl for Edge<I> {
        open(super) spec fn obeys_partial_cmp_spec() -> bool {
            I::obeys_cmp_spec()
        }

        open(super) spec fn partial_cmp_spec(&self, other: &Edge<I>) -> Option<Ordering> {
            Some(edge_order(*self, *other))
        }
    }

    impl<I: Ord> vstd::std_specs::cmp::OrdSpecImpl for Edge<I> {
        open(super) spec fn obeys_cmp_spec() -> bool {
            I::obeys_cmp_spec()
        }

        open(super) spec fn cmp_spec(&self, other: &Edge<I>) -> Ordering {
            edge_order(*self, *other)
        }
    }

    /// `Low` comes first, then each `At` in its id's order, then `High`.
    pub(super) open spec fn edge_order<I: Ord>(this: Edge<I>, that: Edge<I>) -> Ordering {
        match (this, that) {
            (Edge::At(this), Edge::At(that)) => this.cmp_spec(&that),
            (Edge::Low, Edge::Low) => Ordering::Equal,
            (Edge::High, Edge::High) => Ordering::Equal,
            (Edge::Low, _) => Ordering::Less,
            (Edge::At(_), Edge::High) => Ordering::Less,
            _ => Ordering::Greater,
        }
    }

    /// Edges keep their ids' order laws.
    pub(super) proof fn edges_ordered<I: Ord>()
        requires ordered::<I>(),
        ensures ordered::<Edge<I>>(),
    {
        order_laws::<I>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        reveal(vstd::laws_eq::obeys_eq_spec_properties);
        reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        assert(I::obeys_eq_spec() && I::obeys_cmp_spec());
        assert forall|x: Edge<I>, y: Edge<I>| x.eq_spec(&y) <==> x == y by {}
        assert forall|x: Edge<I>, y: Edge<I>| #[trigger] x.cmp_spec(&y) == Ordering::Equal <==> x == y by {}
        assert forall|x: Edge<I>, y: Edge<I>| #[trigger] x.cmp_spec(&y) == Ordering::Less
            <==> y.cmp_spec(&x) == Ordering::Greater by {}
        assert forall|x: Edge<I>, y: Edge<I>, z: Edge<I>|
            x.cmp_spec(&y) == Ordering::Less && #[trigger] y.cmp_spec(&z) == Ordering::Less
                implies #[trigger] x.cmp_spec(&z) == Ordering::Less by {
            if let (Edge::At(a), Edge::At(b), Edge::At(c)) = (x, y, z) {
                assert(below(a, b));
                assert(below(b, c));
            }
        }
        assert forall|x: Edge<I>, y: Edge<I>, z: Edge<I>|
            x.cmp_spec(&y) == Ordering::Greater && #[trigger] y.cmp_spec(&z) == Ordering::Greater
                implies #[trigger] x.cmp_spec(&z) == Ordering::Greater by {
            if let (Edge::At(a), Edge::At(b), Edge::At(c)) = (x, y, z) {
                assert(below(c, b));
                assert(below(b, a));
            }
        }
    }

    /// The keys and ids obey their order laws, and so do the pairs built
    /// from them.
    pub(super) open spec fn ordered_pairs<K: Ord, I: Ord>() -> bool {
        &&& ordered::<K>()
        &&& ordered::<I>()
        &&& ordered::<Edge<I>>()
        &&& ordered::<(K, Edge<I>)>()
        &&& ordered::<(K, I)>()
    }

    /// Keys and ids that obey their order laws make pairs that do.
    pub(super) proof fn pairs_ordered<K: Ord, I: Ord>()
        requires ordered::<K>(), ordered::<I>(),
        ensures ordered_pairs::<K, I>(),
    {
        edges_ordered::<I>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert(vstd::laws_cmp::obeys_cmp::<(K, Edge<I>)>());
        assert(vstd::laws_cmp::obeys_cmp::<(K, I)>());
        assert forall|x: (K, Edge<I>), y: (K, Edge<I>)| x.eq_spec(&y) <==> x == y by {}
        assert forall|x: (K, I), y: (K, I)| x.eq_spec(&y) <==> x == y by {}
    }

    /// Options of keys compare equal only when they are the same option.
    pub(super) proof fn concrete_options<K: PartialEq>()
        requires vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures <Option<K> as PartialEqSpec>::obeys_eq_spec(),
            forall|x: Option<K>, y: Option<K>| #[trigger] x.eq_spec(&y) <==> x == y,
    {
        reveal(vstd::laws_eq::obeys_concrete_eq);
    }

    /// One of the first `upto` places of `keys` holds `key`.
    pub open spec fn named<K, P: Places<K>>(keys: P, key: K, upto: int) -> bool {
        exists|at: int| 0 <= at < upto && at < keys.spec_count() && keys.spec_place(at) == Some(key)
    }

    /// The pairs of `id` with each key the first `upto` places of `keys`
    /// hold.
    pub open spec fn keyed<K, I, P: Places<K>>(keys: P, id: I, upto: int) -> Set<(K, I)> {
        vstd::set_lib::set_int_range(0, upto)
            .filter(|at: int| at < keys.spec_count() && keys.spec_place(at) is Some)
            .map(|at: int| (place_key(keys, at), id))
    }

    /// The key in place `at` of `keys`, when there is one.
    pub open spec fn place_key<K, P: Places<K>>(keys: P, at: int) -> K {
        match keys.spec_place(at) {
            Some(key) => key,
            None => arbitrary(),
        }
    }

    /// The pairs of `id` with the keys `keys` names are those of its keys.
    pub(super) broadcast proof fn keyed_contains<K, I, P: Places<K>>(keys: P, id: I, upto: int, pair: (K, I))
        ensures #[trigger] keyed(keys, id, upto).contains(pair) <==> pair.1 == id && named(keys, pair.0, upto),
    {
        let places = vstd::set_lib::set_int_range(0, upto)
            .filter(|at: int| at < keys.spec_count() && keys.spec_place(at) is Some);
        let key_of = |at: int| (place_key(keys, at), id);
        places.lemma_map_contains(key_of, pair);
        if pair.1 == id && named(keys, pair.0, upto) {
            let at = choose|at: int| 0 <= at < upto && at < keys.spec_count() && keys.spec_place(at) == Some(pair.0);
            assert(places.contains(at));
            assert(pair == key_of(at));
        }
    }

    /// The id an edge is at, when it is at one.
    pub(super) open spec fn edge_id<I>(edge: Edge<I>) -> I {
        match edge {
            Edge::At(id) => id,
            _ => arbitrary(),
        }
    }

    /// The pairs of key and id a set of pairs holds at an id.
    pub(super) open spec fn held_of<K, I>(pairs: Set<(K, Edge<I>)>) -> Set<(K, I)> {
        pairs.map_by(|pair: (K, Edge<I>)| (pair.0, edge_id(pair.1)), |pair: (K, I)| (pair.0, Edge::At(pair.1)))
    }

    /// A pair of key and id is held when the set has it at the id.
    pub(super) broadcast proof fn held_contains<K, I>(pairs: Set<(K, Edge<I>)>, pair: (K, I))
        ensures #[trigger] held_of(pairs).contains(pair) <==> pairs.contains((pair.0, Edge::At(pair.1))),
    {
        pairs.lemma_map_by_contains(
            |pair: (K, Edge<I>)| (pair.0, edge_id(pair.1)), |pair: (K, I)| (pair.0, Edge::At(pair.1)), pair);
    }

    pub(super) broadcast group held_and_keyed {
        keyed_contains,
        held_contains,
    }

    /// Every pair in the set is at an id: none is a bound.
    pub(super) open spec fn only_at_of<K, I>(pairs: Set<(K, Edge<I>)>) -> bool {
        forall|pair: (K, Edge<I>)| #[trigger] pairs.contains(pair) ==> pair.1 is At
    }

    impl<K, I> Index<K, I> {
        /// The pairs of key and id the index holds.
        pub open(super) spec fn held(&self) -> Set<(K, I)> {
            held_of(self.pairs@)
        }

        /// The index holds only pairs at an id.
        pub open(super) spec fn only_at(&self) -> bool {
            only_at_of(self.pairs@)
        }
    }

    /// One more place names a key when the earlier places or that place do.
    pub(super) proof fn named_next<K, P: Places<K>>(keys: P, key: K, at: int)
        requires 0 <= at < keys.spec_count(),
        ensures named(keys, key, at + 1) <==> named(keys, key, at) || keys.spec_place(at) == Some(key),
    {
        if named(keys, key, at + 1) && keys.spec_place(at) != Some(key) {
            let place = choose|place: int| 0 <= place < at + 1 && place < keys.spec_count()
                && keys.spec_place(place) == Some(key);
            assert(named(keys, key, at));
        }
        if named(keys, key, at) {
            let place = choose|place: int| 0 <= place < at && place < keys.spec_count()
                && keys.spec_place(place) == Some(key);
            assert(named(keys, key, at + 1));
        }
        if keys.spec_place(at) == Some(key) {
            assert(named(keys, key, at + 1));
        }
    }

    /// Adding or taking out the pair for place `at` moves the pairs held
    /// on by that place's key.
    pub(super) proof fn keyed_step<K, I, P: Places<K>>(
        keys: P, id: I, at: int, base: Set<(K, I)>,
        before: Set<(K, Edge<I>)>, after: Set<(K, Edge<I>)>, adding: bool,
    )
        requires 0 <= at < keys.spec_count(), only_at_of(before),
            held_of(before) == (if adding { base + keyed(keys, id, at) } else { base - keyed(keys, id, at) }),
            after == match keys.spec_place(at) {
                Some(key) => if adding { before.insert((key, Edge::At(id))) }
                    else { before.remove((key, Edge::At(id))) },
                None => before,
            },
        ensures only_at_of(after),
            held_of(after) == (if adding { base + keyed(keys, id, at + 1) } else { base - keyed(keys, id, at + 1) }),
    {
        broadcast use held_and_keyed;
        let next = if adding { base + keyed(keys, id, at + 1) } else { base - keyed(keys, id, at + 1) };
        assert forall|pair: (K, I)| held_of(after).contains(pair) <==> next.contains(pair) by {
            named_next(keys, pair.0, at);
            let held = (pair.0, Edge::At(pair.1));
            assert(held_of(after).contains(pair) == after.contains(held));
            assert(held_of(before).contains(pair) == before.contains(held));
            assert(keyed(keys, id, at).contains(pair) == (pair.1 == id && named(keys, pair.0, at)));
            assert(keyed(keys, id, at + 1).contains(pair) == (pair.1 == id && named(keys, pair.0, at + 1)));
        }
        assert(held_of(after) =~= next);
    }

    /// Taking out the pair for place `at` of the keys `before` when the
    /// keys `after` do not name its key.
    pub(super) proof fn moved_out<K, I, P: Places<K>>(
        before_keys: P, after_keys: P, id: I, at: int, base: Set<(K, I)>,
        before: Set<(K, Edge<I>)>, after: Set<(K, Edge<I>)>,
    )
        requires 0 <= at < before_keys.spec_count(), only_at_of(before),
            held_of(before) == base - (keyed(before_keys, id, at)
                - keyed(after_keys, id, after_keys.spec_count() as int)),
            after == match before_keys.spec_place(at) {
                Some(key) => if !named(after_keys, key, after_keys.spec_count() as int) {
                    before.remove((key, Edge::At(id)))
                } else { before },
                None => before,
            },
        ensures only_at_of(after),
            held_of(after) == base - (keyed(before_keys, id, at + 1)
                - keyed(after_keys, id, after_keys.spec_count() as int)),
    {
        broadcast use held_and_keyed;
        let next = base - (keyed(before_keys, id, at + 1) - keyed(after_keys, id, after_keys.spec_count() as int));
        assert forall|pair: (K, I)| held_of(after).contains(pair) <==> next.contains(pair) by {
            named_next(before_keys, pair.0, at);
            let held = (pair.0, Edge::At(pair.1));
            assert(held_of(after).contains(pair) == after.contains(held));
            assert(held_of(before).contains(pair) == before.contains(held));
            assert(keyed(before_keys, id, at).contains(pair) == (pair.1 == id && named(before_keys, pair.0, at)));
            assert(keyed(before_keys, id, at + 1).contains(pair) == (pair.1 == id && named(before_keys, pair.0, at + 1)));
        }
        assert(held_of(after) =~= next);
    }

    /// Adding the pair for place `at` of the keys `after` when the keys
    /// `before` do not name its key.
    pub(super) proof fn moved_in<K, I, P: Places<K>>(
        before_keys: P, after_keys: P, id: I, at: int, base: Set<(K, I)>,
        before: Set<(K, Edge<I>)>, after: Set<(K, Edge<I>)>,
    )
        requires 0 <= at < after_keys.spec_count(), only_at_of(before),
            held_of(before) == base - (keyed(before_keys, id, before_keys.spec_count() as int)
                - keyed(after_keys, id, after_keys.spec_count() as int))
                + (keyed(after_keys, id, at) - keyed(before_keys, id, before_keys.spec_count() as int)),
            after == match after_keys.spec_place(at) {
                Some(key) => if !named(before_keys, key, before_keys.spec_count() as int) {
                    before.insert((key, Edge::At(id)))
                } else { before },
                None => before,
            },
        ensures only_at_of(after),
            held_of(after) == base - (keyed(before_keys, id, before_keys.spec_count() as int)
                - keyed(after_keys, id, after_keys.spec_count() as int))
                + (keyed(after_keys, id, at + 1) - keyed(before_keys, id, before_keys.spec_count() as int)),
    {
        broadcast use held_and_keyed;
        let next = base - (keyed(before_keys, id, before_keys.spec_count() as int)
            - keyed(after_keys, id, after_keys.spec_count() as int))
            + (keyed(after_keys, id, at + 1) - keyed(before_keys, id, before_keys.spec_count() as int));
        assert forall|pair: (K, I)| held_of(after).contains(pair) <==> next.contains(pair) by {
            named_next(after_keys, pair.0, at);
            let held = (pair.0, Edge::At(pair.1));
            assert(held_of(after).contains(pair) == after.contains(held));
            assert(held_of(before).contains(pair) == before.contains(held));
            assert(keyed(after_keys, id, at).contains(pair) == (pair.1 == id && named(after_keys, pair.0, at)));
            assert(keyed(after_keys, id, at + 1).contains(pair) == (pair.1 == id && named(after_keys, pair.0, at + 1)));
        }
        assert(held_of(after) =~= next);
    }

    /// The two walks of `rekey` leave what taking out every old pair and
    /// adding every new one would.
    pub(super) proof fn rekeyed<K, I, P: Places<K>>(before_keys: P, after_keys: P, id: I, base: Set<(K, I)>, end: Set<(K, I)>)
        requires keyed(before_keys, id, before_keys.spec_count() as int).subset_of(base),
            end == base - (keyed(before_keys, id, before_keys.spec_count() as int)
                - keyed(after_keys, id, after_keys.spec_count() as int))
                + (keyed(after_keys, id, after_keys.spec_count() as int)
                - keyed(before_keys, id, before_keys.spec_count() as int)),
        ensures end == base - keyed(before_keys, id, before_keys.spec_count() as int)
            + keyed(after_keys, id, after_keys.spec_count() as int),
    {
        broadcast use held_and_keyed;
        assert(end =~= base - keyed(before_keys, id, before_keys.spec_count() as int)
            + keyed(after_keys, id, after_keys.spec_count() as int));
    }

    /// An empty set of pairs holds no pair and no bound.
    pub(super) proof fn nothing_held<K, I>()
        ensures only_at_of(Set::<(K, Edge<I>)>::empty()), held_of(Set::<(K, Edge<I>)>::empty()) == Set::<(K, I)>::empty(),
    {
        broadcast use held_and_keyed;
        assert(held_of(Set::<(K, Edge<I>)>::empty()) =~= Set::<(K, I)>::empty());
    }

    /// The pairs at an id in a sequence of pairs, as pairs of key and id,
    /// in their order.
    pub(super) open spec fn ats<K, I>(items: Seq<(K, Edge<I>)>) -> Seq<(K, I)>
        decreases items.len(),
    {
        if items.len() == 0 {
            Seq::empty()
        } else {
            let rest = ats(items.drop_first());
            match items[0].1 {
                Edge::At(id) => seq![(items[0].0, id)] + rest,
                _ => rest,
            }
        }
    }

    /// What `ats` gives for a sequence, from its first pair and the rest.
    pub(super) proof fn ats_front<K, I>(items: Seq<(K, Edge<I>)>)
        ensures items.len() == 0 ==> ats(items) == Seq::<(K, I)>::empty(),
            items.len() > 0 ==> ats(items) == match items[0].1 {
                Edge::At(id) => seq![(items[0].0, id)] + ats(items.drop_first()),
                _ => ats(items.drop_first()),
            },
    {
    }

    impl<'a, K, I> Pairs<'a, K, I> {
        /// The pairs of the set's range the walk has still to look at.
        pub(super) open spec fn left(&self) -> Seq<(K, Edge<I>)> {
            match self.range {
                Some(range) => range_left(range),
                None => Seq::empty(),
            }
        }
    }

    impl<'a, K: Copy, I: Copy> vstd::std_specs::iter::IteratorSpecImpl for Pairs<'a, K, I> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }

        open(super) spec fn remaining(&self) -> Seq<(K, I)> {
            ats(self.left())
        }

        open(super) spec fn produces(&self) -> Seq<bool> {
            Seq::new(ats(self.left()).len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(self.left().len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<(K, I)> {
            let remaining = ats(self.left());
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }

    /// Exec comparisons of keys give their order.
    pub(super) proof fn compares<K: Ord>()
        requires ordered::<K>(),
        ensures K::obeys_partial_cmp_spec(),
            forall|a: K, b: K| #[trigger] a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)),
    {
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
    }

    /// The bound below every pair whose key is within `low`.
    pub(super) open spec fn lower_edge<K, I>(low: Bound<K>) -> Bound<(K, Edge<I>)> {
        match low {
            Bound::Included(key) => Bound::Included((key, Edge::Low)),
            Bound::Excluded(key) => Bound::Excluded((key, Edge::High)),
            Bound::Unbounded => Bound::Unbounded,
        }
    }

    /// The bound above every pair whose key is within `high`.
    pub(super) open spec fn upper_edge<K, I>(high: Bound<K>) -> Bound<(K, Edge<I>)> {
        match high {
            Bound::Included(key) => Bound::Included((key, Edge::High)),
            Bound::Excluded(key) => Bound::Excluded((key, Edge::Low)),
            Bound::Unbounded => Bound::Unbounded,
        }
    }

    /// Bounds on keys that do not cross give bounds on pairs that the
    /// set's range accepts.
    pub(super) proof fn edges_apart<K: Ord, I: Ord>(low: Bound<K>, high: Bound<K>)
        requires ordered_pairs::<K, I>(),
        ensures !crossed(low, high) ==> !bounds_cross(
            vstd::std_specs::range::bound_as_ref(&lower_edge::<K, I>(low)),
            vstd::std_specs::range::bound_as_ref(&upper_edge::<K, I>(high))),
    {
        order_laws::<K>();
    }

    /// A pair at an id lies within the bounds on pairs exactly when its
    /// key lies within the bounds on keys.
    pub(super) proof fn edge_within<K: Ord, I: Ord>(low: Bound<K>, high: Bound<K>, key: K, id: I)
        requires ordered_pairs::<K, I>(),
        ensures (!before_lower_bound((key, Edge::At(id)), vstd::std_specs::range::bound_as_ref(&lower_edge::<K, I>(low)))
            && before_upper_bound((key, Edge::At(id)), vstd::std_specs::range::bound_as_ref(&upper_edge::<K, I>(high))))
            <==> within(low, high, key),
    {
        order_laws::<K>();
    }

    /// Stripping the edges from a sequence of pairs at ids keeps their
    /// order and gives the pairs of key and id they hold.
    pub(super) proof fn ats_listed<K: Ord, I: Ord>(items: Seq<(K, Edge<I>)>)
        requires ordered_pairs::<K, I>(), increasing(items),
            forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).1 is At,
        ensures ats(items).len() == items.len(),
            forall|k: int| 0 <= k < items.len() ==>
                #[trigger] ats(items)[k] == (items[k].0, edge_id(items[k].1)),
            increasing(ats(items)),
            ats(items).to_set() == held_of(items.to_set()),
        decreases items.len(),
    {
        broadcast use held_and_keyed;
        order_laws::<K>();
        if items.len() > 0 {
            let rest = items.drop_first();
            assert(increasing(rest));
            assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).1 is At by {
                assert(rest[k] == items[k + 1]);
            }
            ats_listed(rest);
            let listed = ats(items);
            assert(items[0].1 is At);
            assert forall|k: int| 0 <= k < items.len() implies
                #[trigger] listed[k] == (items[k].0, edge_id(items[k].1)) by {
                if k > 0 {
                    assert(rest[k - 1] == items[k]);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < listed.len() implies below(listed[i], listed[j]) by {
                assert(below(items[i], items[j]));
                assert(listed[i] == (items[i].0, edge_id(items[i].1)));
                assert(listed[j] == (items[j].0, edge_id(items[j].1)));
                assert(items[i].1 is At && items[j].1 is At);
            }
            assert forall|pair: (K, I)| listed.to_set().contains(pair) <==> held_of(items.to_set()).contains(pair) by {
                if listed.to_set().contains(pair) {
                    assert(listed.contains(pair));
                    let k = choose|k: int| 0 <= k < listed.len() && listed[k] == pair;
                    assert(items[k] == (pair.0, Edge::At(pair.1)));
                    assert(items.contains(items[k]));
                }
                if held_of(items.to_set()).contains(pair) {
                    assert(items.to_set().contains((pair.0, Edge::At(pair.1))));
                    assert(items.contains((pair.0, Edge::At(pair.1))));
                    let k = choose|k: int| 0 <= k < items.len() && items[k] == (pair.0, Edge::At(pair.1));
                    assert(listed[k] == pair);
                    assert(listed.contains(pair));
                }
            }
            assert(listed.to_set() =~= held_of(items.to_set()));
        } else {
            assert(items.to_set() =~= Set::empty());
            assert(held_of(items.to_set()) =~= Set::empty());
            assert(ats(items).to_set() =~= Set::empty());
        }
    }

    /// The walk `Index::range` builds gives the pairs held within the
    /// bounds, in order.
    pub(super) proof fn lists_within<'a, K: Ord + Copy, I: Ord + Copy>(
        pairs: Set<(K, Edge<I>)>, low: Bound<K>, high: Bound<K>, walk: Pairs<'a, K, I>,
    )
        requires ordered_pairs::<K, I>(), only_at_of(pairs),
            match walk.range {
                None => crossed(low, high),
                Some(range) => {
                    &&& range_left(range).to_set() == pairs.filter(|item: (K, Edge<I>)|
                        !before_lower_bound(item, vstd::std_specs::range::bound_as_ref(&lower_edge::<K, I>(low)))
                        && before_upper_bound(item, vstd::std_specs::range::bound_as_ref(&upper_edge::<K, I>(high))))
                    &&& vstd::std_specs::btree::increasing_seq(range_left(range))
                },
            },
        ensures ats(walk.left()) == sorted(keyed_within(held_of(pairs), low, high)),
    {
        broadcast use held_and_keyed;
        let wanted = keyed_within(held_of(pairs), low, high);
        match walk.range {
            None => {
                assert forall|pair: (K, I)| !wanted.contains(pair) by {
                    nothing_within(low, high, pair.0);
                }
                assert(wanted =~= Set::empty());
                assert(sorted(wanted) =~= Seq::<(K, I)>::empty());
            }
            Some(range) => {
                let items = range_left(range);
                assert(increasing(items));
                assert forall|k: int| 0 <= k < items.len() implies (#[trigger] items[k]).1 is At by {
                    assert(items.contains(items[k]));
                    assert(items.to_set().contains(items[k]));
                }
                ats_listed(items);
                assert forall|pair: (K, I)| held_of(items.to_set()).contains(pair) <==> wanted.contains(pair) by {
                    edge_within::<K, I>(low, high, pair.0, pair.1);
                }
                assert(held_of(items.to_set()) =~= wanted);
                sorted_unique(wanted, ats(items));
            }
        }
    }

    /// The first pair a walk of the whole set gives is the least one held.
    pub(super) proof fn first_listed<K: Ord, I: Ord>(held: Set<(K, I)>)
        requires ordered_pairs::<K, I>(),
        ensures sorted(keyed_within(held, Bound::Unbounded, Bound::Unbounded)).len() == held.len(),
            held.len() > 0 ==> sorted(keyed_within(held, Bound::Unbounded, Bound::Unbounded))[0] == least(held),
    {
        assert(keyed_within(held, Bound::<K>::Unbounded, Bound::<K>::Unbounded) =~= held);
        listing_starts(held);
    }

    /// The pairs of `id` with each key `value` names.
    pub open spec fn keys_at<T: Keys>(value: Option<T>, id: Id<T>) -> Set<(T::Key, Id<T>)> {
        match value {
            Some(value) => keyed(value.spec_keys(), id, value.spec_keys().spec_count() as int),
            None => Set::empty(),
        }
    }

    /// The pairs of key and id the live values of an arena name.
    pub open spec fn pairs_of<T: Keys, const N: usize>(arena: Arena<T, N>) -> Set<(T::Key, Id<T>)> {
        arena.values().dom().map(|slot: (usize, u32)| keys_at(Some(arena.values()[slot]), id_of::<T>(slot))).flatten()
    }

    /// A pair is named by the live values exactly when its id resolves to
    /// a value that names its key.
    pub(super) proof fn pairs_of_contains<T: Keys, const N: usize>(arena: Arena<T, N>, pair: (T::Key, Id<T>))
        requires arena.valid(),
        ensures pairs_of(arena).contains(pair) <==> keys_at(arena.resolve(pair.1), pair.1).contains(pair),
    {
        broadcast use held_and_keyed, id_of_names;
        let slots = arena.values().dom();
        let sets = |slot: (usize, u32)| keys_at(Some(arena.values()[slot]), id_of::<T>(slot));
        let id = pair.1;
        let slot = (id.slot_index(), id.slot_generation());
        arena.values_facts(id);
        arena.values_slots();
        slots.map(sets).lemma_flatten_contains(pair);
        slots.lemma_map_contains(sets, keys_at(Some(arena.values()[slot]), id));
        if pairs_of(arena).contains(pair) {
            let part = choose|part: Set<(T::Key, Id<T>)>| slots.map(sets).contains(part) && part.contains(pair);
            let from = choose|from: (usize, u32)| slots.contains(from) && part == sets(from);
            assert(arena.values().contains_key(from));
            arena.values_id(from);
            assert(from.0 <= u32::MAX);
            assert(pair.1 == id_of::<T>(from));
            assert(from == slot);
        }
        if keys_at(arena.resolve(id), id).contains(pair) {
            assert(slots.contains(slot));
            assert(slots.map(sets).contains(sets(slot)));
        }
    }

    impl<T: Keys, const N: usize> IndexedArena<T, N> {
        /// The values, held as an arena.
        pub open(super) spec fn arena(&self) -> Arena<T, N> {
            self.values
        }

        /// The index holds exactly the pairs of key and id the live values
        /// name, and no bound.
        pub open(super) spec fn indexed(&self) -> bool {
            &&& self.index.only_at()
            &&& self.index.held() == pairs_of(self.values)
        }
    }

    /// Ids, and the pairs built from keys and ids, obey their order laws
    /// when the keys do.
    pub(super) proof fn ids_and_keys_ordered<T: Keys>()
        requires ordered::<T::Key>(),
        ensures ordered_pairs::<T::Key, Id<T>>(),
    {
        ids_concrete::<T>();
        ids_ordered::<T>();
        pairs_ordered::<T::Key, Id<T>>();
    }

    /// An empty arena names no pair.
    pub(super) proof fn nothing_named<T: Keys, const N: usize>(arena: Arena<T, N>)
        requires arena.valid(), arena.stored_live() == 0,
        ensures pairs_of(arena) == Set::<(T::Key, Id<T>)>::empty(),
    {
        assert forall|pair: (T::Key, Id<T>)| !pairs_of(arena).contains(pair) by {
            pairs_of_contains(arena, pair);
            arena.values_facts(pair.1);
            if arena.resolve(pair.1).is_some() {
                assert(arena.values().contains_key((pair.1.slot_index(), pair.1.slot_generation())));
                assert(arena.values().dom().contains((pair.1.slot_index(), pair.1.slot_generation())));
            }
        }
        assert(pairs_of(arena) =~= Set::empty());
    }

    /// One slot changed from `was` to `now` at `id`, and every other id
    /// resolves as before: the pairs move by that id's keys.
    pub(super) proof fn pairs_moved<T: Keys, const N: usize>(
        before: Arena<T, N>, after: Arena<T, N>, id: Id<T>, was: Option<T>, now: Option<T>,
    )
        requires before.valid(), after.valid(), before.resolve(id) == was, after.resolve(id) == now,
            forall|other: Id<T>| other != id ==> after.resolve(other) == before.resolve(other),
        ensures pairs_of(after) == pairs_of(before) - keys_at(was, id) + keys_at(now, id),
            keys_at(was, id).subset_of(pairs_of(before)),
    {
        broadcast use held_and_keyed;
        let moved = pairs_of(before) - keys_at(was, id) + keys_at(now, id);
        assert forall|pair: (T::Key, Id<T>)| pairs_of(after).contains(pair) <==> moved.contains(pair) by {
            pairs_of_contains(before, pair);
            pairs_of_contains(after, pair);
        }
        assert(pairs_of(after) =~= moved);
        assert forall|pair: (T::Key, Id<T>)| keys_at(was, id).contains(pair) implies pairs_of(before).contains(pair) by {
            pairs_of_contains(before, pair);
        }
    }

    /// Two different ids differ in slot or in generation.
    pub(super) proof fn distinct_ids<T>(first: Id<T>, second: Id<T>)
        requires first != second,
        ensures first.slot_index() != second.slot_index() || first.slot_generation() != second.slot_generation(),
    {
        broadcast use id_of_names;
        if first.slot_index() == second.slot_index() && first.slot_generation() == second.slot_generation() {
            assert(id_of::<T>((first.slot_index(), first.slot_generation())) == first);
            assert(id_of::<T>((second.slot_index(), second.slot_generation())) == second);
        }
    }

    /// When `id` names nothing, taking it out leaves the same pairs.
    pub(super) proof fn nothing_to_remove<T: Keys, const N: usize>(before: Arena<T, N>, id: Id<T>)
        requires before.valid(),
        ensures before.resolve(id).is_none() ==> forall|after: Arena<T, N>|
            after.values() == before.values().remove((id.slot_index(), id.slot_generation()))
                ==> #[trigger] pairs_of(after) == pairs_of(before),
    {
        before.values_facts(id);
        if before.resolve(id).is_none() {
            assert(before.values().remove((id.slot_index(), id.slot_generation())) =~= before.values());
        }
    }

    /// What `Arena::insert` leaves: the new id's keys join the pairs.
    pub(super) proof fn inserted<T: Keys, const N: usize>(before: Arena<T, N>, after: Arena<T, N>, id: Id<T>, value: T)
        requires before.valid(), after.valid(), after.resolve(id) == Some(value),
            forall|other: Id<T>| before.resolve(other).is_some() ==>
                other.slot_index() != id.slot_index() && after.resolve(other) == before.resolve(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                after.resolve(other) == before.resolve(other),
        ensures pairs_of(after) == pairs_of(before) + keys_at(Some(value), id),
    {
        ids_concrete::<T>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert forall|other: Id<T>| other != id implies after.resolve(other) == before.resolve(other) by {
            after.resolve_slot(other);
            after.resolve_slot(id);
            distinct_ids(other, id);
        }
        assert(before.resolve(id).is_none());
        pairs_moved(before, after, id, None, Some(value));
        assert(pairs_of(before) - keys_at(None, id) =~= pairs_of(before));
    }

    /// What `Arena::remove` leaves when it took `value`: the id's keys
    /// leave the pairs.
    pub(super) proof fn removed<T: Keys, const N: usize>(before: Arena<T, N>, after: Arena<T, N>, id: Id<T>, value: T)
        requires before.valid(), after.valid(), before.resolve(id) == Some(value),
            after.slot_view() =~= before.slot_view().update(id.slot_index() as int,
                (if id.slot_generation() < u32::MAX { (id.slot_generation() + 1) as u32 }
                    else { id.slot_generation() }, None)),
        ensures pairs_of(after) == pairs_of(before) - keys_at(Some(value), id),
    {
        ids_concrete::<T>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        before.resolve_slot(id);
        after.resolve_slot(id);
        assert forall|other: Id<T>| other != id implies after.resolve(other) == before.resolve(other) by {
            distinct_ids(other, id);
            after.resolve_slot(other);
            before.resolve_slot(other);
        }
        pairs_moved(before, after, id, Some(value), None);
        assert(pairs_of(before) - keys_at(Some(value), id) + keys_at(None, id)
            =~= pairs_of(before) - keys_at(Some(value), id));
    }

    /// What a replacement at `id` leaves: the old value's keys leave the
    /// pairs and the new one's join, and nothing moves when the keys are
    /// the same.
    pub(super) proof fn replaced<T: Keys, const N: usize>(
        before: Arena<T, N>, after: Arena<T, N>, id: Id<T>, old: T, value: T,
    )
        requires before.valid(), after.valid(), before.resolve(id) == Some(old),
            vstd::laws_eq::obeys_concrete_eq::<T::Keys>(),
            after.slot_view() =~= before.slot_view().update(id.slot_index() as int, (id.slot_generation(), Some(value))),
        ensures pairs_of(after) == pairs_of(before) - keys_at(Some(old), id) + keys_at(Some(value), id),
            keys_at(Some(old), id).subset_of(pairs_of(before)),
            old.spec_keys() == value.spec_keys() ==> pairs_of(after) == pairs_of(before),
            <T::Keys as PartialEqSpec>::obeys_eq_spec(),
            forall|x: T::Keys, y: T::Keys| #[trigger] x.eq_spec(&y) <==> x == y,
    {
        ids_concrete::<T>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        before.resolve_slot(id);
        after.resolve_slot(id);
        assert forall|other: Id<T>| other != id implies after.resolve(other) == before.resolve(other) by {
            distinct_ids(other, id);
            after.resolve_slot(other);
            before.resolve_slot(other);
        }
        pairs_moved(before, after, id, Some(old), Some(value));
        if old.spec_keys() == value.spec_keys() {
            assert(pairs_of(after) =~= pairs_of(before));
        }
    }

    /// The pairs of key and id a walk gives, without the values.
    pub open spec fn found_pairs<'a, T: Keys>(items: Seq<(T::Key, Id<T>, &'a T)>) -> Seq<(T::Key, Id<T>)> {
        items.map_values(|item: (T::Key, Id<T>, &'a T)| (item.0, item.1))
    }

    /// Each value a walk gives is the one its id names.
    pub open spec fn resolved_found<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, items: Seq<(T::Key, Id<T>, &'a T)>,
    ) -> bool {
        forall|k: int| 0 <= k < items.len() ==> arena.resolve((#[trigger] items[k]).1) == Some(*items[k].2)
    }

    /// The ids a walk of matching values gives.
    pub open spec fn found_ids<'a, T>(items: Seq<(Id<T>, &'a T)>) -> Seq<Id<T>> {
        items.map_values(|item: (Id<T>, &'a T)| item.0)
    }

    /// The ids of the values that name `key`, in order.
    pub open spec fn named_ids<T: Keys, const N: usize>(arena: Arena<T, N>, key: T::Key) -> Seq<Id<T>> {
        sorted(keyed_within(pairs_of(arena), Bound::Included(key), Bound::Included(key)))
            .map_values(|pair: (T::Key, Id<T>)| pair.1)
    }

    /// Each value a walk of matching values gives is the one its id names.
    pub open spec fn resolved<'a, T, const N: usize>(arena: Arena<T, N>, items: Seq<(Id<T>, &'a T)>) -> bool {
        forall|k: int| 0 <= k < items.len() ==> arena.resolve((#[trigger] items[k]).0) == Some(*items[k].1)
    }

    /// `first` gave the least pair the values name, with its value, or
    /// nothing when they name none.
    pub open spec fn first_found<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, result: Option<(T::Key, Id<T>, &'a T)>,
    ) -> bool {
        match (first_of(pairs_of(arena)), result) {
            (None, None) => true,
            (Some(pair), Some(found)) => found.0 == pair.0 && found.1 == pair.1 && arena.resolve(pair.1) == Some(*found.2),
            _ => false,
        }
    }

    /// The pairs among `pairs` whose ids name a value of `values`, each with
    /// that value, in order.
    pub open spec fn here<'a, T: Keys, const N: usize>(
        values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>,
    ) -> Seq<(T::Key, Id<T>, &'a T)>
        decreases pairs.len(),
    {
        if pairs.len() == 0 {
            Seq::empty()
        } else {
            let rest = here(values, pairs.drop_first());
            match (*values).resolve(pairs[0].1) {
                Some(_) => seq![(pairs[0].0, pairs[0].1, &(*values).resolve(pairs[0].1)->Some_0)] + rest,
                None => rest,
            }
        }
    }

    /// What `here` gives for a sequence, from its first pair and the rest.
    pub(super) proof fn here_front<'a, T: Keys, const N: usize>(values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>)
        ensures pairs.len() == 0 ==> here(values, pairs) == Seq::<(T::Key, Id<T>, &'a T)>::empty(),
            pairs.len() > 0 ==> here(values, pairs) == match (*values).resolve(pairs[0].1) {
                Some(_) => seq![(pairs[0].0, pairs[0].1, &(*values).resolve(pairs[0].1)->Some_0)]
                    + here(values, pairs.drop_first()),
                None => here(values, pairs.drop_first()),
            },
    {
    }

    /// When every id among `pairs` names a value, `here` keeps every pair,
    /// and each value it gives is the one its id names.
    pub(super) proof fn here_all<'a, T: Keys, const N: usize>(values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>)
        ensures resolved_found(*values, here(values, pairs)),
            (forall|k: int| 0 <= k < pairs.len() ==> (*values).resolve((#[trigger] pairs[k]).1) is Some)
                ==> found_pairs(here(values, pairs)) == pairs,
        decreases pairs.len(),
    {
        if pairs.len() > 0 {
            let rest = pairs.drop_first();
            here_all(values, rest);
            here_front(values, pairs);
            let found = here(values, pairs);
            let after = here(values, rest);
            if (*values).resolve(pairs[0].1) is Some {
                assert forall|k: int| 0 <= k < found.len() implies
                    (*values).resolve((#[trigger] found[k]).1) == Some(*found[k].2) by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                    }
                }
            } else {
                assert(found == after);
            }
            if forall|k: int| 0 <= k < pairs.len() ==> (*values).resolve((#[trigger] pairs[k]).1) is Some {
                assert forall|k: int| 0 <= k < rest.len() implies (*values).resolve((#[trigger] rest[k]).1) is Some by {
                    assert(rest[k] == pairs[k + 1]);
                }
                assert((*values).resolve(pairs[0].1) is Some);
                assert(found_pairs(after) == rest);
                assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] found_pairs(found)[k] == pairs[k] by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                        assert(rest[k - 1] == pairs[k]);
                    }
                }
                assert(found_pairs(found) =~= pairs);
            }
        } else {
            assert(found_pairs(here(values, pairs)) =~= pairs);
        }
    }

    impl<'a, T: Keys, const N: usize> Found<'a, T, N> {
        /// What the walk has still to give: each pair left whose id names a
        /// value here, with that value.
        pub(super) open spec fn left(&self) -> Seq<(T::Key, Id<T>, &'a T)> {
            here(self.values, ats(self.pairs.left()))
        }
    }

    impl<'a, T: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Found<'a, T, N> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }

        open(super) spec fn remaining(&self) -> Seq<(T::Key, Id<T>, &'a T)> {
            self.left()
        }

        open(super) spec fn produces(&self) -> Seq<bool> {
            Seq::new(self.left().len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(self.pairs.left().len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<(T::Key, Id<T>, &'a T)> {
            if 0 <= index < self.left().len() { Some(self.left()[index]) } else { None }
        }
    }

    impl<'a, T: Keys, const N: usize> Matching<'a, T, N> {
        /// What the walk has still to give: each matching id, with its value.
        pub(super) open spec fn left_matching(&self) -> Seq<(Id<T>, &'a T)> {
            self.found.left().map_values(|item: (T::Key, Id<T>, &'a T)| (item.1, item.2))
        }
    }

    impl<'a, T: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Matching<'a, T, N> {
        open(super) spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }

        open(super) spec fn remaining(&self) -> Seq<(Id<T>, &'a T)> {
            self.left_matching()
        }

        open(super) spec fn produces(&self) -> Seq<bool> {
            Seq::new(self.found.left().len(), |i: int| true)
        }

        open(super) spec fn decrease(&self) -> Option<nat> {
            Some(self.found.pairs.left().len())
        }

        open(super) spec fn peek(&self, index: int) -> Option<(Id<T>, &'a T)> {
            if 0 <= index < self.found.left().len() { Some(self.left_matching()[index]) } else { None }
        }
    }

    /// One step of the walk of pairs: the walk of values moves one on when
    /// the pair's id names a value here, and stays where it was when not.
    pub(super) proof fn found_step<'a, T: Keys, const N: usize>(before: Found<'a, T, N>, after: Found<'a, T, N>)
        requires after.values == before.values,
            ats(before.pairs.left()).len() > 0,
            ats(after.pairs.left()) == ats(before.pairs.left()).drop_first(),
        ensures ({
            let pair = ats(before.pairs.left())[0];
            match (*before.values).resolve(pair.1) {
                Some(_) => before.left().len() > 0
                    && before.left()[0] == (pair.0, pair.1, &(*before.values).resolve(pair.1)->Some_0)
                    && after.left() == before.left().drop_first(),
                None => after.left() == before.left(),
            }
        }),
    {
        let pairs = ats(before.pairs.left());
        here_front(before.values, pairs);
        if (*before.values).resolve(pairs[0].1) is Some {
            assert(after.left() =~= before.left().drop_first());
        }
    }

    /// One step of the walk of values moves the walk of matching values
    /// one on.
    pub(super) proof fn matching_step<'a, T: Keys, const N: usize>(before: Matching<'a, T, N>, after: Matching<'a, T, N>)
        requires before.found.left().len() > 0 ==>
            after.found.left() == before.found.left().drop_first(),
        ensures before.found.left().len() > 0 ==> after.left_matching() == before.left_matching().drop_first(),
    {
        if before.found.left().len() > 0 {
            assert(after.left_matching() =~= before.left_matching().drop_first());
        }
    }

    /// Every pair listed within bounds names a value here.
    pub(super) proof fn listed_here<T: Keys, const N: usize>(arena: Arena<T, N>, low: Bound<T::Key>, high: Bound<T::Key>)
        requires arena.valid(), ordered_pairs::<T::Key, Id<T>>(),
        ensures forall|k: int| 0 <= k < sorted(keyed_within(pairs_of(arena), low, high)).len() ==>
            arena.resolve((#[trigger] sorted(keyed_within(pairs_of(arena), low, high))[k]).1) is Some,
    {
        broadcast use held_and_keyed;
        let listed = sorted(keyed_within(pairs_of(arena), low, high));
        sorted_lists(keyed_within(pairs_of(arena), low, high));
        assert forall|k: int| 0 <= k < listed.len() implies arena.resolve((#[trigger] listed[k]).1) is Some by {
            assert(listed.to_set().contains(listed[k]));
            pairs_of_contains(arena, listed[k]);
        }
    }

    /// A walk of pairs whose ids all name a value here gives exactly those
    /// pairs, each with its value.
    pub(super) proof fn found_listed<'a, T: Keys, const N: usize>(found: Found<'a, T, N>)
        requires forall|k: int| 0 <= k < ats(found.pairs.left()).len() ==>
            (*found.values).resolve((#[trigger] ats(found.pairs.left())[k]).1) is Some,
        ensures found_pairs(found.left()) == ats(found.pairs.left()),
            resolved_found(*found.values, found.left()),
    {
        here_all(found.values, ats(found.pairs.left()));
    }

    /// `key..=key` is the bounds of one key.
    pub(super) proof fn one_key<K: Ord>(key: K, one: core::ops::RangeInclusive<K>)
        requires ordered::<K>(), one@ == (vstd::std_specs::range::RangeInclusiveView { start: key, end: key, exhausted: false }),
        ensures owned(vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&one)) == Bound::Included(key),
            owned(vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&one)) == Bound::Included(key),
    {
        order_laws::<K>();
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        assert(key.partial_cmp_spec(&key) == Some(key.cmp_spec(&key)));
        assert(!vstd::std_specs::range::spec_range_inclusive_is_empty(&one));
    }

    /// The walk `matching` returns gives the ids of the values that name
    /// the key, in order, each with its value.
    pub(super) proof fn matching_named<'a, T: Keys, const N: usize>(arena: Arena<T, N>, key: T::Key, matching: Matching<'a, T, N>)
        requires resolved_found(arena, matching.found.left()),
            found_pairs(matching.found.left())
                == sorted(keyed_within(pairs_of(arena), Bound::Included(key), Bound::Included(key))),
        ensures found_ids(matching.left_matching()) == named_ids(arena, key),
            resolved(arena, matching.left_matching()),
    {
        assert(found_ids(matching.left_matching()) =~= named_ids(arena, key));
    }

    /// The least pair the values name names a value here.
    pub(super) proof fn least_named<T: Keys, const N: usize>(arena: Arena<T, N>, key: T::Key, id: Id<T>)
        requires arena.valid(), ordered_pairs::<T::Key, Id<T>>(), first_of(pairs_of(arena)) == Some((key, id)),
        ensures arena.resolve(id) is Some,
    {
        broadcast use held_and_keyed;
        least_is_least(pairs_of(arena));
        pairs_of_contains(arena, (key, id));
    }
}
