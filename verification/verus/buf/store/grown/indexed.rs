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

use super::super::super::indexed::Places;
use super::super::super::indexed::verus_proofs::{
    below, crossed, increasing, keyed_within, least, listing_starts, nothing_within, order_laws,
    ordered, sorted, sorted_unique, within,
};
use super::super::verus_proofs::bounds_cross;
pub(super) use super::super::verus_proofs::range_left;
use super::{Edge, Index, Pairs};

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
    pub(super) open spec fn named<K, P: Places<K>>(keys: P, key: K, upto: int) -> bool {
        exists|at: int| 0 <= at < upto && at < keys.spec_count() && keys.spec_place(at) == Some(key)
    }

    /// The pairs of `id` with each key the first `upto` places of `keys`
    /// hold.
    pub(super) open spec fn keyed<K, I, P: Places<K>>(keys: P, id: I, upto: int) -> Set<(K, I)> {
        vstd::set_lib::set_int_range(0, upto)
            .filter(|at: int| at < keys.spec_count() && keys.spec_place(at) is Some)
            .map(|at: int| (place_key(keys, at), id))
    }

    /// The key in place `at` of `keys`, when there is one.
    pub(super) open spec fn place_key<K, P: Places<K>>(keys: P, at: int) -> K {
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
}
