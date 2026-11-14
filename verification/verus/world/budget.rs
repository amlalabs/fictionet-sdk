//! Verus specifications, invariants and lemmas for the budget tree. The
//! contracts and loop invariants sit on the methods in `src/world/budget.rs`;
//! each proof step there calls a lemma here.

use std::cmp::Ordering;
use std::ops::RangeInclusive;

use fictionet_buf::{Id, Seq};
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdIs};
use vstd::std_specs::range::{RangeBoundsSpec, RangeInclusiveView};

use super::super::core::{ProcId, ProcKey, ProcKeyed};
use super::super::link::Link;
use super::{BudgetId, Budgets, Charge, Held, NODES, Node, Wait, WaitKey, Want, Watch};

verus! {
    pub(super) type NodeKey = (usize, u32);

    impl vstd::std_specs::cmp::PartialEqSpecImpl for BudgetId {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool {
            self.identity() == other.identity()
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for BudgetId {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
            Some(vstd::std_specs::cmp::OrdSpec::cmp_spec(&self.0, &other.0))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for BudgetId {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
            vstd::std_specs::cmp::OrdSpec::cmp_spec(&self.0, &other.0)
        }
    }

    impl BudgetId {
        /// The slot and generation that determine identifier equality.
        pub open(super) spec fn identity(self) -> (usize, u32) {
            (self.0.slot_index(), self.0.slot_generation())
        }

        /// Budget ids obey the order laws, as the arena ids in them do.
        pub(in crate::world) proof fn ordered()
            ensures fictionet_buf::indexed_specs::ordered::<BudgetId>(),
        {
            fictionet_buf::indexed_specs::ids_in_order::<Node>();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert forall|x: BudgetId, y: BudgetId|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x.0, &y.0) <==> x.0 == y.0);
            }
        }
    }

    impl Budgets {
        pub(super) open spec fn walk_keys(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat) -> vstd::seq::Seq<NodeKey>
            decreases steps,
        {
            if steps == 0 || at.is_none() || !nodes.contains_key(at.unwrap()) {
                vstd::seq::Seq::empty()
            } else {
                let id = at.unwrap();
                let next = match nodes[id].parent {
                    Some(parent) => Some(parent.identity()),
                    None => None,
                };
                vstd::seq::Seq::empty().push(id) + Self::walk_keys(nodes, next, (steps - 1) as nat)
            }
        }

        pub(super) open spec fn prefix_changed(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, visited: Set<NodeKey>, delta: int) -> bool {
            &&& before.dom() == after.dom()
            &&& forall|id: NodeKey| before.contains_key(id) ==> {
                &&& before[id].parent == after[id].parent
                &&& before[id].limit == after[id].limit
                &&& after[id].used as int == before[id].used as int
                    + if visited.contains(id) { delta } else { 0 }
                &&& within_limit(after[id])
                &&& after[id] == (Node { used: after[id].used, ..before[id] })
            }
        }

        pub(super) proof fn walk_keys_valid(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
            ensures Self::walk_keys(nodes, at, steps).len() <= steps,
                forall|i: int| 0 <= i < Self::walk_keys(nodes, at, steps).len()
                    ==> nodes.contains_key(Self::walk_keys(nodes, at, steps)[i]),
            decreases steps,
        {
            if steps > 0 && at.is_some() && nodes.contains_key(at.unwrap()) {
                let next = match nodes[at.unwrap()].parent {
                    Some(parent) => Some(parent.identity()),
                    None => None,
                };
                Self::walk_keys_valid(nodes, next, (steps - 1) as nat);
            }
        }

        pub(super) proof fn advance_prefix(before: Map<NodeKey, Node>, current: Map<NodeKey, Node>, visited: Set<NodeKey>, id: NodeKey, value: Node, delta: int)
            requires Self::prefix_changed(before, current, visited, delta),
                before.contains_key(id), !visited.contains(id),
                value.parent == current[id].parent, value.limit == current[id].limit,
                value.used as int == current[id].used as int + delta,
                within_limit(value), value == (Node { used: value.used, ..current[id] }),
            ensures Self::prefix_changed(before, current.insert(id, value), visited.insert(id), delta),
        {
            assert(current.insert(id, value).dom() =~= before.dom());
            assert forall|key: NodeKey| before.contains_key(key) implies {
                let updated = current.insert(id, value);
                &&& before[key].parent == updated[key].parent
                &&& before[key].limit == updated[key].limit
                &&& updated[key].used as int == before[key].used as int
                    + if visited.insert(id).contains(key) { delta } else { 0 }
                &&& within_limit(updated[key])
                &&& updated[key] == (Node { used: updated[key].used, ..before[key] })
            } by {}
        }

        pub(super) proof fn ancestor_monotone(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, smaller: nat, larger: nat)
            requires smaller <= larger,
            ensures ancestor(nodes, below, above, smaller) ==> ancestor(nodes, below, above, larger),
            decreases smaller,
        {
            if nodes.contains_key(below) && below != above && smaller > 0
                && nodes[below].parent.is_some() {
                Self::ancestor_monotone(nodes, nodes[below].parent.unwrap().identity(), above,
                    (smaller - 1) as nat, (larger - 1) as nat);
            }
        }

        pub(super) proof fn walk_members_are_ancestors(nodes: Map<NodeKey, Node>, below: NodeKey, steps: nat)
            ensures forall|key: NodeKey| Self::walk_keys(nodes, Some(below), steps).contains(key)
                ==> ancestor(nodes, below, key, steps),
            decreases steps,
        {
            reveal_with_fuel(Budgets::walk_keys, 2);
            reveal_with_fuel(ancestor, 2);
            if steps > 0 && nodes.contains_key(below) {
                if nodes[below].parent.is_some() {
                    let parent = nodes[below].parent.unwrap().identity();
                    Self::walk_members_are_ancestors(nodes, parent, (steps - 1) as nat);
                    assert forall|key: NodeKey| Self::walk_keys(nodes, Some(below), steps).contains(key)
                        implies ancestor(nodes, below, key, steps) by {
                        if key != below {
                            let path = Self::walk_keys(nodes, Some(below), steps);
                            let position = choose|i: int| 0 <= i < path.len() && path[i] == key;
                            assert(position > 0);
                            assert(Self::walk_keys(nodes, Some(parent), (steps - 1) as nat)[position - 1] == key);
                            assert(Self::walk_keys(nodes, Some(parent), (steps - 1) as nat).contains(key));
                            assert(ancestor(nodes, parent, key, (steps - 1) as nat));
                        }
                    }
                } else {
                    assert(Self::walk_keys(nodes, Some(below), steps) =~= vstd::seq::Seq::empty().push(below));
                }
            }
        }

        pub(super) proof fn walk_acyclic(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
            requires steps <= nodes.dom().len() + 1,
                forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                    !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures Self::walk_keys(nodes, at, steps).no_duplicates(),
            decreases steps,
        {
            reveal_with_fuel(Budgets::walk_keys, 2);
            if steps > 0 && at.is_some() && nodes.contains_key(at.unwrap()) {
                let id = at.unwrap();
                if nodes[id].parent.is_some() {
                    let parent = nodes[id].parent.unwrap().identity();
                    let tail = Self::walk_keys(nodes, Some(parent), (steps - 1) as nat);
                    Self::walk_acyclic(nodes, Some(parent), (steps - 1) as nat);
                    Self::walk_members_are_ancestors(nodes, parent, (steps - 1) as nat);
                    Self::ancestor_monotone(nodes, parent, id, (steps - 1) as nat, nodes.dom().len());
                    assert(!tail.contains(id));
                    vstd::seq_lib::lemma_no_dup_in_concat(vstd::seq::Seq::empty().push(id), tail);
                } else {
                    assert(Self::walk_keys(nodes, at, steps) =~= vstd::seq::Seq::empty().push(id));
                }
            }
        }

        pub(super) proof fn room_covers_walk(&self, id: BudgetId, steps: nat)
            requires self.storage_valid(),
            ensures self.lookup(id).is_some() ==>
                forall|key: NodeKey| Self::walk_keys(self.node_map(), Some(id.identity()), steps).contains(key)
                    ==> self.path_room(self.lookup(id).unwrap(), steps)
                        <= self.node_map()[key].limit as int - self.node_map()[key].used as int,
            decreases steps,
        {
            reveal_with_fuel(Budgets::walk_keys, 2);
            reveal_with_fuel(Budgets::path_room, 2);
            self.lookup_map(id);
            if self.lookup(id).is_some() && steps > 0 {
                let node = self.lookup(id).unwrap();
                if node.parent.is_some() {
                    let parent = node.parent.unwrap();
                    self.lookup_map(parent);
                    self.room_covers_walk(parent, (steps - 1) as nat);
                    assert forall|key: NodeKey| Self::walk_keys(self.node_map(), Some(id.identity()), steps).contains(key)
                        implies self.path_room(node, steps)
                            <= self.node_map()[key].limit as int - self.node_map()[key].used as int by {
                        if key != id.identity() {
                            let path = Self::walk_keys(self.node_map(), Some(id.identity()), steps);
                            let position = choose|i: int| 0 <= i < path.len() && path[i] == key;
                            assert(position > 0);
                            assert(Self::walk_keys(self.node_map(), Some(parent.identity()), (steps - 1) as nat)[position - 1] == key);
                            assert(Self::walk_keys(self.node_map(), Some(parent.identity()), (steps - 1) as nat).contains(key));
                        }
                    }
                } else {
                    assert(Self::walk_keys(self.node_map(), Some(id.identity()), steps) =~= vstd::seq::Seq::empty().push(id.identity()));
                }
            }
        }

        pub(super) proof fn walk_prefix(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, smaller: nat, larger: nat)
            requires smaller <= larger,
            ensures Self::walk_keys(nodes, at, smaller) == Self::walk_keys(nodes, at, larger).take(
                vstd::math::min(smaller as int, Self::walk_keys(nodes, at, larger).len() as int)),
            decreases smaller,
        {
            Self::walk_keys_valid(nodes, at, larger);
            if smaller > 0 && at.is_some() && nodes.contains_key(at.unwrap()) {
                let next = match nodes[at.unwrap()].parent {
                    Some(parent) => Some(parent.identity()), None => None,
                };
                Self::walk_prefix(nodes, next, (smaller - 1) as nat, (larger - 1) as nat);
                assert(Self::walk_keys(nodes, at, smaller) =~= Self::walk_keys(nodes, at, larger).take(
                    vstd::math::min(smaller as int, Self::walk_keys(nodes, at, larger).len() as int)));
            }
        }

        pub(super) proof fn walk_prefix_stable(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, smaller: nat, larger: nat)
            requires smaller <= larger, Self::walk_keys(nodes, at, smaller).len() < smaller,
            ensures Self::walk_keys(nodes, at, larger) == Self::walk_keys(nodes, at, smaller),
            decreases smaller,
        {
            if at.is_some() && nodes.contains_key(at.unwrap()) {
                let next = match nodes[at.unwrap()].parent {
                    Some(parent) => Some(parent.identity()), None => None,
                };
                Self::walk_prefix_stable(nodes, next, (smaller - 1) as nat, (larger - 1) as nat);
            }
        }

        pub(super) proof fn walk_saturated(nodes: Map<NodeKey, Node>, at: Option<NodeKey>)
            requires forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures Self::walk_keys(nodes, at, nodes.len() + 1) == Self::walk_keys(nodes, at, nodes.len()),
                Self::walk_keys(nodes, at, nodes.len() + 1).len() <= nodes.len(),
        {
            let n = nodes.len();
            let path = Self::walk_keys(nodes, at, n + 1);
            Self::walk_keys_valid(nodes, at, n + 1);
            Self::walk_acyclic(nodes, at, n + 1);
            path.unique_seq_to_set();
            path.to_set_ensures();
            assert(path.to_set().subset_of(nodes.dom())) by {
                assert forall|key: NodeKey| path.to_set().contains(key) implies nodes.contains_key(key) by {
                    let i = choose|i: int| 0 <= i < path.len() && path[i] == key;
                    assert(nodes.contains_key(path[i]));
                }
            }
            vstd::set_lib::lemma_len_subset(path.to_set(), nodes.dom());
            Self::walk_prefix(nodes, at, n, n + 1);
            assert(path.take(path.len() as int) =~= path);
        }

        pub(super) proof fn walk_adjacent(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
            ensures forall|i: int| 0 <= i < Self::walk_keys(nodes, at, steps).len() - 1 ==>
                nodes[Self::walk_keys(nodes, at, steps)[i]].parent.is_some()
                && nodes[Self::walk_keys(nodes, at, steps)[i]].parent.unwrap().identity()
                    == Self::walk_keys(nodes, at, steps)[i + 1],
                Self::walk_keys(nodes, at, steps).len() > 0 && Self::walk_keys(nodes, at, steps).len() < steps ==>
                    nodes[Self::walk_keys(nodes, at, steps).last()].parent.is_none()
                    || !nodes.contains_key(nodes[Self::walk_keys(nodes, at, steps).last()].parent.unwrap().identity()),
            decreases steps,
        {
            if steps > 0 && at.is_some() && nodes.contains_key(at.unwrap()) {
                let next = match nodes[at.unwrap()].parent {
                    Some(parent) => Some(parent.identity()), None => None,
                };
                Self::walk_adjacent(nodes, next, (steps - 1) as nat);
            }
        }

        pub(super) proof fn walk_exhausted(nodes: Map<NodeKey, Node>, at: Option<NodeKey>)
            requires forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures Self::walk_keys(nodes, at, nodes.len()).len() > 0 ==>
                nodes[Self::walk_keys(nodes, at, nodes.len()).last()].parent.is_none()
                || !nodes.contains_key(nodes[Self::walk_keys(nodes, at, nodes.len()).last()].parent.unwrap().identity()),
        {
            Self::walk_saturated(nodes, at);
            Self::walk_adjacent(nodes, at, nodes.len() + 1);
        }

        pub(super) proof fn ancestor_walk(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
            ensures ancestor(nodes, below, above, steps)
                == Self::walk_keys(nodes, Some(below), steps + 1).contains(above),
            decreases steps,
        {
            reveal_with_fuel(Budgets::walk_keys, 2);
            reveal_with_fuel(ancestor, 2);
            if nodes.contains_key(below) {
                let path = Self::walk_keys(nodes, Some(below), steps + 1);
                assert(path[0] == below);
                if above == below { assert(path.contains(above)); }
                if steps > 0 && nodes[below].parent.is_some() {
                    let parent = nodes[below].parent.unwrap().identity();
                    Self::ancestor_walk(nodes, parent, above, (steps - 1) as nat);
                    let path = Self::walk_keys(nodes, Some(below), steps + 1);
                    let tail = Self::walk_keys(nodes, Some(parent), steps);
                    if path.contains(above) && above != below {
                        let i = choose|i: int| 0 <= i < path.len() && path[i] == above;
                        assert(tail[i - 1] == above);
                        assert(tail.contains(above));
                    }
                    if tail.contains(above) {
                        let i = choose|i: int| 0 <= i < tail.len() && tail[i] == above;
                        assert(path[i + 1] == above);
                        assert(path.contains(above));
                    }
                } else {
                    assert(path =~= vstd::seq::Seq::empty().push(below));
                    assert(path.contains(above) == (below == above));
                }
            }
        }

        pub(super) proof fn ancestor_saturated(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, larger: nat)
            requires nodes.len() <= larger,
                forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                    !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures ancestor(nodes, below, above, larger) == ancestor(nodes, below, above, nodes.len()),
        {
            Self::walk_saturated(nodes, Some(below));
            Self::walk_prefix_stable(nodes, Some(below), nodes.len() + 1, larger + 1);
            Self::ancestor_walk(nodes, below, above, nodes.len());
            Self::ancestor_walk(nodes, below, above, larger);
        }

        pub(super) proof fn walk_covers_ancestors(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey)
            requires forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures ancestor(nodes, below, above, nodes.len())
                == Self::walk_keys(nodes, Some(below), nodes.len()).contains(above),
        {
            Self::walk_saturated(nodes, Some(below));
            Self::ancestor_walk(nodes, below, above, nodes.len());
        }

        pub(super) open spec fn follows(&self, at: Option<BudgetId>, path: vstd::seq::Seq<NodeKey>, progress: nat) -> bool {
            if progress < path.len() {
                at.is_some() && at.unwrap().identity() == path[progress as int]
            } else {
                at.is_none() || self.lookup(at.unwrap()).is_none()
            }
        }

        pub(in crate::world) open(super) spec fn lookup(&self, id: BudgetId) -> Option<Node> {
            self.nodes.arena().resolve(id.0)
        }

        pub(in crate::world) open(super) spec fn node_is(&self, id: BudgetId, limit: usize, used: usize, parent: Option<BudgetId>) -> bool {
            self.lookup(id) == Some(Node { limit, used, parent, held_by: 0, watch: Watch::Clear })
        }

        pub(in crate::world) open(super) spec fn node_map(&self) -> Map<NodeKey, Node> {
            self.nodes.arena().values()
        }

        pub(in crate::world) proof fn lookup_map(&self, id: BudgetId)
            requires self.storage_valid(),
            ensures self.lookup(id).is_some() == self.node_map().contains_key(id.identity()),
                self.lookup(id).is_some() ==> self.lookup(id).unwrap() == self.node_map()[id.identity()],
        {
            self.nodes.arena().values_facts(id.0);
        }

        /// Arena iteration lists every live semantic identity once and carries its value.
        pub(super) proof fn iteration_map(&self, items: vstd::seq::Seq<(Id<Node>, &Node)>)
            requires self.storage_valid(), self.nodes.arena().iteration_from(items, 0),
            ensures
                items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity()).no_duplicates(),
                items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity()).to_set()
                    == self.node_map().dom(),
                items.len() == self.node_map().len(),
                forall|i: int| 0 <= i < items.len() ==>
                    self.node_map().contains_key(BudgetId(items[i].0).identity())
                    && self.node_map()[BudgetId(items[i].0).identity()] == *items[i].1,
        {
            self.nodes.arena().values_slots();
            let keys = items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
            assert forall|i: int, j: int| 0 <= i < j < keys.len() implies keys[i] != keys[j] by {
                assert(items[i].0.slot_index() < items[j].0.slot_index());
            }
            assert(keys.no_duplicates());
            keys.to_set_ensures();
            keys.unique_seq_to_set();
            assert forall|i: int| 0 <= i < items.len() implies
                self.node_map().contains_key(BudgetId(items[i].0).identity())
                && self.node_map()[BudgetId(items[i].0).identity()] == *items[i].1 by {
                self.lookup_map(BudgetId(items[i].0));
            }
            vstd::set_lib::assert_sets_equal!(keys.to_set(), self.node_map().dom(), key => {
                if keys.to_set().contains(key) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
                    self.lookup_map(BudgetId(items[i].0));
                }
                if self.node_map().contains_key(key) {
                    let i = choose|i: int| 0 <= i < items.len() && items[i].0.slot_index() == key.0;
                    self.nodes.arena().resolve_slot(items[i].0);
                    assert(keys[i] == key);
                }
            });
        }

        /// Filtering a complete arena traversal collects precisely the requested subtree.
        pub(super) proof fn subtree_collection(&self, items: vstd::seq::Seq<(Id<Node>, &Node)>, id: BudgetId)
            requires self.storage_valid(), self.nodes.arena().iteration_from(items, 0),
            ensures {
                let keys = items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
                let predicate = |key: NodeKey| ancestor(self.node_map(), key, id.identity(), self.node_map().len());
                keys.filter(predicate).no_duplicates()
                    && keys.filter(predicate).to_set() == self.node_map().dom().filter(predicate)
            },
        {
            self.iteration_map(items);
            let keys = items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
            filtered_node_keys(keys,
                |key: NodeKey| ancestor(self.node_map(), key, id.identity(), self.node_map().len()));
        }

        /// The executable parent search and the map ancestry predicate select the same live nodes.
        pub(super) proof fn parent_search_ancestor(&self, below: BudgetId, above: BudgetId, steps: nat)
            requires self.valid_tree(), self.lookup(below).is_some(),
            ensures (below.identity() == above.identity() || self.parents_reach(below, above, steps))
                == ancestor(self.node_map(), below.identity(), above.identity(), steps),
            decreases steps,
        {
            self.lookup_map(below);
            if below.identity() != above.identity() && steps > 0 && self.lookup(below).unwrap().parent.is_some() {
                let parent = self.lookup(below).unwrap().parent.unwrap();
                assert(self.node_map().contains_key(parent.identity()));
                self.lookup_map(parent);
                self.parent_search_ancestor(parent, above, (steps - 1) as nat);
            }
        }

        pub(in crate::world) open(super) spec fn storage_valid(&self) -> bool {
            &&& self.nodes.arena().valid()
            &&& self.nodes.indexed()
        }

        pub(in crate::world) open(super) spec fn node_count(&self) -> nat {
            self.nodes.arena().stored_live()
        }

        pub(in crate::world) open(super) spec fn can_add(&self) -> bool {
            self.nodes.arena().has_room()
        }

        /// The held charges' arena keeps its own invariant.
        pub(in crate::world) open(super) spec fn charges_kept(&self) -> bool {
            &&& self.charges.arena().valid()
            &&& self.charges.indexed()
        }

        /// The held charges' arena has a place for another charge.
        pub(in crate::world) open(super) spec fn charges_room(&self) -> bool {
            self.charges.arena().has_room()
        }

        /// Two trees with the same nodes have the same map of nodes, and
        /// one is valid exactly when the other is: the held charges and the
        /// waits play no part in either.
        pub(super) proof fn nodes_alike(a: Self, b: Self)
            requires a.nodes == b.nodes,
            ensures a.node_map() == b.node_map(), a.valid_tree() == b.valid_tree(),
        {
            assert(a.node_map() =~= b.node_map());
            assert forall|id: BudgetId| a.lookup(id) == b.lookup(id) by {}
        }

        /// What letting go of `charge` leaves: everything but the held
        /// charges as it was, and every held charge in another slot.
        pub(in crate::world) open(super) spec fn let_go(&self, after: Self, charge: Charge) -> bool {
            &&& after == (Budgets { charges: after.charges, ..*self })
            &&& forall|other: Id<Held>| other.slot_index() != charge.held.slot_index() ==>
                after.charges.arena().resolve(other) == self.charges.arena().resolve(other)
        }

        /// The tree holds `charge` as it was made: its place names its node
        /// and its bytes.
        pub(in crate::world) open(super) spec fn holds(&self, charge: Charge) -> bool {
            match self.charges.arena().resolve(charge.held) {
                Some(held) => held.node.identity() == charge.node.identity() && held.bytes == charge.bytes,
                None => false,
            }
        }

        /// What each held charge holds against its node, by the charge's
        /// place.
        pub(in crate::world) open(super) spec fn charge_holdings(&self) -> Map<(usize, u32), (NodeKey, nat)> {
            self.charges.arena().values().map_values(|held: Held| (held.node.identity(), held.bytes as nat))
        }

        /// A tree whose charges' arena has no slots holds no charge.
        pub(super) proof fn no_charges(&self)
            requires self.charges_kept(), self.charges.arena().slot_view().len() == 0,
            ensures self.charge_holdings() == Map::<NodeKey, (NodeKey, nat)>::empty(),
        {
            self.charges.arena().values_slots();
            assert(self.charge_holdings() =~= Map::<NodeKey, (NodeKey, nat)>::empty());
        }

        pub(in crate::world) open(super) spec fn counts_fit(&self) -> bool {
            forall|id: BudgetId| #[trigger] self.lookup(id).is_some()
                ==> within_limit(self.lookup(id).unwrap())
        }

        pub(super) proof fn map_counts_fit(&self)
            requires self.storage_valid(), self.counts_fit(),
            ensures forall|key: NodeKey| self.node_map().contains_key(key) ==> within_limit(self.node_map()[key]),
        {
            assert forall|key: NodeKey| self.node_map().contains_key(key) implies within_limit(self.node_map()[key]) by {
                fictionet_buf::indexed_specs::arena_fits(self.nodes.arena());
                self.nodes.arena().values_id(key);
                let id = choose|id: Id<Node>| id.slot_index() == key.0 && id.slot_generation() == key.1
                    && self.nodes.arena().resolve(id) == Some(self.node_map()[key]);
                assert(self.lookup(BudgetId(id)) == Some(self.node_map()[key]));
                assert(self.lookup(BudgetId(id)).is_some());
                assert(within_limit(self.lookup(BudgetId(id)).unwrap()));
            }
        }

        pub(super) proof fn prefix_preserves_tree(&self, before: Self, visited: Set<NodeKey>, delta: int)
            requires before.valid_tree(), self.storage_valid(),
                Self::prefix_changed(before.node_map(), self.node_map(), visited, delta),
            ensures self.valid_tree(),
        {
            assert forall|id: BudgetId| self.lookup(id).is_some() implies within_limit(self.lookup(id).unwrap()) by {
                self.lookup_map(id);
            }
            assert forall|key: NodeKey| self.node_map().contains_key(key) && self.node_map()[key].parent.is_some() implies {
                let parent = self.node_map()[key].parent.unwrap().identity();
                self.node_map().contains_key(parent) && !ancestor(self.node_map(), parent, key, self.node_map().dom().len())
            } by {
                let parent = self.node_map()[key].parent.unwrap().identity();
                ancestor_parent_frame(before.node_map(), self.node_map(), parent, key, before.node_map().dom().len());
            }
        }

        /// Parent links name live nodes and contain no cycle.
        pub(in crate::world) open(super) spec fn valid_tree(&self) -> bool {
            let nodes = self.node_map();
            &&& self.storage_valid()
            &&& self.counts_fit()
            &&& forall|id: NodeKey| nodes.contains_key(id) && nodes[id].parent.is_some() ==> {
                let parent = nodes[id].parent.unwrap().identity();
                nodes.contains_key(parent) && !ancestor(nodes, parent, id, nodes.dom().len())
            }
        }

        /// Every affected count can return these bytes without underflow.
        pub(in crate::world) open(super) spec fn refundable(&self, id: BudgetId, bytes: usize) -> bool {
            let nodes = self.node_map();
            forall|at: NodeKey| nodes.contains_key(at)
                && ancestor(nodes, id.identity(), at, nodes.dom().len()) ==> bytes <= nodes[at].used
        }

        pub(in crate::world) open(super) spec fn root_countable(&self, root: BudgetId, bytes: usize) -> bool {
            self.valid_tree() && self.lookup(root).is_some()
                && self.lookup(root).unwrap().parent.is_none() && bytes <= self.room_spec(root)
        }

        pub(in crate::world) open(super) spec fn retirable(&self, id: BudgetId) -> bool {
            self.lookup(id).is_none() || self.refundable(id, self.lookup(id).unwrap().used)
        }

        pub(in crate::world) open(super) spec fn charged(&self, after: Self, id: BudgetId, bytes: usize) -> bool {
            charged_tree(self.node_map(), after.node_map(), id.identity(), bytes)
        }

        pub(in crate::world) open(super) spec fn released(&self, after: Self, id: BudgetId, bytes: usize) -> bool {
            released_tree(self.node_map(), after.node_map(), id.identity(), bytes)
        }

        /// This numeric condition does not establish ownership of the charge.
        pub(in crate::world) open(super) spec fn charge_returnable(&self, charge: Charge) -> bool {
            self.refundable(charge.node, charge.bytes)
        }

        pub(in crate::world) open(super) spec fn returned_charge(&self, after: Self, charge: Charge, freed: bool) -> bool {
            self.released(after, charge.node, charge.bytes)
                && freed == (self.lookup(charge.node).is_some() && charge.bytes > 0)
        }

        pub(in crate::world) open(super) spec fn unchanged(&self, after: Self) -> bool {
            self.node_map() == after.node_map()
        }

        pub(in crate::world) open(super) spec fn retired_result(&self, after: Self, id: BudgetId, gone: Seq<BudgetId, NODES>) -> bool {
            let nodes = self.node_map();
            let keys = gone@.map_values(|removed: BudgetId| removed.identity());
            &&& retired_tree(nodes, after.node_map(), id.identity())
            &&& keys.no_duplicates()
            &&& keys.to_set() == nodes.dom().filter(
                |at: NodeKey| ancestor(nodes, at, id.identity(), nodes.dom().len()))
        }

        pub(super) open spec fn path_room(&self, node: Node, steps: nat) -> int
            decreases steps,
        {
            let here = node.limit as int - node.used as int;
            if steps == 0 || node.parent.is_none() || self.lookup(node.parent.unwrap()).is_none() {
                here
            } else {
                vstd::math::min(here, self.path_room(self.lookup(node.parent.unwrap()).unwrap(),
                    (steps - 1) as nat))
            }
        }

        pub(in crate::world) open(super) spec fn room_spec(&self, id: BudgetId) -> int {
            if self.lookup(id).is_none() { 0 }
            else { self.path_room(self.lookup(id).unwrap(), self.nodes.arena().stored_live()) }
        }

        pub(in crate::world) open(super) spec fn parents_reach(&self, id: BudgetId, above: BudgetId, steps: nat) -> bool
            decreases steps,
        {
            if steps == 0 || self.lookup(id).is_none() || self.lookup(id).unwrap().parent.is_none() {
                false
            } else {
                let parent = self.lookup(id).unwrap().parent.unwrap();
                parent.identity() == above.identity()
                    || self.parents_reach(parent, above, (steps - 1) as nat)
            }
        }
    }

    /// Deleting identities cannot create an ancestry path.
    pub(super) proof fn ancestor_submap(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
        requires after.dom().subset_of(before.dom()),
            forall|key: NodeKey| after.contains_key(key) ==> after[key] == before[key],
        ensures ancestor(after, below, above, steps) ==> ancestor(before, below, above, steps),
        decreases steps,
    {
        if after.contains_key(below) && below != above && steps > 0 && after[below].parent.is_some() {
            ancestor_submap(before, after, after[below].parent.unwrap().identity(), above, (steps - 1) as nat);
        }
    }

    /// Every successful ancestry query ends at a live identity.
    pub(super) proof fn ancestor_live_above(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
        ensures ancestor(nodes, below, above, steps) ==> nodes.contains_key(above),
        decreases steps,
    {
        if nodes.contains_key(below) && below != above && steps > 0 && nodes[below].parent.is_some() {
            ancestor_live_above(nodes, nodes[below].parent.unwrap().identity(), above, (steps - 1) as nat);
        }
    }

    /// Unchanged live identities and parent links preserve every bounded ancestry query.
    pub(super) proof fn ancestor_parent_frame(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
        requires before.dom() == after.dom(),
            forall|key: NodeKey| before.contains_key(key) ==> before[key].parent == after[key].parent,
        ensures ancestor(before, below, above, steps) == ancestor(after, below, above, steps),
        decreases steps,
    {
        if before.contains_key(below) && below != above && steps > 0 && before[below].parent.is_some() {
            ancestor_parent_frame(before, after, before[below].parent.unwrap().identity(), above, (steps - 1) as nat);
        }
    }

    /// Removing the next collected identity extends the removed prefix by exactly that key.
    pub(super) proof fn remove_collected_prefix(nodes: Map<NodeKey, Node>, keys: vstd::seq::Seq<NodeKey>, done: int)
        requires 0 <= done < keys.len(), keys.no_duplicates(),
            forall|i: int| 0 <= i < keys.len() ==> nodes.contains_key(keys[i]),
        ensures
            nodes.remove_keys(keys.take(done).to_set()).contains_key(keys[done]),
            nodes.remove_keys(keys.take(done).to_set()).remove(keys[done])
                == nodes.remove_keys(keys.take(done + 1).to_set()),
    {
        let prefix = keys.take(done);
        let next = keys.take(done + 1);
        assert(next =~= prefix.push(keys[done]));
        prefix.to_set_ensures();
        next.to_set_ensures();
        assert(!prefix.contains(keys[done]));
        vstd::set_lib::assert_sets_equal!(next.to_set(), prefix.to_set().insert(keys[done]), key => {
            if next.contains(key) {
                let i = choose|i: int| 0 <= i < next.len() && next[i] == key;
                if i < done { assert(prefix[i] == key); }
            }
            if prefix.contains(key) {
                let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == key;
                assert(next[i] == key);
            }
            if key == keys[done] {
                assert(next[done] == key);
            }
        });
        assert(nodes.remove_keys(prefix.to_set()).remove(keys[done])
            =~= nodes.remove_keys(next.to_set()));
    }

    /// Filtering distinct identities preserves uniqueness and has the exact filtered set.
    pub(super) proof fn filtered_node_keys(keys: vstd::seq::Seq<NodeKey>, predicate: spec_fn(NodeKey) -> bool)
        requires keys.no_duplicates(),
        ensures keys.filter(predicate).no_duplicates(),
            keys.filter(predicate).to_set() == keys.to_set().filter(predicate),
        decreases keys.len(),
    {
        reveal(vstd::seq::Seq::filter);
        if keys.len() > 0 {
            let prefix = keys.drop_last();
            filtered_node_keys(prefix, predicate);
            if predicate(keys.last()) {
                assert(!prefix.contains(keys.last()));
                if prefix.filter(predicate).contains(keys.last()) {
                    prefix.lemma_filter_contains_rev(predicate, keys.last());
                }
                assert(!prefix.filter(predicate).contains(keys.last()));
            }
        }
        keys.to_set_ensures();
        keys.filter(predicate).to_set_ensures();
        vstd::set_lib::assert_sets_equal!(keys.filter(predicate).to_set(), keys.to_set().filter(predicate), key => {
            if keys.filter(predicate).contains(key) {
                let i = choose|i: int| 0 <= i < keys.filter(predicate).len() && keys.filter(predicate)[i] == key;
                keys.lemma_filter_pred(predicate, i);
                keys.lemma_filter_contains_rev(predicate, key);
            }
            if keys.contains(key) && predicate(key) {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
                keys.lemma_filter_contains(predicate, i);
            }
        });
    }

    /// A node's count remains within its declared limit.
    pub(in crate::world) open(super) spec fn within_limit(node: Node) -> bool {
        node.used <= node.limit
    }

    /// Counting bytes changes the count exactly and preserves the limit.
    pub(super) open spec fn counted(before: Node, after: Node, bytes: usize) -> bool {
        &&& before.used as int + bytes as int == after.used as int
        &&& before.limit == after.limit
        &&& before.parent == after.parent
        &&& within_limit(after)
        &&& after == (Node { used: after.used, ..before })
    }

    /// Returning bytes changes only the count, without underflow.
    pub(super) open spec fn returned(before: Node, after: Node, bytes: usize) -> bool {
        &&& before.used >= bytes
        &&& after.used as int == before.used as int - bytes as int
        &&& before.limit == after.limit
        &&& before.parent == after.parent
        &&& within_limit(after)
        &&& after == (Node { used: after.used, ..before })
    }

    /// A successful charge records exactly the node and bytes requested.
    pub(in crate::world) open(super) spec fn records(charge: Charge, id: BudgetId, bytes: usize) -> bool {
        charge.node == id && charge.bytes == bytes
    }

    impl Charge {
        /// The node the charge counts against.
        pub(in crate::world) open(super) spec fn node_of(self) -> BudgetId {
            self.node
        }

        /// The bytes the charge stands for.
        pub(in crate::world) open(super) spec fn bytes_of(self) -> usize {
            self.bytes
        }
    }

    impl Node {
        /// Two nodes' keys compare equal exactly when they are the same.
        pub(super) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<BudgetId>; 1]>(),
        {
            BudgetId::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<BudgetId>>());
            assert forall|x: [Option<BudgetId>; 1], y: [Option<BudgetId>; 1]|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0]);
            }
        }

        /// A node is found by its parent, and by nothing else.
        pub(super) proof fn keys_are_parent(&self)
            ensures fictionet_buf::indexed_specs::keys_of(*self) == [self.parent],
        {
        }
    }

    /// Follows live parents, with enough fuel for every live node.
    pub(in crate::world) open(super) spec fn ancestor(
        nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, fuel: nat,
    ) -> bool
        decreases fuel,
    {
        if !nodes.contains_key(below) {
            false
        } else if below == above {
            true
        } else if fuel == 0 || nodes[below].parent.is_none() {
            false
        } else {
            ancestor(nodes, nodes[below].parent.unwrap().identity(), above, (fuel - 1) as nat)
        }
    }

    /// The live holdings charged to a node or any of its descendants.
    pub(in crate::world) open(super) spec fn held_under(
        nodes: Map<NodeKey, Node>, holdings: vstd::seq::Seq<(NodeKey, nat)>, id: NodeKey,
    ) -> nat
        decreases holdings.len(),
    {
        if holdings.len() == 0 {
            0
        } else {
            let last = holdings.last();
            held_under(nodes, holdings.drop_last(), id)
                + if ancestor(nodes, last.0, id, nodes.dom().len()) { last.1 } else { 0nat }
        }
    }

    /// The intended invariant uses semantic slot identities and owned holdings.
    /// The ownership relation and preservation over updates remain obligations.
    pub(in crate::world) open(super) spec fn ledger(
        nodes: Map<NodeKey, Node>, holdings: vstd::seq::Seq<(NodeKey, nat)>, root: NodeKey,
    ) -> bool {
        &&& nodes.contains_key(root)
        &&& nodes[root].parent.is_none()
        &&& forall|id: NodeKey| #[trigger] nodes.contains_key(id) ==> {
            &&& within_limit(nodes[id])
            &&& nodes[id].used == held_under(nodes, holdings, id)
            &&& ancestor(nodes, id, root, nodes.dom().len())
            &&& if nodes[id].parent.is_some() {
                let parent = nodes[id].parent.unwrap().identity();
                nodes.contains_key(parent)
                    && !ancestor(nodes, parent, id, nodes.dom().len())
            } else {
                id == root
            }
        }
    }

    /// A charge changes every ancestor by exactly its bytes and no other node.
    pub(super) open spec fn charged_tree(
        before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, id: NodeKey, bytes: usize,
    ) -> bool {
        &&& before.dom() == after.dom()
        &&& forall|at: NodeKey| before.contains_key(at) ==> {
            if ancestor(before, id, at, before.dom().len()) {
                counted(before[at], after[at], bytes)
            } else {
                before[at] == after[at]
            }
        }
    }

    /// A release returns exactly its bytes along the old ancestor chain.
    pub(super) open spec fn released_tree(
        before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, id: NodeKey, bytes: usize,
    ) -> bool {
        &&& before.dom() == after.dom()
        &&& forall|at: NodeKey| before.contains_key(at) ==> {
            if ancestor(before, id, at, before.dom().len()) {
                returned(before[at], after[at], bytes)
            } else {
                before[at] == after[at]
            }
        }
    }

    /// Retirement removes the whole subtree and returns its old total once.
    pub(in crate::world) open(super) spec fn retired_tree(
        before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, id: NodeKey,
    ) -> bool {
        &&& after.dom() == before.dom().filter(
            |at: NodeKey| !ancestor(before, at, id, before.dom().len()),
        )
        &&& forall|at: NodeKey| after.contains_key(at) ==> {
            if ancestor(before, id, at, before.dom().len()) {
                returned(before[at], after[at], before[id].used)
            } else {
                before[at] == after[at]
            }
        }
    }

    impl Budgets {
        /// An arena with no slots holds no node, so every count fits.
        pub(super) proof fn empty_fits(&self)
            requires self.nodes.arena().slot_view().len() == 0,
            ensures self.counts_fit(),
        {
            assert forall|id: BudgetId| self.lookup(id).is_some()
                implies within_limit(self.lookup(id).unwrap()) by {
                self.nodes.arena().resolve_slot(id.0);
            }
        }

        /// A node added with nothing counted keeps every count within its limit.
        pub(super) proof fn added(before: Self, after: Self, id: BudgetId)
            requires
                after.lookup(id).is_some(), after.lookup(id).unwrap().used == 0,
                forall|other: BudgetId| other.0.slot_index() != id.0.slot_index() ==>
                    after.lookup(other) == before.lookup(other),
            ensures before.counts_fit() ==> after.counts_fit(),
        {
            if before.counts_fit() {
                assert forall|other: BudgetId| after.lookup(other).is_some()
                    implies within_limit(after.lookup(other).unwrap()) by {
                    if other.0.slot_index() == id.0.slot_index() {
                        after.nodes.arena().resolve_slot(other.0);
                        after.nodes.arena().resolve_slot(id.0);
                    } else {
                        assert(before.lookup(other).is_some());
                        assert(within_limit(before.lookup(other).unwrap()));
                    }
                }
            }
        }

        /// The arena puts a new node in a slot no live node holds, so its
        /// identity is new to the tree.
        pub(super) proof fn added_fresh(before: Self, id: BudgetId)
            requires before.storage_valid(),
                forall|other: Id<Node>| before.nodes.arena().resolve(other).is_some() ==>
                    other.slot_index() != id.0.slot_index(),
            ensures !before.node_map().contains_key(id.identity()),
        {
            if before.node_map().contains_key(id.identity()) {
                fictionet_buf::indexed_specs::arena_fits(before.nodes.arena());
                before.nodes.arena().values_id(id.identity());
                let other = choose|other: Id<Node>| other.slot_index() == id.identity().0
                    && other.slot_generation() == id.identity().1
                    && before.nodes.arena().resolve(other) == Some(before.node_map()[id.identity()]);
                assert(before.nodes.arena().resolve(other).is_some());
            }
        }

        /// `self` is `before` with one new node, `id`, which holds nothing.
        pub(in crate::world) open(super) spec fn added_node(
            &self, before: Self, id: BudgetId, limit: usize, parent: Option<BudgetId>,
        ) -> bool {
            &&& !before.node_map().contains_key(id.identity())
            &&& self.node_map() == before.node_map().insert(id.identity(), Node { limit, used: 0, parent, held_by: 0, watch: Watch::Clear })
        }

        /// The node added is live, and so is every node that was.
        pub(in crate::world) proof fn added_live(&self, before: Self, id: BudgetId, limit: usize, parent: Option<BudgetId>)
            requires self.added_node(before, id, limit, parent),
            ensures self.node_map().contains_key(id.identity()),
                forall|key: NodeKey| before.node_map().contains_key(key) ==> #[trigger] self.node_map().contains_key(key),
        {}

        /// An arena with no slots has no node.
        pub(super) proof fn empty_map(&self)
            requires self.storage_valid(), self.nodes.arena().slot_view().len() == 0,
            ensures self.node_map() == Map::<NodeKey, Node>::empty(),
        {
            self.nodes.arena().values_slots();
            assert(self.node_map() =~= Map::<NodeKey, Node>::empty());
        }

        /// A live node's count is within its limit.
        pub(super) proof fn node_fits(&self, id: BudgetId)
            requires self.counts_fit(),
            ensures self.lookup(id).is_some() ==> within_limit(self.lookup(id).unwrap()),
        {}

        /// The nodes a charge to `id` changes: its parent walk, as far as
        /// there are nodes.
        pub(super) open spec fn path(&self, id: BudgetId) -> vstd::seq::Seq<NodeKey> {
            Self::walk_keys(self.node_map(), Some(id.identity()), self.node_count())
        }

        /// The walk in `count` and `uncount` after `done` steps from `before`:
        /// the nodes visited have changed by `delta`, and every node on the
        /// path can take that change.
        pub(super) open spec fn walking(&self, before: Self, id: BudgetId, delta: int, done: int, total: int) -> bool {
            let path = before.path(id);
            let nodes = before.node_map();
            &&& self.valid_tree() && self.node_count() == before.node_count()
            &&& total == before.node_count() && before.valid_tree()
            &&& before.node_count() == nodes.len()
            &&& path.no_duplicates() && path.len() <= before.node_count()
            &&& path.subrange(0, path.len() as int) == path
            &&& forall|i: int| #![trigger path[i]] 0 <= i < path.len() ==> nodes.contains_key(path[i])
            &&& forall|i: int| #![trigger path[i]] 0 <= i < path.len() ==>
                0 <= nodes[path[i]].used as int + delta <= nodes[path[i]].limit as int
            &&& Self::prefix_changed(nodes, self.node_map(),
                path.subrange(0, vstd::math::min(done, path.len() as int)).to_set(), delta)
            &&& done >= path.len() ==> Self::prefix_changed(nodes, self.node_map(), path.to_set(), delta)
        }

        /// The walk is over: every node on the path has changed by `delta`.
        pub(super) open spec fn walked(&self, before: Self, id: BudgetId, delta: int) -> bool {
            self.valid_tree() && Self::prefix_changed(before.node_map(), self.node_map(), before.path(id).to_set(), delta)
        }

        /// Where the walk in `count` starts: every node on the path has room.
        pub(super) proof fn charge_walk(&self, id: BudgetId, bytes: usize)
            requires self.valid_tree(), bytes <= self.room_spec(id),
            ensures self.walking(*self, id, bytes as int, 0, self.node_count() as int),
                self.follows(Some(id), self.path(id), 0),
        {
            let path = self.path(id);
            Self::walk_keys_valid(self.node_map(), Some(id.identity()), self.node_count());
            self.nodes.arena().values_facts(id.0);
            Self::walk_acyclic(self.node_map(), Some(id.identity()), self.node_count());
            self.room_covers_walk(id, self.node_count());
            self.map_counts_fit();
            assert(path.subrange(0, path.len() as int) =~= path);
            assert(Self::prefix_changed(self.node_map(), self.node_map(), Set::empty(), bytes as int));
            assert(path.subrange(0, 0).to_set() =~= Set::<NodeKey>::empty());
            assert forall|i: int| 0 <= i < path.len() implies
                bytes as int <= self.node_map()[path[i]].limit as int - self.node_map()[path[i]].used as int by {
                assert(path.contains(path[i]));
            }
        }

        /// Where the walk in `uncount` starts: every node on the path holds the bytes.
        pub(super) proof fn refund_walk(&self, id: BudgetId, bytes: usize)
            requires self.valid_tree(), self.refundable(id, bytes), self.lookup(id).is_some(),
            ensures self.walking(*self, id, -(bytes as int), 0, self.node_count() as int),
                self.follows(Some(id), self.path(id), 0),
        {
            let path = self.path(id);
            Self::walk_keys_valid(self.node_map(), Some(id.identity()), self.node_count());
            self.nodes.arena().values_facts(id.0);
            Self::walk_acyclic(self.node_map(), Some(id.identity()), self.node_count());
            Self::walk_members_are_ancestors(self.node_map(), id.identity(), self.node_count());
            self.map_counts_fit();
            assert(path.subrange(0, path.len() as int) =~= path);
            assert(Self::prefix_changed(self.node_map(), self.node_map(), Set::empty(), -(bytes as int)));
            assert(path.subrange(0, 0).to_set() =~= Set::<NodeKey>::empty());
            assert forall|i: int| 0 <= i < path.len() implies
                bytes <= self.node_map()[path[i]].used by {
                assert(path.contains(path[i]));
            }
        }

        /// Before a step of the walk: the node at `at` is the next on the
        /// path, not yet visited, and can take the change.
        pub(super) proof fn walk_node(&self, before: Self, id: BudgetId, delta: int, done: int, at: Option<BudgetId>)
            requires
                self.walking(before, id, delta, done, before.node_count() as int),
                self.follows(at, before.path(id), done as nat), 0 <= done,
                at.is_some() && self.lookup(at.unwrap()).is_some(),
            ensures
                done < before.path(id).len(),
                at.unwrap().identity() == before.path(id)[done],
                !before.path(id).subrange(0, done).contains(before.path(id)[done]),
                self.lookup(at.unwrap()).unwrap() == self.node_map()[before.path(id)[done]],
                self.node_map()[before.path(id)[done]].used == before.node_map()[before.path(id)[done]].used,
                0 <= self.lookup(at.unwrap()).unwrap().used as int + delta
                    <= self.lookup(at.unwrap()).unwrap().limit as int,
        {
            let path = before.path(id);
            self.lookup_map(at.unwrap());
            assert(done < path.len());
            assert(!path.subrange(0, done).contains(path[done])) by {
                if path.subrange(0, done).contains(path[done]) {
                    let earlier = choose|j: int| 0 <= j < done && path[j] == path[done];
                }
            }
        }

        /// After a step of the walk: the node has changed by `delta`, and
        /// the walk goes on from its parent.
        pub(super) proof fn walk_stepped(
            current: Self, after: Self, before: Self, id: BudgetId, delta: int, done: int,
            changed: Node, at: Option<BudgetId>,
        )
            requires
                current.walking(before, id, delta, done, before.node_count() as int),
                0 <= done < before.path(id).len(),
                !before.path(id).subrange(0, done).contains(before.path(id)[done]),
                after.storage_valid(), after.node_count() == current.node_count(),
                after.node_map() == current.node_map().insert(before.path(id)[done], changed),
                changed.parent == current.node_map()[before.path(id)[done]].parent,
                changed.limit == current.node_map()[before.path(id)[done]].limit,
                changed.used as int == current.node_map()[before.path(id)[done]].used as int + delta,
                changed == (Node { used: changed.used, ..current.node_map()[before.path(id)[done]] }),
                current.node_map()[before.path(id)[done]].used == before.node_map()[before.path(id)[done]].used,
                at == changed.parent,
            ensures
                after.walking(before, id, delta, done + 1, before.node_count() as int),
                after.follows(at, before.path(id), (done + 1) as nat),
        {
            let path = before.path(id);
            let key = path[done];
            Self::advance_prefix(before.node_map(), current.node_map(),
                path.subrange(0, done).to_set(), key, changed, delta);
            assert(path.subrange(0, done + 1) =~= path.subrange(0, done).push(key));
            path.subrange(0, done).lemma_push_to_set_commute(key);
            after.prefix_preserves_tree(before, path.subrange(0, done + 1).to_set(), delta);
            Self::walk_adjacent(before.node_map(), Some(id.identity()), before.node_count());
            Self::walk_exhausted(before.node_map(), Some(id.identity()));
            if at.is_some() {
                after.lookup_map(at.unwrap());
            }
            assert(after.follows(at, path, (done + 1) as nat));
            if done + 1 >= path.len() {
                assert(Self::prefix_changed(before.node_map(), after.node_map(), path.to_set(), delta));
            }
        }

        /// Where the walk stops: past the end of the path.
        pub(super) proof fn walk_ended(
            current: Self, after: Self, before: Self, id: BudgetId, delta: int, done: int,
            at: Option<BudgetId>,
        )
            requires
                current.walking(before, id, delta, done, before.node_count() as int),
                current.follows(at, before.path(id), done as nat), 0 <= done,
                at.is_none() || current.lookup(at.unwrap()).is_none(),
                after.storage_valid(), after.node_map() == current.node_map(),
            ensures after.walked(before, id, delta),
        {
            let path = before.path(id);
            if at.is_some() {
                current.lookup_map(at.unwrap());
            }
            after.prefix_preserves_tree(before,
                path.subrange(0, vstd::math::min(done, path.len() as int)).to_set(), delta);
            assert(done >= path.len());
            assert(Self::prefix_changed(before.node_map(), after.node_map(), path.to_set(), delta));
        }

        /// A finished walk in `count` is exactly the charge.
        pub(super) proof fn charge_done(&self, after: Self, id: BudgetId, bytes: usize)
            requires self.valid_tree(), after.walked(*self, id, bytes as int),
            ensures self.charged(after, id, bytes),
        {
            self.nodes.arena().values_facts(id.0);
            assert forall|key: NodeKey| self.node_map().contains_key(key) implies {
                if ancestor(self.node_map(), id.identity(), key, self.node_map().len()) {
                    counted(self.node_map()[key], after.node_map()[key], bytes)
                } else { self.node_map()[key] == after.node_map()[key] }
            } by {
                Self::walk_covers_ancestors(self.node_map(), id.identity(), key);
            }
        }

        /// A finished walk in `uncount` is exactly the release.
        pub(super) proof fn refund_done(&self, after: Self, id: BudgetId, bytes: usize)
            requires self.valid_tree(), after.walked(*self, id, -(bytes as int)),
            ensures self.released(after, id, bytes),
        {
            self.nodes.arena().values_facts(id.0);
            assert forall|key: NodeKey| self.node_map().contains_key(key) implies {
                if ancestor(self.node_map(), id.identity(), key, self.node_map().len()) {
                    returned(self.node_map()[key], after.node_map()[key], bytes)
                } else { self.node_map()[key] == after.node_map()[key] }
            } by {
                Self::walk_covers_ancestors(self.node_map(), id.identity(), key);
            }
        }

        /// Releasing from a node that is gone changes nothing.
        pub(super) proof fn nothing_released(&self, id: BudgetId, bytes: usize)
            requires self.storage_valid(), self.lookup(id).is_none(),
            ensures self.released(*self, id, bytes),
        {
            self.lookup_map(id);
            assert forall|key: NodeKey| self.node_map().contains_key(key) implies
                !ancestor(self.node_map(), id.identity(), key, self.node_map().dom().len()) by {}
            assert(released_tree(self.node_map(), self.node_map(), id.identity(), bytes));
        }

        /// One step of the parent search in `is_under`.
        pub(super) proof fn reach_unfolds(&self, at: BudgetId, above: BudgetId, steps: nat)
            ensures self.parents_reach(at, above, steps) == (steps > 0 && self.lookup(at).is_some()
                && self.lookup(at).unwrap().parent.is_some() && {
                    let parent = self.lookup(at).unwrap().parent.unwrap();
                    parent.identity() == above.identity()
                        || self.parents_reach(parent, above, (steps - 1) as nat)
                }),
        {
            reveal(Budgets::parents_reach);
        }

        /// The identities of the nodes `retire` has collected.
        pub(super) open spec fn identities(gone: vstd::seq::Seq<BudgetId>) -> vstd::seq::Seq<NodeKey> {
            gone.map_values(|removed: BudgetId| removed.identity())
        }

        /// The ids of an arena traversal's entries, in its order.
        pub(in crate::world) open(super) spec fn ids(items: vstd::seq::Seq<(Id<Node>, &Node)>) -> vstd::seq::Seq<BudgetId> {
            items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0))
        }

        /// The identities an arena traversal lists, in its order.
        pub(super) open spec fn item_keys(items: vstd::seq::Seq<(Id<Node>, &Node)>) -> vstd::seq::Seq<NodeKey> {
            items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity())
        }

        /// The identities at or under `id`.
        pub(super) open spec fn in_subtree(&self, id: BudgetId) -> spec_fn(NodeKey) -> bool {
            |key: NodeKey| ancestor(self.node_map(), key, id.identity(), self.node_map().len())
        }

        /// `gone` lists the nodes at or under `id`, each once.
        pub(in crate::world) open(super) spec fn lists_subtree(&self, id: BudgetId, gone: Seq<BudgetId, NODES>) -> bool {
            let nodes = self.node_map();
            let keys = Self::identities(gone@);
            &&& keys.no_duplicates()
            &&& keys.to_set() == nodes.dom().filter(
                |at: NodeKey| ancestor(nodes, at, id.identity(), nodes.dom().len()))
        }

        /// Giving back what a retiring node held changes no parent, so the
        /// nodes listed under it before are the nodes under it after.
        pub(super) proof fn listed_after_refund(&self, refunded: Self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires
                self.valid_tree(), self.lookup(id).is_some(), self.lists_subtree(id, gone),
                match self.lookup(id).unwrap().parent {
                    Some(parent) => self.released(refunded, parent, self.lookup(id).unwrap().used),
                    None => refunded.node_map() == self.node_map(),
                },
            ensures Self::identities(gone@).no_duplicates(),
                Self::identities(gone@).to_set() == refunded.node_map().dom().filter(refunded.in_subtree(id)),
        {
            self.refund_frame(refunded, id);
            assert(refunded.node_map().dom().filter(refunded.in_subtree(id))
                =~= self.node_map().dom().filter(|at: NodeKey|
                    ancestor(self.node_map(), at, id.identity(), self.node_map().dom().len())));
        }

        /// Retiring a node that is gone takes nothing out.
        pub(super) proof fn nothing_retired(&self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires self.valid_tree(), self.lookup(id).is_none(), self.lists_subtree(id, gone),
            ensures self.retired_result(*self, id, gone),
        {
            self.lookup_map(id);
            assert forall|key: NodeKey| !#[trigger] ancestor(self.node_map(), key, id.identity(), self.node_map().len()) by {
                ancestor_live_above(self.node_map(), key, id.identity(), self.node_map().len());
            }
            assert(self.node_map().dom().filter(|key: NodeKey|
                ancestor(self.node_map(), key, id.identity(), self.node_map().len())) =~= Set::<NodeKey>::empty());
            Self::identities(gone@).unique_seq_to_set();
            assert(gone@.len() == 0);
            assert(self.node_map().dom().filter(|key: NodeKey|
                !ancestor(self.node_map(), key, id.identity(), self.node_map().len())) =~= self.node_map().dom());
            assert(self.node_map().dom().filter(|key: NodeKey|
                ancestor(self.node_map(), key, id.identity(), self.node_map().len())) =~= Set::<NodeKey>::empty());
            assert forall|key: NodeKey| !#[trigger] ancestor(self.node_map(), id.identity(), key, self.node_map().len()) by {}
            assert(gone@.map_values(|removed: BudgetId| removed.identity()) =~= vstd::seq::Seq::<NodeKey>::empty());
            assert(gone@.map_values(|removed: BudgetId| removed.identity()).no_duplicates());
            assert(gone@.map_values(|removed: BudgetId| removed.identity()).to_set() == Set::<NodeKey>::empty());
            assert(retired_tree(self.node_map(), self.node_map(), id.identity()));
        }

        /// The parent of a retiring node holds what the node holds, as does
        /// every node above it.
        pub(super) proof fn parent_refundable(&self, id: BudgetId)
            requires
                self.valid_tree(), self.retirable(id), self.lookup(id).is_some(),
                self.lookup(id).unwrap().parent.is_some(),
            ensures self.refundable(self.lookup(id).unwrap().parent.unwrap(), self.lookup(id).unwrap().used),
        {
            let parent = self.lookup(id).unwrap().parent.unwrap();
            let used = self.lookup(id).unwrap().used;
            self.lookup_map(id);
            self.lookup_map(parent);
            let nodes = self.node_map();
            assert forall|key: NodeKey| nodes.contains_key(key)
                && #[trigger] ancestor(nodes, parent.identity(), key, nodes.len())
                implies used <= nodes[key].used by {
                assert(ancestor(nodes, id.identity(), key, nodes.len() + 1));
                Self::ancestor_saturated(nodes, id.identity(), key, nodes.len() + 1);
            }
        }

        /// What giving a retiring node's bytes back to its parent keeps:
        /// the live nodes, their parents, and so which nodes are under which.
        pub(super) proof fn refund_frame(&self, refunded: Self, id: BudgetId)
            requires
                self.valid_tree(), self.lookup(id).is_some(),
                match self.lookup(id).unwrap().parent {
                    Some(parent) => self.released(refunded, parent, self.lookup(id).unwrap().used),
                    None => refunded.node_map() == self.node_map(),
                },
            ensures
                self.node_map().dom() == refunded.node_map().dom(),
                forall|key: NodeKey| self.node_map().contains_key(key)
                    ==> self.node_map()[key].parent == refunded.node_map()[key].parent,
                forall|below: NodeKey, above: NodeKey, steps: nat|
                    #![trigger ancestor(self.node_map(), below, above, steps)]
                    #![trigger ancestor(refunded.node_map(), below, above, steps)]
                    ancestor(self.node_map(), below, above, steps)
                    == ancestor(refunded.node_map(), below, above, steps),
        {
            let parent = self.lookup(id).unwrap().parent;
            let used = self.lookup(id).unwrap().used;
            assert forall|key: NodeKey| self.node_map().contains_key(key)
                implies self.node_map()[key].parent == refunded.node_map()[key].parent by {
                if parent.is_some() {
                    assert(self.released(refunded, parent.unwrap(), used));
                }
            }
            assert forall|below: NodeKey, above: NodeKey, steps: nat|
                #![trigger ancestor(self.node_map(), below, above, steps)]
                #![trigger ancestor(refunded.node_map(), below, above, steps)]
                ancestor(self.node_map(), below, above, steps)
                == ancestor(refunded.node_map(), below, above, steps) by {
                ancestor_parent_frame(self.node_map(), refunded.node_map(), below, above, steps);
            }
        }

        /// The collection loop in `retire` after `done` of the arena's
        /// `items`: `gone` holds the identities under `id` among them.
        pub(super) open spec fn collecting(
            &self, refunded: Self, id: BudgetId, items: vstd::seq::Seq<(Id<Node>, &Node)>,
            done: int, gone: vstd::seq::Seq<BudgetId>,
        ) -> bool {
            let keys = Self::item_keys(items);
            let under = refunded.in_subtree(id);
            &&& self.valid_tree() && self.node_map() == refunded.node_map()
            &&& self.node_count() == refunded.node_map().len()
            &&& self.nodes.arena().iteration_from(items, 0)
            &&& items.len() == self.node_count()
            &&& keys.filter(under).no_duplicates()
            &&& keys.filter(under).to_set() == refunded.node_map().dom().filter(under)
            &&& Self::identities(gone) == keys.take(done).filter(under)
            &&& done == items.len() ==> Self::identities(gone) == keys.filter(under)
            &&& done == items.len() ==> Self::identities(gone).no_duplicates()
                && Self::identities(gone).to_set() == refunded.node_map().dom().filter(under)
        }

        /// Where the collection loop in `retire` starts, for whatever order
        /// the arena lists its nodes in.
        pub(super) proof fn collect_start(&self, before: Self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires
                self.valid_tree(), gone@.len() == 0,
                before.valid_tree(), before.lookup(id).is_some(),
                match before.lookup(id).unwrap().parent {
                    Some(parent) => before.released(*self, parent, before.lookup(id).unwrap().used),
                    None => before.node_map() == self.node_map(),
                },
            ensures forall|items: vstd::seq::Seq<(Id<Node>, &Node)>|
                #[trigger] self.nodes.arena().iteration_from(items, 0) ==> self.collecting(*self, id, items, 0, gone@),
        {
            before.refund_frame(*self, id);
            self.nodes.arena().values_facts(id.0);
            assert forall|items: vstd::seq::Seq<(Id<Node>, &Node)>|
                #[trigger] self.nodes.arena().iteration_from(items, 0) implies self.collecting(*self, id, items, 0, gone@) by {
                self.subtree_collection(items, id);
                reveal(vstd::seq::Seq::filter);
                assert(Self::item_keys(items).take(0).filter(self.in_subtree(id)) =~= vstd::seq::Seq::<NodeKey>::empty());
                if items.len() == 0 {
                    assert(Self::item_keys(items) =~= Self::item_keys(items).take(0));
                }
                self.iteration_map(items);
                assert(Self::item_keys(items).take(0) =~= vstd::seq::Seq::<NodeKey>::empty());
                assert(Self::identities(gone@) =~= vstd::seq::Seq::<NodeKey>::empty());
            }
        }

        /// One step of the collection loop in `retire`: whether `other` is
        /// taken out, and the identities collected so far.
        pub(super) proof fn collect_step(
            &self, refunded: Self, id: BudgetId, items: vstd::seq::Seq<(Id<Node>, &Node)>,
            done: int, gone: vstd::seq::Seq<BudgetId>, other: BudgetId,
        )
            requires
                self.collecting(refunded, id, items, done, gone),
                0 <= done < items.len(), other == BudgetId(items[done].0),
            ensures
                (other.identity() == id.identity() || self.parents_reach(other, id, self.node_count()))
                    == (refunded.in_subtree(id))(other.identity()),
                (refunded.in_subtree(id))(other.identity()) ==>
                    Self::identities(gone.push(other)) == Self::item_keys(items).take(done + 1).filter(refunded.in_subtree(id)),
                !(refunded.in_subtree(id))(other.identity()) ==>
                    Self::identities(gone) == Self::item_keys(items).take(done + 1).filter(refunded.in_subtree(id)),
                done + 1 == items.len() ==> Self::item_keys(items).take(done + 1) == Self::item_keys(items),
        {
            let keys = Self::item_keys(items);
            self.lookup_map(other);
            self.parent_search_ancestor(other, id, self.node_count());
            assert(keys[done] == other.identity());
            assert(keys.take(done + 1) =~= keys.take(done).push(other.identity()));
            keys.take(done).lemma_filter_push(other.identity(), refunded.in_subtree(id));
            assert(Self::identities(gone.push(other)) =~= Self::identities(gone).push(other.identity()));
            if done + 1 == items.len() {
                assert(keys.take(done + 1) =~= keys);
            }
        }

        /// The removal loop in `retire` after `done` of the collected nodes.
        pub(super) open spec fn removing(&self, refunded: Self, id: BudgetId, gone: vstd::seq::Seq<BudgetId>, done: int) -> bool {
            let keys = Self::identities(gone);
            &&& self.storage_valid() && refunded.valid_tree()
            &&& keys.no_duplicates()
            &&& keys.to_set() == refunded.node_map().dom().filter(refunded.in_subtree(id))
            &&& self.node_map() == refunded.node_map().remove_keys(keys.take(done).to_set())
            &&& done == keys.len() ==> self.node_map() == refunded.node_map().remove_keys(keys.to_set())
        }

        /// Where the removal loop in `retire` starts.
        pub(super) proof fn remove_start(&self, refunded: Self, id: BudgetId, gone: vstd::seq::Seq<BudgetId>)
            requires
                self.storage_valid(), self.node_map() == refunded.node_map(), refunded.valid_tree(),
                Self::identities(gone).no_duplicates(),
                Self::identities(gone).to_set() == refunded.node_map().dom().filter(refunded.in_subtree(id)),
            ensures self.removing(refunded, id, gone, 0),
        {
            Self::identities(gone).take(0).to_set_ensures();
            assert(Self::identities(gone).take(0).to_set() =~= Set::<NodeKey>::empty());
            if Self::identities(gone).len() == 0 {
                assert(Self::identities(gone) =~= Self::identities(gone).take(0));
            }
            assert(refunded.node_map().remove_keys(Set::<NodeKey>::empty()) =~= refunded.node_map());
        }

        /// One step of the removal loop in `retire`: the next collected
        /// node is still there, and taking it out extends the removed prefix.
        pub(super) proof fn remove_step(&self, id: BudgetId, gone: vstd::seq::Seq<BudgetId>, at: int)
            requires
                Self::identities(gone).no_duplicates(),
                Self::identities(gone).to_set() == self.node_map().dom().filter(self.in_subtree(id)),
                0 <= at < gone.len(),
            ensures
                self.node_map().remove_keys(Self::identities(gone).take(at).to_set())
                    .contains_key(Self::identities(gone)[at]),
                self.node_map().remove_keys(Self::identities(gone).take(at).to_set()).remove(Self::identities(gone)[at])
                    == self.node_map().remove_keys(Self::identities(gone).take(at + 1).to_set()),
                at + 1 == gone.len() ==> Self::identities(gone).take(at + 1) == Self::identities(gone),
        {
            let keys = Self::identities(gone);
            keys.to_set_ensures();
            assert forall|i: int| 0 <= i < keys.len()
                implies self.node_map().contains_key(keys[i]) by {
                assert(keys.to_set().contains(keys[i]));
            }
            remove_collected_prefix(self.node_map(), keys, at);
            if at + 1 == keys.len() {
                assert(keys.take(at + 1) =~= keys);
            }
        }

        /// What `retire` leaves once every collected node is out: a valid
        /// tree without the subtree, its bytes given back once above it.
        pub(super) proof fn retire_done(&self, refunded: Self, after: Self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires
                self.valid_tree(), self.lookup(id).is_some(),
                match self.lookup(id).unwrap().parent {
                    Some(parent) => self.released(refunded, parent, self.lookup(id).unwrap().used),
                    None => refunded.node_map() == self.node_map(),
                },
                after.removing(refunded, id, gone@, gone@.len() as int),
            ensures after.valid_tree(), self.retired_result(after, id, gone),
        {
            let parent = self.lookup(id).unwrap().parent;
            let keys = Self::identities(gone@);
            self.lookup_map(id);
            if parent.is_some() {
                self.lookup_map(parent.unwrap());
            }
            self.refund_frame(refunded, id);
            assert(after.node_map() == refunded.node_map().remove_keys(keys.to_set()));
            let original = refunded.node_map();
            let remaining = after.node_map();
            assert(remaining.dom().subset_of(original.dom()));
            refunded.nodes.arena().values_facts(id.0);
            vstd::set_lib::lemma_len_subset(remaining.dom(), original.dom());
            assert forall|key: NodeKey| remaining.contains_key(key) implies remaining[key] == original[key] by {}
            assert forall|key: NodeKey| remaining.contains_key(key) && remaining[key].parent.is_some() implies {
                let parent = remaining[key].parent.unwrap().identity();
                remaining.contains_key(parent) && !ancestor(remaining, parent, key, remaining.len())
            } by {
                let parent = remaining[key].parent.unwrap().identity();
                if ancestor(original, parent, id.identity(), original.len()) {
                    assert(ancestor(original, key, id.identity(), original.len() + 1));
                    Self::ancestor_saturated(original, key, id.identity(), original.len() + 1);
                }
                assert(remaining.contains_key(parent));
                if ancestor(remaining, parent, key, remaining.len()) {
                    ancestor_submap(original, remaining, parent, key, remaining.len());
                    Self::ancestor_monotone(original, parent, key, remaining.len(), original.len());
                }
            }
            assert forall|other: BudgetId| after.lookup(other).is_some()
                implies within_limit(after.lookup(other).unwrap()) by {
                after.lookup_map(other);
                refunded.lookup_map(other);
            }
            assert(after.valid_tree());
            let initial = self.node_map();
            assert forall|key: NodeKey| #[trigger] ancestor(initial, key, id.identity(), initial.len())
                == ancestor(original, key, id.identity(), original.len()) by {
                ancestor_parent_frame(initial, original, key, id.identity(), initial.len());
            }
            assert(remaining.dom() =~= initial.dom().filter(|key: NodeKey|
                !ancestor(initial, key, id.identity(), initial.len())));
            assert(keys.to_set() =~= initial.dom().filter(|key: NodeKey|
                ancestor(initial, key, id.identity(), initial.len())));
            assert forall|key: NodeKey| remaining.contains_key(key) implies {
                if ancestor(initial, id.identity(), key, initial.len()) {
                    returned(initial[key], remaining[key], initial[id.identity()].used)
                } else {
                    initial[key] == remaining[key]
                }
            } by {
                assert(key != id.identity());
                if parent.is_some() {
                    let parent = parent.unwrap();
                    if ancestor(initial, id.identity(), key, initial.len()) {
                        Self::ancestor_monotone(initial, parent.identity(), key, (initial.len() - 1) as nat, initial.len());
                    }
                    if ancestor(initial, parent.identity(), key, initial.len()) {
                        assert(ancestor(initial, id.identity(), key, initial.len() + 1));
                        Self::ancestor_saturated(initial, id.identity(), key, initial.len() + 1);
                    }
                }
            }
        }
    }
    impl Wait {
        /// The keys a wait names, as a specification.
        pub(super) open spec fn key_places(&self) -> [Option<WaitKey>; 3] {
            [
                Some(WaitKey::By(self.by)),
                Some(WaitKey::Through(self.through)),
                match self.want {
                    Want::Charge | Want::Admit => None,
                    Want::Send(end) => Some(WaitKey::On(end.link)),
                    Want::Post(link) => Some(WaitKey::On(link)),
                },
            ]
        }

        /// Two waits' keys compare equal exactly when they are the same.
        pub(super) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<WaitKey>; 3]>(),
        {
            WaitKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<WaitKey>>());
            assert forall|x: [Option<WaitKey>; 3], y: [Option<WaitKey>; 3]|
                PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0] && x[1] == y[1] && x[2] == y[2]);
            }
        }
    }

    /// The order of two wait keys: every proc before every node, and every
    /// node before every link, each by its id.
    pub open(in crate::world) spec fn wait_key_order(first: WaitKey, second: WaitKey) -> Ordering {
        match (first, second) {
            (WaitKey::By(by), WaitKey::By(other)) => OrdSpec::cmp_spec(&by.0, &other.0),
            (WaitKey::By(_), _) => Ordering::Less,
            (WaitKey::Through(_), WaitKey::By(_)) => Ordering::Greater,
            (WaitKey::Through(node), WaitKey::Through(other)) => OrdSpec::cmp_spec(&node.0, &other.0),
            (WaitKey::Through(_), WaitKey::On(_)) => Ordering::Less,
            (WaitKey::On(link), WaitKey::On(other)) => OrdSpec::cmp_spec(&link, &other),
            (WaitKey::On(_), _) => Ordering::Greater,
        }
    }

    impl vstd::std_specs::cmp::PartialEqSpecImpl for WaitKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(in crate::world) spec fn eq_spec(&self, other: &Self) -> bool {
            match (*self, *other) {
                (WaitKey::By(by), WaitKey::By(other)) => PartialEqSpec::eq_spec(&by, &other),
                (WaitKey::Through(node), WaitKey::Through(other)) => PartialEqSpec::eq_spec(&node, &other),
                (WaitKey::On(link), WaitKey::On(other)) => PartialEqSpec::eq_spec(&link, &other),
                _ => false,
            }
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for WaitKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(in crate::world) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(wait_key_order(*self, *other))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for WaitKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(in crate::world) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            wait_key_order(*self, *other)
        }
    }

    impl WaitKey {
        /// The keys waits are found by obey the order laws, as the proc
        /// ids, budget ids and link ids in them do.
        pub(in crate::world) proof fn ordered()
            ensures fictionet_buf::indexed_specs::ordered::<WaitKey>(),
        {
            ProcKey::ordered();
            fictionet_buf::indexed_specs::ids_in_order::<ProcKeyed>();
            fictionet_buf::indexed_specs::ids_in_order::<Node>();
            fictionet_buf::indexed_specs::ids_in_order::<Link>();
            BudgetId::ordered();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(fictionet_buf::indexed_specs::ordered::<ProcId>());
            assert forall|x: WaitKey, y: WaitKey| PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                match (x, y) {
                    (WaitKey::By(a), WaitKey::By(b)) =>
                        assert(PartialEqSpec::eq_spec(&a, &b) <==> a == b),
                    (WaitKey::Through(a), WaitKey::Through(b)) =>
                        assert(PartialEqSpec::eq_spec(&a, &b) <==> a == b),
                    (WaitKey::On(a), WaitKey::On(b)) =>
                        assert(PartialEqSpec::eq_spec(&a, &b) <==> a == b),
                    _ => {},
                }
            }
            assert(vstd::laws_eq::obeys_concrete_eq::<WaitKey>());
            assert(vstd::laws_cmp::obeys_cmp::<WaitKey>());
        }
    }

    /// The order laws the queue of waits and its index under the nodes
    /// need: of the waits' ages, of the keys waits are found by, and of the
    /// pairs of node and age the index is kept by.
    pub open(in crate::world) spec fn waits_laws() -> bool {
        &&& fictionet_buf::indexed_specs::ordered::<u64>()
        &&& fictionet_buf::indexed_specs::ordered::<WaitKey>()
        &&& vstd::laws_eq::obeys_concrete_eq::<[Option<WaitKey>; 3]>()
        &&& fictionet_buf::indexed_specs::ordered::<(BudgetId, u64)>()
    }

    /// Those laws hold.
    pub(in crate::world) proof fn waits_ordered()
        ensures waits_laws(),
    {
        WaitKey::ordered();
        Wait::keys_compare();
        BudgetId::ordered();
        broadcast use vstd::laws_cmp::group_laws_cmp;
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        assert(vstd::laws_cmp::obeys_cmp::<(BudgetId, u64)>());
        assert forall|x: (BudgetId, u64), y: (BudgetId, u64)|
            PartialEqSpec::eq_spec(&x, &y) <==> x == y by {}
    }

    /// The range of the index from a node's first age to its last is in
    /// order, so its bounds do not cross.
    pub(super) proof fn under_bounds(node: BudgetId, range: RangeInclusive<(BudgetId, u64)>)
        requires range@ == (RangeInclusiveView {
            start: (node, 0u64), end: (node, u64::MAX), exhausted: false }),
        ensures waits_laws(),
            !fictionet_buf::indexed_specs::bounds_cross(range.spec_start_bound(), range.spec_end_bound()),
    {
        waits_ordered();
        broadcast use vstd::std_specs::range::axiom_range_inclusive_out_of_order;
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        let (low, high) = ((node, 0u64), (node, u64::MAX));
        assert(OrdSpec::cmp_spec(&node, &node) == Ordering::Equal);
        assert(low.is_le(&high));
    }

    impl Budgets {
        /// The queue of waits keeps its own invariant.
        pub(in crate::world) open(super) spec fn waits_kept(&self) -> bool {
            self.waits.indexed()
        }

        /// What every call on the tree keeps: the tree is valid, and the
        /// queue of waits keeps its invariant.
        pub(in crate::world) open(super) spec fn kept(&self) -> bool {
            self.valid_tree() && self.waits_kept()
        }

        /// What a call on the waits leaves of the tree: the held charges,
        /// and every node as it was but for what it knows of its waits.
        pub(in crate::world) open(super) spec fn rewatched(&self, after: Self) -> bool {
            &&& after.charges == self.charges
            &&& after.skips == self.skips
            &&& after.node_map().dom() == self.node_map().dom()
            &&& forall|key: NodeKey| #[trigger] self.node_map().contains_key(key) ==>
                after.node_map()[key] == (Node { watch: after.node_map()[key].watch, ..self.node_map()[key] })
        }

        /// A tree with the same nodes and held charges is the tree as it
        /// was, whatever its waits.
        pub(super) proof fn same_kept(&self, after: Self)
            requires self.valid_tree(), after.nodes == self.nodes, after.charges == self.charges,
                after.skips == self.skips,
            ensures after.valid_tree(), self.rewatched(after),
        {
            Self::nodes_alike(*self, after);
        }

        /// A call on the waits after another leaves what one such call
        /// leaves.
        pub(in crate::world) proof fn rewatched_on(&self, between: Self, after: Self)
            requires self.rewatched(between), between.rewatched(after),
            ensures self.rewatched(after),
        {
            assert forall|key: NodeKey| #[trigger] self.node_map().contains_key(key) implies
                after.node_map()[key] == (Node { watch: after.node_map()[key].watch, ..self.node_map()[key] }) by {
                assert(between.node_map().contains_key(key));
            }
        }

        /// A tree whose nodes differ only in what they know of their waits
        /// is as valid as it was.
        pub(in crate::world) proof fn rewatched_valid(&self, after: Self)
            requires self.valid_tree(), self.rewatched(after), after.storage_valid(),
            ensures after.valid_tree(),
        {
            let (before, now) = (self.node_map(), after.node_map());
            self.map_counts_fit();
            assert forall|id: BudgetId| after.lookup(id).is_some() implies within_limit(after.lookup(id).unwrap()) by {
                after.lookup_map(id);
                assert(before.contains_key(id.identity()));
            }
            assert forall|key: NodeKey| now.contains_key(key) && now[key].parent.is_some() implies {
                let parent = now[key].parent.unwrap().identity();
                now.contains_key(parent) && !ancestor(now, parent, key, now.dom().len())
            } by {
                assert(before.contains_key(key));
                let parent = now[key].parent.unwrap().identity();
                ancestor_parent_frame(before, now, parent, key, before.dom().len());
            }
        }

        /// Where the tree keeps `charge`.
        pub(in crate::world) open(super) spec fn place_of(charge: Charge) -> (usize, u32) {
            (charge.held.slot_index(), charge.held.slot_generation())
        }

        /// What folding `from` into `into` leaves: the nodes and the waits
        /// as they were, `from` held no more, and `into` held as `grown`,
        /// which stands for the bytes of both on their one node.
        pub(in crate::world) open(super) spec fn absorbed(
            &self, after: Self, into: Charge, from: Charge, grown: Charge,
        ) -> bool {
            &&& after == (Budgets { charges: after.charges, ..*self })
            &&& self.holds(into) && self.holds(from)
            &&& Self::place_of(into) != Self::place_of(from)
            &&& into.node.identity() == from.node.identity()
            &&& into.bytes + from.bytes <= usize::MAX
            &&& grown == (Charge { bytes: (into.bytes + from.bytes) as usize, ..into })
            &&& after.holds(grown) && !after.holds(from)
            &&& after.charges.arena().values() == self.charges.arena().values()
                .remove(Self::place_of(from))
                .insert(Self::place_of(into), Held { node: into.node, bytes: grown.bytes })
        }

        /// Two held charges with different ids are in different slots.
        pub(super) proof fn held_apart(&self, first: Id<Held>, second: Id<Held>)
            requires self.charges.arena().resolve(first) is Some, self.charges.arena().resolve(second) is Some,
                first != second,
            ensures first.slot_index() != second.slot_index(),
        {
            self.charges.arena().resolve_slot(first);
            self.charges.arena().resolve_slot(second);
            fictionet_buf::indexed_specs::ids_in_order::<Held>();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            if first.slot_index() == second.slot_index() {
                assert(first.slot_generation() == second.slot_generation());
                assert(PartialEqSpec::eq_spec(&first, &second));
            }
        }

        /// A charge that records a node and a byte count names them.
        pub(in crate::world) proof fn recorded(charge: Charge, id: BudgetId, bytes: usize)
            requires records(charge, id, bytes),
            ensures charge.node_of() == id, charge.bytes_of() == bytes,
        {}

        /// What a count or its return leaves: the held charges and the
        /// waits as they were. Only the nodes' counts change.
        pub(in crate::world) open(super) spec fn nodes_only(&self, after: Self) -> bool {
            after == (Budgets { nodes: after.nodes, ..*self })
        }

        /// A tree that differs only in its nodes holds the charges it held,
        /// and its queue of waits is as it was.
        pub(in crate::world) proof fn nodes_only_frame(&self, after: Self)
            requires self.nodes_only(after),
            ensures after.charge_holdings() == self.charge_holdings(),
                after.charges_kept() == self.charges_kept(), after.waits_kept() == self.waits_kept(),
                forall|charge: Charge| after.holds(charge) == self.holds(charge),
        {}

        /// What a new charge leaves of the held charges: those there were,
        /// and the new one in a place none had, holding its bytes against
        /// its node. The waits are as they were.
        pub(in crate::world) open(super) spec fn held_added(&self, after: Self, charge: Charge) -> bool {
            &&& after == (Budgets { nodes: after.nodes, charges: after.charges, ..*self })
            &&& !self.charge_holdings().contains_key(Self::place_of(charge))
            &&& after.charge_holdings() == self.charge_holdings().insert(
                Self::place_of(charge), (charge.node.identity(), charge.bytes as nat))
        }

        /// What letting go of a held charge leaves of the held charges:
        /// the others, and nothing else changed.
        pub(in crate::world) open(super) spec fn held_removed(&self, after: Self, charge: Charge) -> bool {
            &&& after == (Budgets { charges: after.charges, ..*self })
            &&& self.charge_holdings().contains_key(Self::place_of(charge))
            &&& self.charge_holdings()[Self::place_of(charge)] == (charge.node.identity(), charge.bytes as nat)
            &&& after.charge_holdings() == self.charge_holdings().remove(Self::place_of(charge))
        }

        /// A charge put in the held charges' arena is in a place no held
        /// charge had.
        pub(super) proof fn held_new(&self, after: Self, held: Id<Held>, node: BudgetId, bytes: usize)
            requires self.charges_kept(), after == (Budgets { charges: after.charges, ..*self }),
                after.charges.arena().values() == self.charges.arena().values().insert(
                    (held.slot_index(), held.slot_generation()), Held { node, bytes }),
                forall|id: Id<Held>| self.charges.arena().resolve(id).is_some() ==>
                    id.slot_index() != held.slot_index(),
            ensures self.held_added(after, Charge { node, bytes, held }),
        {
            let place = (held.slot_index(), held.slot_generation());
            if self.charges.arena().values().contains_key(place) {
                fictionet_buf::indexed_specs::arena_fits(self.charges.arena());
                self.charges.arena().values_id(place);
                let id = choose|id: Id<Held>| id.slot_index() == place.0 && id.slot_generation() == place.1
                    && self.charges.arena().resolve(id) == Some(self.charges.arena().values()[place]);
                assert(self.charges.arena().resolve(id).is_some());
            }
            assert(after.charge_holdings() =~= self.charge_holdings().insert(place, (node.identity(), bytes as nat)));
        }

        /// A held charge taken out of the held charges' arena leaves the
        /// others.
        pub(super) proof fn held_gone(&self, after: Self, charge: Charge)
            requires self.charges_kept(), self.holds(charge), after == (Budgets { charges: after.charges, ..*self }),
                after.charges.arena().values() == self.charges.arena().values().remove(Self::place_of(charge)),
            ensures self.held_removed(after, charge),
        {
            self.charges.arena().values_facts(charge.held);
            assert(after.charge_holdings() =~= self.charge_holdings().remove(Self::place_of(charge)));
        }

        /// What a tree that keeps what every call on it keeps, keeps.
        pub(in crate::world) proof fn kept_parts(&self)
            requires self.kept(),
            ensures self.valid_tree(), self.waits_kept(), self.counts_fit(),
        {}

        /// The tree as it is, is the tree as a call on the waits leaves it.
        pub(in crate::world) proof fn rewatched_same(&self)
            ensures self.rewatched(*self),
        {}

        /// What a call on the waits leaves holds every charge the tree
        /// held, and no other.
        pub(in crate::world) proof fn rewatched_holds(&self, after: Self)
            requires self.rewatched(after),
            ensures after.charge_holdings() == self.charge_holdings(),
                after.charges_kept() == self.charges_kept(),
                forall|charge: Charge| after.holds(charge) == self.holds(charge),
                after.node_map().dom() == self.node_map().dom(),
        {}

        /// A node whose watch alone is replaced leaves the tree as a call
        /// on the waits leaves it.
        pub(super) proof fn watch_set(&self, after: Self, id: BudgetId, watch: Watch)
            requires self.kept(), self.lookup(id).is_some(), after.storage_valid(),
                after == (Budgets { nodes: after.nodes, ..*self }),
                after.node_map() == self.node_map().insert(
                    id.identity(), Node { watch, ..self.lookup(id).unwrap() }),
            ensures after.kept(), self.rewatched(after),
        {
            self.lookup_map(id);
            assert(after.node_map().dom() =~= self.node_map().dom());
            self.rewatched_valid(after);
        }
    }
}

/// The ledger: the counts are exactly the holdings, after every call.
#[path = "ledger.rs"]
pub(in crate::world) mod ledger;

/// The subtree a retirement lists.
#[path = "subtree.rs"]
mod subtree;
