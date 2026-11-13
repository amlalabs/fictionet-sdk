//! Budget nodes: the world's tree of byte counts, and the charges made
//! against them.

use fictionet_buf::{Arena, Audit, Fork, Id, Seq};

#[cfg(all(verus_keep_ghost, verus_budget))]
use vstd::prelude::*;

use super::core::NODES;

/// A node in the world's tree of budgets.
///
/// A node is a limit and a count of bytes, under a parent. A charge to a
/// node counts in it and in every node above it, and fits only while each
/// of them has room for it, so a node holds no more than its limit and
/// what its children hold counts against it. The root never refuses.
///
/// Every proc has a node of its own, with no limit, under the node it was
/// spawned into ([`Env::spawn_in`](super::Env::spawn_in)), its parent
/// proc's, or the root. [`Env::child_budget`](super::Env::child_budget)
/// and [`World::budget`](super::World::budget) make nodes with a limit.
/// Retiring a node, which a proc's retirement does for its own, takes out
/// the node and every node under it, and gives what they held back to
/// the nodes above.
#[derive(Clone, Copy, Debug, Eq, PartialOrd, Ord, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
pub struct BudgetId(pub(super) Id<Node>);

#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
impl PartialEq for BudgetId {
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        ensures result == (self.identity() == other.identity())
    ))]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl std::hash::Hash for BudgetId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.0, state);
    }
}

/// Bytes counted against a budget node, made by
/// [`Env::charge`](super::Env::charge) or the [`charge`](super::charge)
/// step, and given back with [`Env::release`](super::Env::release).
///
/// It is plain data: a node and a byte count. It has no `Drop`, so a
/// charge that is dropped is not given back, and it is not `Clone`, so it
/// is given back once. A charge against a node that has retired gives
/// nothing back: retiring the node gave its bytes back already.
///
/// It is [`Fork`] for one reason: a fork of a world forks the charges its
/// procs and state hold together with its counts, so a charge in the fork
/// is given back to the fork's node. Forking a charge in place, inside one
/// world, makes a second charge for bytes counted once, and giving both
/// back gives the bytes back twice.
#[must_use = "a charge is given back with Env::release, not dropped"]
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
pub struct Charge {
    node: BudgetId,
    bytes: usize,
}

/// One node: plain integers.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
pub(super) struct Node {
    /// The most it holds.
    limit: usize,
    /// What it holds: what was charged to it and to the nodes under it,
    /// and not given back.
    used: usize,
    parent: Option<BudgetId>,
}

/// Every budget node of a world.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
pub(super) struct Budgets {
    nodes: Arena<Node, NODES>,
}

#[cfg(all(verus_keep_ghost, verus_budget))]
vstd::prelude::verus! {
    type NodeKey = (usize, u32);

    impl vstd::std_specs::cmp::PartialEqSpecImpl for BudgetId {
        open spec fn obeys_eq_spec() -> bool { true }
        open spec fn eq_spec(&self, other: &Self) -> bool {
            self.identity() == other.identity()
        }
    }

    impl BudgetId {
        /// The slot and generation that determine identifier equality.
        pub closed spec fn identity(self) -> (usize, u32) {
            (self.0.slot_index(), self.0.slot_generation())
        }
    }

    impl Budgets {
        spec fn walk_keys(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat) -> vstd::seq::Seq<NodeKey>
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

        spec fn prefix_changed(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, visited: Set<NodeKey>, delta: int) -> bool {
            &&& before.dom() == after.dom()
            &&& forall|id: NodeKey| before.contains_key(id) ==> {
                &&& before[id].parent == after[id].parent
                &&& before[id].limit == after[id].limit
                &&& after[id].used as int == before[id].used as int
                    + if visited.contains(id) { delta } else { 0 }
                &&& within_limit(after[id])
            }
        }

        proof fn walk_keys_valid(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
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

        proof fn advance_prefix(before: Map<NodeKey, Node>, current: Map<NodeKey, Node>, visited: Set<NodeKey>, id: NodeKey, value: Node, delta: int)
            requires Self::prefix_changed(before, current, visited, delta),
                before.contains_key(id), !visited.contains(id),
                value.parent == current[id].parent, value.limit == current[id].limit,
                value.used as int == current[id].used as int + delta,
                within_limit(value),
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
            } by {}
        }

        proof fn ancestor_monotone(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, smaller: nat, larger: nat)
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

        proof fn walk_members_are_ancestors(nodes: Map<NodeKey, Node>, below: NodeKey, steps: nat)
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

        proof fn walk_acyclic(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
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

        proof fn room_covers_walk(&self, id: BudgetId, steps: nat)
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

        proof fn walk_prefix(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, smaller: nat, larger: nat)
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

        proof fn walk_prefix_stable(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, smaller: nat, larger: nat)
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

        proof fn walk_saturated(nodes: Map<NodeKey, Node>, at: Option<NodeKey>)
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

        proof fn walk_adjacent(nodes: Map<NodeKey, Node>, at: Option<NodeKey>, steps: nat)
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

        proof fn walk_exhausted(nodes: Map<NodeKey, Node>, at: Option<NodeKey>)
            requires forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures Self::walk_keys(nodes, at, nodes.len()).len() > 0 ==>
                nodes[Self::walk_keys(nodes, at, nodes.len()).last()].parent.is_none()
                || !nodes.contains_key(nodes[Self::walk_keys(nodes, at, nodes.len()).last()].parent.unwrap().identity()),
        {
            Self::walk_saturated(nodes, at);
            Self::walk_adjacent(nodes, at, nodes.len() + 1);
        }

        proof fn ancestor_walk(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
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

        proof fn ancestor_saturated(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, larger: nat)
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

        proof fn walk_covers_ancestors(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey)
            requires forall|key: NodeKey| nodes.contains_key(key) && nodes[key].parent.is_some() ==>
                !ancestor(nodes, nodes[key].parent.unwrap().identity(), key, nodes.dom().len()),
            ensures ancestor(nodes, below, above, nodes.len())
                == Self::walk_keys(nodes, Some(below), nodes.len()).contains(above),
        {
            Self::walk_saturated(nodes, Some(below));
            Self::ancestor_walk(nodes, below, above, nodes.len());
        }

        spec fn follows(&self, at: Option<BudgetId>, path: vstd::seq::Seq<NodeKey>, progress: nat) -> bool {
            if progress < path.len() {
                at.is_some() && at.unwrap().identity() == path[progress as int]
            } else {
                at.is_none() || self.lookup(at.unwrap()).is_none()
            }
        }

        pub(super) closed spec fn lookup(&self, id: BudgetId) -> Option<Node> {
            self.nodes.resolve(id.0)
        }

        pub(super) closed spec fn node_is(&self, id: BudgetId, limit: usize, used: usize, parent: Option<BudgetId>) -> bool {
            self.lookup(id) == Some(Node { limit, used, parent })
        }

        spec fn node_map(&self) -> Map<NodeKey, Node> {
            self.nodes.values()
        }

        proof fn lookup_map(&self, id: BudgetId)
            requires self.storage_valid(),
            ensures self.lookup(id).is_some() == self.node_map().contains_key(id.identity()),
                self.lookup(id).is_some() ==> self.lookup(id).unwrap() == self.node_map()[id.identity()],
        {
            self.nodes.values_facts(id.0);
        }

        /// Arena iteration lists every live semantic identity once and carries its value.
        proof fn iteration_map(&self, items: vstd::seq::Seq<(Id<Node>, &Node)>)
            requires self.storage_valid(), self.nodes.iteration_from(items, 0),
            ensures
                items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity()).no_duplicates(),
                items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity()).to_set()
                    == self.node_map().dom(),
                items.len() == self.node_map().len(),
                forall|i: int| 0 <= i < items.len() ==>
                    self.node_map().contains_key(BudgetId(items[i].0).identity())
                    && self.node_map()[BudgetId(items[i].0).identity()] == *items[i].1,
        {
            self.nodes.values_slots();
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
                    self.nodes.resolve_slot(items[i].0);
                    assert(keys[i] == key);
                }
            });
        }

        /// Filtering a complete arena traversal collects precisely the requested subtree.
        proof fn subtree_collection(&self, items: vstd::seq::Seq<(Id<Node>, &Node)>, id: BudgetId)
            requires self.storage_valid(), self.nodes.iteration_from(items, 0),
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
        proof fn parent_search_ancestor(&self, below: BudgetId, above: BudgetId, steps: nat)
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

        pub(super) closed spec fn storage_valid(&self) -> bool {
            self.nodes.valid()
        }

        pub(super) closed spec fn node_count(&self) -> nat {
            self.nodes.stored_live()
        }

        pub(super) closed spec fn has_room(&self) -> bool {
            self.nodes.has_room()
        }

        pub(super) closed spec fn counts_fit(&self) -> bool {
            forall|id: BudgetId| #[trigger] self.lookup(id).is_some()
                ==> within_limit(self.lookup(id).unwrap())
        }

        proof fn map_counts_fit(&self)
            requires self.storage_valid(), self.counts_fit(),
            ensures forall|key: NodeKey| self.node_map().contains_key(key) ==> within_limit(self.node_map()[key]),
        {
            assert forall|key: NodeKey| self.node_map().contains_key(key) implies within_limit(self.node_map()[key]) by {
                self.nodes.values_id(key);
                let id = choose|id: Id<Node>| id.slot_index() == key.0 && id.slot_generation() == key.1
                    && self.nodes.resolve(id) == Some(self.node_map()[key]);
                assert(self.lookup(BudgetId(id)) == Some(self.node_map()[key]));
                assert(self.lookup(BudgetId(id)).is_some());
                assert(within_limit(self.lookup(BudgetId(id)).unwrap()));
            }
        }

        proof fn prefix_preserves_tree(&self, before: Self, visited: Set<NodeKey>, delta: int)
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
        pub(super) closed spec fn valid_tree(&self) -> bool {
            let nodes = self.node_map();
            &&& self.storage_valid()
            &&& self.counts_fit()
            &&& forall|id: NodeKey| nodes.contains_key(id) && nodes[id].parent.is_some() ==> {
                let parent = nodes[id].parent.unwrap().identity();
                nodes.contains_key(parent) && !ancestor(nodes, parent, id, nodes.dom().len())
            }
        }

        /// Every affected count can return these bytes without underflow.
        pub(super) closed spec fn refundable(&self, id: BudgetId, bytes: usize) -> bool {
            let nodes = self.node_map();
            forall|at: NodeKey| nodes.contains_key(at)
                && ancestor(nodes, id.identity(), at, nodes.dom().len()) ==> bytes <= nodes[at].used
        }

        pub(super) closed spec fn root_countable(&self, root: BudgetId, bytes: usize) -> bool {
            self.valid_tree() && self.lookup(root).is_some()
                && self.lookup(root).unwrap().parent.is_none() && bytes <= self.room_spec(root)
        }

        pub(super) closed spec fn retirable(&self, id: BudgetId) -> bool {
            self.lookup(id).is_none() || self.refundable(id, self.lookup(id).unwrap().used)
        }

        pub(super) closed spec fn charged(&self, after: Self, id: BudgetId, bytes: usize) -> bool {
            charged_tree(self.node_map(), after.node_map(), id.identity(), bytes)
        }

        pub(super) closed spec fn released(&self, after: Self, id: BudgetId, bytes: usize) -> bool {
            released_tree(self.node_map(), after.node_map(), id.identity(), bytes)
        }

        /// This numeric condition does not establish ownership of the charge.
        pub(super) closed spec fn charge_returnable(&self, charge: Charge) -> bool {
            self.refundable(charge.node, charge.bytes)
        }

        pub(super) closed spec fn returned_charge(&self, after: Self, charge: Charge, freed: bool) -> bool {
            self.released(after, charge.node, charge.bytes)
                && freed == (self.lookup(charge.node).is_some() && charge.bytes > 0)
        }

        pub(super) closed spec fn unchanged(&self, after: Self) -> bool {
            self.node_map() == after.node_map()
        }

        pub(super) closed spec fn retired_result(&self, after: Self, id: BudgetId, gone: Seq<BudgetId, NODES>) -> bool {
            let nodes = self.node_map();
            let keys = gone@.map_values(|removed: BudgetId| removed.identity());
            &&& retired_tree(nodes, after.node_map(), id.identity())
            &&& keys.no_duplicates()
            &&& keys.to_set() == nodes.dom().filter(
                |at: NodeKey| ancestor(nodes, at, id.identity(), nodes.dom().len()))
        }

        spec fn path_room(&self, node: Node, steps: nat) -> int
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

        pub(super) closed spec fn room_spec(&self, id: BudgetId) -> int {
            if self.lookup(id).is_none() { 0 }
            else { self.path_room(self.lookup(id).unwrap(), self.nodes.stored_live()) }
        }

        pub(super) closed spec fn parents_reach(&self, id: BudgetId, above: BudgetId, steps: nat) -> bool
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
    proof fn ancestor_submap(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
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
    proof fn ancestor_live_above(nodes: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
        ensures ancestor(nodes, below, above, steps) ==> nodes.contains_key(above),
        decreases steps,
    {
        if nodes.contains_key(below) && below != above && steps > 0 && nodes[below].parent.is_some() {
            ancestor_live_above(nodes, nodes[below].parent.unwrap().identity(), above, (steps - 1) as nat);
        }
    }

    /// Unchanged live identities and parent links preserve every bounded ancestry query.
    proof fn ancestor_parent_frame(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, below: NodeKey, above: NodeKey, steps: nat)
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
    proof fn remove_collected_prefix(nodes: Map<NodeKey, Node>, keys: vstd::seq::Seq<NodeKey>, done: int)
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
    proof fn filtered_node_keys(keys: vstd::seq::Seq<NodeKey>, predicate: spec_fn(NodeKey) -> bool)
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
    spec fn within_limit(node: Node) -> bool {
        node.used <= node.limit
    }

    /// Counting bytes changes the count exactly and preserves the limit.
    spec fn counted(before: Node, after: Node, bytes: usize) -> bool {
        &&& before.used as int + bytes as int == after.used as int
        &&& before.limit == after.limit
        &&& before.parent == after.parent
        &&& within_limit(after)
    }

    /// Returning bytes changes only the count, without underflow.
    spec fn returned(before: Node, after: Node, bytes: usize) -> bool {
        &&& before.used >= bytes
        &&& after.used as int == before.used as int - bytes as int
        &&& before.limit == after.limit
        &&& before.parent == after.parent
        &&& within_limit(after)
    }

    /// A successful charge records exactly the node and bytes requested.
    pub(super) closed spec fn records(charge: Charge, id: BudgetId, bytes: usize) -> bool {
        charge.node == id && charge.bytes == bytes
    }

    /// Follows live parents, with enough fuel for every live node.
    spec fn ancestor(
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
    spec fn held_under(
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
    spec fn ledger(
        nodes: Map<NodeKey, Node>, holdings: vstd::seq::Seq<(NodeKey, nat)>, root: NodeKey,
    ) -> bool {
        &&& nodes.contains_key(root)
        &&& nodes[root].parent.is_none()
        &&& forall|id: NodeKey| nodes.contains_key(id) ==> {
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
    spec fn charged_tree(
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
    spec fn released_tree(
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
    spec fn retired_tree(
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
}

/// A charge names the node it counts against.
impl super::Rebase for Charge {
    fn rebase(&mut self, basis: &mut super::Basis) {
        basis.budget(&mut self.node);
    }
}

impl Budgets {
    /// The slots of the nodes' arena, for a [`Basis`](super::Basis).
    pub(super) fn lives(&self) -> super::basis::Lives {
        super::basis::Lives::of(self.nodes.iter().map(|(id, _)| id))
    }

    /// Renumbers the parent of every node, as `basis` reads ids.
    pub(super) fn rebase(&mut self, basis: &mut super::Basis) {
        let mut ids: Seq<Id<Node>, NODES> = Seq::new();
        for (id, _) in self.nodes.iter() {
            ids.push(id);
        }
        for at in 0..ids.len() {
            let id = *ids.get(at).expect("within the length");
            if let Some(parent) = self.nodes.get_mut(id).and_then(|node| node.parent.as_mut()) {
                basis.budget(parent);
            }
        }
    }

    /// Sets the generations of the nodes' arena to zero, once every id of
    /// a node has been renumbered.
    pub(super) fn renumber(&mut self) {
        self.nodes.renumber();
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
impl Budgets {
    /// The tree with only its root, which never refuses.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        ensures result.0.storage_valid(), result.0.node_count() == 1, result.0.counts_fit(),
            result.0.node_is(result.1, usize::MAX, 0, None)
    ))]
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert forall|id: BudgetId| budgets.lookup(id).is_some()
                implies within_limit(budgets.lookup(id).unwrap()) by {
                budgets.nodes.resolve_slot(id.0);
            }
        }
        let root = budgets.add(None, usize::MAX);
        (budgets, root)
    }
}

impl Budgets {
    /// A new node of at most `limit` bytes, under `parent`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).storage_valid(), old(self).has_room(),
        ensures final(self).storage_valid(),
            old(self).counts_fit() ==> final(self).counts_fit(),
            final(self).node_is(result, limit, 0, parent),
            final(self).node_count() == old(self).node_count() + 1,
            forall|other: BudgetId| other.0.slot_index() != result.0.slot_index() ==>
                final(self).lookup(other) == old(self).lookup(other)
    ))]
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        let id = BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
        }));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            if old(self).counts_fit() {
                assert forall|other: BudgetId| self.lookup(other).is_some()
                    implies within_limit(self.lookup(other).unwrap()) by {
                    if other.0.slot_index() == id.0.slot_index() {
                        self.nodes.resolve_slot(other.0);
                        self.nodes.resolve_slot(id.0);
                    } else {
                        assert(old(self).lookup(other).is_some());
                        assert(within_limit(old(self).lookup(other).unwrap()));
                    }
                }
            }
        }
        id
    }

    /// Whether `id` names a node that has not been retired.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        ensures result == self.lookup(id).is_some()
    ))]
    pub(super) fn contains(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some()
    }

    /// The bytes a charge to `id` may take now: the least room of `id` and
    /// every node above it. None if the node is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires self.counts_fit(),
        ensures result as int == self.room_spec(id)
    ))]
    pub(super) fn room(&self, id: BudgetId) -> usize {
        let Some(mut node) = self.nodes.get(id.0) else {
            return 0;
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert(self.lookup(id).is_some());
            assert(within_limit(*node));
        }
        let mut room = node.limit - node.used;
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(progress =>
            invariant self.counts_fit(), within_limit(*node),
                room <= node.limit as int - node.used as int,
            invariant_except_break
                self.room_spec(id) == vstd::math::min(room as int,
                    self.path_room(*node, (self.nodes.stored_live() - progress.index@) as nat)),
            ensures room as int == self.room_spec(id)
        ))]
        for _ in 0..self.nodes.len() {
            let Some(parent) = node.parent.and_then(
                #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
                    ensures result.is_some() == self.lookup(parent).is_some(),
                        result.is_some() ==> *result.unwrap() == self.lookup(parent).unwrap()
                ))]
                |parent: BudgetId| -> Option<&Node> { self.nodes.get(parent.0) },
            ) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! {
                    assert(node.parent.is_none() || self.lookup(node.parent.unwrap()).is_none());
                }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(self.lookup(node.parent.unwrap()).is_some());
                assert(within_limit(*parent));
            }
            room = room.min(parent.limit - parent.used);
            node = parent;
        }
        room
    }

    /// The most a charge to `id` could ever take: the least limit of `id`
    /// and every node above it. None if the node is gone.
    pub(super) fn whole(&self, id: BudgetId) -> usize {
        let Some(mut node) = self.nodes.get(id.0) else {
            return 0;
        };
        let mut whole = node.limit;
        for _ in 0..self.nodes.len() {
            let Some(parent) = node.parent.and_then(|parent| self.nodes.get(parent.0)) else {
                break;
            };
            whole = whole.min(parent.limit);
            node = parent;
        }
        whole
    }

    /// Whether charges to `a` and to `b` compete for room: some node with
    /// a limit is `a` or above it, and `b` or above it.
    pub(super) fn compete(&self, a: BudgetId, b: BudgetId) -> bool {
        let mut at = Some(a);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get(id.0)) else {
                return false;
            };
            let id = at.expect("looked up above");
            if node.limit < usize::MAX && (id == b || self.is_under(b, id)) {
                return true;
            }
            at = node.parent;
        }
        false
    }

    /// Counts `bytes` against `id` and every node above it, if they fit.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(),
        ensures
            final(self).valid_tree(),
            result.is_some() ==> records(result.unwrap(), id, bytes)
                && old(self).charged(*final(self), id, bytes),
            result.is_none() ==> old(self).unchanged(*final(self))
    ))]
    pub(super) fn charge(&mut self, id: BudgetId, bytes: usize) -> Option<Charge> {
        if self.room(id) < bytes {
            return None;
        }
        self.count(id, bytes);
        Some(Charge { node: id, bytes })
    }

    /// Counts `bytes` against `id` and every node above it, whatever room
    /// they have. Only for bytes the root pays for, which always fit.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(
        requires old(self).valid_tree(), bytes <= old(self).room_spec(id),
        ensures final(self).valid_tree(), old(self).charged(*final(self), id, bytes)
    ))]
    fn count(&mut self, id: BudgetId, bytes: usize) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let path = verus_exec_expr!(Ghost(Budgets::walk_keys(
            self.node_map(),
            Some(id.identity()),
            self.node_count()
        )));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            Budgets::walk_keys_valid(before@.node_map(), Some(id.identity()), before@.node_count());
            before@.nodes.values_facts(id.0);
            Budgets::walk_acyclic(before@.node_map(), Some(id.identity()), before@.node_count());
            before@.room_covers_walk(id, before@.node_count());
            before@.map_counts_fit();
            assert(path@.subrange(0, path@.len() as int) =~= path@);
            assert(Budgets::prefix_changed(before@.node_map(), before@.node_map(), Set::empty(), bytes as int));
            assert forall|i: int| 0 <= i < path@.len() implies bytes as int <= before@.node_map()[path@[i]].limit as int - before@.node_map()[path@[i]].used as int by {
                assert(path@.contains(path@[i]));
            }
        }
        let mut at = Some(id);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(progress =>
            invariant self.valid_tree(), self.node_count() == before@.node_count(),
                progress.seq().len() == before@.node_count(),
                before@.valid_tree(), bytes <= before@.room_spec(id),
                before@.node_count() == before@.node_map().len(),
                path@ == Budgets::walk_keys(before@.node_map(), Some(id.identity()), before@.node_count()),
                path@.no_duplicates(),
                path@.len() <= before@.node_count(),
                path@.subrange(0, path@.len() as int) == path@,
                forall|i: int| 0 <= i < path@.len() ==> before@.node_map().contains_key(path@[i]),
                forall|i: int| 0 <= i < path@.len() ==> bytes as int <= before@.node_map()[path@[i]].limit as int - before@.node_map()[path@[i]].used as int,
                Budgets::prefix_changed(before@.node_map(), self.node_map(),
                    path@.subrange(0, vstd::math::min(progress.index@ as int, path@.len() as int)).to_set(), bytes as int),
                progress.index@ >= path@.len() ==> Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), bytes as int),
            invariant_except_break self.follows(at, path@, progress.index@ as nat),
            ensures self.valid_tree(), Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), bytes as int)
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                if at.is_some() { self.nodes.values_facts(at.unwrap().0); }
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(self.node_map()));
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let key = verus_exec_expr!(Ghost(match at {
                Some(at) => at.identity(),
                None => id.identity(),
            }));
            let Some(node) = (match at {
                Some(id) => self.nodes.get_mut(id.0),
                None => None,
            }) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! {
                    assert(self.node_map() == current@);
                    self.prefix_preserves_tree(before@, path@.subrange(0, vstd::math::min(progress.index@ as int, path@.len() as int)).to_set(), bytes as int);
                    assert(progress.index@ >= path@.len());
                    assert(Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), bytes as int));
                }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(progress.index@ < path@.len());
                assert(key@ == path@[progress.index@ as int]);
                assert(!path@.subrange(0, progress.index@ as int).contains(key@)) by {
                    if path@.subrange(0, progress.index@ as int).contains(key@) {
                        let earlier = choose|j: int| 0 <= j < progress.index@ && path@[j] == key@;
                    }
                }
                assert(node.used == before@.node_map()[key@].used);
            }
            node.used += bytes;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(*node));
            at = node.parent;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(self.node_map() == current@.insert(key@, changed@));
                Budgets::advance_prefix(before@.node_map(), current@,
                    path@.subrange(0, progress.index@ as int).to_set(), key@, changed@, bytes as int);
                assert(path@.subrange(0, progress.index@ as int + 1)
                    =~= path@.subrange(0, progress.index@ as int).push(key@));
                path@.subrange(0, progress.index@ as int).lemma_push_to_set_commute(key@);
                self.prefix_preserves_tree(before@, path@.subrange(0, progress.index@ as int + 1).to_set(), bytes as int);
                Budgets::walk_adjacent(before@.node_map(), Some(id.identity()), before@.node_count());
                Budgets::walk_exhausted(before@.node_map(), Some(id.identity()));
                if at.is_some() { self.nodes.values_facts(at.unwrap().0); }
                assert(self.follows(at, path@, (progress.index@ + 1) as nat));
                if progress.index@ + 1 >= path@.len() {
                    assert(Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), bytes as int));
                }
            }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert forall|key: NodeKey| before@.node_map().contains_key(key) implies {
                if ancestor(before@.node_map(), id.identity(), key, before@.node_map().len()) {
                    counted(before@.node_map()[key], self.node_map()[key], bytes)
                } else { before@.node_map()[key] == self.node_map()[key] }
            } by {
                Budgets::walk_covers_ancestors(before@.node_map(), id.identity(), key);
            }
        }
    }

    /// Gives `charge` back to its node and every node above it. True if
    /// that freed room; false if the node has retired, which gave its
    /// bytes back already.
    ///
    /// # Panics
    ///
    /// If a node holds fewer bytes than the charge: a charge given back
    /// twice, or to a world other than the one that made it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(), old(self).charge_returnable(charge),
        ensures final(self).valid_tree(), old(self).returned_charge(*final(self), charge, result)
    ))]
    pub(super) fn release(&mut self, charge: Charge) -> bool {
        self.uncount(charge.node, charge.bytes)
    }

    /// Takes `bytes` off `id` and every node above it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(), old(self).refundable(id, bytes),
        ensures final(self).valid_tree(), old(self).released(*final(self), id, bytes),
            result == (old(self).lookup(id).is_some() && bytes > 0)
    ))]
    fn uncount(&mut self, id: BudgetId, bytes: usize) -> bool {
        if !self.contains(id) {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                self.lookup_map(id);
                assert forall|key: NodeKey| self.node_map().contains_key(key) implies
                    !ancestor(self.node_map(), id.identity(), key, self.node_map().dom().len()) by {}
                assert(released_tree(self.node_map(), self.node_map(), id.identity(), bytes));
            }
            return false;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let path = verus_exec_expr!(Ghost(Budgets::walk_keys(
            self.node_map(),
            Some(id.identity()),
            self.node_count()
        )));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            Budgets::walk_keys_valid(before@.node_map(), Some(id.identity()), before@.node_count());
            before@.nodes.values_facts(id.0);
            Budgets::walk_acyclic(before@.node_map(), Some(id.identity()), before@.node_count());
            Budgets::walk_members_are_ancestors(before@.node_map(), id.identity(), before@.node_count());
            before@.map_counts_fit();
            assert(path@.subrange(0, path@.len() as int) =~= path@);
            assert(Budgets::prefix_changed(before@.node_map(), before@.node_map(), Set::empty(), -(bytes as int)));
        }
        let mut at = Some(id);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(progress =>
            invariant self.valid_tree(), self.node_count() == before@.node_count(),
                progress.seq().len() == before@.node_count(),
                before@.valid_tree(), before@.refundable(id, bytes),
                before@.node_count() == before@.node_map().len(),
                path@ == Budgets::walk_keys(before@.node_map(), Some(id.identity()), before@.node_count()),
                path@.no_duplicates(),
                path@.len() <= before@.node_count(),
                path@.subrange(0, path@.len() as int) == path@,
                forall|i: int| 0 <= i < path@.len() ==> before@.node_map().contains_key(path@[i]),
                forall|i: int| 0 <= i < path@.len() ==> bytes <= before@.node_map()[path@[i]].used,
                Budgets::prefix_changed(before@.node_map(), self.node_map(),
                    path@.subrange(0, vstd::math::min(progress.index@ as int, path@.len() as int)).to_set(), -(bytes as int)),
                progress.index@ >= path@.len() ==> Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), -(bytes as int)),
            invariant_except_break self.follows(at, path@, progress.index@ as nat),
            ensures self.valid_tree(), Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), -(bytes as int))
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                if at.is_some() { self.nodes.values_facts(at.unwrap().0); }
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(self.node_map()));
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let key = verus_exec_expr!(Ghost(match at {
                Some(at) => at.identity(),
                None => id.identity(),
            }));
            let Some(node) = (match at {
                Some(id) => self.nodes.get_mut(id.0),
                None => None,
            }) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! {
                    assert(self.node_map() == current@);
                    self.prefix_preserves_tree(before@, path@.subrange(0, vstd::math::min(progress.index@ as int, path@.len() as int)).to_set(), -(bytes as int));
                    assert(progress.index@ >= path@.len());
                    assert(Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), -(bytes as int)));
                }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(progress.index@ < path@.len());
                assert(key@ == path@[progress.index@ as int]);
                assert(!path@.subrange(0, progress.index@ as int).contains(key@)) by {
                    if path@.subrange(0, progress.index@ as int).contains(key@) {
                        let earlier = choose|j: int| 0 <= j < progress.index@ && path@[j] == key@;
                    }
                }
                assert(node.used == before@.node_map()[key@].used);
            }
            node.used = node
                .used
                .checked_sub(bytes)
                .expect("a charge is given back once, to the world that made it");
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(*node));
            at = node.parent;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(self.node_map() == current@.insert(key@, changed@));
                Budgets::advance_prefix(before@.node_map(), current@,
                    path@.subrange(0, progress.index@ as int).to_set(), key@, changed@, -(bytes as int));
                assert(path@.subrange(0, progress.index@ as int + 1)
                    =~= path@.subrange(0, progress.index@ as int).push(key@));
                path@.subrange(0, progress.index@ as int).lemma_push_to_set_commute(key@);
                self.prefix_preserves_tree(before@, path@.subrange(0, progress.index@ as int + 1).to_set(), -(bytes as int));
                Budgets::walk_adjacent(before@.node_map(), Some(id.identity()), before@.node_count());
                Budgets::walk_exhausted(before@.node_map(), Some(id.identity()));
                if at.is_some() { self.nodes.values_facts(at.unwrap().0); }
                assert(self.follows(at, path@, (progress.index@ + 1) as nat));
                if progress.index@ + 1 >= path@.len() {
                    assert(Budgets::prefix_changed(before@.node_map(), self.node_map(), path@.to_set(), -(bytes as int)));
                }
            }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert forall|key: NodeKey| before@.node_map().contains_key(key) implies {
                if ancestor(before@.node_map(), id.identity(), key, before@.node_map().len()) {
                    returned(before@.node_map()[key], self.node_map()[key], bytes)
                } else { before@.node_map()[key] == self.node_map()[key] }
            } by {
                Budgets::walk_covers_ancestors(before@.node_map(), id.identity(), key);
            }
        }
        bytes > 0
    }

    /// Whether `id` is under `above`, and not `above` itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        ensures result == self.parents_reach(id, above, self.node_count())
    ))]
    pub(super) fn is_under(&self, id: BudgetId, above: BudgetId) -> bool {
        let mut at = id;
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(progress =>
            invariant self.parents_reach(id, above, self.nodes.stored_live())
                == self.parents_reach(at, above, (self.nodes.stored_live() - progress.index@) as nat)
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(progress.index@ < self.node_count());
                reveal(Budgets::parents_reach);
            }
            let Some(parent) = self.nodes.get(at.0).and_then(
                #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
                    ensures result == node.parent
                ))]
                |node: &Node| -> Option<BudgetId> { node.parent },
            ) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! {
                    assert(self.lookup(at).is_none() || self.lookup(at).unwrap().parent.is_none());
                }
                return false;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                assert(self.lookup(at).unwrap().parent == Some(parent));
            }
            if parent == above {
                return true;
            }
            at = parent;
        }
        false
    }

    /// Retires `id` and every node under it: what `id` held is given back
    /// to the nodes above it, and the nodes are taken out. Returns the
    /// nodes taken out.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(), old(self).retirable(id),
        ensures final(self).valid_tree(), old(self).retired_result(*final(self), id, result)
    ))]
    pub(super) fn retire(&mut self, id: BudgetId) -> Seq<BudgetId, NODES> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let before = verus_exec_expr!(Ghost(*self));
        let mut gone = Seq::new();
        let Some(&Node { parent, used, .. }) = self.nodes.get(id.0) else {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                self.lookup_map(id);
                assert forall|key: NodeKey| !#[trigger] ancestor(self.node_map(), key, id.identity(), self.node_map().len()) by {
                    ancestor_live_above(self.node_map(), key, id.identity(), self.node_map().len());
                }
                assert(self.node_map().dom().filter(|key: NodeKey|
                    !ancestor(self.node_map(), key, id.identity(), self.node_map().len())) =~= self.node_map().dom());
                assert(self.node_map().dom().filter(|key: NodeKey|
                    ancestor(self.node_map(), key, id.identity(), self.node_map().len())) =~= Set::<NodeKey>::empty());
                assert forall|key: NodeKey| !#[trigger] ancestor(self.node_map(), id.identity(), key, self.node_map().len()) by {}
                assert(gone@.map_values(|removed: BudgetId| removed.identity()) =~= vstd::seq::Seq::<NodeKey>::empty());
                assert(gone@.map_values(|removed: BudgetId| removed.identity()).no_duplicates());
                assert(gone@.map_values(|removed: BudgetId| removed.identity()).to_set() == Set::<NodeKey>::empty());
                assert(retired_tree(before@.node_map(), self.node_map(), id.identity()));
                assert(before@.retired_result(*self, id, gone));
            }
            return gone;
        };
        if let Some(parent) = parent {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                self.lookup_map(id);
                self.lookup_map(parent);
                let nodes = self.node_map();
                assert forall|key: NodeKey| nodes.contains_key(key)
                    && #[trigger] ancestor(nodes, parent.identity(), key, nodes.len())
                    implies used <= nodes[key].used by {
                    assert(ancestor(nodes, id.identity(), key, nodes.len() + 1));
                    Budgets::ancestor_saturated(nodes, id.identity(), key, nodes.len() + 1);
                }
            }
            self.uncount(parent, used);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let refunded = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let predicate = verus_exec_expr!(Ghost(|key: NodeKey|
            ancestor(refunded@.node_map(), key, id.identity(), refunded@.node_map().len())));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            self.nodes.values_facts(id.0);
            assert(before@.node_map().dom() == self.node_map().dom());
            assert forall|key: NodeKey| before@.node_map().contains_key(key)
                implies before@.node_map()[key].parent == self.node_map()[key].parent by {
                if parent.is_some() {
                    assert(before@.released(*self, parent.unwrap(), used));
                }
            }
            assert forall|key: NodeKey| #[trigger] ancestor(before@.node_map(), key, id.identity(), before@.node_map().len())
                == ancestor(self.node_map(), key, id.identity(), self.node_map().len()) by {
                ancestor_parent_frame(before@.node_map(), self.node_map(), key, id.identity(), before@.node_map().len());
            }
            assert forall|items: vstd::seq::Seq<(Id<Node>, &Node)>|
                #[trigger] self.nodes.iteration_from(items, 0) implies {
                    let keys = items.map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
                    items.len() == self.node_count() && keys.filter(predicate@).no_duplicates()
                        && keys.filter(predicate@).to_set() == self.node_map().dom().filter(predicate@)
                } by {
                self.subtree_collection(items, id);
                self.iteration_map(items);
            }
        }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(progress =>
            invariant
                self.valid_tree(), self.node_map() == refunded@.node_map(),
                vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&progress.iter),
                self.node_count() == refunded@.node_map().len(),
                self.nodes.iteration_from(progress.seq(), 0),
                progress.seq().len() == self.node_count(),
                progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity())
                    .filter(predicate@).no_duplicates(),
                progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity())
                    .filter(predicate@).to_set() == refunded@.node_map().dom().filter(predicate@),
                gone@.map_values(|removed: BudgetId| removed.identity())
                    == progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity())
                        .take(progress.index@).filter(predicate@),
                progress.index@ == progress.seq().len() ==>
                    gone@.map_values(|removed: BudgetId| removed.identity())
                    == progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity()).filter(predicate@),
                predicate@ == (|key: NodeKey|
                    ancestor(refunded@.node_map(), key, id.identity(), refunded@.node_map().len())),
            decreases self.node_count() - progress.index@,
        ))]
        for (other, _) in self.nodes.iter() {
            let other = BudgetId(other);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                self.lookup_map(other);
                self.parent_search_ancestor(other, id, self.node_count());
                let keys = progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
                assert(keys[progress.index@] == other.identity());
                assert(keys.take(progress.index@ + 1) =~= keys.take(progress.index@).push(other.identity()));
                keys.take(progress.index@).lemma_filter_push(other.identity(), predicate@);
            }
            if other == id || self.is_under(other, id) {
                gone.push(other);
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                if progress.index@ + 1 == progress.seq().len() {
                    let all = progress.seq().map_values(|item: (Id<Node>, &Node)| BudgetId(item.0).identity());
                    assert(all.take(progress.index@ + 1) =~= all);
                    assert(gone@.map_values(|removed: BudgetId| removed.identity()) == all.filter(predicate@));
                }
            }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let keys =
            verus_exec_expr!(Ghost(gone@.map_values(|removed: BudgetId| removed.identity())));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert(keys@.no_duplicates());
            assert(keys@.to_set() == refunded@.node_map().dom().filter(predicate@));
        }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(removing =>
            invariant
                self.storage_valid(),
                refunded@.valid_tree(),
                predicate@ == (|key: NodeKey|
                    ancestor(refunded@.node_map(), key, id.identity(), refunded@.node_map().len())),
                gone@.map_values(|removed: BudgetId| removed.identity()) == keys@,
                keys@.no_duplicates(),
                keys@.to_set() == refunded@.node_map().dom().filter(predicate@),
                self.node_map() == refunded@.node_map().remove_keys(keys@.take(removing.index@).to_set()),
                removing.index@ == keys@.len() ==>
                    self.node_map() == refunded@.node_map().remove_keys(keys@.to_set()),
        ))]
        for at in 0..gone.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                keys@.to_set_ensures();
                assert forall|i: int| 0 <= i < keys@.len()
                    implies refunded@.node_map().contains_key(keys@[i]) by {
                    assert(keys@.to_set().contains(keys@[i]));
                }
                remove_collected_prefix(refunded@.node_map(), keys@, at as int);
            }
            let gone = *gone.get(at).expect("within the length");
            self.nodes.remove(gone.0);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! {
                if at as int + 1 == keys@.len() {
                    assert(keys@.take(at as int + 1) =~= keys@);
                }
            }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            assert(self.node_map() == refunded@.node_map().remove_keys(keys@.to_set()));
            let original = refunded@.node_map();
            let remaining = self.node_map();
            assert(remaining.dom().subset_of(original.dom()));
            refunded@.nodes.values_facts(id.0);
            vstd::set_lib::lemma_len_subset(remaining.dom(), original.dom());
            assert forall|key: NodeKey| remaining.contains_key(key) implies remaining[key] == original[key] by {}
            assert forall|key: NodeKey| remaining.contains_key(key) && remaining[key].parent.is_some() implies {
                let parent = remaining[key].parent.unwrap().identity();
                remaining.contains_key(parent) && !ancestor(remaining, parent, key, remaining.len())
            } by {
                let parent = remaining[key].parent.unwrap().identity();
                if ancestor(original, parent, id.identity(), original.len()) {
                    assert(ancestor(original, key, id.identity(), original.len() + 1));
                    Budgets::ancestor_saturated(original, key, id.identity(), original.len() + 1);
                }
                assert(remaining.contains_key(parent));
                if ancestor(remaining, parent, key, remaining.len()) {
                    ancestor_submap(original, remaining, parent, key, remaining.len());
                    Budgets::ancestor_monotone(original, parent, key, remaining.len(), original.len());
                }
            }
            assert forall|other: BudgetId| self.lookup(other).is_some()
                implies within_limit(self.lookup(other).unwrap()) by {
                self.lookup_map(other);
                refunded@.lookup_map(other);
            }
            assert(self.valid_tree());
            let initial = before@.node_map();
            assert forall|key: NodeKey| #[trigger] ancestor(initial, key, id.identity(), initial.len())
                == ancestor(original, key, id.identity(), original.len()) by {
                ancestor_parent_frame(initial, original, key, id.identity(), initial.len());
            }
            assert(remaining.dom() =~= initial.dom().filter(|key: NodeKey|
                !ancestor(initial, key, id.identity(), initial.len())));
            assert(keys@.to_set() =~= initial.dom().filter(|key: NodeKey|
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
                        Budgets::ancestor_monotone(initial, parent.identity(), key, (initial.len() - 1) as nat, initial.len());
                    }
                    if ancestor(initial, parent.identity(), key, initial.len()) {
                        assert(ancestor(initial, id.identity(), key, initial.len() + 1));
                        Budgets::ancestor_saturated(initial, id.identity(), key, initial.len() + 1);
                    }
                }
            }
        }
        gone
    }

    /// Counts `bytes` against the root, which always has room: the bytes
    /// a retired node paid for that something still holds.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(
        requires old(self).root_countable(root, bytes),
        ensures final(self).valid_tree(), old(self).charged(*final(self), root, bytes)
    ))]
    pub(super) fn count_at_root(&mut self, root: BudgetId, bytes: usize) {
        debug_assert!(
            match self.nodes.get(root.0) {
                Some(node) => node.parent.is_none(),
                None => false,
            },
            "only the root takes bytes without a charge"
        );
        self.count(root, bytes);
    }

    /// Takes `bytes` that something counted without a charge off `id`
    /// and every node above it: the bytes a queue counted, as the packet
    /// that held them leaves it. True if that freed room.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(), old(self).refundable(id, bytes),
        ensures final(self).valid_tree(), old(self).released(*final(self), id, bytes),
            result == (old(self).lookup(id).is_some() && bytes > 0)
    ))]
    pub(super) fn uncount_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        self.uncount(id, bytes)
    }

    /// Counts `bytes` against `id` and every node above it if they fit,
    /// for a queue that keeps the count itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec(result =>
        requires old(self).valid_tree(),
        ensures final(self).valid_tree(),
            result == (bytes <= old(self).room_spec(id)),
            result ==> old(self).charged(*final(self), id, bytes),
            !result ==> old(self).unchanged(*final(self))
    ))]
    pub(super) fn count_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        if self.room(id) < bytes {
            return false;
        }
        self.count(id, bytes);
        true
    }
}
