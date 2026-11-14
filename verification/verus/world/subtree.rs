//! The subtree `Budgets::under` lists: breadth first, through each node's
//! children, which the node arena's `matching` finds by parent. The proof
//! that the list holds every node at or under the retiring one, each once,
//! is here; the loop invariants that use it sit on `under` in
//! `src/world/budget.rs`.

use fictionet_buf::indexed_specs::{
    arena_fits, found_ids, keys_of, named_ids, named_ids_live, named_in_array, names,
};
use fictionet_buf::{Id, Seq};
use vstd::prelude::*;

use super::super::{BudgetId, Budgets, NODES, Node};
use super::ledger::{parented, saturated, tree_parented};
use super::{NodeKey, ancestor};

verus! {
    /// `child`'s parent is `parent`.
    pub(super) open spec fn child_of(nodes: Map<NodeKey, Node>, child: NodeKey, parent: NodeKey) -> bool {
        &&& nodes.contains_key(child)
        &&& nodes[child].parent.is_some()
        &&& nodes[child].parent.unwrap().identity() == parent
    }

    /// Entry `j`'s parent is one of the first `parents` entries.
    pub(super) open spec fn parent_among(nodes: Map<NodeKey, Node>, keys: vstd::seq::Seq<NodeKey>, j: int, parents: int) -> bool {
        exists|i: int| 0 <= i < parents && i < keys.len() && #[trigger] child_of(nodes, keys[j], keys[i])
    }

    impl Budgets {
        /// `list` starts at `id` and names live nodes at or under it, each
        /// once; every entry after the first has its parent among the first
        /// `parents` entries; and every child of the first `closed` entries
        /// is listed.
        pub(in crate::world) open(super) spec fn listing(
            &self, id: BudgetId, list: vstd::seq::Seq<BudgetId>, parents: int, closed: int,
        ) -> bool {
            let nodes = self.node_map();
            let keys = Self::identities(list);
            &&& list.len() >= 1 && keys[0] == id.identity()
            &&& 0 <= closed <= parents && closed <= list.len()
            &&& keys.no_duplicates()
            &&& forall|j: int| 0 <= j < list.len() ==>
                nodes.contains_key(#[trigger] keys[j]) && ancestor(nodes, keys[j], id.identity(), nodes.dom().len())
            &&& forall|j: int| 1 <= j < list.len() ==> #[trigger] parent_among(nodes, keys, j, parents)
            &&& forall|i: int, child: NodeKey| 0 <= i < closed && #[trigger] child_of(nodes, child, keys[i])
                ==> keys.contains(child)
        }

        /// A node that is gone has nothing under it.
        pub(in crate::world::budget) proof fn nothing_under(&self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires self.valid_tree(), self.lookup(id).is_none(), gone@.len() == 0,
            ensures self.lists_subtree(id, gone),
        {
            self.lookup_map(id);
            let nodes = self.node_map();
            assert forall|key: NodeKey| !#[trigger] ancestor(nodes, key, id.identity(), nodes.dom().len()) by {
                super::ancestor_live_above(nodes, key, id.identity(), nodes.dom().len());
            }
            assert(nodes.dom().filter(|key: NodeKey| ancestor(nodes, key, id.identity(), nodes.dom().len()))
                =~= Set::<NodeKey>::empty());
            assert(Self::identities(gone@) =~= vstd::seq::Seq::<NodeKey>::empty());
            assert(Self::identities(gone@).to_set() =~= Set::<NodeKey>::empty());
        }

        /// The list holding only a live `id` starts the listing.
        pub(in crate::world::budget) proof fn listing_start(&self, id: BudgetId, list: vstd::seq::Seq<BudgetId>)
            requires self.valid_tree(), self.lookup(id).is_some(), list == seq![id],
            ensures self.listing(id, list, 0, 0), list.len() <= self.node_count(),
        {
            self.lookup_map(id);
            self.nodes.arena().values_facts(id.0);
            let nodes = self.node_map();
            assert(Self::identities(list)[0] == id.identity());
            assert(ancestor(nodes, id.identity(), id.identity(), nodes.dom().len()));
            vstd::set_lib::lemma_set_empty_equivalency_len(nodes.dom());
        }

        /// A node's keys name `node` exactly when its parent is `node`.
        pub(in crate::world::budget) proof fn names_parent(value: Node, node: BudgetId)
            ensures names(value, node) == (value.parent == Some(node)),
        {
            value.keys_are_parent();
            let keys = keys_of(value);
            named_in_array(keys, node);
            if value.parent == Some(node) {
                assert(keys[0] == Some(node));
            }
        }

        /// The children of `node` that `matching` finds, in its order.
        pub(in crate::world) open(super) spec fn children(&self, node: BudgetId) -> vstd::seq::Seq<BudgetId> {
            named_ids(self.nodes.arena(), node).map_values(|id: Id<Node>| BudgetId(id))
        }

        /// The children of a live `node`: each is a live child of it, every
        /// live child of it is listed, and each once.
        proof fn found_children(&self, node: BudgetId)
            requires self.valid_tree(),
            ensures Self::identities(self.children(node)).no_duplicates(),
                forall|j: int| 0 <= j < self.children(node).len()
                    ==> #[trigger] child_of(self.node_map(), Self::identities(self.children(node))[j], node.identity()),
                forall|child: NodeKey| child_of(self.node_map(), child, node.identity())
                    ==> Self::identities(self.children(node)).contains(child),
        {
            BudgetId::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            let arena = self.nodes.arena();
            let nodes = self.node_map();
            let ids = named_ids(arena, node);
            let keys = Self::identities(self.children(node));
            arena_fits(arena);
            named_ids_live(arena, node);
            assert forall|j: int| 0 <= j < ids.len() implies #[trigger] child_of(nodes, keys[j], node.identity()) by {
                assert(ids.contains(ids[j]));
                self.lookup_map(BudgetId(ids[j]));
                Self::names_parent(arena.resolve(ids[j]).unwrap(), node);
            }
            assert forall|child: NodeKey| child_of(nodes, child, node.identity()) implies keys.contains(child) by {
                arena.values_id(child);
                let id = choose|id: Id<Node>| id.slot_index() == child.0 && id.slot_generation() == child.1
                    && arena.resolve(id) == Some(nodes[child]);
                let parent = nodes[child].parent.unwrap();
                assert(vstd::std_specs::cmp::PartialEqSpec::eq_spec(&parent, &node));
                Self::names_parent(nodes[child], node);
                assert(ids.contains(id));
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == id;
                assert(keys[k] == child);
            }
            assert forall|a: int, b: int| 0 <= a < b < keys.len() implies keys[a] != keys[b] by {
                assert(ids[a] != ids[b]);
                assert(vstd::std_specs::cmp::PartialEqSpec::eq_spec(&BudgetId(ids[a]), &BudgetId(ids[b]))
                    <==> BudgetId(ids[a]) == BudgetId(ids[b]));
            }
        }

        /// The listing reaches every node at or under `id`: a node under it
        /// is a child of a node nearer to it, which is listed, and the
        /// children of every listed node are listed.
        pub(in crate::world::budget) proof fn reach_listed(&self, id: BudgetId, list: vstd::seq::Seq<BudgetId>, key: NodeKey, fuel: nat)
            requires self.listing(id, list, list.len() as int, list.len() as int),
                ancestor(self.node_map(), key, id.identity(), fuel),
            ensures Self::identities(list).contains(key),
            decreases fuel,
        {
            let nodes = self.node_map();
            let keys = Self::identities(list);
            if key == id.identity() {
                assert(keys[0] == key);
            } else {
                let up = nodes[key].parent.unwrap().identity();
                self.reach_listed(id, list, up, (fuel - 1) as nat);
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == up;
                assert(child_of(nodes, key, keys[i]));
            }
        }

        /// A listing whose every entry has its children listed is the
        /// subtree.
        pub(in crate::world::budget) proof fn listing_complete(&self, id: BudgetId, gone: Seq<BudgetId, NODES>)
            requires self.valid_tree(),
                self.listing(id, gone@, gone@.len() as int, gone@.len() as int),
            ensures self.lists_subtree(id, gone),
        {
            let nodes = self.node_map();
            let keys = Self::identities(gone@);
            let under = nodes.dom().filter(|at: NodeKey| ancestor(nodes, at, id.identity(), nodes.dom().len()));
            assert forall|key: NodeKey| keys.to_set().contains(key) <==> under.contains(key) by {
                if keys.to_set().contains(key) {
                    let j = choose|j: int| 0 <= j < keys.len() && keys[j] == key;
                    assert(nodes.contains_key(keys[j]));
                }
                if under.contains(key) {
                    self.reach_listed(id, gone@, key, nodes.dom().len());
                }
            }
            assert(keys.to_set() =~= under);
        }

        /// After the children of entry `at` are added, the first `at + 1`
        /// entries have their children listed. Each child is new to the
        /// list: its parent is entry `at`, and no earlier entry is.
        pub(in crate::world::budget) proof fn children_listed(
            &self, id: BudgetId, start: vstd::seq::Seq<BudgetId>, at: int, node: BudgetId,
            list: vstd::seq::Seq<BudgetId>,
        )
            requires self.valid_tree(), self.listing(id, start, at, at), 0 <= at < start.len(),
                start[at] == node, list == start + self.children(node),
            ensures self.listing(id, list, at + 1, at + 1), list.len() <= self.node_count(),
        {
            let nodes = self.node_map();
            let keys = Self::identities(list);
            self.children_new(id, start, at, node, list);
            self.children_under(id, start, at, node, list);
            self.children_parents(id, start, at, node, list);
            // The list is no longer than the tree.
            keys.unique_seq_to_set();
            assert(keys.to_set().subset_of(nodes.dom())) by {
                assert forall|key: NodeKey| keys.to_set().contains(key) implies nodes.contains_key(key) by {
                    let j = choose|j: int| 0 <= j < keys.len() && keys[j] == key;
                }
            }
            vstd::set_lib::lemma_len_subset(keys.to_set(), nodes.dom());
            self.nodes.arena().values_facts(node.0);
        }

        /// The children of `node` are new to the list, so the list still
        /// names each node once.
        proof fn children_new(
            &self, id: BudgetId, start: vstd::seq::Seq<BudgetId>, at: int, node: BudgetId,
            list: vstd::seq::Seq<BudgetId>,
        )
            requires self.valid_tree(), self.listing(id, start, at, at), 0 <= at < start.len(),
                start[at] == node, list == start + self.children(node),
            ensures Self::identities(list).no_duplicates(),
        {
            let nodes = self.node_map();
            let n = nodes.dom().len();
            let old_keys = Self::identities(start);
            let new_keys = Self::identities(self.children(node));
            let keys = Self::identities(list);
            self.found_children(node);
            assert(old_keys[at] == node.identity());
            assert(ancestor(nodes, node.identity(), id.identity(), n));
            tree_parented(*self);
            assert(keys =~= old_keys + new_keys);
            // A child found is not listed before.
            assert forall|j: int, k: int| 0 <= j < new_keys.len() && 0 <= k < old_keys.len()
                implies new_keys[j] != old_keys[k] by {
                assert(child_of(nodes, new_keys[j], node.identity()));
                if new_keys[j] == old_keys[k] {
                    if k == 0 {
                        assert(ancestor(nodes, node.identity(), id.identity(), n));
                    } else {
                        assert(parent_among(nodes, old_keys, k, at));
                        let i = choose|i: int| 0 <= i < at && i < old_keys.len() && child_of(nodes, old_keys[k], old_keys[i]);
                        assert(old_keys[i] == old_keys[at]);
                    }
                }
            }
            assert forall|a: int, b: int| 0 <= a < b < keys.len() implies keys[a] != keys[b] by {
                if b >= old_keys.len() && a < old_keys.len() {
                    assert(keys[b] == new_keys[b - old_keys.len()]);
                }
            }
        }

        /// Each child of `node` lies under `id`, through `node`.
        #[verifier::spinoff_prover]
        proof fn children_under(
            &self, id: BudgetId, start: vstd::seq::Seq<BudgetId>, at: int, node: BudgetId,
            list: vstd::seq::Seq<BudgetId>,
        )
            requires self.valid_tree(), self.listing(id, start, at, at), 0 <= at < start.len(),
                start[at] == node, list == start + self.children(node),
            ensures forall|j: int| 0 <= j < list.len() ==>
                self.node_map().contains_key(#[trigger] Self::identities(list)[j])
                && ancestor(self.node_map(), Self::identities(list)[j], id.identity(), self.node_map().dom().len()),
        {
            let nodes = self.node_map();
            let n = nodes.dom().len();
            let old_keys = Self::identities(start);
            let new_keys = Self::identities(self.children(node));
            let keys = Self::identities(list);
            self.found_children(node);
            assert(old_keys[at] == node.identity());
            assert(ancestor(nodes, node.identity(), id.identity(), n));
            tree_parented(*self);
            assert(keys =~= old_keys + new_keys);
            assert forall|j: int| 0 <= j < list.len() implies
                nodes.contains_key(#[trigger] keys[j]) && ancestor(nodes, keys[j], id.identity(), n) by {
                if j >= start.len() {
                    let child = new_keys[j - start.len()];
                    assert(child_of(nodes, child, node.identity()));
                    assert(ancestor(nodes, node.identity(), id.identity(), n));
                    if child != id.identity() {
                        assert(ancestor(nodes, child, id.identity(), n + 1));
                        saturated(nodes, child, id.identity(), n + 1);
                    }
                }
            }
        }

        /// Every entry after the first has its parent among the first
        /// `at + 1`, and the children of each of those are listed.
        #[verifier::spinoff_prover]
        proof fn children_parents(
            &self, id: BudgetId, start: vstd::seq::Seq<BudgetId>, at: int, node: BudgetId,
            list: vstd::seq::Seq<BudgetId>,
        )
            requires self.valid_tree(), self.listing(id, start, at, at), 0 <= at < start.len(),
                start[at] == node, list == start + self.children(node),
            ensures
                forall|j: int| 1 <= j < list.len() ==>
                    #[trigger] parent_among(self.node_map(), Self::identities(list), j, at + 1),
                forall|i: int, child: NodeKey| 0 <= i < at + 1
                    && #[trigger] child_of(self.node_map(), child, Self::identities(list)[i])
                    ==> Self::identities(list).contains(child),
        {
            let nodes = self.node_map();
            let old_keys = Self::identities(start);
            let new_keys = Self::identities(self.children(node));
            let keys = Self::identities(list);
            self.found_children(node);
            assert(old_keys[at] == node.identity());
            assert(keys =~= old_keys + new_keys);
            assert forall|j: int| 1 <= j < list.len() implies #[trigger] parent_among(nodes, keys, j, at + 1) by {
                if j >= start.len() {
                    assert(child_of(nodes, keys[j], keys[at]));
                } else {
                    assert(parent_among(nodes, old_keys, j, at));
                    let i = choose|i: int| 0 <= i < at && i < old_keys.len() && child_of(nodes, old_keys[j], old_keys[i]);
                    assert(child_of(nodes, keys[j], keys[i]));
                }
            }
            assert forall|i: int, child: NodeKey| 0 <= i < at + 1 && #[trigger] child_of(nodes, child, keys[i])
                implies keys.contains(child) by {
                if i == at {
                    let k = choose|k: int| 0 <= k < new_keys.len() && new_keys[k] == child;
                    assert(keys[start.len() + k] == child);
                } else {
                    let k = choose|k: int| 0 <= k < old_keys.len() && old_keys[k] == child;
                    assert(keys[k] == child);
                }
            }
        }

        /// A walk that gives the ids `matching` names for `node` gives its
        /// children.
        pub(in crate::world::budget) proof fn found_are_children(
            &self, items: vstd::seq::Seq<(Id<Node>, &Node)>, node: BudgetId,
        )
            requires found_ids(items) == named_ids(self.nodes.arena(), node),
            ensures Self::ids(items) == self.children(node),
        {
            assert(Self::ids(items) =~= self.children(node)) by {
                assert forall|k: int| 0 <= k < items.len() implies Self::ids(items)[k] == self.children(node)[k] by {
                    assert(found_ids(items)[k] == items[k].0);
                }
            }
        }
    }
}
