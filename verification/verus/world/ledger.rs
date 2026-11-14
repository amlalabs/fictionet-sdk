//! The budget ledger. A world's holdings are the byte counts that something
//! holds against a node: a charge a proc holds, or the bytes a link's queue
//! counted. `tracks` says that the tree is valid, every node lies under the
//! root, every holding names a live node, and each node's count is exactly
//! the sum of the holdings in its subtree.
//!
//! For every call that changes the tree there is a theorem here: from
//! `tracks` before the call and the call's proved contract, `tracks` holds
//! after it, for the holdings the call leaves. A charge adds its holding, a
//! release takes its holding out, retiring a node drops the holdings of its
//! subtree, and adding a node leaves the holdings as they were. `tracks`
//! also gives the numeric conditions that release and retirement require,
//! so a caller that keeps the ledger never needs them separately.

use vstd::prelude::*;

use super::super::{BudgetId, Budgets, Charge, Held, Node};
use super::{NodeKey, ancestor, held_under, ledger, released_tree, retired_tree, within_limit};

verus! {
    /// What a holding adds to `id`'s count: its bytes if it is held under
    /// `id`, nothing otherwise.
    pub(in crate::world) open(super) spec fn share(nodes: Map<NodeKey, Node>, holding: (NodeKey, nat), id: NodeKey) -> nat {
        if ancestor(nodes, holding.0, id, nodes.dom().len()) { holding.1 } else { 0 }
    }

    /// Every parent is live, and no node lies above its own parent.
    pub(in crate::world) open(super) spec fn parented(nodes: Map<NodeKey, Node>) -> bool {
        forall|id: NodeKey| #[trigger] nodes.contains_key(id) && nodes[id].parent.is_some() ==>
            nodes.contains_key(nodes[id].parent.unwrap().identity())
            && !ancestor(nodes, nodes[id].parent.unwrap().identity(), id, nodes.dom().len())
    }

    /// The holdings whose node is in `nodes`, in their order.
    pub(in crate::world) open(super) spec fn kept(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>) -> Seq<(NodeKey, nat)>
        decreases holdings.len(),
    {
        if holdings.len() == 0 {
            holdings
        } else {
            let rest = kept(nodes, holdings.drop_last());
            if nodes.contains_key(holdings.last().0) { rest.push(holdings.last()) } else { rest }
        }
    }

    /// What the ledger says of one node.
    pub(in crate::world) open(super) spec fn ledger_node(
        nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, root: NodeKey, id: NodeKey,
    ) -> bool {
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

    /// The ledger, node by node.
    pub(super) proof fn ledger_nodes(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, root: NodeKey)
        ensures ledger(nodes, holdings, root) == (nodes.contains_key(root) && nodes[root].parent.is_none()
            && forall|id: NodeKey| #[trigger] nodes.contains_key(id) ==> ledger_node(nodes, holdings, root, id)),
    {
        if ledger(nodes, holdings, root) {
            assert forall|id: NodeKey| #[trigger] nodes.contains_key(id) implies
                ledger_node(nodes, holdings, root, id) by {}
        }
        if nodes.contains_key(root) && nodes[root].parent.is_none()
            && forall|id: NodeKey| #[trigger] nodes.contains_key(id) ==> ledger_node(nodes, holdings, root, id) {
            assert forall|id: NodeKey| nodes.contains_key(id) implies {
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
            } by {
                assert(ledger_node(nodes, holdings, root, id));
            }
        }
    }

    impl Budgets {
        /// The counts are exactly the holdings, over a valid tree under
        /// `root`, and every holding names a live node.
        pub(in crate::world) open(super) spec fn tracks(&self, holdings: Seq<(NodeKey, nat)>, root: BudgetId) -> bool {
            &&& self.valid_tree()
            &&& ledger(self.node_map(), holdings, root.identity())
            &&& forall|i: int| 0 <= i < holdings.len() ==> self.node_map().contains_key(#[trigger] holdings[i].0)
        }

        /// A tree that keeps the ledger is valid, so with its queue of
        /// waits in order it keeps what every call on it keeps.
        pub(in crate::world) proof fn tracks_kept(&self, holdings: Seq<(NodeKey, nat)>, root: BudgetId)
            requires self.tracks(holdings, root), self.waits_kept(),
            ensures self.kept(),
        {}

        /// A call on the waits keeps the ledger: no count, parent or limit
        /// changes.
        pub(in crate::world) proof fn rewatched_tracks(&self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId)
            requires self.tracks(holdings, root), self.rewatched(after), after.kept(),
            ensures after.tracks(holdings, root),
        {
            let (before, now) = (self.node_map(), after.node_map());
            let top = root.identity();
            ledger_nodes(before, holdings, top);
            assert forall|id: NodeKey| #[trigger] now.contains_key(id) implies ledger_node(now, holdings, top, id) by {
                assert(before.contains_key(id));
                assert(ledger_node(before, holdings, top, id));
                assert forall|i: int| 0 <= i < holdings.len() implies
                    ancestor(before, #[trigger] holdings[i].0, id, before.dom().len())
                        == ancestor(now, holdings[i].0, id, now.dom().len()) by {
                    super::ancestor_parent_frame(before, now, holdings[i].0, id, before.dom().len());
                }
                held_same(before, now, holdings, id);
                super::ancestor_parent_frame(before, now, id, top, before.dom().len());
                if now[id].parent.is_some() {
                    super::ancestor_parent_frame(before, now, now[id].parent.unwrap().identity(), id, before.dom().len());
                }
            }
            assert(before.contains_key(top));
            ledger_nodes(now, holdings, top);
        }

        /// The ledger names only live nodes, and its root is one, in a tree
        /// whose nodes' arena keeps its invariant.
        pub(in crate::world) proof fn tracks_live(&self, holdings: Seq<(NodeKey, nat)>, root: BudgetId)
            requires self.tracks(holdings, root),
            ensures forall|i: int| 0 <= i < holdings.len() ==> self.node_map().contains_key(#[trigger] holdings[i].0),
                self.node_map().contains_key(root.identity()),
                self.storage_valid(), self.counts_fit(),
        {
            ledger_nodes(self.node_map(), holdings, root.identity());
        }

        /// The new tree, with its root and nothing held, keeps the ledger.
        pub(in crate::world) proof fn new_tracks(empty: Self, tree: Self, root: BudgetId)
            requires empty.node_map() == Map::<NodeKey, Node>::empty(),
                tree.storage_valid(), tree.counts_fit(),
                tree.added_node(empty, root, usize::MAX, None),
            ensures tree.valid_tree(), tree.tracks(Seq::empty(), root),
        {
            let nodes = tree.node_map();
            assert(nodes.dom().len() == 1) by {
                assert(nodes.dom() =~= Set::<NodeKey>::empty().insert(root.identity()));
            }
            assert(ancestor(nodes, root.identity(), root.identity(), 1));
        }

        /// A node added under a live parent keeps the ledger: it holds
        /// nothing, and lies under the root through its parent.
        pub(in crate::world) proof fn add_tracks(
            before: Self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId,
            id: BudgetId, limit: usize, parent: BudgetId,
        )
            requires before.tracks(holdings, root),
                after.storage_valid(), after.counts_fit(),
                before.node_map().contains_key(parent.identity()),
                after.added_node(before, id, limit, Some(parent)),
            ensures after.valid_tree(), after.tracks(holdings, root),
        {
            let b = before.node_map();
            let a = after.node_map();
            let k = id.identity();
            let p = parent.identity();
            let top = root.identity();
            let nb = b.dom().len();
            assert(a.dom() =~= b.dom().insert(k));
            assert(a.dom().len() == nb + 1);
            tree_parented(before);
            ledger_nodes(b, holdings, top);
            assert forall|x: NodeKey, y: NodeKey| b.contains_key(x) implies
                ancestor(a, x, y, a.dom().len()) == ancestor(b, x, y, nb) by {
                add_frame(b, a, k, x, y, a.dom().len());
                saturated(b, x, y, a.dom().len());
            }
            assert forall|x: NodeKey| b.contains_key(x) implies !ancestor(a, x, k, a.dom().len()) by {
                super::ancestor_live_above(b, x, k, nb);
            }
            // The new node lies under the root through its parent.
            assert(ledger_node(b, holdings, top, p));
            add_frame(b, a, k, p, top, nb);
            assert(ancestor(a, k, top, a.dom().len()));
            after.map_fits();
            assert forall|at: NodeKey| #[trigger] a.contains_key(at) implies ledger_node(a, holdings, top, at) by {
                if at == k {
                    held_none(a, holdings, k);
                } else {
                    assert(b.contains_key(at));
                    assert(ledger_node(b, holdings, top, at));
                    assert(a[at] == b[at]);
                    held_same(b, a, holdings, at);
                    if b[at].parent.is_some() {
                        assert(b.contains_key(b[at].parent.unwrap().identity()));
                    }
                }
            }
            ledger_nodes(a, holdings, top);
            assert forall|at: NodeKey| a.contains_key(at) && a[at].parent.is_some() implies
                a.contains_key(a[at].parent.unwrap().identity())
                && !ancestor(a, a[at].parent.unwrap().identity(), at, a.dom().len()) by {
                assert(ledger_node(a, holdings, top, at));
            }
        }

        /// A charge, a queued count or a transfer to the root keeps the
        /// ledger, with a holding for its bytes when its node is live.
        pub(in crate::world) proof fn charge_tracks(
            before: Self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId,
            id: BudgetId, bytes: usize,
        )
            requires before.tracks(holdings, root), before.charged(after, id, bytes),
                after.valid_tree(),
            ensures after.tracks(
                if before.node_map().contains_key(id.identity()) {
                    holdings.push((id.identity(), bytes as nat))
                } else {
                    holdings
                }, root),
        {
            let b = before.node_map();
            let a = after.node_map();
            let k = id.identity();
            let top = root.identity();
            let after_holdings = if b.contains_key(k) { holdings.push((k, bytes as nat)) } else { holdings };
            assert(a.dom() == b.dom());
            assert forall|key: NodeKey| b.contains_key(key) implies a[key].parent == b[key].parent by {}
            assert forall|x: NodeKey, y: NodeKey, fuel: nat| ancestor(b, x, y, fuel) == ancestor(a, x, y, fuel) by {
                super::ancestor_parent_frame(b, a, x, y, fuel);
            }
            after.map_fits();
            ledger_nodes(b, holdings, top);
            assert forall|at: NodeKey| #[trigger] a.contains_key(at) implies ledger_node(a, after_holdings, top, at) by {
                assert(ledger_node(b, holdings, top, at));
                held_same(b, a, holdings, at);
                if b.contains_key(k) {
                    held_push(a, holdings, (k, bytes as nat), at);
                }
            }
            ledger_nodes(a, after_holdings, top);
            assert forall|i: int| 0 <= i < after_holdings.len() implies
                a.contains_key(#[trigger] after_holdings[i].0) by {
                if i < holdings.len() {
                    assert(after_holdings[i] == holdings[i]);
                }
            }
        }

        /// A holding's bytes can be given back: every node above it counts
        /// at least that much. This is the condition `release` and
        /// `uncount_held` require.
        pub(in crate::world) proof fn owned_refundable(
            &self, holdings: Seq<(NodeKey, nat)>, root: BudgetId, at: int, id: BudgetId, bytes: usize,
        )
            requires self.tracks(holdings, root), 0 <= at < holdings.len(),
                holdings[at] == (id.identity(), bytes as nat),
            ensures self.refundable(id, bytes),
        {
            let nodes = self.node_map();
            assert forall|above: NodeKey| nodes.contains_key(above)
                && ancestor(nodes, id.identity(), above, nodes.dom().len()) implies bytes <= nodes[above].used by {
                held_remove(nodes, holdings, at, above);
            }
        }

        /// Giving a holding back keeps the ledger without that holding.
        pub(in crate::world) proof fn release_tracks(
            before: Self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId,
            at: int, id: BudgetId, bytes: usize,
        )
            requires before.tracks(holdings, root), 0 <= at < holdings.len(),
                holdings[at] == (id.identity(), bytes as nat),
                before.released(after, id, bytes), after.valid_tree(),
            ensures after.tracks(holdings.remove(at), root),
        {
            let b = before.node_map();
            let a = after.node_map();
            let rest = holdings.remove(at);
            let top = root.identity();
            assert(a.dom() == b.dom());
            assert forall|key: NodeKey| b.contains_key(key) implies a[key].parent == b[key].parent by {}
            assert forall|x: NodeKey, y: NodeKey, fuel: nat| ancestor(b, x, y, fuel) == ancestor(a, x, y, fuel) by {
                super::ancestor_parent_frame(b, a, x, y, fuel);
            }
            after.map_fits();
            ledger_nodes(b, holdings, top);
            assert forall|node: NodeKey| #[trigger] a.contains_key(node) implies ledger_node(a, rest, top, node) by {
                assert(ledger_node(b, holdings, top, node));
                held_remove(b, holdings, at, node);
                held_same(b, a, rest, node);
            }
            ledger_nodes(a, rest, top);
            assert forall|i: int| 0 <= i < rest.len() implies a.contains_key(#[trigger] rest[i].0) by {
                if i < at {
                    assert(rest[i] == holdings[i]);
                } else {
                    assert(rest[i] == holdings[i + 1]);
                }
            }
        }

        /// Giving back bytes against a node that has retired changes
        /// nothing, and keeps the ledger as it was.
        pub(in crate::world) proof fn stale_release_tracks(
            before: Self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId,
            id: BudgetId, bytes: usize,
        )
            requires before.tracks(holdings, root), !before.node_map().contains_key(id.identity()),
                before.released(after, id, bytes), after.valid_tree(),
            ensures after.tracks(holdings, root),
        {
            let b = before.node_map();
            let a = after.node_map();
            assert forall|node: NodeKey| b.contains_key(node) implies
                !ancestor(b, id.identity(), node, b.dom().len()) by {}
            assert(a =~= b);
        }

        /// A node counts at least what each node under it counts. This is
        /// the condition `retire` requires.
        pub(in crate::world) proof fn tracks_retirable(&self, holdings: Seq<(NodeKey, nat)>, root: BudgetId, id: BudgetId)
            requires self.tracks(holdings, root),
            ensures self.retirable(id),
        {
            self.lookup_map(id);
            let nodes = self.node_map();
            tree_parented(*self);
            if nodes.contains_key(id.identity()) {
                assert forall|above: NodeKey| nodes.contains_key(above)
                    && ancestor(nodes, id.identity(), above, nodes.dom().len())
                    implies nodes[id.identity()].used <= nodes[above].used by {
                    held_monotone(nodes, holdings, id.identity(), above);
                }
            }
        }

        /// Retiring a node other than the root keeps the ledger, with the
        /// holdings of the nodes it took out dropped: every node above the
        /// retired one gave back exactly what they held.
        pub(in crate::world) proof fn retire_tracks(
            before: Self, after: Self, holdings: Seq<(NodeKey, nat)>, root: BudgetId, id: BudgetId,
        )
            requires before.tracks(holdings, root), id.identity() != root.identity(),
                retired_tree(before.node_map(), after.node_map(), id.identity()),
                after.valid_tree(),
            ensures after.tracks(kept(after.node_map(), holdings), root),
        {
            let b = before.node_map();
            let a = after.node_map();
            let r = id.identity();
            let nb = b.dom().len();
            let left = kept(a, holdings);
            let top = root.identity();
            tree_parented(before);
            tree_parented(after);
            ledger_nodes(b, holdings, top);
            assert(a.dom().subset_of(b.dom()));
            vstd::set_lib::lemma_len_subset(a.dom(), b.dom());
            // The root stays: it lies under nothing but itself.
            assert(!ancestor(b, top, r, nb));
            assert(a.contains_key(top));
            assert forall|key: NodeKey| a.contains_key(key) implies
                b.contains_key(key) && !ancestor(b, key, r, nb) && a[key].parent == b[key].parent by {}
            assert forall|x: NodeKey, y: NodeKey| a.contains_key(x) implies
                ancestor(a, x, y, a.dom().len()) == ancestor(b, x, y, nb) by {
                retire_frame(b, a, r, x, y, nb);
                saturated(a, x, y, nb);
            }
            after.map_fits();
            assert forall|node: NodeKey| #[trigger] a.contains_key(node) implies ledger_node(a, left, top, node) by {
                assert(ledger_node(b, holdings, top, node));
                held_kept(b, a, holdings, r, node);
                if ancestor(b, r, node, nb) {
                    super::ancestor_live_above(b, r, node, nb);
                    assert(b.contains_key(r));
                    assert(ledger_node(b, holdings, top, r));
                }
            }
            ledger_nodes(a, left, top);
            kept_live(a, holdings);
        }

        /// The tree's counts, read through the map, are within their limits.
        pub(in crate::world) proof fn map_fits(&self)
            requires self.storage_valid(), self.counts_fit(),
            ensures forall|key: NodeKey| self.node_map().contains_key(key) ==> within_limit(self.node_map()[key]),
        {
            self.map_counts_fit();
        }
    }

    /// A valid tree's map has live parents and no cycle.
    pub(super) proof fn tree_parented(tree: Budgets)
        requires tree.valid_tree(),
        ensures parented(tree.node_map()),
    {
        let nodes = tree.node_map();
        assert forall|id: NodeKey| #[trigger] nodes.contains_key(id) && nodes[id].parent.is_some() implies
            nodes.contains_key(nodes[id].parent.unwrap().identity())
            && !ancestor(nodes, nodes[id].parent.unwrap().identity(), id, nodes.dom().len()) by {}
    }

    /// Past as many steps as there are nodes, more steps find nothing new.
    pub(super) proof fn saturated(nodes: Map<NodeKey, Node>, x: NodeKey, y: NodeKey, fuel: nat)
        requires parented(nodes), nodes.dom().len() <= fuel,
        ensures ancestor(nodes, x, y, fuel) == ancestor(nodes, x, y, nodes.dom().len()),
    {
        Budgets::ancestor_saturated(nodes, x, y, fuel);
    }

    /// Above is transitive, with the steps added.
    pub(super) proof fn ancestor_trans(nodes: Map<NodeKey, Node>, x: NodeKey, y: NodeKey, z: NodeKey, first: nat, second: nat)
        requires ancestor(nodes, x, y, first), ancestor(nodes, y, z, second),
        ensures ancestor(nodes, x, z, first + second),
        decreases first,
    {
        if x == y {
            Budgets::ancestor_monotone(nodes, y, z, second, first + second);
        } else {
            let up = nodes[x].parent.unwrap().identity();
            ancestor_trans(nodes, up, y, z, (first - 1) as nat, second);
        }
    }

    /// Two nodes above one node lie one above the other: a node's parents
    /// form one line.
    pub(super) proof fn ancestor_line(nodes: Map<NodeKey, Node>, x: NodeKey, y: NodeKey, z: NodeKey, first: nat, second: nat)
        requires ancestor(nodes, x, y, first), ancestor(nodes, x, z, second),
        ensures ancestor(nodes, y, z, second) || ancestor(nodes, z, y, first),
        decreases first,
    {
        if x != y && x != z {
            let up = nodes[x].parent.unwrap().identity();
            ancestor_line(nodes, up, y, z, (first - 1) as nat, (second - 1) as nat);
            Budgets::ancestor_monotone(nodes, y, z, (second - 1) as nat, second);
            Budgets::ancestor_monotone(nodes, z, y, (first - 1) as nat, first);
        }
    }

    /// Adding a node that no parent names leaves every walk from an old
    /// node as it was.
    pub(super) proof fn add_frame(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, k: NodeKey, x: NodeKey, y: NodeKey, fuel: nat)
        requires parented(before), !before.contains_key(k), before.contains_key(x),
            after.dom() == before.dom().insert(k),
            forall|key: NodeKey| before.contains_key(key) ==> after[key] == before[key],
        ensures ancestor(after, x, y, fuel) == ancestor(before, x, y, fuel),
        decreases fuel,
    {
        assert(after.contains_key(x));
        if x != y && fuel > 0 && before[x].parent.is_some() {
            add_frame(before, after, k, before[x].parent.unwrap().identity(), y, (fuel - 1) as nat);
        }
    }

    /// Retiring a subtree leaves every walk from a node outside it as it
    /// was: a walk from outside never enters it.
    pub(super) proof fn retire_frame(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, r: NodeKey, x: NodeKey, y: NodeKey, fuel: nat)
        requires parented(before), retired_tree(before, after, r), after.contains_key(x),
        ensures ancestor(after, x, y, fuel) == ancestor(before, x, y, fuel),
        decreases fuel,
    {
        let nb = before.dom().len();
        assert(before.contains_key(x) && !ancestor(before, x, r, nb));
        assert(after[x].parent == before[x].parent);
        if x != y && fuel > 0 && before[x].parent.is_some() {
            let up = before[x].parent.unwrap().identity();
            assert(before.contains_key(up));
            if ancestor(before, up, r, nb) {
                assert(x != r);
                assert(ancestor(before, x, r, nb + 1));
                saturated(before, x, r, nb + 1);
            }
            assert(after.contains_key(up));
            retire_frame(before, after, r, up, y, (fuel - 1) as nat);
        }
    }

    /// A holding taken out with the retired subtree lies under a surviving
    /// node exactly when the retired node does.
    pub(super) proof fn removed_share(nodes: Map<NodeKey, Node>, r: NodeKey, x: NodeKey, at: NodeKey)
        requires parented(nodes), ancestor(nodes, x, r, nodes.dom().len()), nodes.contains_key(at),
            !ancestor(nodes, at, r, nodes.dom().len()),
        ensures ancestor(nodes, x, at, nodes.dom().len()) == ancestor(nodes, r, at, nodes.dom().len()),
    {
        let n = nodes.dom().len();
        if ancestor(nodes, r, at, n) {
            ancestor_trans(nodes, x, r, at, n, n);
            saturated(nodes, x, at, n + n);
        }
        if ancestor(nodes, x, at, n) {
            ancestor_line(nodes, x, r, at, n, n);
        }
    }

    /// The share of the last holding is added to the rest.
    pub(super) proof fn held_push(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, holding: (NodeKey, nat), id: NodeKey)
        ensures held_under(nodes, holdings.push(holding), id) == held_under(nodes, holdings, id) + share(nodes, holding, id),
    {
        assert(holdings.push(holding).drop_last() =~= holdings);
    }

    /// Any one holding's share is part of the count.
    pub(super) proof fn held_remove(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, at: int, id: NodeKey)
        requires 0 <= at < holdings.len(),
        ensures held_under(nodes, holdings, id) == held_under(nodes, holdings.remove(at), id) + share(nodes, holdings[at], id),
        decreases holdings.len(),
    {
        let rest = holdings.drop_last();
        if at == holdings.len() - 1 {
            assert(holdings.remove(at) =~= rest);
        } else {
            held_remove(nodes, rest, at, id);
            assert(rest[at] == holdings[at]);
            assert(holdings.remove(at) =~= rest.remove(at).push(holdings.last()));
            held_push(nodes, rest.remove(at), holdings.last(), id);
        }
    }

    /// Counts over two trees agree when every holding's share does.
    pub(super) proof fn held_same(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, id: NodeKey)
        requires forall|i: int| 0 <= i < holdings.len() ==>
            ancestor(before, #[trigger] holdings[i].0, id, before.dom().len())
                == ancestor(after, holdings[i].0, id, after.dom().len()),
        ensures held_under(before, holdings, id) == held_under(after, holdings, id),
        decreases holdings.len(),
    {
        if holdings.len() > 0 {
            let rest = holdings.drop_last();
            assert forall|i: int| 0 <= i < rest.len() implies
                ancestor(before, #[trigger] rest[i].0, id, before.dom().len())
                    == ancestor(after, rest[i].0, id, after.dom().len()) by {
                assert(rest[i] == holdings[i]);
            }
            held_same(before, after, rest, id);
            assert(holdings[holdings.len() - 1] == holdings.last());
        }
    }

    /// Nothing is held under a node that no holding lies under.
    pub(super) proof fn held_none(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, id: NodeKey)
        requires forall|i: int| 0 <= i < holdings.len() ==>
            !ancestor(nodes, #[trigger] holdings[i].0, id, nodes.dom().len()),
        ensures held_under(nodes, holdings, id) == 0,
        decreases holdings.len(),
    {
        if holdings.len() > 0 {
            let rest = holdings.drop_last();
            assert forall|i: int| 0 <= i < rest.len() implies
                !ancestor(nodes, #[trigger] rest[i].0, id, nodes.dom().len()) by {
                assert(rest[i] == holdings[i]);
            }
            held_none(nodes, rest, id);
            assert(holdings[holdings.len() - 1] == holdings.last());
        }
    }

    /// A node counts at least what a node under it counts.
    pub(super) proof fn held_monotone(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, below: NodeKey, above: NodeKey)
        requires parented(nodes), ancestor(nodes, below, above, nodes.dom().len()),
        ensures held_under(nodes, holdings, below) <= held_under(nodes, holdings, above),
        decreases holdings.len(),
    {
        if holdings.len() > 0 {
            let n = nodes.dom().len();
            let last = holdings.last();
            held_monotone(nodes, holdings.drop_last(), below, above);
            if ancestor(nodes, last.0, below, n) {
                ancestor_trans(nodes, last.0, below, above, n, n);
                saturated(nodes, last.0, above, n + n);
            }
        }
    }

    /// After a retirement, a surviving node counts what it counted before,
    /// less what the retired node counted if it lay above it.
    pub(super) proof fn held_kept(before: Map<NodeKey, Node>, after: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>, r: NodeKey, at: NodeKey)
        requires parented(before), parented(after), retired_tree(before, after, r), after.contains_key(at),
            after.dom().len() <= before.dom().len(),
            forall|i: int| 0 <= i < holdings.len() ==> before.contains_key(#[trigger] holdings[i].0),
        ensures held_under(after, kept(after, holdings), at) as int
            == held_under(before, holdings, at) as int
                - if ancestor(before, r, at, before.dom().len()) { held_under(before, holdings, r) as int } else { 0 },
        decreases holdings.len(),
    {
        if holdings.len() > 0 {
            let nb = before.dom().len();
            let rest = holdings.drop_last();
            let last = holdings.last();
            assert forall|i: int| 0 <= i < rest.len() implies before.contains_key(#[trigger] rest[i].0) by {
                assert(rest[i] == holdings[i]);
            }
            assert(holdings[holdings.len() - 1] == last);
            held_kept(before, after, rest, r, at);
            assert(before.contains_key(at) && !ancestor(before, at, r, nb));
            if after.contains_key(last.0) {
                held_push(after, kept(after, rest), last, at);
                retire_frame(before, after, r, last.0, at, nb);
                saturated(after, last.0, at, nb);
            } else {
                removed_share(before, r, last.0, at);
            }
        }
    }

    /// The holdings kept are holdings of live nodes.
    pub(super) proof fn kept_live(nodes: Map<NodeKey, Node>, holdings: Seq<(NodeKey, nat)>)
        ensures forall|i: int| 0 <= i < kept(nodes, holdings).len() ==>
            nodes.contains_key(#[trigger] kept(nodes, holdings)[i].0),
        decreases holdings.len(),
    {
        if holdings.len() > 0 {
            kept_live(nodes, holdings.drop_last());
            let rest = kept(nodes, holdings.drop_last());
            if nodes.contains_key(holdings.last().0) {
                assert forall|i: int| 0 <= i < rest.push(holdings.last()).len() implies
                    nodes.contains_key(#[trigger] rest.push(holdings.last())[i].0) by {
                    if i < rest.len() {
                        assert(rest.push(holdings.last())[i] == rest[i]);
                    }
                }
            }
        }
    }

    /// The holdings a map holds, each value once, in the order `choose`
    /// takes them out. A world keeps its holdings in maps, by the place
    /// that holds each one; this is their order for the ledger.
    pub(in crate::world) open(super) spec fn listed<K>(holdings: Map<K, (NodeKey, nat)>) -> Seq<(NodeKey, nat)>
        decreases holdings.dom().len(),
    {
        let key = holdings.dom().choose();
        if holdings.dom().contains(key) {
            listed(holdings.remove(key)).push(holdings[key])
        } else {
            Seq::empty()
        }
    }

    /// A map with nothing in it lists no holding.
    pub(in crate::world) proof fn nothing_listed<K>()
        ensures listed(Map::<K, (NodeKey, nat)>::empty()) == Seq::<(NodeKey, nat)>::empty(),
    {
        let empty = Map::<K, (NodeKey, nat)>::empty();
        assert(!empty.dom().contains(empty.dom().choose()));
    }

    /// A set with a length holds an element, which `choose` gives.
    pub(super) proof fn chosen<K>(keys: Set<K>)
        requires keys.len() > 0,
        ensures keys.contains(keys.choose()), keys.remove(keys.choose()).len() + 1 == keys.len(),
    {
        if !keys.contains(keys.choose()) {
            assert forall|key: K| !keys.contains(key) by {}
            assert(keys =~= Set::<K>::empty());
        }
    }

    /// A map's holdings count, under any node, its holding at `key` and
    /// the rest's.
    pub(in crate::world) proof fn listed_without<K>(nodes: Map<NodeKey, Node>, holdings: Map<K, (NodeKey, nat)>, key: K, id: NodeKey)
        requires holdings.dom().contains(key),
        ensures held_under(nodes, listed(holdings), id)
            == held_under(nodes, listed(holdings.remove(key)), id) + share(nodes, holdings[key], id),
        decreases holdings.dom().len(),
    {
        let keys = holdings.dom();
        assert(keys.len() > 0) by {
            if keys.len() == 0 {
                assert(keys =~= Set::<K>::empty());
            }
        }
        chosen(keys);
        let first = keys.choose();
        let rest = holdings.remove(first);
        assert(rest.dom() =~= keys.remove(first));
        held_push(nodes, listed(rest), holdings[first], id);
        if first != key {
            listed_without(nodes, rest, key, id);
            let other = holdings.remove(key);
            assert(other.dom() =~= keys.remove(key));
            assert(keys.remove(key).len() + 1 == keys.len());
            assert(other.remove(first) =~= rest.remove(key));
            listed_without(nodes, other, first, id);
        }
    }

    /// Two maps of holdings that agree but at `key` count, under any node,
    /// the same apart from what each holds at `key`.
    pub(in crate::world) proof fn listed_apart<K>(
        nodes: Map<NodeKey, Node>, before: Map<K, (NodeKey, nat)>, after: Map<K, (NodeKey, nat)>, key: K, id: NodeKey,
    )
        requires before.remove(key) == after.remove(key),
        ensures held_under(nodes, listed(before), id)
                + (if after.dom().contains(key) { share(nodes, after[key], id) } else { 0 })
            == held_under(nodes, listed(after), id)
                + (if before.dom().contains(key) { share(nodes, before[key], id) } else { 0 }),
    {
        if before.dom().contains(key) {
            listed_without(nodes, before, key, id);
        } else {
            assert(before.remove(key) =~= before);
        }
        if after.dom().contains(key) {
            listed_without(nodes, after, key, id);
        } else {
            assert(after.remove(key) =~= after);
        }
    }

    /// Each holding a map holds names a node the ledger's list names.
    pub(in crate::world) proof fn listed_names<K>(holdings: Map<K, (NodeKey, nat)>, live: Map<NodeKey, Node>, key: K)
        requires holdings.dom().contains(key),
            forall|i: int| 0 <= i < listed(holdings).len() ==> live.contains_key(#[trigger] listed(holdings)[i].0),
        ensures live.contains_key(holdings[key].0),
    {
        listed_covers(holdings, key);
        let i = choose|i: int| 0 <= i < listed(holdings).len() && listed(holdings)[i] == holdings[key];
        assert(live.contains_key(listed(holdings)[i].0));
    }

    impl Budgets {
        /// Folding one held charge into another on its node keeps the
        /// ledger: the two count together what the one now counts.
        pub(in crate::world) proof fn absorb_tracks(
            before: Self, after: Self, into: Charge, from: Charge, grown: Charge,
            rest: Seq<(NodeKey, nat)>, root: BudgetId,
        )
            requires before.tracks(listed(before.charge_holdings()) + rest, root),
                before.charges_kept(), before.absorbed(after, into, from, grown),
            ensures after.tracks(listed(after.charge_holdings()) + rest, root),
                after.unchanged_but_charges(before),
        {
            let nodes = before.node_map();
            let (old, new) = (before.charge_holdings(), after.charge_holdings());
            let (at, gone) = (Self::place_of(into), Self::place_of(from));
            let node = into.node.identity();
            let between = old.remove(gone);
            before.charges.arena().values_facts(into.held);
            before.charges.arena().values_facts(from.held);
            assert(old[gone] == (node, from.bytes as nat));
            assert(old[at] == (node, into.bytes as nat));
            assert(new =~= between.insert(at, (node, (into.bytes + from.bytes) as nat)));
            assert(between.remove(at) =~= new.remove(at));
            let first = listed(old) + rest;
            let second = listed(new) + rest;
            assert forall|id: NodeKey| held_under(nodes, second, id) == held_under(nodes, first, id) by {
                listed_without(nodes, old, gone, id);
                listed_apart(nodes, between, new, at, id);
                held_joined(nodes, listed(old), rest, id);
                held_joined(nodes, listed(new), rest, id);
            }
            assert forall|i: int| 0 <= i < first.len() implies nodes.contains_key(#[trigger] first[i].0) by {}
            assert forall|i: int| 0 <= i < listed(old).len() implies nodes.contains_key(#[trigger] listed(old)[i].0) by {
                assert(first[i] == listed(old)[i]);
            }
            listed_names(old, nodes, at);
            assert forall|key: (usize, u32)| #[trigger] new.dom().contains(key) implies nodes.contains_key(new[key].0) by {
                if key != at {
                    assert(old.dom().contains(key) && old[key] == new[key]);
                    listed_names(old, nodes, key);
                }
            }
            listed_live(new, nodes);
            assert forall|i: int| 0 <= i < second.len() implies nodes.contains_key(#[trigger] second[i].0) by {
                if i >= listed(new).len() {
                    assert(second[i] == rest[i - listed(new).len()]);
                    assert(first[listed(old).len() + (i - listed(new).len())] == rest[i - listed(new).len()]);
                } else {
                    assert(second[i] == listed(new)[i]);
                }
            }
            before.tracks_alike(first, second, root);
            Self::nodes_alike(before, after);
        }

        /// The ledger with one held charge's holding listed last.
        proof fn held_last(
            &self, held: Map<(usize, u32), (NodeKey, nat)>, key: (usize, u32), rest: Seq<(NodeKey, nat)>, root: BudgetId,
        )
            requires self.tracks(listed(held) + rest, root), held.contains_key(key),
            ensures self.tracks((listed(held.remove(key)) + rest).push(held[key]), root),
        {
            let nodes = self.node_map();
            let first = listed(held) + rest;
            let others = listed(held.remove(key)) + rest;
            let moved = others.push(held[key]);
            assert forall|id: NodeKey| held_under(nodes, moved, id) == held_under(nodes, first, id) by {
                listed_without(nodes, held, key, id);
                held_joined(nodes, listed(held), rest, id);
                held_joined(nodes, listed(held.remove(key)), rest, id);
                held_push(nodes, others, held[key], id);
            }
            assert forall|i: int| 0 <= i < listed(held).len() implies nodes.contains_key(#[trigger] listed(held)[i].0) by {
                assert(first[i] == listed(held)[i]);
            }
            listed_names(held, nodes, key);
            assert forall|other: (usize, u32)| #[trigger] held.remove(key).dom().contains(other)
                implies nodes.contains_key(held.remove(key)[other].0) by {
                listed_names(held, nodes, other);
            }
            listed_live(held.remove(key), nodes);
            assert forall|i: int| 0 <= i < moved.len() implies nodes.contains_key(#[trigger] moved[i].0) by {
                let kept = listed(held.remove(key)).len();
                if i < kept {
                    assert(moved[i] == listed(held.remove(key))[i]);
                } else if i < others.len() {
                    assert(moved[i] == rest[i - kept]);
                    assert(first[listed(held).len() + (i - kept)] == rest[i - kept]);
                }
            }
            self.tracks_alike(first, moved, root);
        }

        /// A new held charge, counted against its node and every node
        /// above it, keeps the ledger.
        pub(in crate::world) proof fn charge_held_tracks(
            before: Self, after: Self, charge: Charge, rest: Seq<(NodeKey, nat)>, root: BudgetId,
        )
            requires before.tracks(listed(before.charge_holdings()) + rest, root),
                before.charged(after, charge.node_of(), charge.bytes_of()), after.valid_tree(),
                before.held_added(after, charge), before.node_map().contains_key(charge.node_of().identity()),
            ensures after.tracks(listed(after.charge_holdings()) + rest, root),
                after.waits_kept() == before.waits_kept(),
                after.node_map().dom() == before.node_map().dom(),
        {
            let nodes = after.node_map();
            let (old, new) = (before.charge_holdings(), after.charge_holdings());
            let key = Self::place_of(charge);
            let holding = (charge.node.identity(), charge.bytes as nat);
            let first = listed(old) + rest;
            let pushed = first.push(holding);
            let second = listed(new) + rest;
            Self::charge_tracks(before, after, first, root, charge.node, charge.bytes);
            assert(old.remove(key) =~= old);
            assert(new.remove(key) =~= old);
            assert forall|id: NodeKey| held_under(nodes, second, id) == held_under(nodes, pushed, id) by {
                listed_apart(nodes, old, new, key, id);
                held_joined(nodes, listed(old), rest, id);
                held_joined(nodes, listed(new), rest, id);
                held_push(nodes, first, holding, id);
            }
            assert forall|i: int| 0 <= i < listed(old).len() implies nodes.contains_key(#[trigger] listed(old)[i].0) by {
                assert(pushed[i] == listed(old)[i]);
            }
            assert(pushed[pushed.len() - 1] == holding);
            assert forall|other: (usize, u32)| #[trigger] new.dom().contains(other) implies nodes.contains_key(new[other].0) by {
                if other != key {
                    listed_names(old, nodes, other);
                }
            }
            listed_live(new, nodes);
            assert forall|i: int| 0 <= i < second.len() implies nodes.contains_key(#[trigger] second[i].0) by {
                let listed_new = listed(new).len();
                if i < listed_new {
                    assert(second[i] == listed(new)[i]);
                } else {
                    assert(second[i] == rest[i - listed_new]);
                    assert(pushed[listed(old).len() + (i - listed_new)] == rest[i - listed_new]);
                }
            }
            after.tracks_alike(pushed, second, root);
        }

        /// A charge the tree no longer holds, or holds on a node that is
        /// there, can be given back: every node above it counts its bytes.
        pub(in crate::world) proof fn let_go_returnable(
            &self, after: Self, charge: Charge, rest: Seq<(NodeKey, nat)>, root: BudgetId,
        )
            requires self.tracks(listed(self.charge_holdings()) + rest, root), self.charges_kept(),
                self.holds(charge) ==> self.held_removed(after, charge),
                !self.holds(charge) ==> after == *self && self.lookup(charge.node_of()) is None,
            ensures after.valid_tree(), after.charge_returnable(charge),
        {
            let held = self.charge_holdings();
            if self.holds(charge) {
                let key = Self::place_of(charge);
                self.held_last(held, key, rest, root);
                let moved = (listed(held.remove(key)) + rest).push(held[key]);
                self.owned_refundable(moved, root, moved.len() - 1, charge.node, charge.bytes);
                Self::nodes_alike(*self, after);
            } else {
                self.tracks_live(listed(held) + rest, root);
                self.lookup_map(charge.node);
            }
        }

        /// Giving back a charge the tree was made to let go of keeps the
        /// ledger, without the charge's holding.
        pub(in crate::world) proof fn release_held_tracks(
            before: Self, between: Self, after: Self, charge: Charge, freed: bool,
            rest: Seq<(NodeKey, nat)>, root: BudgetId,
        )
            requires before.tracks(listed(before.charge_holdings()) + rest, root), before.charges_kept(),
                before.holds(charge) ==> before.held_removed(between, charge),
                !before.holds(charge) ==> between == before && before.lookup(charge.node_of()) is None,
                between.returned_charge(after, charge, freed), between.nodes_only(after), after.valid_tree(),
            ensures after.tracks(listed(after.charge_holdings()) + rest, root),
                after.waits_kept() == before.waits_kept(),
                after.node_map().dom() == before.node_map().dom(),
                forall|other: Charge| after.holds(other) == between.holds(other),
                after.charges_kept() == between.charges_kept(),
        {
            let held = before.charge_holdings();
            Self::nodes_alike(before, between);
            if before.holds(charge) {
                let key = Self::place_of(charge);
                before.held_last(held, key, rest, root);
                let moved = (listed(held.remove(key)) + rest).push(held[key]);
                Self::release_tracks(between, after, moved, root, moved.len() - 1, charge.node, charge.bytes);
                assert(moved.remove(moved.len() - 1) =~= listed(held.remove(key)) + rest);
            } else {
                before.tracks_live(listed(held) + rest, root);
                before.lookup_map(charge.node);
                Self::stale_release_tracks(between, after, listed(held) + rest, root, charge.node, charge.bytes);
            }
        }

        /// Everything but the held charges is as in `before`.
        pub(in crate::world) open(super) spec fn unchanged_but_charges(&self, before: Self) -> bool {
            *self == (Budgets { charges: self.charges, ..before })
        }

        /// A tree that differs only in its held charges has the nodes and
        /// the waits it had.
        pub(in crate::world) proof fn charges_alone(&self, before: Self)
            requires self.unchanged_but_charges(before),
            ensures before.unchanged(*self), self.waits_kept() == before.waits_kept(),
                self.valid_tree() == before.valid_tree(), self.node_map() == before.node_map(),
        {
            Self::nodes_alike(before, *self);
        }
    }

    /// Each holding a map holds is listed.
    pub(in crate::world) proof fn listed_covers<K>(holdings: Map<K, (NodeKey, nat)>, key: K)
        requires holdings.dom().contains(key),
        ensures exists|i: int| 0 <= i < listed(holdings).len() && listed(holdings)[i] == holdings[key],
        decreases holdings.dom().len(),
    {
        let keys = holdings.dom();
        assert(keys.len() > 0) by {
            if keys.len() == 0 {
                assert(keys =~= Set::<K>::empty());
            }
        }
        chosen(keys);
        let first = keys.choose();
        let rest = holdings.remove(first);
        assert(rest.dom() =~= keys.remove(first));
        let all = listed(holdings);
        assert(all == listed(rest).push(holdings[first]));
        if first == key {
            assert(all[all.len() - 1] == holdings[key]);
        } else {
            listed_covers(rest, key);
            let i = choose|i: int| 0 <= i < listed(rest).len() && listed(rest)[i] == rest[key];
            assert(all[i] == listed(rest)[i]);
        }
    }

    /// A map that gains a holding of nothing, at a key it did not have,
    /// counts what it counted under every node, and names only live nodes
    /// if it did and the new holding's node is live.
    pub(in crate::world) proof fn listed_nothing_added<K>(
        nodes: Map<NodeKey, Node>, holdings: Map<K, (NodeKey, nat)>, key: K, node: NodeKey,
    )
        requires !holdings.dom().contains(key),
        ensures
            forall|id: NodeKey| held_under(nodes, listed(holdings.insert(key, (node, 0))), id)
                == #[trigger] held_under(nodes, listed(holdings), id),
            (forall|i: int| 0 <= i < listed(holdings).len() ==> nodes.contains_key(#[trigger] listed(holdings)[i].0))
                && nodes.contains_key(node)
                ==> forall|i: int| 0 <= i < listed(holdings.insert(key, (node, 0))).len()
                    ==> nodes.contains_key(#[trigger] listed(holdings.insert(key, (node, 0)))[i].0),
    {
        let more = holdings.insert(key, (node, 0));
        assert(more.remove(key) =~= holdings);
        assert forall|id: NodeKey| held_under(nodes, listed(more), id)
            == #[trigger] held_under(nodes, listed(holdings), id) by {
            listed_without(nodes, more, key, id);
        }
        if (forall|i: int| 0 <= i < listed(holdings).len() ==> nodes.contains_key(#[trigger] listed(holdings)[i].0))
            && nodes.contains_key(node) {
            assert forall|other: K| #[trigger] more.dom().contains(other) implies nodes.contains_key(more[other].0) by {
                if other != key {
                    listed_covers(holdings, other);
                    let i = choose|i: int| 0 <= i < listed(holdings).len() && listed(holdings)[i] == holdings[other];
                    assert(nodes.contains_key(listed(holdings)[i].0));
                }
            }
            listed_live(more, nodes);
        }
    }

    /// A map's holdings name only nodes its values name.
    pub(in crate::world) proof fn listed_live<K>(holdings: Map<K, (NodeKey, nat)>, live: Map<NodeKey, Node>)
        requires forall|key: K| #[trigger] holdings.dom().contains(key) ==> live.contains_key(holdings[key].0),
        ensures forall|i: int| 0 <= i < listed(holdings).len() ==> live.contains_key(#[trigger] listed(holdings)[i].0),
        decreases holdings.dom().len(),
    {
        if holdings.dom().contains(holdings.dom().choose()) {
            let first = holdings.dom().choose();
            let rest = holdings.remove(first);
            assert(rest.dom() =~= holdings.dom().remove(first));
            listed_live(rest, live);
            assert forall|i: int| 0 <= i < listed(holdings).len() implies live.contains_key(#[trigger] listed(holdings)[i].0) by {
                if i < listed(rest).len() {
                    assert(listed(holdings)[i] == listed(rest)[i]);
                }
            }
        }
    }

    /// Two runs of holdings put one after the other count what each does.
    pub(in crate::world) proof fn held_joined(nodes: Map<NodeKey, Node>, first: Seq<(NodeKey, nat)>, second: Seq<(NodeKey, nat)>, id: NodeKey)
        ensures held_under(nodes, first + second, id) == held_under(nodes, first, id) + held_under(nodes, second, id),
        decreases second.len(),
    {
        if second.len() == 0 {
            assert(first + second =~= first);
        } else {
            assert((first + second).drop_last() =~= first + second.drop_last());
            assert((first + second).last() == second.last());
            held_joined(nodes, first, second.drop_last(), id);
        }
    }

    impl Budgets {
        /// Holdings that count what the ledger's holdings count under every
        /// node, and name only live nodes, keep the ledger too.
        pub(in crate::world) proof fn tracks_alike(&self, first: Seq<(NodeKey, nat)>, second: Seq<(NodeKey, nat)>, root: BudgetId)
            requires self.tracks(first, root),
                forall|id: NodeKey| held_under(self.node_map(), second, id) == held_under(self.node_map(), first, id),
                forall|i: int| 0 <= i < second.len() ==> self.node_map().contains_key(#[trigger] second[i].0),
            ensures self.tracks(second, root),
        {
            let nodes = self.node_map();
            let top = root.identity();
            ledger_nodes(nodes, first, top);
            assert forall|id: NodeKey| #[trigger] nodes.contains_key(id) implies ledger_node(nodes, second, top, id) by {
                assert(ledger_node(nodes, first, top, id));
                assert(held_under(nodes, second, id) == held_under(nodes, first, id));
            }
            ledger_nodes(nodes, second, top);
        }
    }

    /// Two maps of holdings that agree but at `key`, where both hold
    /// against one node and `big` holds `more` bytes more, count the same
    /// under any node once the smaller is given a holding of `more`.
    pub(in crate::world) proof fn recounted<K>(
        nodes: Map<NodeKey, Node>, pre: Seq<(NodeKey, nat)>, big: Map<K, (NodeKey, nat)>,
        small: Map<K, (NodeKey, nat)>, post: Seq<(NodeKey, nat)>, key: K, more: nat, id: NodeKey,
    )
        requires big.dom().contains(key), small.dom().contains(key), big.remove(key) == small.remove(key),
            big[key] == (small[key].0, small[key].1 + more),
        ensures held_under(nodes, pre + listed(big) + post, id)
            == held_under(nodes, (pre + listed(small) + post).push((small[key].0, more)), id),
    {
        listed_apart(nodes, big, small, key, id);
        held_joined(nodes, pre, listed(big), id);
        held_joined(nodes, pre + listed(big), post, id);
        held_joined(nodes, pre, listed(small), id);
        held_joined(nodes, pre + listed(small), post, id);
        held_push(nodes, pre + listed(small) + post, (small[key].0, more), id);
    }

    /// If every holding of a list around one map names a live node, so
    /// does every holding of the list around a map that names the same
    /// nodes.
    pub(in crate::world) proof fn recounted_live<K>(
        nodes: Map<NodeKey, Node>, pre: Seq<(NodeKey, nat)>, first: Map<K, (NodeKey, nat)>,
        second: Map<K, (NodeKey, nat)>, post: Seq<(NodeKey, nat)>,
    )
        requires first.dom() == second.dom(),
            forall|key: K| #[trigger] first.dom().contains(key) ==> first[key].0 == second[key].0,
            forall|i: int| 0 <= i < (pre + listed(first) + post).len() ==>
                nodes.contains_key(#[trigger] (pre + listed(first) + post)[i].0),
        ensures forall|i: int| 0 <= i < (pre + listed(second) + post).len() ==>
                nodes.contains_key(#[trigger] (pre + listed(second) + post)[i].0),
            forall|key: K| #[trigger] second.dom().contains(key) ==> nodes.contains_key(second[key].0),
    {
        let was = pre + listed(first) + post;
        let now = pre + listed(second) + post;
        assert forall|i: int| 0 <= i < listed(first).len() implies
            nodes.contains_key(#[trigger] listed(first)[i].0) by {
            assert(listed(first)[i] == was[pre.len() + i]);
        }
        assert forall|key: K| #[trigger] second.dom().contains(key) implies nodes.contains_key(second[key].0) by {
            listed_names(first, nodes, key);
        }
        listed_live(second, nodes);
        assert forall|i: int| 0 <= i < now.len() implies nodes.contains_key(#[trigger] now[i].0) by {
            if i < pre.len() {
                assert(now[i] == was[i]);
            } else if i < pre.len() + listed(second).len() {
                assert(now[i] == listed(second)[i - pre.len()]);
            } else {
                assert(now[i] == post[i - pre.len() - listed(second).len()]);
                assert(was[i - listed(second).len() + listed(first).len()] == post[i - pre.len() - listed(second).len()]);
            }
        }
    }

    impl Budgets {
        /// Part of what a map's holding counts can be given back: every
        /// node above its node counts at least that much.
        pub(in crate::world) proof fn held_refundable<K>(
            &self, pre: Seq<(NodeKey, nat)>, held: Map<K, (NodeKey, nat)>, post: Seq<(NodeKey, nat)>,
            root: BudgetId, key: K, id: BudgetId, bytes: usize,
        )
            requires self.tracks(pre + listed(held) + post, root), held.dom().contains(key),
                held[key].0 == id.identity(), bytes <= held[key].1,
            ensures self.refundable(id, bytes),
        {
            let nodes = self.node_map();
            let less = held.insert(key, (id.identity(), (held[key].1 - bytes) as nat));
            let split = (pre + listed(less) + post).push((id.identity(), bytes as nat));
            assert(held.remove(key) =~= less.remove(key));
            assert forall|at: NodeKey| held_under(nodes, split, at)
                == held_under(nodes, pre + listed(held) + post, at) by {
                recounted(nodes, pre, held, less, post, key, bytes as nat, at);
            }
            recounted_live(nodes, pre, held, less, post);
            assert(less.dom().contains(key));
            assert forall|i: int| 0 <= i < split.len() implies nodes.contains_key(#[trigger] split[i].0) by {
                if i < split.len() - 1 {
                    assert(split[i] == (pre + listed(less) + post)[i]);
                }
            }
            self.tracks_alike(pre + listed(held) + post, split, root);
            self.owned_refundable(split, root, split.len() - 1, id, bytes);
        }

        /// Bytes counted at a live node that counts `held` already fit a
        /// count beside them.
        pub(in crate::world) proof fn counted_fits(before: Self, after: Self, id: BudgetId, held: usize, bytes: usize)
            requires before.refundable(id, held), before.charged(after, id, bytes),
                before.node_map().contains_key(id.identity()),
            ensures held + bytes <= usize::MAX,
        {
            let nodes = before.node_map();
            assert(ancestor(nodes, id.identity(), id.identity(), nodes.dom().len()));
        }

        /// Bytes a map's holding no longer counts, given back along its
        /// node's line, keep the ledger with the holding that much less.
        pub(in crate::world) proof fn uncount_tracks<K>(
            before: Self, after: Self, pre: Seq<(NodeKey, nat)>, big: Map<K, (NodeKey, nat)>,
            small: Map<K, (NodeKey, nat)>, post: Seq<(NodeKey, nat)>, root: BudgetId, key: K, id: BudgetId,
            bytes: usize,
        )
            requires before.tracks(pre + listed(big) + post, root),
                big.dom().contains(key), big.dom() == small.dom(),
                forall|other: K| #[trigger] big.dom().contains(other) && other != key ==> big[other] == small[other],
                small[key].0 == id.identity(), big[key] == (id.identity(), small[key].1 + bytes as nat),
                before.released(after, id, bytes), after.valid_tree(),
            ensures after.tracks(pre + listed(small) + post, root),
                after.node_map().dom() == before.node_map().dom(),
        {
            let nodes = before.node_map();
            let rest = pre + listed(small) + post;
            let split = rest.push((id.identity(), bytes as nat));
            assert(big.remove(key) =~= small.remove(key));
            assert forall|at: NodeKey| held_under(nodes, split, at)
                == held_under(nodes, pre + listed(big) + post, at) by {
                recounted(nodes, pre, big, small, post, key, bytes as nat, at);
            }
            recounted_live(nodes, pre, big, small, post);
            assert forall|i: int| 0 <= i < split.len() implies nodes.contains_key(#[trigger] split[i].0) by {
                if i < split.len() - 1 {
                    assert(split[i] == rest[i]);
                }
            }
            before.tracks_alike(pre + listed(big) + post, split, root);
            Self::release_tracks(before, after, split, root, split.len() - 1, id, bytes);
            assert(split.remove(split.len() - 1) =~= rest);
        }

        /// Bytes a map's holding counts anew, counted along its live
        /// node's line, keep the ledger with the holding that much more.
        pub(in crate::world) proof fn count_tracks<K>(
            before: Self, after: Self, pre: Seq<(NodeKey, nat)>, small: Map<K, (NodeKey, nat)>,
            big: Map<K, (NodeKey, nat)>, post: Seq<(NodeKey, nat)>, root: BudgetId, key: K, id: BudgetId,
            bytes: usize,
        )
            requires before.tracks(pre + listed(small) + post, root),
                big.dom().contains(key), big.dom() == small.dom(),
                forall|other: K| #[trigger] big.dom().contains(other) && other != key ==> big[other] == small[other],
                small[key].0 == id.identity(), big[key] == (id.identity(), small[key].1 + bytes as nat),
                before.node_map().contains_key(id.identity()),
                before.charged(after, id, bytes), after.valid_tree(),
            ensures after.tracks(pre + listed(big) + post, root),
                after.node_map().dom() == before.node_map().dom(),
        {
            let nodes = after.node_map();
            let rest = pre + listed(small) + post;
            let split = rest.push((id.identity(), bytes as nat));
            Self::charge_tracks(before, after, rest, root, id, bytes);
            assert(big.remove(key) =~= small.remove(key));
            assert forall|at: NodeKey| held_under(nodes, pre + listed(big) + post, at)
                == held_under(nodes, split, at) by {
                recounted(nodes, pre, big, small, post, key, bytes as nat, at);
            }
            assert forall|i: int| 0 <= i < rest.len() implies nodes.contains_key(#[trigger] rest[i].0) by {
                assert(split[i] == rest[i]);
            }
            recounted_live(nodes, pre, small, big, post);
            after.tracks_alike(split, pre + listed(big) + post, root);
        }
    }
}
