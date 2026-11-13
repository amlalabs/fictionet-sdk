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
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_verify)]
pub struct BudgetId(pub(super) Id<Node>);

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
    /// The shipping identifier is opaque until its identity contract is supplied.
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::accept_recursive_types(T)]
    pub struct ArenaId<T>(fictionet_buf::Id<T>);

    /// This declares the real container type without assuming any operation.
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::accept_recursive_types(T)]
    pub struct ArenaNodes<T, const N: usize>(fictionet_buf::Arena<T, N>);

    /// Retirement uses the real sequence, with its operations still unspecified.
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::accept_recursive_types(T)]
    pub struct RetiredNodes<T, const N: usize>(fictionet_buf::Seq<T, N>);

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
        nodes: Map<BudgetId, Node>, below: BudgetId, above: BudgetId, fuel: nat,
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
            ancestor(nodes, nodes[below].parent.unwrap(), above, (fuel - 1) as nat)
        }
    }

    /// The live holdings charged to a node or any of its descendants.
    spec fn held_under(
        nodes: Map<BudgetId, Node>, holdings: vstd::seq::Seq<(BudgetId, nat)>, id: BudgetId,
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

    /// The intended invariant needs an Arena view and an owned holdings view.
    /// Neither view is supplied or assumed by this trial.
    spec fn ledger(
        nodes: Map<BudgetId, Node>, holdings: vstd::seq::Seq<(BudgetId, nat)>, root: BudgetId,
    ) -> bool {
        &&& nodes.contains_key(root)
        &&& nodes[root].parent.is_none()
        &&& forall|id: BudgetId| nodes.contains_key(id) ==> {
            &&& within_limit(nodes[id])
            &&& nodes[id].used == held_under(nodes, holdings, id)
            &&& ancestor(nodes, id, root, nodes.dom().len())
            &&& if nodes[id].parent.is_some() {
                let parent = nodes[id].parent.unwrap();
                nodes.contains_key(parent)
                    && !ancestor(nodes, parent, id, nodes.dom().len())
            } else {
                id == root
            }
        }
    }

    /// A charge changes every ancestor by exactly its bytes and no other node.
    spec fn charged_tree(
        before: Map<BudgetId, Node>, after: Map<BudgetId, Node>, id: BudgetId, bytes: usize,
    ) -> bool {
        &&& before.dom() == after.dom()
        &&& forall|at: BudgetId| before.contains_key(at) ==> {
            if ancestor(before, id, at, before.dom().len()) {
                counted(before[at], after[at], bytes)
            } else {
                before[at] == after[at]
            }
        }
    }

    /// A release returns exactly its bytes along the old ancestor chain.
    spec fn released_tree(
        before: Map<BudgetId, Node>, after: Map<BudgetId, Node>, id: BudgetId, bytes: usize,
    ) -> bool {
        &&& before.dom() == after.dom()
        &&& forall|at: BudgetId| before.contains_key(at) ==> {
            if ancestor(before, id, at, before.dom().len()) {
                returned(before[at], after[at], bytes)
            } else {
                before[at] == after[at]
            }
        }
    }

    /// Retirement removes the whole subtree and returns its old total once.
    spec fn retired_tree(
        before: Map<BudgetId, Node>, after: Map<BudgetId, Node>, id: BudgetId,
    ) -> bool {
        &&& after.dom() == before.dom().filter(
            |at: BudgetId| !ancestor(before, at, id, before.dom().len()),
        )
        &&& forall|at: BudgetId| after.contains_key(at) ==> {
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

    /// The tree with only its root, which never refuses.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
        };
        let root = budgets.add(None, usize::MAX);
        (budgets, root)
    }

    /// A new node of at most `limit` bytes, under `parent`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
        }))
    }

    /// Whether `id` names a node that has not been retired.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn contains(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some()
    }

    /// The bytes a charge to `id` may take now: the least room of `id` and
    /// every node above it. None if the node is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn room(&self, id: BudgetId) -> usize {
        let Some(mut node) = self.nodes.get(id.0) else {
            return 0;
        };
        let mut room = node.limit - node.used;
        for _ in 0..self.nodes.len() {
            let Some(parent) = node.parent.and_then(|parent| self.nodes.get(parent.0)) else {
                break;
            };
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
        ensures result.is_some() ==> records(result.unwrap(), id, bytes)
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    fn count(&mut self, id: BudgetId, bytes: usize) {
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get_mut(id.0)) else {
                break;
            };
            node.used += bytes;
            at = node.parent;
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn release(&mut self, charge: Charge) -> bool {
        self.uncount(charge.node, charge.bytes)
    }

    /// Takes `bytes` off `id` and every node above it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    fn uncount(&mut self, id: BudgetId, bytes: usize) -> bool {
        if !self.contains(id) {
            return false;
        }
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get_mut(id.0)) else {
                break;
            };
            node.used = node
                .used
                .checked_sub(bytes)
                .expect("a charge is given back once, to the world that made it");
            at = node.parent;
        }
        bytes > 0
    }

    /// Whether `id` is under `above`, and not `above` itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn is_under(&self, id: BudgetId, above: BudgetId) -> bool {
        let mut at = id;
        for _ in 0..self.nodes.len() {
            let Some(parent) = self.nodes.get(at.0).and_then(|node| node.parent) else {
                return false;
            };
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn retire(&mut self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut gone = Seq::new();
        let Some(&Node { parent, used, .. }) = self.nodes.get(id.0) else {
            return gone;
        };
        if let Some(parent) = parent {
            self.uncount(parent, used);
        }
        for (other, _) in self.nodes.iter() {
            let other = BudgetId(other);
            if other == id || self.is_under(other, id) {
                gone.push(other);
            }
        }
        for at in 0..gone.len() {
            let gone = *gone.get(at).expect("within the length");
            self.nodes.remove(gone.0);
        }
        gone
    }

    /// Counts `bytes` against the root, which always has room: the bytes
    /// a retired node paid for that something still holds.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn count_at_root(&mut self, root: BudgetId, bytes: usize) {
        debug_assert!(
            self.nodes
                .get(root.0)
                .is_some_and(|node| node.parent.is_none()),
            "only the root takes bytes without a charge"
        );
        self.count(root, bytes);
    }

    /// Takes `bytes` that something counted without a charge off `id`
    /// and every node above it: the bytes a queue counted, as the packet
    /// that held them leaves it. True if that freed room.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn uncount_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        self.uncount(id, bytes)
    }

    /// Counts `bytes` against `id` and every node above it if they fit,
    /// for a queue that keeps the count itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), vstd::prelude::verus_spec)]
    pub(super) fn count_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        if self.room(id) < bytes {
            return false;
        }
        self.count(id, bytes);
        true
    }
}
