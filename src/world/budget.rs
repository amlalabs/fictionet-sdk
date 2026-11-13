//! Budget nodes: the world's tree of byte counts, and the charges made
//! against them.

use fictionet_buf::{Arena, Audit, Fork, Id, Seq};

#[cfg(all(verus_keep_ghost, verus_budget))]
use self::verus_proofs::{records, within_limit};
#[cfg(all(verus_keep_ghost, verus_budget))]
use vstd::prelude::*;

use super::core::NODES;

/// A node in the world's tree of budgets.
///
/// A node is a limit and a count of bytes, under a parent. A charge to a
/// node counts in it and in every node above it, and fits only while each
/// of them has room for it, so a node holds no more than its limit and
/// what its children hold counts against it. The root's limit is
/// `usize::MAX`, and every charge counts at the root too. So the root
/// refuses a charge only when the charge and the bytes the whole tree
/// holds would together pass `usize::MAX`.
///
/// Every proc has a node of its own, with no limit, under the node it was
/// spawned into ([`Env::spawn_in`](super::Env::spawn_in)), its parent
/// proc's, or the root. [`Env::child_budget`](super::Env::child_budget)
/// and [`World::budget`](super::World::budget) make nodes with a limit.
/// Retiring a node, which a proc's retirement does for its own, takes out
/// the node and every node under it, and gives what they held back to
/// the nodes above.
#[derive(Clone, Copy, Debug, Eq, PartialOrd, Ord, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub struct BudgetId(pub(super) Id<Node>);

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl PartialEq for BudgetId {
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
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
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub struct Charge {
    node: BudgetId,
    bytes: usize,
}

/// One node: plain integers.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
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
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) struct Budgets {
    nodes: Arena<Node, NODES>,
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

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl Budgets {
    /// The tree with only its root, whose limit is `usize::MAX`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result.0.storage_valid(), result.0.node_count() == 1, result.0.counts_fit(),
            result.0.node_is(result.1, usize::MAX, 0, None),
            result.0.valid_tree(), result.0.tracks(vstd::seq::Seq::empty(), result.1)
    ))]
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { budgets.empty_fits(); budgets.empty_map(); }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let empty = verus_exec_expr!(Ghost(budgets));
        let root = budgets.add(None, usize::MAX);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Budgets::new_tracks(empty@, budgets, root); }
        (budgets, root)
    }
}

impl Budgets {
    /// A new node of at most `limit` bytes, under `parent`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).storage_valid(), old(self).has_room(),
        ensures final(self).storage_valid(),
            old(self).counts_fit() ==> final(self).counts_fit(),
            final(self).node_is(result, limit, 0, parent),
            final(self).node_count() == old(self).node_count() + 1,
            forall|other: BudgetId| other.0.slot_index() != result.0.slot_index() ==>
                final(self).lookup(other) == old(self).lookup(other),
            final(self).added_node(*old(self), result, limit, parent)
    ))]
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        let id = BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
        }));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Self::added(*old(self), *self, id); Self::added_fresh(*old(self), id); }
        id
    }

    /// Whether `id` names a node that has not been retired.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == self.lookup(id).is_some()
    ))]
    pub(super) fn contains(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some()
    }

    /// The bytes a charge to `id` may take now: the least room of `id` and
    /// every node above it. None if the node is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires self.counts_fit(),
        ensures result as int == self.room_spec(id)
    ))]
    pub(super) fn room(&self, id: BudgetId) -> usize {
        let Some(mut node) = self.nodes.get(id.0) else {
            return 0;
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.node_fits(id); }
        let mut room = node.limit - node.used;
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.counts_fit(), within_limit(*node),
                room <= node.limit as int - node.used as int,
            invariant_except_break
                self.room_spec(id) == vstd::math::min(room as int,
                    self.path_room(*node, (self.nodes.stored_live() - progress.index@) as nat)),
            ensures room as int == self.room_spec(id)
        ))]
        for _ in 0..self.nodes.len() {
            let Some(parent) = node.parent.and_then(
                #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
                    ensures result.is_some() == self.lookup(parent).is_some(),
                        result.is_some() ==> *result.unwrap() == self.lookup(parent).unwrap()
                ))]
                |parent: BudgetId| -> Option<&Node> { self.nodes.get(parent.0) },
            ) else {
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.node_fits(node.parent.unwrap()); }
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).valid_tree(), bytes <= old(self).room_spec(id),
        ensures final(self).valid_tree(), old(self).charged(*final(self), id, bytes)
    ))]
    fn count(&mut self, id: BudgetId, bytes: usize) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.charge_walk(id, bytes); }
        let mut at = Some(id);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.walking(*old(self), id, bytes as int, progress.index@, progress.seq().len() as int),
            invariant_except_break self.follows(at, old(self).path(id), progress.index@ as nat),
            ensures self.walked(*old(self), id, bytes as int)
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(*self));
            let Some(node) = (match at {
                Some(id) => self.nodes.get_mut(id.0),
                None => None,
            }) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { Self::walk_ended(current@, *self, *old(self), id, bytes as int, progress.index@, at); }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { current@.walk_node(*old(self), id, bytes as int, progress.index@, at); }
            node.used += bytes;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(*node));
            at = node.parent;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { Self::walk_stepped(current@, *self, *old(self), id, bytes as int, progress.index@, changed@, at); }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).charge_done(*self, id, bytes); }
    }

    /// Gives `charge` back to its node and every node above it. True if
    /// that freed room; false if the node has retired, which gave its
    /// bytes back already.
    ///
    /// # Panics
    ///
    /// If a node holds fewer bytes than the charge: a charge given back
    /// twice, or to a world other than the one that made it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charge_returnable(charge),
        ensures final(self).valid_tree(), old(self).returned_charge(*final(self), charge, result)
    ))]
    pub(super) fn release(&mut self, charge: Charge) -> bool {
        self.uncount(charge.node, charge.bytes)
    }

    /// Takes `bytes` off `id` and every node above it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).refundable(id, bytes),
        ensures final(self).valid_tree(), old(self).released(*final(self), id, bytes),
            result == (old(self).lookup(id).is_some() && bytes > 0)
    ))]
    fn uncount(&mut self, id: BudgetId, bytes: usize) -> bool {
        if !self.contains(id) {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.nothing_released(id, bytes); }
            return false;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.refund_walk(id, bytes); }
        let mut at = Some(id);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.walking(*old(self), id, -(bytes as int), progress.index@, progress.seq().len() as int),
            invariant_except_break self.follows(at, old(self).path(id), progress.index@ as nat),
            ensures self.walked(*old(self), id, -(bytes as int))
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(*self));
            let Some(node) = (match at {
                Some(id) => self.nodes.get_mut(id.0),
                None => None,
            }) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { Self::walk_ended(current@, *self, *old(self), id, -(bytes as int), progress.index@, at); }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { current@.walk_node(*old(self), id, -(bytes as int), progress.index@, at); }
            node.used = node
                .used
                .checked_sub(bytes)
                .expect("a charge is given back once, to the world that made it");
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(*node));
            at = node.parent;
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { Self::walk_stepped(current@, *self, *old(self), id, -(bytes as int), progress.index@, changed@, at); }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).refund_done(*self, id, bytes); }
        bytes > 0
    }

    /// Whether `id` is under `above`, and not `above` itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == self.parents_reach(id, above, self.node_count())
    ))]
    pub(super) fn is_under(&self, id: BudgetId, above: BudgetId) -> bool {
        let mut at = id;
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.parents_reach(id, above, self.nodes.stored_live())
                == self.parents_reach(at, above, (self.nodes.stored_live() - progress.index@) as nat)
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.reach_unfolds(at, above, (self.node_count() - progress.index@) as nat); }
            let Some(parent) = self.nodes.get(at.0).and_then(
                #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
                    ensures result == node.parent
                ))]
                |node: &Node| -> Option<BudgetId> { node.parent },
            ) else {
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).retirable(id),
        ensures final(self).valid_tree(), old(self).retired_result(*final(self), id, result)
    ))]
    pub(super) fn retire(&mut self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut gone = Seq::new();
        let Some(&Node { parent, used, .. }) = self.nodes.get(id.0) else {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.nothing_retired(id, gone); }
            return gone;
        };
        if let Some(parent) = parent {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.parent_refundable(id); }
            self.uncount(parent, used);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let refunded = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.collect_start(*old(self), id, gone); }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.collecting(refunded@, id, progress.seq(), progress.index@, gone@),
                vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&progress.iter),
            decreases self.node_count() - progress.index@,
        ))]
        for (other, _) in self.nodes.iter() {
            let other = BudgetId(other);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.collect_step(refunded@, id, progress.seq(), progress.index@, gone@, other); }
            if other == id || self.is_under(other, id) {
                gone.push(other);
            }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.remove_start(refunded@, id, gone@); }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(removing =>
            invariant self.removing(refunded@, id, gone@, removing.index@),
        ))]
        for at in 0..gone.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { refunded@.remove_step(id, gone@, at as int); }
            let gone = *gone.get(at).expect("within the length");
            self.nodes.remove(gone.0);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).retire_done(refunded@, *self, id, gone); }
        gone
    }

    /// Counts `bytes` against the root, which always has room: the bytes
    /// a retired node paid for that something still holds.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).refundable(id, bytes),
        ensures final(self).valid_tree(), old(self).released(*final(self), id, bytes),
            result == (old(self).lookup(id).is_some() && bytes > 0)
    ))]
    pub(super) fn uncount_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        self.uncount(id, bytes)
    }

    /// Counts `bytes` against `id` and every node above it if they fit,
    /// for a queue that keeps the count itself.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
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

#[cfg(all(verus_keep_ghost, verus_budget))]
#[path = "../../verification/verus/world/budget.rs"]
mod verus_proofs;
