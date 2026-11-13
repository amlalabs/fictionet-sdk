//! Budget nodes: the world's tree of byte counts, and the charges made
//! against them.

use fictionet_buf::{Arena, Audit, Fork, Id, Seq};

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
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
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
pub struct Charge {
    node: BudgetId,
    bytes: usize,
}

/// One node: plain integers.
#[derive(Fork, PartialEq, Eq, Hash)]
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

    /// The tree with only its root, whose limit is `usize::MAX`.
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
        };
        let root = budgets.add(None, usize::MAX);
        (budgets, root)
    }

    /// A new node of at most `limit` bytes, under `parent`.
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
        }))
    }

    /// Whether `id` names a node that has not been retired.
    pub(super) fn contains(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some()
    }

    /// The bytes a charge to `id` may take now: the least room of `id` and
    /// every node above it. None if the node is gone.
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
    pub(super) fn charge(&mut self, id: BudgetId, bytes: usize) -> Option<Charge> {
        if self.room(id) < bytes {
            return None;
        }
        self.count(id, bytes);
        Some(Charge { node: id, bytes })
    }

    /// Counts `bytes` against `id` and every node above it, whatever room
    /// they have. Only for bytes the root pays for, which always fit.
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
    pub(super) fn release(&mut self, charge: Charge) -> bool {
        self.uncount(charge.node, charge.bytes)
    }

    /// Takes `bytes` off `id` and every node above it.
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
    pub(super) fn uncount_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        self.uncount(id, bytes)
    }

    /// Counts `bytes` against `id` and every node above it if they fit,
    /// for a queue that keeps the count itself.
    pub(super) fn count_held(&mut self, id: BudgetId, bytes: usize) -> bool {
        if self.room(id) < bytes {
            return false;
        }
        self.count(id, bytes);
        true
    }
}
