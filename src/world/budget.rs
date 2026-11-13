//! Budget nodes: the world's tree of byte counts, and the charges made
//! against them.

use fictionet_buf::{Arena, Audit, Fork, Id, Seq, Table};

use super::core::{Mark, NODES, of, reread};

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
    /// How many procs that have not retired have their own node here or
    /// under here: while any has, the node is charged and does not retire.
    held_by: usize,
}

/// Every budget node of a world, and each node's children.
#[derive(Fork, PartialEq, Eq, Hash)]
pub(super) struct Budgets {
    nodes: Arena<Node, NODES>,
    /// Each node's children, by parent: a retire finds the nodes under it
    /// here, without a look at every node.
    children: Table<(BudgetId, Mark<BudgetId>), (), NODES>,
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

    /// Renumbers the parent of every node, and the index of children, as
    /// `basis` reads ids.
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
        reread(&mut self.children, |(parent, child), ()| {
            basis.budget(parent);
            if let Mark::At(child) = child {
                basis.budget(child);
            }
        });
    }

    /// Sets the generations of the nodes' arena to zero, once every id of
    /// a node has been renumbered.
    pub(super) fn renumber(&mut self) {
        self.nodes.renumber();
    }

    /// The tree with only its root, which never refuses.
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
            children: Table::new(),
        };
        let root = budgets.add(None, usize::MAX);
        (budgets, root)
    }

    /// A new node of at most `limit` bytes, under `parent`.
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        let id = BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
            held_by: 0,
        }));
        if let Some(parent) = parent {
            self.children.insert((parent, Mark::At(id)), ());
        }
        id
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

    /// Whether `id` itself, apart from the nodes above it, has room for
    /// `bytes` more.
    pub(super) fn has_room(&self, id: BudgetId, bytes: usize) -> bool {
        self.nodes
            .get(id.0)
            .is_some_and(|node| node.limit - node.used >= bytes)
    }

    /// The parent of `id`, if it has one and is there.
    pub(super) fn parent(&self, id: BudgetId) -> Option<BudgetId> {
        self.nodes.get(id.0)?.parent
    }

    /// The nodes with a limit among `id` and the nodes above it, `id`
    /// first: the nodes a charge to `id` needs room in.
    pub(super) fn limited(&self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut limited = Seq::new();
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some(here) = at else { break };
            let Some(node) = self.nodes.get(here.0) else {
                break;
            };
            if node.limit < usize::MAX {
                limited.push(here);
            }
            at = node.parent;
        }
        limited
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

    /// Gives `charge` back to its node and every node above it. The node
    /// if that freed room; `None` for a charge of nothing, or one whose
    /// node has retired, which gave its bytes back already.
    ///
    /// # Panics
    ///
    /// If a node holds fewer bytes than the charge: a charge given back
    /// twice, or to a world other than the one that made it.
    pub(super) fn release(&mut self, charge: Charge) -> Option<BudgetId> {
        self.uncount(charge.node, charge.bytes)
            .then_some(charge.node)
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

    /// Notes a proc whose own node is `id`, if `held`, or that proc's
    /// retirement: `id` and every node above it count it.
    pub(super) fn hold(&mut self, id: BudgetId, held: bool) {
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get_mut(id.0)) else {
                break;
            };
            if held {
                node.held_by += 1;
            } else {
                node.held_by -= 1;
            }
            at = node.parent;
        }
    }

    /// Whether a proc that has not retired has its own node at `id` or
    /// under it.
    pub(super) fn held(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some_and(|node| node.held_by > 0)
    }

    /// Retires `id` and every node under it: what `id` held is given back
    /// to the nodes above it, and the nodes are taken out. Returns the
    /// nodes taken out.
    pub(super) fn retire(&mut self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let gone = self.under(id);
        let Some(&Node { parent, used, .. }) = self.nodes.get(id.0) else {
            return gone;
        };
        if let Some(parent) = parent {
            self.uncount(parent, used);
            self.children.remove(&(parent, Mark::At(id)));
        }
        for at in 0..gone.len() {
            let node = *gone.get(at).expect("within the length");
            let mut under: Seq<BudgetId, NODES> = Seq::new();
            for (&(_, child), ()) in self.children.range(of(node)) {
                if let Mark::At(child) = child {
                    under.push(child);
                }
            }
            for at in 0..under.len() {
                let child = *under.get(at).expect("within the length");
                self.children.remove(&(node, Mark::At(child)));
            }
            self.nodes.remove(node.0);
        }
        gone
    }

    /// `id` and every node under it, found through each node's children:
    /// every node found is listed once, and each is looked at once. Empty
    /// if `id` is gone.
    pub(super) fn under(&self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut under: Seq<BudgetId, NODES> = Seq::new();
        if !self.contains(id) {
            return under;
        }
        under.push(id);
        for at in 0..self.nodes.len() {
            let Some(&node) = under.get(at) else { break };
            for (&(_, child), ()) in self.children.range(of(node)) {
                if let Mark::At(child) = child {
                    under.push(child);
                }
            }
        }
        under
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
