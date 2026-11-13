//! Budget nodes: the world's tree of budgets, in the form today's
//! [`Budget`] can carry.

use std::collections::BTreeMap;

use fictionet_buf::{Arena, Audit, Budget, Fork, Id};

/// A node in the world's tree of budgets. Every proc has one, and
/// [`Env::child_budget`](super::Env::child_budget) makes more.
///
/// Until the ledger replaces today's [`Budget`] (the ledger merge), a node
/// is one of two things. A proc's own node shares the count and limit of
/// its parent proc's node, or of the world's root for a proc with no
/// parent, which never refuses. A node made with `child_budget` is a
/// budget of its own, with its own limit and count: what is charged to it
/// is not also counted in its parent. The tree still says what retiring a
/// node ends: the node, and every node under it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub struct BudgetId(Id<Node>);

/// One node: what pays for it, and where it sits in the tree.
#[derive(Fork)]
pub(super) struct Node {
    pays: Pays,
    parent: Option<BudgetId>,
    children: Vec<BudgetId>,
}

/// What a node's charges count against.
#[derive(Clone, Copy, Fork)]
enum Pays {
    /// A count of its own.
    Own,
    /// Its parent's count.
    Parent,
}

/// Every budget node of a world, and the count behind each node that has
/// one of its own.
pub(super) struct Budgets {
    nodes: Arena<Node>,
    counts: BTreeMap<BudgetId, Budget>,
}

impl Budgets {
    /// The tree with only its root, which never refuses.
    pub(super) fn new() -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: Arena::new(),
            counts: BTreeMap::new(),
        };
        let root = budgets.own(None, usize::MAX);
        (budgets, root)
    }

    /// A node with a count of its own, of at most `limit` bytes, under
    /// `parent`.
    pub(super) fn own(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        let id = self.add(parent, Pays::Own);
        self.counts.insert(id, Budget::new(limit));
        id
    }

    /// A node under `parent` that charges its parent's count.
    pub(super) fn share(&mut self, parent: BudgetId) -> BudgetId {
        self.add(Some(parent), Pays::Parent)
    }

    fn add(&mut self, parent: Option<BudgetId>, pays: Pays) -> BudgetId {
        let id = BudgetId(self.nodes.insert(Node {
            pays,
            parent,
            children: Vec::new(),
        }));
        if let Some(parent) = parent.and_then(|parent| self.nodes.get_mut(parent.0)) {
            parent.children.push(id);
        }
        id
    }

    /// Whether `id` names a node that has not been retired.
    pub(super) fn contains(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some()
    }

    /// The count `id`'s charges go to, if the node is there.
    pub(super) fn budget(&self, mut id: BudgetId) -> Option<&Budget> {
        loop {
            let node = self.nodes.get(id.0)?;
            match node.pays {
                Pays::Own => return self.counts.get(&id),
                Pays::Parent => id = node.parent?,
            }
        }
    }

    /// The bytes that still fit in `id`'s count, or none if the node is
    /// gone.
    pub(super) fn room(&self, id: BudgetId) -> usize {
        self.budget(id)
            .map_or(0, |budget| budget.limit().saturating_sub(budget.used()))
    }

    /// Whether `id` is under `above`, and not `above` itself.
    pub(super) fn is_under(&self, id: BudgetId, above: BudgetId) -> bool {
        let mut at = id;
        while let Some(parent) = self.nodes.get(at.0).and_then(|node| node.parent) {
            if parent == above {
                return true;
            }
            at = parent;
        }
        false
    }

    /// Takes out `id` and every node under it, children before their
    /// parents, and gives each one to `gone`. Charges already made stay
    /// valid and give their bytes back when they are released.
    pub(super) fn retire(&mut self, id: BudgetId, gone: &mut impl FnMut(BudgetId)) {
        let Some(node) = self.nodes.get(id.0) else {
            return;
        };
        let (parent, children) = (node.parent, node.children.clone());
        for child in children {
            self.retire(child, gone);
        }
        self.nodes.remove(id.0);
        self.counts.remove(&id);
        if let Some(parent) = parent.and_then(|parent| self.nodes.get_mut(parent.0)) {
            parent.children.retain(|&child| child != id);
        }
        gone(id);
    }
}

/// A fork of the tree has every node in the same place. Until the ledger
/// (its own merge) a count is today's [`Budget`], one count shared by
/// every handle to it, which a fork must not touch, and the charges
/// against it cannot be split. So each node with a count of its own gets
/// a new count with the same limit in the fork, counting nothing: bytes
/// the original's counts held at the fork are not counted in the fork,
/// and what the fork charges or gives back never reaches the original.
/// A forking world's parts hold no charge, so what the fork leaves out is
/// what the original's queues held, which [`Packet`](crate::Packet)'s
/// fork copies unpaid. The ledger forks its table whole, counts included.
impl Fork for Budgets {
    fn fork(&self) -> Budgets {
        Budgets {
            nodes: self.nodes.fork(),
            counts: self
                .counts
                .iter()
                .map(|(id, budget)| (*id, Budget::new(budget.limit())))
                .collect(),
        }
    }
}
