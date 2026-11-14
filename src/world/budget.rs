//! Budget nodes: the world's tree of byte counts, the charges made
//! against them, and the waits for room in them.

use fictionet_buf::{Audit, Fork, Id, IndexedArena, IndexedTable, Keys, Seq, Table};

#[cfg(all(verus_keep_ghost, verus_budget))]
use self::verus_proofs::{records, within_limit};
#[cfg(all(verus_keep_ghost, verus_budget))]
use vstd::prelude::*;

use super::core::{CHARGES, NODES, ProcId, WAITS};
use super::link::{Link, LinkEnd};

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
#[derive(Clone, Copy, Debug, Eq, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub struct BudgetId(pub(super) Id<Node>);

impl BudgetId {
    /// The id a call that made no node returns: it names no node, and
    /// never will ([`Id::detached`]).
    pub(super) fn detached() -> BudgetId {
        BudgetId(Id::detached())
    }
}

/// Ids order as their arena ids do.
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl Ord for BudgetId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

/// The comparison is the arena ids', as in `cmp`, and not a call of
/// `cmp`: Verus checks `cmp` against the order's specification only if it
/// reads the specification first, and a call from here to `cmp` led it to
/// read `cmp` first (`verification/verus/README.md`, "Trust boundary").
/// Verus proves that both give the arena ids' order, so they agree.
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
#[allow(clippy::non_canonical_partial_ord_impl)]
impl PartialOrd for BudgetId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.0.cmp(&other.0))
    }
}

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
    /// Where the budget tree keeps it while it is not given back.
    held: Id<Held>,
}

impl Charge {
    /// The bytes it stands for.
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// The node it counts against.
    pub fn node(&self) -> BudgetId {
        self.node
    }
}

/// A charge not given back yet: its node and its bytes. The budget tree
/// keeps one for each [`Charge`] it made, until that charge is given back
/// or its node retires, so that a charge is given back once, and by
/// whichever proc holds the charge that was made.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) struct Held {
    node: BudgetId,
    bytes: usize,
}

/// A held charge is found by its node, so that a node's retirement finds
/// the charges against it.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Held {
    type Key = BudgetId;
    type Keys = [Option<BudgetId>; 1];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            [Some(self.node)]
        }
    }

    fn keys(&self) -> Self::Keys {
        [Some(self.node)]
    }
}

/// One node: plain integers, and what it knows of its waits for room.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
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
    /// For a node with a limit: how often the oldest wait under it that
    /// it has no room for has been passed over, or that this wait holds
    /// the node's one reservation.
    watch: Watch,
}

/// Bytes promised at nodes with a limit, by node: what the readied waits
/// older than a wait will take there, which the wait's bytes must fit
/// beside.
pub(super) type Promised = Seq<(BudgetId, usize), NODES>;

/// What a node with a limit knows of the oldest wait under it that it has
/// no room for, which it names by the wait's age.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) enum Watch {
    /// No such wait has been passed over.
    Clear,
    /// The wait armed at `armed` has seen bytes of other procs go through
    /// the node `times` times while it waited.
    Passed { armed: u64, times: usize },
    /// The wait armed at `armed` holds the node's reservation: no bytes of
    /// another proc may go through the node into the room it needs.
    Reserved { armed: u64 },
}

impl Watch {
    /// The age of the wait it names, if any.
    fn armed(self) -> Option<u64> {
        match self {
            Watch::Clear => None,
            Watch::Passed { armed, .. } | Watch::Reserved { armed } => Some(armed),
        }
    }
}

/// A node is found by its parent: `parent` is the one copy of where it
/// sits, and a retire finds the nodes under a node by it, without a look
/// at every node.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Node {
    type Key = BudgetId;
    type Keys = [Option<BudgetId>; 1];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            [self.parent]
        }
    }

    fn keys(&self) -> Self::Keys {
        [self.parent]
    }
}

/// What a proc waits for room for: the call that was refused, which ends
/// the wait when it goes through.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) enum Want {
    /// A charge to its own node.
    Charge,
    /// A packet sent from this end of a link, counted against the link's
    /// paying node.
    Send(LinkEnd),
    /// A packet posted to this inbox, counted against the inbox's paying
    /// node.
    Post(Id<Link>),
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Want {
    /// The link the packet goes on, for a send or a post.
    pub(super) fn link(self) -> Option<Id<Link>> {
        match self {
            Want::Charge => None,
            Want::Send(end) => Some(end.link),
            Want::Post(link) => Some(link),
        }
    }
}

/// A wait for room, kept once, in [`Budgets`] under its age: the proc that
/// waits, what for, the node its bytes count against, and the bytes it
/// was refused. A proc has one wait for each thing it wants.
#[derive(Clone, Copy, Debug, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) struct Wait {
    pub(super) by: ProcId,
    pub(super) want: Want,
    /// The proc's own node for a charge, the link's paying node for a
    /// packet. It is that node for as long as the wait lasts: a proc keeps
    /// its node, and a wait ends when the node it names retires.
    pub(super) through: BudgetId,
    pub(super) need: usize,
    /// Whether the step of its proc now running was refused it again, or
    /// made it. False between steps: a step that ends without asking for
    /// it again ends it ([`settle`](Budgets::settle)).
    pub(super) asked: bool,
}

/// What a wait for room is found by: the proc that waits, that proc and
/// what it wants, the node its bytes count against, or the link its
/// packet goes on. `By` finds all of a proc's waits by one exact key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) enum WaitKey {
    By(ProcId),
    For(ProcId, Want),
    Through(BudgetId),
    On(Id<Link>),
}

/// A wait for room is found by its proc, by its proc and what it wants,
/// by its node and by its link, each read from the wait itself.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Wait {
    type Key = WaitKey;
    type Keys = [Option<WaitKey>; 4];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            self.key_places()
        }
    }

    #[allow(
        clippy::let_and_return,
        reason = "Verus proves the keys equal to their specification before they are returned"
    )]
    fn keys(&self) -> Self::Keys {
        let keys = [
            Some(WaitKey::By(self.by)),
            Some(WaitKey::For(self.by, self.want)),
            Some(WaitKey::Through(self.through)),
            match self.want {
                Want::Charge => None,
                Want::Send(end) => Some(WaitKey::On(end.link)),
                Want::Post(link) => Some(WaitKey::On(link)),
            },
        ];
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { assert(keys =~= self.key_places()); }
        keys
    }
}

/// What retiring a node ended: the procs whose waits for room named one
/// of the nodes that went, and the nodes above them whose reservation one
/// of those waits held.
pub(super) struct Retired {
    pub(super) waiters: Seq<ProcId, WAITS>,
    pub(super) freed: Seq<BudgetId, NODES>,
}

/// Every budget node of a world, each found by its parent, and every wait
/// for room in them.
///
/// The waits are one queue, by age, and the queue is the one place a wait
/// is kept: [`wait`](Self::wait) puts one in, [`renew`](Self::renew)
/// changes what it needs, and [`unwait`](Self::unwait), or the retirement
/// of its node, takes it out. A release at a node asks it for the waits
/// that room may serve ([`waiting`](Self::waiting)). It answers that from
/// an index of its own, the age of each wait under each node with a limit
/// at or above the wait's node, which those calls alone change.
///
/// A wait whose bytes could never fit, more than the least limit at or
/// above its node, is in the queue but under no node: it holds no one
/// back, and its proc's own timer ends it.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) struct Budgets {
    nodes: IndexedArena<Node, NODES>,
    /// Every wait for room, by age.
    waits: IndexedTable<u64, Wait, WAITS>,
    /// The index of the waits under each node with a limit: the node and
    /// the wait's age.
    under: Table<(BudgetId, u64), (), WAITS>,
    /// Every charge not given back, found by its node.
    charges: IndexedArena<Held, CHARGES>,
    /// How many times bytes of other procs may go through a node past the
    /// oldest wait it has no room for before that wait holds its
    /// reservation: [`ROOM_SKIP_BOUND`](super::ROOM_SKIP_BOUND) in a
    /// world a program runs.
    skips: usize,
    /// The rule the explorer has taken out of the core, if any. It is kept
    /// here, where the budget rules read it, and the rest of the core
    /// reads it through `Core::mutation`.
    #[cfg(feature = "explore")]
    pub(super) mutation: super::Mutation,
}

/// A charge names the node it counts against, and where the budget tree
/// keeps it.
impl super::Rebase for Charge {
    fn rebase(&mut self, basis: &mut super::Basis) {
        basis.budget(&mut self.node);
        basis.charge(&mut self.held);
    }
}

impl Budgets {
    /// The slots of the nodes' arena, for a [`Basis`](super::Basis).
    pub(super) fn lives(&self) -> super::basis::Lives {
        super::basis::Lives::of(self.nodes.iter().map(|(id, _)| id))
    }

    /// The held charges by node, then bytes, then slot: an order that
    /// does not change with which other charges were held when each was
    /// made, but for charges alike in node and bytes.
    fn charges_in_order(&self) -> Seq<Id<Held>, CHARGES> {
        let place = |held: &Held| (held.node.0.index(), held.bytes);
        let mut order: Seq<Id<Held>, CHARGES> = Seq::new();
        for (id, held) in self.charges.iter() {
            let at = order.partition_point(|&before| {
                place(self.charges.get(before).expect("listed from the arena")) <= place(held)
            });
            order.insert(at, id);
        }
        order
    }

    /// Where each held charge sits once rebased, for a
    /// [`Basis`](super::Basis): the first of [`charges_in_order`](Self::charges_in_order)
    /// in the first slot, and so on, as [`rebase`](Self::rebase) then
    /// places them.
    pub(super) fn charge_places(&self) -> super::basis::Places {
        let order = self.charges_in_order();
        let mut placed: IndexedArena<Held, CHARGES> = IndexedArena::new();
        let mut places = Table::new();
        for at in 0..order.len() {
            let id = *order.get(at).expect("within the length");
            let held = *self.charges.get(id).expect("listed from the arena");
            places.insert(id, placed.insert(held));
        }
        super::basis::Places::of(places)
    }

    /// The rule the explorer has taken out of the core, if any.
    #[cfg(feature = "explore")]
    pub(super) fn mutation(&self) -> super::Mutation {
        self.mutation
    }

    /// Counts `bytes` against `id` alone, past any limit: what a refused
    /// charge leaves behind without the rule that a refusal changes
    /// nothing.
    #[cfg(feature = "explore")]
    pub(super) fn keep_refused(&mut self, id: BudgetId, bytes: usize) {
        if let Some(&node) = self.nodes.get(id.0) {
            self.nodes.replace(
                id.0,
                Node {
                    used: node.used + bytes,
                    ..node
                },
            );
        }
    }

    /// Every node that has not retired: its id, its parent, its limit and
    /// what it holds.
    pub(super) fn nodes(
        &self,
    ) -> impl Iterator<Item = (BudgetId, Option<BudgetId>, usize, usize)> + '_ {
        self.nodes
            .iter()
            .map(|(id, node)| (BudgetId(id), node.parent, node.limit, node.used))
    }

    /// Renumbers every id in the nodes and the waits as `basis` reads ids,
    /// and the ages of the waits by `rank`, and places the held charges
    /// where `basis` reads them ([`charge_places`](Self::charge_places)).
    pub(super) fn rebase(&mut self, basis: &mut super::Basis, rank: impl Fn(u64) -> u64) {
        let mut ids: Seq<Id<Node>, NODES> = Seq::new();
        for (id, _) in self.nodes.iter() {
            ids.push(id);
        }
        for at in 0..ids.len() {
            let id = *ids.get(at).expect("within the length");
            let mut node = *self.nodes.get(id).expect("listed above");
            if let Some(parent) = &mut node.parent {
                basis.budget(parent);
            }
            node.watch = match node.watch {
                Watch::Clear => Watch::Clear,
                Watch::Passed { armed, times } => Watch::Passed {
                    armed: rank(armed),
                    times,
                },
                Watch::Reserved { armed } => Watch::Reserved { armed: rank(armed) },
            };
            self.nodes.replace(id, node);
        }
        let mut waits: Seq<(u64, Wait), WAITS> = Seq::new();
        while let Some(wait) = self.waits.pop_first() {
            waits.push(wait);
        }
        for at in 0..waits.len() {
            let (armed, mut wait) = *waits.get(at).expect("within the length");
            basis.proc(&mut wait.by);
            basis.budget(&mut wait.through);
            match &mut wait.want {
                Want::Charge => {}
                Want::Send(end) => basis.end(end),
                Want::Post(link) => basis.link(link),
            }
            self.waits.insert(rank(armed), wait);
        }
        let mut under: Seq<(BudgetId, u64), WAITS> = Seq::new();
        while let Some((entry, ())) = self.under.pop_first() {
            under.push(entry);
        }
        for at in 0..under.len() {
            let (mut node, armed) = *under.get(at).expect("within the length");
            basis.budget(&mut node);
            self.under.insert((node, rank(armed)), ());
        }
        let order = self.charges_in_order();
        let mut placed = IndexedArena::new();
        for at in 0..order.len() {
            let id = *order.get(at).expect("within the length");
            let mut charge = *self.charges.get(id).expect("listed from the arena");
            basis.budget(&mut charge.node);
            placed.insert(charge);
        }
        self.charges = placed;
    }

    /// Sets the generations of the nodes' arena to zero, once every id of
    /// a node has been renumbered. The held charges were placed afresh as
    /// they were rebased.
    pub(super) fn renumber(&mut self) {
        self.nodes.renumber();
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl Budgets {
    /// The tree with only its root, whose limit is `usize::MAX`, and
    /// `skips` as the skip bound for waits for room.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result.0.storage_valid(), result.0.node_count() == 1, result.0.counts_fit(),
            result.0.node_is(result.1, usize::MAX, 0, None),
            result.0.valid_tree(), result.0.tracks(vstd::seq::Seq::empty(), result.1),
            result.0.charges_kept(),
            result.0.charge_holdings() == Map::<(usize, u32), ((usize, u32), nat)>::empty()
    ))]
    pub(super) fn new(skips: usize) -> (Budgets, BudgetId) {
        let mut budgets = Budgets {
            nodes: IndexedArena::new(),
            waits: IndexedTable::new(),
            under: Table::new(),
            charges: IndexedArena::new(),
            skips,
            #[cfg(feature = "explore")]
            mutation: super::Mutation::None,
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            budgets.empty_fits();
            budgets.empty_map();
            budgets.no_charges();
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let empty = verus_exec_expr!(Ghost(budgets));
        let root = budgets.add(None, usize::MAX);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Budgets::new_tracks(empty@, budgets, root); }
        (budgets, root)
    }
}

impl Budgets {
    /// Sets the skip bound for waits for room, for a check of the
    /// reservation.
    #[cfg(any(test, feature = "explore"))]
    pub(super) fn set_skips(&mut self, skips: usize) {
        self.skips = skips;
    }

    /// A new node of at most `limit` bytes, under `parent`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).storage_valid(), old(self).can_add(),
        ensures final(self).storage_valid(),
            old(self).counts_fit() ==> final(self).counts_fit(),
            final(self).node_is(result, limit, 0, parent),
            final(self).node_count() == old(self).node_count() + 1,
            forall|other: BudgetId| other.0.slot_index() != result.0.slot_index() ==>
                final(self).lookup(other) == old(self).lookup(other),
            final(self).added_node(*old(self), result, limit, parent),
            final(self).charge_holdings() == old(self).charge_holdings(),
            old(self).charges_kept() ==> final(self).charges_kept()
    ))]
    pub(super) fn add(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); }
        let id = BudgetId(self.nodes.insert(Node {
            limit,
            used: 0,
            parent,
            held_by: 0,
            watch: Watch::Clear,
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
        // Without its rule, the nodes above are not asked.
        #[cfg(feature = "explore")]
        if without!(self, AdmitsOwnOnly) {
            return room;
        }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.counts_fit(), within_limit(*node),
                room <= node.limit as int - node.used as int,
            invariant_except_break
                self.room_spec(id) == vstd::math::min(room as int,
                    self.path_room(*node, (self.nodes.arena().stored_live() - progress.index@) as nat)),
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

    /// Whether `id` itself, apart from the nodes above it, has room for
    /// `bytes` more.
    fn has_room(&self, id: BudgetId, bytes: usize) -> bool {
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
    /// The charge is held until it is given back or its node retires. The
    /// held charges' arena must have room ([`charges_full`](Self::charges_full)).
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charges_kept(), old(self).charges_room(),
        ensures
            final(self).valid_tree(), final(self).charges_kept(),
            result.is_some() ==> records(result.unwrap(), id, bytes)
                && old(self).charged(*final(self), id, bytes)
                && final(self).holds(result.unwrap()),
            result.is_none() ==> old(self).unchanged(*final(self))
    ))]
    pub(super) fn charge(&mut self, id: BudgetId, bytes: usize) -> Option<Charge> {
        if self.room(id) < bytes {
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); }
        self.count(id, bytes);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let counted = verus_exec_expr!(Ghost(*self));
        let held = self.charges.insert(Held { node: id, bytes });
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Budgets::nodes_alike(counted@, *self); }
        Some(Charge {
            node: id,
            bytes,
            held,
        })
    }

    /// Whether the held charges' arena has no place for another charge.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == !self.charges_room()
    ))]
    pub(super) fn charges_full(&self) -> bool {
        self.charges.is_full()
    }

    /// Counts `bytes` against `id` and every node above it, whatever room
    /// they have. Only for bytes the root pays for, which always fit.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).valid_tree(), bytes <= old(self).room_spec(id),
        ensures final(self).valid_tree(), old(self).charged(*final(self), id, bytes),
            final(self).charges == old(self).charges,
    ))]
    fn count(&mut self, id: BudgetId, bytes: usize) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.charge_walk(id, bytes); }
        let mut at = Some(id);
        #[cfg(feature = "explore")]
        let own_only = without!(self, CountsOwnOnly);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.walking(*old(self), id, bytes as int, progress.index@, progress.seq().len() as int),
                self.charges == old(self).charges,
            invariant_except_break self.follows(at, old(self).path(id), progress.index@ as nat),
            ensures self.walked(*old(self), id, bytes as int)
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(*self));
            let Some((here, mut node)) = self.found(at) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { Self::walk_ended(current@, *self, *old(self), id, bytes as int, progress.index@, at); }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { current@.walk_node(*old(self), id, bytes as int, progress.index@, at); BudgetId::ordered(); Node::keys_compare(); }
            node.used += bytes;
            self.nodes.replace(here.0, node);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(node));
            at = node.parent;
            // Without its rule, a charge stops at its own node.
            #[cfg(feature = "explore")]
            if own_only {
                at = None;
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { Self::walk_stepped(current@, *self, *old(self), id, bytes as int, progress.index@, changed@, at); }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).charge_done(*self, id, bytes); }
    }

    /// Gives `charge` back to its node and every node above it. The node
    /// if that freed room; `None` for a charge of nothing, or one whose
    /// node has retired, which gave its bytes back already.
    ///
    /// # Panics
    ///
    /// If a node holds fewer bytes than the charge: a charge given back
    /// twice, or to a world other than the one that made it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charge_returnable(charge),
        ensures final(self).valid_tree(),
            old(self).returned_charge(*final(self), charge, result.is_some()),
            result.is_some() ==> result.unwrap() == charge.node_of()
    ))]
    pub(super) fn release(&mut self, charge: Charge) -> Option<BudgetId> {
        if self.uncount(charge.node, charge.bytes) {
            Some(charge.node)
        } else {
            None
        }
    }

    /// Makes `charge` stand for `more` bytes more, counted against its
    /// node and every node above it, if the tree holds the charge and the
    /// bytes fit. False, with nothing changed, if not.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charges_kept(),
        ensures final(self).valid_tree(), final(self).charges_kept(),
            final(charge).node_of() == old(charge).node_of(),
            result ==> old(self).holds(*old(charge))
                && old(self).charged(*final(self), old(charge).node_of(), more)
                && final(self).holds(*final(charge))
                && final(charge).bytes_of() == old(charge).bytes_of() + more,
            !result ==> *final(self) == *old(self) && *final(charge) == *old(charge)
    ))]
    pub(super) fn grow(&mut self, charge: &mut Charge, more: usize) -> bool {
        let Some(bytes) = charge.bytes.checked_add(more) else {
            return false;
        };
        if !self.holds_charge(charge) || self.room(charge.node) < more {
            return false;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); Node::keys_compare(); }
        self.count(charge.node, more);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let counted = verus_exec_expr!(Ghost(*self));
        charge.bytes = bytes;
        self.charges.replace(
            charge.held,
            Held {
                node: charge.node,
                bytes,
            },
        );
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Budgets::nodes_alike(counted@, *self); }
        true
    }

    /// Makes `charge`, which the tree holds, stand for `less` bytes fewer,
    /// and gives those back to its node and every node above it. The node
    /// if that freed room, as [`release`](Self::release).
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charges_kept(),
            old(self).holds(*old(charge)), less <= old(charge).bytes_of(),
            old(self).refundable(old(charge).node_of(), less),
        ensures final(self).valid_tree(), final(self).charges_kept(),
            final(self).holds(*final(charge)),
            final(charge).node_of() == old(charge).node_of(),
            final(charge).bytes_of() == old(charge).bytes_of() - less,
            old(self).released(*final(self), old(charge).node_of(), less),
            result.is_some() == (old(self).lookup(old(charge).node_of()).is_some() && less > 0),
            result.is_some() ==> result.unwrap() == old(charge).node_of()
    ))]
    pub(super) fn shrink(&mut self, charge: &mut Charge, less: usize) -> Option<BudgetId> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); Node::keys_compare(); }
        charge.bytes -= less;
        self.charges.replace(
            charge.held,
            Held {
                node: charge.node,
                bytes: charge.bytes,
            },
        );
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { Budgets::nodes_alike(before@, *self); }
        if self.uncount(charge.node, less) {
            Some(charge.node)
        } else {
            None
        }
    }

    /// Takes `bytes` off `id` and every node above it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).refundable(id, bytes),
        ensures final(self).valid_tree(), old(self).released(*final(self), id, bytes),
            result == (old(self).lookup(id).is_some() && bytes > 0),
            final(self).charges == old(self).charges,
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
        #[cfg(feature = "explore")]
        let own_only = without!(self, CountsOwnOnly);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.walking(*old(self), id, -(bytes as int), progress.index@, progress.seq().len() as int),
                self.charges == old(self).charges,
            invariant_except_break self.follows(at, old(self).path(id), progress.index@ as nat),
            ensures self.walked(*old(self), id, -(bytes as int))
        ))]
        for _ in 0..self.nodes.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let current = verus_exec_expr!(Ghost(*self));
            let Some((here, mut node)) = self.found(at) else {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { Self::walk_ended(current@, *self, *old(self), id, -(bytes as int), progress.index@, at); }
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { current@.walk_node(*old(self), id, -(bytes as int), progress.index@, at); BudgetId::ordered(); Node::keys_compare(); }
            node.used = node
                .used
                .checked_sub(bytes)
                .expect("a charge is given back once, to the world that made it");
            self.nodes.replace(here.0, node);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let changed = verus_exec_expr!(Ghost(node));
            at = node.parent;
            // Without its rule, a charge stops at its own node.
            #[cfg(feature = "explore")]
            if own_only {
                at = None;
            }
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
            invariant self.parents_reach(id, above, self.nodes.arena().stored_live())
                == self.parents_reach(at, above, (self.nodes.arena().stored_live() - progress.index@) as nat)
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

    /// Notes a proc whose own node is `id`, if `held`, or that proc's
    /// retirement: `id` and every node above it count it.
    pub(super) fn hold(&mut self, id: BudgetId, held: bool) {
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some((here, mut node)) = self.found(at) else {
                break;
            };
            if held {
                node.held_by += 1;
            } else {
                node.held_by -= 1;
            }
            self.nodes.replace(here.0, node);
            at = node.parent;
        }
    }

    /// Whether a proc that has not retired has its own node at `id` or
    /// under it.
    pub(super) fn held(&self, id: BudgetId) -> bool {
        self.nodes.get(id.0).is_some_and(|node| node.held_by > 0)
    }

    /// Whether the nodes' arena has no place for another node.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == !self.can_add()
    ))]
    pub(super) fn is_full(&self) -> bool {
        self.nodes.is_full()
    }

    /// Whether the proc whose own node is `by` may give `charge` back: its
    /// node has retired, which gave its bytes back already, or the tree
    /// holds it as it was made and it counts against `by` or a node under
    /// it. False, while its node is here, for a charge given back already,
    /// one made in another world that this tree does not hold, and one
    /// another proc made.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == (self.lookup(charge.node_of()).is_none() || (self.holds(*charge)
            && (charge.node_of().identity() == by.identity()
                || self.parents_reach(charge.node_of(), by, self.node_count()))))
    ))]
    pub(super) fn returnable(&self, charge: &Charge, by: BudgetId) -> bool {
        !self.contains(charge.node)
            || (self.holds_charge(charge) && (charge.node == by || self.is_under(charge.node, by)))
    }

    /// Whether the tree holds `charge` as it was made.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == self.holds(*charge)
    ))]
    pub(super) fn holds_charge(&self, charge: &Charge) -> bool {
        match self.charges.get(charge.held) {
            Some(held) => held.node == charge.node && held.bytes == charge.bytes,
            None => false,
        }
    }

    /// Lets go of `charge`, about to be given back, if the tree holds it:
    /// it is given back once.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).charges_kept(),
        ensures final(self).charges_kept(), !final(self).holds(*charge),
            old(self).let_go(*final(self), *charge),
    ))]
    pub(super) fn let_go_of(&mut self, charge: &Charge) {
        if self.holds_charge(charge) {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { BudgetId::ordered(); }
            self.charges.remove(charge.held);
        }
    }

    /// Lets go of every charge held against one of `gone`, the nodes about
    /// to retire: a charge against them gives nothing back after.
    pub(super) fn let_go_of_all(&mut self, gone: &Seq<BudgetId, NODES>) {
        let mut held: Seq<Id<Held>, CHARGES> = Seq::new();
        for at in 0..gone.len() {
            let node = *gone.get(at).expect("within the length");
            for (id, _) in self.charges.matching(node) {
                held.push(id);
            }
        }
        for at in 0..held.len() {
            self.charges
                .remove(*held.get(at).expect("within the length"));
        }
    }

    /// Ends every wait for room that names one of `gone`, the nodes about
    /// to retire: they are still here, for the waits to find their places
    /// in the index by. Returns what the waits that ended leave to do.
    pub(super) fn end_waits(&mut self, gone: &Seq<BudgetId, NODES>) -> Retired {
        let mut retired = Retired {
            waiters: Seq::new(),
            freed: Seq::new(),
        };
        let mut ended: Seq<u64, WAITS> = Seq::new();
        if !self.waits.is_empty() {
            for at in 0..gone.len() {
                let node = *gone.get(at).expect("within the length");
                for (armed, _) in self.waits.matching(WaitKey::Through(node)) {
                    ended.push(armed);
                }
            }
        }
        for at in 0..ended.len() {
            let armed = *ended.get(at).expect("within the length");
            if let Some((wait, freed)) = self.unwait(armed) {
                retired.waiters.push(wait.by);
                for at in 0..freed.len() {
                    retired
                        .freed
                        .push(*freed.get(at).expect("within the length"));
                }
            }
        }
        retired
    }

    /// Retires `id` and the nodes under it, which `gone` lists as
    /// [`under`](Self::under) gave them: what `id` held is given back to
    /// the nodes above it, and the nodes are taken out. The waits for room
    /// that name them end first, with [`end_waits`](Self::end_waits).
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).valid_tree(), old(self).retirable(id), old(self).lists_subtree(id, *gone),
        ensures final(self).valid_tree(), old(self).retired_result(*final(self), id, *gone)
    ))]
    pub(super) fn retire(&mut self, id: BudgetId, gone: &Seq<BudgetId, NODES>) {
        let Some(&Node { parent, used, .. }) = self.nodes.get(id.0) else {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.nothing_retired(id, *gone); }
            return;
        };
        if let Some(parent) = parent {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.parent_refundable(id); }
            self.uncount(parent, used);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let refunded = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).listed_after_refund(*self, id, *gone); self.remove_start(*self, id, gone@); }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(removing =>
            invariant self.removing(refunded@, id, gone@, removing.index@),
        ))]
        for at in 0..gone.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { refunded@.remove_step(id, gone@, at as int); BudgetId::ordered(); }
            let node = *gone.get(at).expect("within the length");
            self.nodes.remove(node.0);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).retire_done(refunded@, *self, id, *gone); }
    }

    /// `id` and every node under it, found through each node's children:
    /// every node found is listed once, and each is looked at once. Empty
    /// if `id` is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires self.valid_tree(),
        ensures self.lists_subtree(id, result)
    ))]
    pub(super) fn under(&self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut under: Seq<BudgetId, NODES> = Seq::new();
        if !self.contains(id) {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.nothing_under(id, under); }
            return under;
        }
        under.push(id);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.listing_start(id, under@); }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.valid_tree(), under@.len() <= self.node_count(),
            invariant_except_break progress.index@ <= under@.len(),
                self.listing(id, under@, progress.index@, progress.index@),
            ensures self.listing(id, under@, under@.len() as int, under@.len() as int),
        ))]
        for at in 0..self.nodes.len() {
            let Some(&node) = under.get(at) else { break };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { BudgetId::ordered(); }
            let children = self.nodes.matching(node);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let start = verus_exec_expr!(Ghost(under@));
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.found_are_children(vstd::std_specs::iter::IteratorSpec::remaining(&children), node); }
            #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
                invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
                    Self::ids(walk.seq()) == self.children(node),
                    under@ =~= start@ + Self::ids(walk.seq()).take(walk.index()),
                ensures under@ =~= start@ + self.children(node),
            ))]
            for (child, _) in children {
                under.push(BudgetId(child));
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.children_listed(id, start@, at as int, node, under@); }
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.listing_complete(id, under); }
        under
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

    // The waits for room.
    //
    // Bytes counted against a node go through when every node at or above
    // it has room for them, unless one of those nodes holds a reservation
    // for another proc's wait and the bytes would eat into the room that
    // wait needs there. Each node with a limit watches the oldest wait
    // under it that it has no room for, and counts the times bytes of
    // other procs, none of whose waits is older, go through it while that
    // wait waits: once the count reaches the skip bound, that wait holds
    // the node's one reservation, until it ends.

    /// Whether `bytes` more counted against `through` by `me`, or by no
    /// proc, would go through now: every node at or above `through` has
    /// room for them, and no node there holds a reservation for a wait of
    /// another proc whose room they would eat into. A node that has
    /// retired admits anything: a wait that named it ended, and its proc
    /// tries again against the root.
    pub(super) fn admits(&self, me: Option<ProcId>, through: BudgetId, bytes: usize) -> bool {
        self.admits_beside(me, through, bytes, &Seq::new())
    }

    /// [`admits`](Self::admits), with the room of each node in `promised`
    /// smaller by the bytes promised there: whether the bytes go through
    /// beside them.
    pub(super) fn admits_beside(
        &self,
        me: Option<ProcId>,
        through: BudgetId,
        bytes: usize,
        promised: &Promised,
    ) -> bool {
        if !self.contains(through) {
            return true;
        }
        let mut at = Some(through);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get(id.0)) else {
                break;
            };
            let here = at.expect("found above");
            let mut room = node.limit - node.used;
            for place in 0..promised.len() {
                let &(of, bytes) = promised.get(place).expect("within the length");
                if of == here {
                    room = room.saturating_sub(bytes);
                }
            }
            if room < bytes {
                return false;
            }
            // Nothing eats into a reservation's room but bytes.
            if bytes > 0
                && let Watch::Reserved { armed } = node.watch
                && let Some(held) = self.waits.get(&armed)
                && Some(held.by) != me
                && bytes.checked_add(held.need).is_none_or(|both| room < both)
            {
                return false;
            }
            at = node.parent;
            // Without its rule, only the node the bytes are counted against
            // is asked.
            #[cfg(feature = "explore")]
            if without!(self, AdmitsOwnOnly) {
                at = None;
            }
        }
        true
    }

    /// Adds `wait`'s bytes to what is promised at each node with a limit
    /// at or above its node.
    pub(super) fn promise(&self, wait: &Wait, promised: &mut Promised) {
        let limited = self.limited(wait.through);
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            let mut found = false;
            for place in 0..promised.len() {
                let entry = promised.get_mut(place).expect("within the length");
                if entry.0 == node {
                    entry.1 = entry.1.saturating_add(wait.need);
                    found = true;
                }
            }
            if !found {
                promised.push((node, wait.need));
            }
        }
    }

    /// The proc whose wait holds `node`'s reservation, if one does.
    pub(super) fn reservation(&self, node: BudgetId) -> Option<ProcId> {
        let Watch::Reserved { armed } = self.nodes.get(node.0)?.watch else {
            return None;
        };
        Some(self.waits.get(&armed)?.by)
    }

    /// The wait for room armed at `armed`.
    pub(super) fn wait_at(&self, armed: u64) -> Option<&Wait> {
        self.waits.get(&armed)
    }

    /// Every wait for room, oldest first.
    pub(super) fn waits(&self) -> impl Iterator<Item = (u64, &Wait)> {
        self.waits.iter().map(|(&armed, wait)| (armed, wait))
    }

    /// `by`'s waits for room, oldest first.
    pub(super) fn waits_of(&self, by: ProcId) -> impl Iterator<Item = (u64, &Wait)> {
        self.matching(WaitKey::By(by))
    }

    /// `by`'s wait for room for `want`, if it waits for it.
    pub(super) fn wait_for(&self, by: ProcId, want: Want) -> Option<(u64, &Wait)> {
        self.matching(WaitKey::For(by, want)).next()
    }

    /// The waits for room to send or post on `link`, oldest first.
    pub(super) fn waits_on(&self, link: Id<Link>) -> impl Iterator<Item = (u64, &Wait)> {
        self.matching(WaitKey::On(link))
    }

    /// The waits that name `key`. With no wait in the world, which is the
    /// common case on a packet's path, that is the queue's length, read
    /// once, and no look in its index.
    fn matching(&self, key: WaitKey) -> impl Iterator<Item = (u64, &Wait)> {
        (!self.waits.is_empty())
            .then(|| self.waits.matching(key))
            .into_iter()
            .flatten()
    }

    /// Whether `wait`'s bytes could ever go through: they are no more than
    /// the least limit at or above its node.
    fn could_fit(&self, wait: &Wait) -> bool {
        wait.need <= self.whole(wait.through)
    }

    /// Puts `wait`, armed at `armed`, in the queue, under each node with a
    /// limit at or above its node unless it could never fit there, and
    /// brings those nodes' watches up to date.
    pub(super) fn wait(&mut self, armed: u64, wait: Wait) {
        let fits = self.could_fit(&wait);
        self.waits.insert(armed, wait);
        if fits {
            self.place(wait.through, armed);
        }
        self.watch_above(wait.through, None);
    }

    /// Notes that the step of the proc of the wait armed at `armed` asked
    /// for it again, and sets what it needs to `need`. It keeps its age,
    /// and its reservations while it could still fit. Returns the nodes
    /// whose reservation it gave up.
    pub(super) fn renew(&mut self, armed: u64, need: usize) -> Seq<BudgetId, NODES> {
        let Some(&waited) = self.waits.get(&armed) else {
            return Seq::new();
        };
        let wait = Wait {
            need,
            asked: true,
            ..waited
        };
        self.waits.replace(&armed, wait);
        let freed = if self.could_fit(&wait) {
            self.place(wait.through, armed);
            Seq::new()
        } else {
            self.unplace(wait.through, armed)
        };
        self.watch_above(wait.through, None);
        freed
    }

    /// Ends the step of `by` for its waits for room: each wait the step
    /// asked for stays, and the others end. Returns the nodes whose
    /// reservation one of those held.
    pub(super) fn settle(&mut self, by: ProcId) -> Seq<BudgetId, NODES> {
        let mut mine: Seq<(u64, bool), WAITS> = Seq::new();
        for (armed, wait) in self.waits_of(by) {
            mine.push((armed, wait.asked));
        }
        let mut freed: Seq<BudgetId, NODES> = Seq::new();
        for at in 0..mine.len() {
            let (armed, asked) = *mine.get(at).expect("within the length");
            if asked {
                if let Some(&wait) = self.waits.get(&armed) {
                    self.waits.replace(
                        &armed,
                        Wait {
                            asked: false,
                            ..wait
                        },
                    );
                }
            } else if let Some((_, left)) = self.unwait(armed) {
                for at in 0..left.len() {
                    freed.push(*left.get(at).expect("within the length"));
                }
            }
        }
        freed
    }

    /// Takes the wait armed at `armed` out of the queue, and returns it
    /// with the nodes whose reservation it held, whose watches now name the
    /// next wait.
    pub(super) fn unwait(&mut self, armed: u64) -> Option<(Wait, Seq<BudgetId, NODES>)> {
        let wait = self.waits.remove(&armed)?;
        let freed = self.unplace(wait.through, armed);
        Some((wait, freed))
    }

    /// Puts the wait armed at `armed` under each node with a limit at or
    /// above `through`.
    fn place(&mut self, through: BudgetId, armed: u64) {
        let limited = self.limited(through);
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            self.under.insert((node, armed), ());
        }
    }

    /// Takes the wait armed at `armed` from under each node with a limit
    /// at or above `through`, and out of each of their watches that names
    /// it, which then name the next wait. Returns the nodes whose
    /// reservation it held.
    fn unplace(&mut self, through: BudgetId, armed: u64) -> Seq<BudgetId, NODES> {
        let mut freed = Seq::new();
        let limited = self.limited(through);
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            self.under.remove(&(node, armed));
            let watch = self.watch(node);
            if watch.armed() == Some(armed) {
                if let Watch::Reserved { .. } = watch {
                    freed.push(node);
                }
                self.set_watch(node, Watch::Clear);
                self.note(node, None, false);
            }
        }
        freed
    }

    /// The invariant of the index and the watches: every entry of `under`
    /// names a wait in the queue and a node with a limit at or above that
    /// wait's node, every wait that could fit is under each such node, and
    /// every node's watch names a wait that is under it. `place`, `unplace`
    /// and `note` are the only writers of the two.
    #[cfg(any(test, kani))]
    pub(super) fn waits_hold(&self) -> bool {
        for (&(node, armed), ()) in self.under.iter() {
            let Some(wait) = self.waits.get(&armed) else {
                return false;
            };
            let limited = self.limited(wait.through);
            if !limited.iter().any(|&above| above == node) {
                return false;
            }
        }
        for (armed, wait) in self.waits() {
            if self.could_fit(wait) {
                let limited = self.limited(wait.through);
                for at in 0..limited.len() {
                    let node = *limited.get(at).expect("within the length");
                    if self.under.get(&(node, armed)).is_none() {
                        return false;
                    }
                }
            }
        }
        for (id, node) in self.nodes.iter() {
            if let Some(armed) = node.watch.armed()
                && self.under.get(&(BudgetId(id), armed)).is_none()
            {
                return false;
            }
        }
        true
    }

    /// The ages of every wait under a node with a limit at or above
    /// `node`, each once, oldest first: the waits that room freed at `node`
    /// may serve.
    pub(super) fn waiting(&self, node: BudgetId) -> Seq<u64, WAITS> {
        if self.waits.is_empty() {
            return Seq::new();
        }
        // A wait is under every node with a limit at or above its own node,
        // so the waits under the topmost node with a limit at or above
        // `node` are all the waits under any of them: one range of the
        // index, oldest first, with nothing to merge or sort.
        let mut top = None;
        let mut at = Some(node);
        for _ in 0..self.nodes.len() {
            let Some(here) = at else { break };
            let Some(of) = self.nodes.get(here.0) else {
                break;
            };
            if of.limit < usize::MAX {
                top = Some(here);
            }
            at = of.parent;
        }
        let mut waiting: Seq<u64, WAITS> = Seq::new();
        if let Some(top) = top {
            for (&(_, armed), ()) in self.under.range((top, 0)..=(top, u64::MAX)) {
                waiting.push(armed);
            }
        }
        waiting
    }

    /// What `node` knows of its oldest wait it has no room for.
    fn watch(&self, node: BudgetId) -> Watch {
        self.nodes
            .get(node.0)
            .map_or(Watch::Clear, |node| node.watch)
    }

    fn set_watch(&mut self, node: BudgetId, watch: Watch) {
        if let Some(&found) = self.nodes.get(node.0)
            && found.watch != watch
        {
            self.nodes.replace(node.0, Node { watch, ..found });
        }
    }

    /// The node `at` names, with its id, if it has not retired: a copy, to
    /// change and put back with `replace`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result.is_some() == (at.is_some() && self.lookup(at.unwrap()).is_some()),
            result.is_some() ==> result.unwrap().0 == at.unwrap()
                && result.unwrap().1 == self.lookup(at.unwrap()).unwrap()
    ))]
    fn found(&self, at: Option<BudgetId>) -> Option<(BudgetId, Node)> {
        let here = at?;
        let node = self.nodes.get(here.0)?;
        Some((here, *node))
    }

    /// The age of the oldest wait under `node` that `node` itself has no
    /// room for, other than `me`'s.
    fn oldest_short(&self, node: BudgetId, me: Option<ProcId>) -> Option<u64> {
        self.nodes.get(node.0)?;
        for (&(_, armed), ()) in self.under.range((node, 0)..=(node, u64::MAX)) {
            if let Some(wait) = self.waits.get(&armed)
                && Some(wait.by) != me
                && !self.has_room(node, wait.need)
            {
                return Some(armed);
            }
        }
        None
    }

    /// Brings the watch of each node with a limit at or above `through` up
    /// to date.
    fn watch_above(&mut self, through: BudgetId, me: Option<ProcId>) {
        let limited = self.limited(through);
        for at in 0..limited.len() {
            self.note(*limited.get(at).expect("within the length"), me, false);
        }
    }

    /// Brings `node`'s watch up to date: it names the oldest wait under it
    /// that it has no room for, other than `me`'s, counting one more pass
    /// if `passed`, and a wait passed over as many times as the skip bound
    /// takes the node's reservation. A reservation stands until its wait
    /// ends.
    fn note(&mut self, node: BudgetId, me: Option<ProcId>, passed: bool) {
        let watch = self.watch(node);
        if let Watch::Reserved { .. } = watch {
            return;
        }
        let Some(armed) = self.oldest_short(node, me) else {
            self.set_watch(node, Watch::Clear);
            return;
        };
        let before = match watch {
            Watch::Passed { armed: was, times } if was == armed => times,
            _ => 0,
        };
        let times = before + usize::from(passed);
        let watch = if times >= self.skips {
            Watch::Reserved { armed }
        } else {
            Watch::Passed { armed, times }
        };
        self.set_watch(node, watch);
    }

    /// Notes that bytes `me` counted against `through` went through: each
    /// node with a limit at or above it whose oldest wait it has no room
    /// for is older than every wait of `me`'s has seen that wait passed
    /// over once more.
    pub(super) fn passed(&mut self, me: ProcId, through: BudgetId) {
        // With no wait for room there is nothing to pass, and no node to
        // walk to.
        if self.waits.is_empty() {
            return;
        }
        // The age of `me`'s oldest wait, looked up once, and only for a
        // node that has a wait to pass.
        let mut mine: Option<Option<u64>> = None;
        let mut at = Some(through);
        for _ in 0..self.nodes.len() {
            let Some(node) = at.and_then(|id| self.nodes.get(id.0)) else {
                break;
            };
            let (here, limited, parent) = (
                at.expect("found above"),
                node.limit < usize::MAX,
                node.parent,
            );
            if limited && let Some(armed) = self.oldest_short(here, Some(me)) {
                let mine =
                    *mine.get_or_insert_with(|| self.waits_of(me).next().map(|(armed, _)| armed));
                if mine.is_none_or(|mine| armed < mine) {
                    self.note(here, Some(me), true);
                }
            }
            at = parent;
        }
    }
}

#[cfg(all(verus_keep_ghost, verus_budget))]
#[path = "../../verification/verus/world/budget.rs"]
pub(super) mod verus_proofs;
