//! Budget nodes: the world's tree of byte counts, the charges made
//! against them, and the waits for room in them.

use fictionet_buf::{Audit, Fork, Id, IndexedArena, IndexedTable, Keys, Seq, Table};

#[cfg(all(verus_keep_ghost, verus_budget))]
use self::verus_proofs::{records, within_limit};
#[cfg(all(verus_keep_ghost, verus_budget))]
use vstd::prelude::*;

use super::core::{CHARGES, NODES, ProcId, WAITS};
use super::link::{Link, LinkEnd, Side};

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

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl Watch {
    /// Whether `other` is the same watch, as `==` says. It is written out
    /// so that Verus reads it.
    fn same(self, other: Watch) -> bool {
        match (self, other) {
            (Watch::Clear, Watch::Clear) => true,
            (
                Watch::Passed { armed, times },
                Watch::Passed {
                    armed: other,
                    times: other_times,
                },
            ) => armed == other && times == other_times,
            (Watch::Reserved { armed }, Watch::Reserved { armed: other }) => armed == other,
            _ => false,
        }
    }

    /// Whether it names the wait armed at `armed`.
    fn names(self, armed: u64) -> bool {
        match self.armed() {
            Some(named) => named == armed,
            None => false,
        }
    }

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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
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
    /// Charges and buffers admitted to a node, some of them moved from
    /// other nodes ([`Budgets::shift`]). A node above both the old node
    /// and the new counts a moved charge already, so each node on the way
    /// up needs room for its own share of the bytes. The wait names the
    /// first node that refused its share, and needs that room there and
    /// in no other node.
    Admit,
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Want {
    /// The link the packet goes on, for a send or a post.
    pub(super) fn link(self) -> Option<Id<Link>> {
        match self {
            Want::Charge | Want::Admit => None,
            Want::Send(end) => Some(end.link),
            Want::Post(link) => Some(link),
        }
    }

    /// Whether `other` is the same want, as `==` says. It is written out
    /// so that Verus reads it.
    fn same(self, other: Want) -> bool {
        match (self, other) {
            (Want::Charge, Want::Charge) | (Want::Admit, Want::Admit) => true,
            (Want::Send(end), Want::Send(other)) => {
                end.link == other.link
                    && matches!(
                        (end.side, other.side),
                        (Side::Inside, Side::Inside) | (Side::Outside, Side::Outside)
                    )
            }
            (Want::Post(link), Want::Post(other)) => link == other,
            _ => false,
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

/// What a wait for room is found by: the proc that waits, the node its
/// bytes count against, or the link its packet goes on.
#[derive(Clone, Copy, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
pub(super) enum WaitKey {
    By(ProcId),
    Through(BudgetId),
    On(Id<Link>),
}

// Wait keys compare and order as a derive would: every proc before every
// node, and every node before every link, each by its id. They are written
// out so that Verus checks them against their specification
// (`verification/verus/world/budget.rs`).
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl PartialEq for WaitKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (WaitKey::By(by), WaitKey::By(other)) => by == other,
            (WaitKey::Through(node), WaitKey::Through(other)) => node == other,
            (WaitKey::On(link), WaitKey::On(other)) => link == other,
            _ => false,
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl WaitKey {
    /// The order of two keys, which `cmp` and `partial_cmp` both give.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures result == verus_proofs::wait_key_order(*self, *other)
    ))]
    fn order(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (WaitKey::By(by), WaitKey::By(other)) => by.0.cmp(&other.0),
            (WaitKey::By(_), _) => std::cmp::Ordering::Less,
            (WaitKey::Through(_), WaitKey::By(_)) => std::cmp::Ordering::Greater,
            (WaitKey::Through(node), WaitKey::Through(other)) => node.0.cmp(&other.0),
            (WaitKey::Through(_), WaitKey::On(_)) => std::cmp::Ordering::Less,
            (WaitKey::On(link), WaitKey::On(other)) => link.cmp(other),
            (WaitKey::On(_), _) => std::cmp::Ordering::Greater,
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
impl Ord for WaitKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order(other)
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for WaitKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.order(other))
    }
}

/// A wait for room is found by its proc, by its node and by its link, each
/// read from the wait itself.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Wait {
    type Key = WaitKey;
    type Keys = [Option<WaitKey>; 3];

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
            Some(WaitKey::Through(self.through)),
            match self.want {
                Want::Charge | Want::Admit => None,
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
#[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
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
                Want::Charge | Want::Admit => {}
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
            result.0.charges_kept(), result.0.waits_kept(),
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
            old(self).charges_kept() ==> final(self).charges_kept(),
            old(self).waits_kept() ==> final(self).waits_kept()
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
    /// and every node above it. Nothing if the node is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn whole(&self, id: BudgetId) -> usize {
        if !self.contains(id) {
            return 0;
        }
        let mut whole = usize::MAX;
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some((_, node)) = self.found(at) else {
                break;
            };
            whole = whole.min(node.limit);
            at = node.parent;
        }
        whole
    }

    /// Whether `id` itself, apart from the nodes above it, has room for
    /// `bytes` more.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
    fn has_room(&self, id: BudgetId, bytes: usize) -> bool {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.node_fits(id); }
        match self.nodes.get(id.0) {
            Some(node) => node.limit - node.used >= bytes,
            None => false,
        }
    }

    /// The parent of `id`, if it has one and is there.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn parent(&self, id: BudgetId) -> Option<BudgetId> {
        self.nodes.get(id.0)?.parent
    }

    /// The nodes with a limit among `id` and the nodes above it, `id`
    /// first: the nodes a charge to `id` needs room in.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn limited(&self, id: BudgetId) -> Seq<BudgetId, NODES> {
        let mut limited = Seq::new();
        let mut at = Some(id);
        for _ in 0..self.nodes.len() {
            let Some((here, node)) = self.found(at) else {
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
                && final(self).holds(result.unwrap())
                && old(self).held_added(*final(self), result.unwrap()),
            result.is_none() ==> *final(self) == *old(self)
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
        proof! { Budgets::nodes_alike(counted@, *self); counted@.held_new(*self, held, id, bytes); }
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
            old(self).nodes_only(*final(self)),
    ))]
    fn count(&mut self, id: BudgetId, bytes: usize) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.charge_walk(id, bytes); }
        let mut at = Some(id);
        #[cfg(feature = "explore")]
        let own_only = without!(self, CountsOwnOnly);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(progress =>
            invariant self.walking(*old(self), id, bytes as int, progress.index@, progress.seq().len() as int),
                old(self).nodes_only(*self),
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
            result.is_some() ==> result.unwrap() == charge.node_of(),
            old(self).nodes_only(*final(self)),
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

    /// Folds `from` into `into`, two charges the tree holds on one node:
    /// `into` stands for the bytes of both, and the tree holds `from` no
    /// more. No node's count changes, so no room is taken and none is
    /// freed. False, with nothing changed, if the tree does not hold both,
    /// if they are on different nodes, or if they are one charge.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).charges_kept(),
        ensures final(self).charges_kept(),
            result ==> old(self).absorbed(*final(self), *old(into), *from, *final(into)),
            !result ==> *final(self) == *old(self) && *final(into) == *old(into)
    ))]
    pub(super) fn absorb(&mut self, into: &mut Charge, from: &Charge) -> bool {
        let Some(bytes) = into.bytes.checked_add(from.bytes) else {
            return false;
        };
        if into.held == from.held
            || into.node != from.node
            || !self.holds_charge(into)
            || !self.holds_charge(from)
        {
            return false;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); Node::keys_compare(); old(self).held_apart(into.held, from.held); }
        self.charges.remove(from.held);
        // Without its rule, the charge that took the bytes stays as it was.
        #[cfg(feature = "explore")]
        if without!(self, FoldDropsBytes) {
            return true;
        }
        into.bytes = bytes;
        self.charges.replace(
            into.held,
            Held {
                node: into.node,
                bytes,
            },
        );
        true
    }

    /// Moves `charge`, which the tree holds, to `to`, a node that is
    /// there: its bytes come off its node and every node above it, and go
    /// on `to` and every node above that, in this one call. A node above
    /// both counts what it counted. So the move takes room only in the
    /// nodes at or above `to` that are not at or above the charge's own
    /// node, and goes through when each of those has room. False, with
    /// every count as it was and the charge on its node, if one has none.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires old(self).valid_tree(), old(self).charges_kept(), old(self).holds(*old(charge)),
            old(self).lookup(old(charge).node_of()).is_some(), old(self).lookup(to).is_some(),
            old(self).refundable(old(charge).node_of(), old(charge).bytes_of()),
        ensures final(self).valid_tree(), final(self).charges_kept(),
            result ==> old(self).shifted(*final(self), *old(charge), *final(charge), to),
            !result ==> *final(charge) == *old(charge) && old(self).recounted(*final(self)),
    ))]
    pub(super) fn shift(&mut self, charge: &mut Charge, to: BudgetId) -> bool {
        let (from, bytes) = (charge.node, charge.bytes);
        // Without its rule, the bytes stay counted where they were.
        let twice = without!(self, MoveCountsTwice);
        if !twice {
            self.uncount(from, bytes);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let lifted = verus_exec_expr!(Ghost(*self));
        if self.room(to) < bytes {
            if !twice {
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { old(self).refunded_room(lifted@, from, bytes); }
                self.count(from, bytes);
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).put_back(lifted@, *self, from, bytes); }
            return false;
        }
        self.count(to, bytes);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let landed = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); Node::keys_compare(); }
        charge.node = to;
        self.charges.replace(charge.held, Held { node: to, bytes });
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! {
            Budgets::nodes_alike(landed@, *self);
            old(self).shift_done(lifted@, landed@, *self, *old(charge), *charge, to);
        }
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
            old(self).nodes_only(*final(self)),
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
                old(self).nodes_only(*self),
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
            !old(self).holds(*charge) ==> *final(self) == *old(self),
            old(self).holds(*charge) ==> old(self).held_removed(*final(self), *charge),
    ))]
    pub(super) fn let_go_of(&mut self, charge: &Charge) {
        if self.holds_charge(charge) {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { BudgetId::ordered(); }
            self.charges.remove(charge.held);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).held_gone(*self, *charge); }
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn end_waits(&mut self, gone: &Seq<BudgetId, NODES>) -> Retired {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); old(self).same_kept(*self); }
        let mut retired = Retired {
            waiters: Seq::new(),
            freed: Seq::new(),
        };
        let mut ended: Seq<u64, WAITS> = Seq::new();
        if !self.none_wait() {
            #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
                invariant self.waits_kept(), verus_proofs::waits_laws(),
            ))]
            for at in 0..gone.len() {
                let node = *gone.get(at).expect("within the length");
                #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
                    invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
                ))]
                for (armed, _) in self.waits.matching(WaitKey::Through(node)) {
                    ended.push(armed);
                }
            }
        }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.kept(), old(self).rewatched(*self),
        ))]
        for at in 0..ended.len() {
            let armed = *ended.get(at).expect("within the length");
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let before = verus_exec_expr!(Ghost(*self));
            if let Some((wait, freed)) = self.unwait(armed) {
                retired.waiters.push(wait.by);
                for at in 0..freed.len() {
                    retired
                        .freed
                        .push(*freed.get(at).expect("within the length"));
                }
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).rewatched_on(before@, *self); }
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
        ensures final(self).valid_tree(), old(self).charged(*final(self), root, bytes),
            old(self).nodes_only(*final(self)),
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
            result == (old(self).lookup(id).is_some() && bytes > 0),
            old(self).nodes_only(*final(self)),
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
            !result ==> *final(self) == *old(self),
            old(self).nodes_only(*final(self)),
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
    pub(super) fn admits(&self, me: Option<ProcId>, through: BudgetId, bytes: usize) -> bool {
        self.admits_beside(me, through, bytes, &Seq::new())
    }

    /// [`admits`](Self::admits), with the room of each node in `promised`
    /// smaller by the bytes promised there: whether the bytes go through
    /// beside them.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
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
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.counts_fit(),
        ))]
        for _ in 0..self.nodes.len() {
            let Some((here, node)) = self.found(at) else {
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.node_fits(here); }
            if !self.admits_at(me, here, node, bytes, promised) {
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

    /// Whether `node`, which is the node `here`, admits `bytes` more of
    /// `me`'s beside what is promised there: it has room for them, and
    /// holds no reservation for a wait of another proc whose room they
    /// would eat into. The nodes above it are not asked.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires verus_proofs::within_limit(node),
    ))]
    fn admits_at(
        &self,
        me: Option<ProcId>,
        here: BudgetId,
        node: Node,
        bytes: usize,
        promised: &Promised,
    ) -> bool {
        let mut room = node.limit - node.used;
        for place in 0..promised.len() {
            let &(of, taken) = promised.get(place).expect("within the length");
            if of == here {
                room = room.saturating_sub(taken);
            }
        }
        room >= bytes && !self.reserved_from(node.watch, me, bytes, room)
    }

    /// Whether `node` alone admits `bytes` more of `me`'s beside what is
    /// promised there, as each node at or above a charge's node is asked
    /// ([`admits_beside`](Self::admits_beside)): what a wait to
    /// [admit](Want::Admit) waits for. A node that has retired admits
    /// anything.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
    pub(super) fn admits_in(
        &self,
        me: Option<ProcId>,
        node: BudgetId,
        bytes: usize,
        promised: &Promised,
    ) -> bool {
        let Some((here, found)) = self.found(Some(node)) else {
            return true;
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { self.node_fits(here); }
        self.admits_at(me, here, found, bytes, promised)
    }

    /// Whether a group goes through when `me`, or no proc, admits it to
    /// `to`: whether every node at or above `to` admits its share of the
    /// group, the bytes it would newly count. `fresh` bytes are charged
    /// anew, and count in every node. Each charge in `moved`, by its node
    /// and its bytes, moves to `to` ([`shift`](Self::shift)): it counts
    /// already in each node at or above its own, and newly in the others.
    ///
    /// `Ok` if the group goes through, with the first node at or above
    /// `to` that counts all of it already, if there is one: it and the
    /// nodes above it were not asked, and take no bytes. `Err` with the
    /// first node that does not admit its share, and that share.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
    pub(super) fn admits_group(
        &self,
        me: Option<ProcId>,
        to: BudgetId,
        fresh: usize,
        moved: &Promised,
    ) -> Result<Option<BudgetId>, (BudgetId, usize)> {
        let mut at = Some(to);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.counts_fit(),
        ))]
        for _ in 0..self.nodes.len() {
            let Some((here, node)) = self.found(at) else {
                break;
            };
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { self.node_fits(here); }
            let mut share = fresh;
            for place in 0..moved.len() {
                let &(from, bytes) = moved.get(place).expect("within the length");
                if !(from == here || self.is_under(from, here)) {
                    share = share.saturating_add(bytes);
                }
            }
            if share == 0 {
                return Ok(Some(here));
            }
            if !self.admits_at(me, here, node, share, &Seq::new()) {
                return Err((here, share));
            }
            at = node.parent;
        }
        Ok(None)
    }

    /// Whether a node whose watch is `watch`, with `room` left, holds a
    /// reservation for a wait of a proc other than `me` that `bytes` more
    /// would eat into. Nothing eats into a reservation's room but bytes.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    fn reserved_from(&self, watch: Watch, me: Option<ProcId>, bytes: usize, room: usize) -> bool {
        if bytes == 0 {
            return false;
        }
        let Watch::Reserved { armed } = watch else {
            return false;
        };
        let Some(held) = self.waits.get(&armed) else {
            return false;
        };
        if Self::is_by(held, me) {
            return false;
        }
        match bytes.checked_add(held.need) {
            Some(both) => room < both,
            None => true,
        }
    }

    /// Whether `wait` needs its bytes of room in `node`, a node with a
    /// limit at or above its own: any wait but one to
    /// [admit](Want::Admit), which needs room in the node it names and in
    /// no node above it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    fn needs(wait: &Wait, node: BudgetId) -> bool {
        match wait.want {
            Want::Admit => wait.through == node,
            Want::Charge | Want::Send(_) | Want::Post(_) => true,
        }
    }

    /// Adds `wait`'s bytes to what is promised at each node with a limit
    /// at or above its node that it needs room in.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn promise(&self, wait: &Wait, promised: &mut Promised) {
        let limited = self.limited(wait.through);
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            if !Self::needs(wait, node) {
                continue;
            }
            let mut found = false;
            let places = promised.len();
            #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
                invariant promised@.len() == places,
            ))]
            for place in 0..places {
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn wait_at(&self, armed: u64) -> Option<&Wait> {
        self.waits.get(&armed)
    }

    /// Every wait for room, oldest first.
    pub(super) fn waits(&self) -> impl Iterator<Item = (u64, &Wait)> {
        self.waits.iter().map(|(&armed, wait)| (armed, wait))
    }

    /// Whether no proc waits for room: the common case on a packet's path,
    /// read from the queue's length with no look in its index.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn none_wait(&self) -> bool {
        self.waits.is_empty()
    }

    /// `by`'s waits for room, oldest first.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires self.waits_kept(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result) is Some,
    ))]
    pub(super) fn waits_of(&self, by: ProcId) -> impl Iterator<Item = (u64, &Wait)> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        self.waits.matching(WaitKey::By(by))
    }

    /// `by`'s wait for room for `want`, if it waits for it.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.waits_kept(),
    ))]
    pub(super) fn wait_for(&self, by: ProcId, want: Want) -> Option<(u64, Wait)> {
        if self.none_wait() {
            return None;
        }
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (armed, wait) in self.waits_of(by) {
            if wait.want.same(want) {
                return Some((armed, *wait));
            }
        }
        None
    }

    /// The waits for room to send or post on `link`, oldest first.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        requires self.waits_kept(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result) is Some,
    ))]
    pub(super) fn waits_on(&self, link: Id<Link>) -> impl Iterator<Item = (u64, &Wait)> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        self.waits.matching(WaitKey::On(link))
    }

    /// Whether `wait`'s bytes could ever go through: they are no more than
    /// the least limit at or above its node.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    fn could_fit(&self, wait: &Wait) -> bool {
        wait.need <= self.whole(wait.through)
    }

    /// Puts `wait`, armed at `armed`, in the queue, under each node with a
    /// limit at or above its node unless it could never fit there, and
    /// brings those nodes' watches up to date.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn wait(&mut self, armed: u64, wait: Wait) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let fits = self.could_fit(&wait);
        self.waits.insert(armed, wait);
        if fits {
            self.place(wait.through, armed);
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let placed = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).same_kept(placed@); }
        self.watch_above(wait.through, None);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).rewatched_on(placed@, *self); }
    }

    /// Notes that the step of the proc of the wait armed at `armed` asked
    /// for it again, and sets what it needs to `need`. It keeps its age,
    /// and its reservations while it could still fit. Returns the nodes
    /// whose reservation it gave up.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn renew(&mut self, armed: u64, need: usize) -> Seq<BudgetId, NODES> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let Some(&waited) = self.waits.get(&armed) else {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).same_kept(*self); }
            return Seq::new();
        };
        let wait = Wait {
            need,
            asked: true,
            ..waited
        };
        self.waits.replace(&armed, wait);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let replaced = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).same_kept(replaced@); }
        let freed = if self.could_fit(&wait) {
            self.place(wait.through, armed);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).same_kept(*self); }
            Seq::new()
        } else {
            let freed = self.unplace(wait.through, armed);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).rewatched_on(replaced@, *self); }
            freed
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let unplaced = verus_exec_expr!(Ghost(*self));
        self.watch_above(wait.through, None);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).rewatched_on(unplaced@, *self); }
        freed
    }

    /// Ends the step of `by` for its waits for room: each wait the step
    /// asked for stays, and the others end. Returns the nodes whose
    /// reservation one of those held.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn settle(&mut self, by: ProcId) -> Seq<BudgetId, NODES> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let mut mine: Seq<(u64, bool), WAITS> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (armed, wait) in self.waits_of(by) {
            mine.push((armed, wait.asked));
        }
        let mut freed: Seq<BudgetId, NODES> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.kept(), old(self).rewatched(*self),
                verus_proofs::waits_laws(),
        ))]
        for at in 0..mine.len() {
            let (armed, asked) = *mine.get(at).expect("within the length");
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let before = verus_exec_expr!(Ghost(*self));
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
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! { before@.same_kept(*self); }
            } else if let Some((_, left)) = self.unwait(armed) {
                for at in 0..left.len() {
                    freed.push(*left.get(at).expect("within the length"));
                }
            }
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).rewatched_on(before@, *self); }
        }
        freed
    }

    /// Takes the wait armed at `armed` out of the queue, and returns it
    /// with the nodes whose reservation it held, whose watches now name the
    /// next wait.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn unwait(&mut self, armed: u64) -> Option<(Wait, Seq<BudgetId, NODES>)> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let Some(wait) = self.waits.remove(&armed) else {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).same_kept(*self); }
            return None;
        };
        #[cfg(all(verus_keep_ghost, verus_budget))]
        let removed = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).same_kept(removed@); }
        let freed = self.unplace(wait.through, armed);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).rewatched_on(removed@, *self); }
        Some((wait, freed))
    }

    /// Puts the wait armed at `armed` under each node with a limit at or
    /// above `through`.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        ensures *final(self) == (Budgets { under: final(self).under, ..*old(self) }),
    ))]
    fn place(&mut self, through: BudgetId, armed: u64) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let limited = self.limited(through);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant *self == (Budgets { under: self.under, ..*old(self) }),
                verus_proofs::waits_laws(),
        ))]
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            self.under.insert((node, armed), ());
        }
    }

    /// Takes the wait armed at `armed` from under each node with a limit
    /// at or above `through`, and out of each of their watches that names
    /// it, which then name the next wait. Returns the nodes whose
    /// reservation it held.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    fn unplace(&mut self, through: BudgetId, armed: u64) -> Seq<BudgetId, NODES> {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::waits_ordered(); }
        let mut freed = Seq::new();
        let limited = self.limited(through);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.kept(), old(self).rewatched(*self),
                verus_proofs::waits_laws(),
        ))]
        for at in 0..limited.len() {
            let node = *limited.get(at).expect("within the length");
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let start = verus_exec_expr!(Ghost(*self));
            self.under.remove(&(node, armed));
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let removed = verus_exec_expr!(Ghost(*self));
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { start@.same_kept(removed@); old(self).rewatched_on(start@, removed@); }
            let watch = self.watch(node);
            if watch.names(armed) {
                if let Watch::Reserved { .. } = watch {
                    freed.push(node);
                }
                self.set_watch(node, Watch::Clear);
                #[cfg(all(verus_keep_ghost, verus_budget))]
                let cleared = verus_exec_expr!(Ghost(*self));
                self.note(node, None, false);
                #[cfg(all(verus_keep_ghost, verus_budget))]
                proof! {
                    old(self).rewatched_on(removed@, cleared@);
                    old(self).rewatched_on(cleared@, *self);
                }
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    pub(super) fn waiting(&self, node: BudgetId) -> Seq<u64, WAITS> {
        let mut waiting: Seq<u64, WAITS> = Seq::new();
        if self.none_wait() {
            return waiting;
        }
        // A wait is under every node with a limit at or above its own node,
        // so the waits under the topmost node with a limit at or above
        // `node` are all the waits under any of them: one range of the
        // index, oldest first, with nothing to merge or sort.
        let limited = self.limited(node);
        if limited.is_empty() {
            return waiting;
        }
        let top = *limited.get(limited.len() - 1).expect("within the length");
        let under = self.under_node(top);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (under, _) in under {
            waiting.push(under.1);
        }
        waiting
    }

    /// The index's entries for the waits under `node`, oldest first.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(result =>
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result) is Some,
    ))]
    fn under_node(&self, node: BudgetId) -> impl Iterator<Item = (&(BudgetId, u64), &())> {
        let all = (node, 0)..=(node, u64::MAX);
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { verus_proofs::under_bounds(node, all); }
        self.under.range(all)
    }

    /// What `node` knows of its oldest wait it has no room for.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    fn watch(&self, node: BudgetId) -> Watch {
        match self.nodes.get(node.0) {
            Some(node) => node.watch,
            None => Watch::Clear,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    fn set_watch(&mut self, node: BudgetId, watch: Watch) {
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).same_kept(*self); }
        let Some(&found) = self.nodes.get(node.0) else {
            return;
        };
        if found.watch.same(watch) {
            return;
        }
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { BudgetId::ordered(); Node::keys_compare(); }
        self.nodes.replace(node.0, Node { watch, ..found });
        #[cfg(all(verus_keep_ghost, verus_budget))]
        proof! { old(self).watch_set(*self, node, watch); }
    }

    /// The node at `at`, if `at` names one that is there.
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
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.counts_fit(),
    ))]
    fn oldest_short(&self, node: BudgetId, me: Option<ProcId>) -> Option<u64> {
        if !self.contains(node) {
            return None;
        }
        let under = self.under_node(node);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
                self.counts_fit(),
        ))]
        for (under, _) in under {
            let Some(wait) = self.waits.get(&under.1) else {
                continue;
            };
            if !Self::is_by(wait, me)
                && Self::needs(wait, node)
                && !self.has_room(node, wait.need)
            {
                return Some(under.1);
            }
        }
        None
    }

    /// Whether `wait` is `me`'s.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_verify)]
    fn is_by(wait: &Wait, me: Option<ProcId>) -> bool {
        match me {
            Some(me) => wait.by == me,
            None => false,
        }
    }

    /// Brings the watch of each node with a limit at or above `through` up
    /// to date.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    fn watch_above(&mut self, through: BudgetId, me: Option<ProcId>) {
        let limited = self.limited(through);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.kept(), old(self).rewatched(*self),
        ))]
        for at in 0..limited.len() {
            #[cfg(all(verus_keep_ghost, verus_budget))]
            let before = verus_exec_expr!(Ghost(*self));
            self.note(*limited.get(at).expect("within the length"), me, false);
            #[cfg(all(verus_keep_ghost, verus_budget))]
            proof! { old(self).rewatched_on(before@, *self); }
        }
    }

    /// Brings `node`'s watch up to date: it names the oldest wait under it
    /// that it has no room for, other than `me`'s, counting one more pass
    /// if `passed`, and a wait passed over as many times as the skip bound
    /// takes the node's reservation. A reservation stands until its wait
    /// ends.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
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
        let times = if passed {
            before.saturating_add(1)
        } else {
            before
        };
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
    /// over once more. For a group with charges moved from other nodes,
    /// `short_of` is the first node that counted all of it already
    /// ([`admits_group`](Self::admits_group)): the bytes took no room
    /// there or above, and passed no wait.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).rewatched(*final(self)),
    ))]
    pub(super) fn passed(&mut self, me: ProcId, through: BudgetId, short_of: Option<BudgetId>) {
        // With no wait for room there is nothing to pass, and no node to
        // walk to.
        if self.none_wait() {
            return;
        }
        // The age of `me`'s oldest wait, looked up once, and only for a
        // node that has a wait to pass.
        let mut mine: Option<Option<u64>> = None;
        let limited = self.limited(through);
        #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
            invariant self.kept(), old(self).rewatched(*self),
        ))]
        for at in 0..limited.len() {
            let here = *limited.get(at).expect("within the length");
            match short_of {
                Some(top) if top == here || self.is_under(top, here) => break,
                Some(_) | None => {}
            }
            if let Some(armed) = self.oldest_short(here, Some(me)) {
                let oldest = match mine {
                    Some(oldest) => oldest,
                    None => self.oldest_of(me),
                };
                mine = Some(oldest);
                let older = match oldest {
                    Some(oldest) => armed < oldest,
                    None => true,
                };
                if older {
                    #[cfg(all(verus_keep_ghost, verus_budget))]
                    let before = verus_exec_expr!(Ghost(*self));
                    self.note(here, Some(me), true);
                    #[cfg(all(verus_keep_ghost, verus_budget))]
                    proof! { old(self).rewatched_on(before@, *self); }
                }
            }
        }
    }

    /// The age of `by`'s oldest wait for room, if it has one.
    #[cfg_attr(all(verus_keep_ghost, verus_budget), verus_spec(
        requires self.waits_kept(),
    ))]
    #[allow(
        clippy::manual_map,
        reason = "Verus reads a match, and not a closure passed to map"
    )]
    fn oldest_of(&self, by: ProcId) -> Option<u64> {
        let mut mine = self.waits_of(by);
        match mine.next() {
            Some((armed, _)) => Some(armed),
            None => None,
        }
    }
}

#[cfg(all(verus_keep_ghost, verus_budget))]
#[path = "../../verification/verus/world/budget.rs"]
pub(super) mod verus_proofs;
