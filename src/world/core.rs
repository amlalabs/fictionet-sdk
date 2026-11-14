//! The core: everything in a world but its state and its procs' parts. It
//! has no type parameter: it is ids, integers and packets.
//!
//! Each fact is kept once, in the value it belongs to: a proc's wake and
//! parent in its slot, an end's owner and a link's paying node in the
//! link, an ask's proc in the ask, a node's parent in the node. What the
//! core looks up the other way, the wakes in time order, a proc's
//! children, ends and asks, a node's links, it asks of the arena that
//! holds those values: an [`IndexedArena`], which finds its values by the
//! keys they name. It keeps a tree of them in a normal build and scans
//! its values under Kani, so no call walks every proc or every link in a
//! normal build, and the core's code is the same text in both. The core
//! keeps one table of its own, for what is a queue and nothing else: the
//! waits to post to each inbox that is full. The waits for room in budget
//! nodes are one queue too, which [`Budgets`] keeps beside the tree.

use fictionet_buf::{
    Arena, Audit, Fifo, Fork, Id, IndexedArena, IndexedTable, Keys, PairedArena, Seq,
};
#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

use super::Misstep;
use super::ask::{AskId, Asked};
use super::attach::{AttachId, Attached, Input};
use super::basis::{Basis, Lives};
use super::budget::{BudgetId, Budgets, Promised, Wait, Want};
use super::link::{Ends, Link, LinkEnd, LinkKey, Queued, Side, cost};
use crate::time::Instant;
use crate::{AttachError, Packet};

// Proof sizes. Each container in the core is an array of a fixed number of
// places under Kani and grows as it needs in every other build, where these
// numbers mean nothing. Each is the fewest places the core's harnesses
// fill, and the largest harness sets it: the room harness, with two procs,
// a limited node, the root and each proc's own node. The step and
// `wake_at` harnesses run one proc and leave the rest of the places empty.
// A harness that needs more fails loudly when a container fills, and
// raises the number here. A list the core makes while it works is as long
// as what it lists can be.

/// Procs: the room harness runs two. Each proc's part, its place in the
/// ready queue, its wake, and the procs a scan lists are bounded by it.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const PROCS: usize = 2;

/// Waits for room: the room harnesses' one waiter has one, under one node
/// with a limit. It bounds the queue of waits and its index.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const WAITS: usize = PROCS;

/// Budget nodes: the root, a limited node, and two procs' own nodes.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const NODES: usize = 4;

/// Charges not given back: the room harnesses' two procs hold at most one
/// each at a time. In each, the waiter holds at most one charge, its three
/// bytes or the room it waited for, and the other proc charges once, or
/// a second time only after it gave its first charge back. The step and
/// `wake_at` harnesses
/// charge nothing. The explorer runs the grown form, where this number
/// means nothing.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const CHARGES: usize = PROCS;

/// Links: no harness makes one, and one keeps the type usable.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const LINKS: usize = 1;

/// Packets queued at one end of a link: no harness queues one.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const QUEUED: usize = 1;

/// Attachments: no harness attaches a sandbox.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const ATTACHMENTS: usize = 1;

/// Asks in flight: no harness asks.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const ASKS: usize = 1;

/// Procs one step spawns: no harness spawns one in a step.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const SPAWNED: usize = 1;

/// Link ends, two to a link.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
const ENDS: usize = 2 * LINKS;

/// The name of a proc: a part a world runs, spawned with
/// [`World::spawn`](super::World::spawn) or [`Env::spawn`](super::Env::spawn).
#[derive(Clone, Copy, Debug, Eq, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub struct ProcId(pub(super) Id<ProcKeyed>);

// Proc ids compare, order and hash as their arena ids do. The comparisons
// are written out, as the derive wrote them, so that Verus checks them
// against their specification (`verification/verus/world/core.rs`).
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl PartialEq for ProcId {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Ord for ProcId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for ProcId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.0.cmp(&other.0))
    }
}

impl std::hash::Hash for ProcId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.0, state);
    }
}

impl ProcId {
    /// The slot the proc sits in, where the world keeps its part.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    pub(super) fn index(self) -> usize {
        self.0.index()
    }

    /// The id a spawn that made nothing returns: it names no proc, and
    /// never will ([`Id::detached`]).
    pub(super) fn detached() -> ProcId {
        ProcId(Id::detached())
    }
}

/// A proc's wake time, with the number of wakes armed before it, which
/// orders wakes at one time.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Wake {
    pub(super) at: Instant,
    pub(super) arming: u64,
}

/// A proc's wait to post to an inbox, kept under the inbox and the age of
/// the wait: who waits, and what its packet needs.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Poster {
    pub(super) by: ProcId,
    pub(super) need: usize,
}

/// Where a wait to post sits in the posts table: under the inbox it
/// posts to, and then the arming that orders it among that inbox's
/// waits, oldest first.
#[derive(Clone, Copy, Eq, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub(super) struct PostKey {
    pub(super) link: Id<Link>,
    pub(super) armed: u64,
}

// Post keys compare, order and hash as the derive did: by inbox and then
// arming. They are written out so that Verus checks them against their
// specification (`verification/verus/world/core.rs`).
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl PartialEq for PostKey {
    fn eq(&self, other: &Self) -> bool {
        self.link == other.link && self.armed == other.armed
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl PostKey {
    /// The order of two keys, which `cmp` and `partial_cmp` both give.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == verus_proofs::post_order(*self, *other)
    ))]
    fn order(&self, other: &Self) -> std::cmp::Ordering {
        match self.link.cmp(&other.link) {
            std::cmp::Ordering::Equal => self.armed.cmp(&other.armed),
            order => order,
        }
    }

    /// Every key under the inbox `link`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures verus_proofs::all_of(link, result)
    ))]
    fn all_of(link: Id<Link>) -> std::ops::RangeInclusive<PostKey> {
        let all = PostKey { link, armed: 0 }..=PostKey {
            link,
            armed: u64::MAX,
        };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::all_of_bounds(link, all); }
        all
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl Ord for PostKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order(other)
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for PostKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.order(other))
    }
}

impl std::hash::Hash for PostKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.link.hash(state);
        self.armed.hash(state);
    }
}

/// A wait to post is found by the proc that waits.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Poster {
    type Key = ProcId;
    type Keys = [Option<ProcId>; 1];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            [Some(self.by)]
        }
    }

    fn keys(&self) -> Self::Keys {
        [Some(self.by)]
    }
}

/// What a proc is found by: its wake, so that the procs' arena lists the
/// wakes in time and then arming order ahead of every parent, or its
/// parent.
#[derive(Clone, Copy, Eq)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) enum ProcKey {
    Wake(Instant, u64),
    Parent(ProcId),
}

// Keys compare and order as the derive did: every wake before every
// parent, wakes by time and then arming, parents by proc id. They are
// written out so that Verus checks them against their specification.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl PartialEq for ProcKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) => {
                at == other_at && arming == other_arming
            }
            (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) => parent == other_parent,
            _ => false,
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl ProcKey {
    /// The order of two keys, which `cmp` and `partial_cmp` both give.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == verus_proofs::key_order(*self, *other)
    ))]
    fn order(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) => {
                match at.cmp(other_at) {
                    std::cmp::Ordering::Equal => arming.cmp(other_arming),
                    order => order,
                }
            }
            (ProcKey::Wake(..), ProcKey::Parent(_)) => std::cmp::Ordering::Less,
            (ProcKey::Parent(_), ProcKey::Wake(..)) => std::cmp::Ordering::Greater,
            (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) => {
                parent.0.cmp(&other_parent.0)
            }
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Ord for ProcKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order(other)
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for ProcKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.order(other))
    }
}

/// A proc is found by its [`ProcKeyed::wake`] and its parent, which stay
/// the one copy of each: a proc has one wake at most, as it has one slot.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for ProcKeyed {
    type Key = ProcKey;
    type Keys = [Option<ProcKey>; 2];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            self.key_places()
        }
    }

    #[allow(
        clippy::manual_map,
        reason = "Verus reads a match, and not a closure passed to map"
    )]
    #[allow(
        clippy::let_and_return,
        reason = "Verus proves the keys equal to their specification before they are returned"
    )]
    fn keys(&self) -> Self::Keys {
        let keys = [
            match self.wake {
                Some(wake) => Some(ProcKey::Wake(wake.at, wake.arming)),
                None => None,
            },
            match self.parent {
                Some(parent) => Some(ProcKey::Parent(parent)),
                None => None,
            },
        ];
        #[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
        proof! { assert(keys =~= self.key_places()); }
        keys
    }
}

/// What the core keeps of a proc, in two parts at one id: everything that
/// belongs to it but its part, which the world keeps at the same index,
/// and its link ends, each of which names it as its owner. Nothing in it
/// is a list.
///
/// The keyed part is what the procs are found by, its parent and its
/// wake, and changes only by replacing it, which finds it anew under its
/// keys when its wake is armed, fires or is cleared. The rest changes in
/// place, with no index work: whether it is queued and what it waits on
/// change on every step of a proc that waits.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct ProcKeyed {
    parent: Option<ProcId>,
    /// Its one wake time, if it armed one.
    pub(super) wake: Option<Wake>,
}

/// The rest of a proc, which names no key: see [`ProcKeyed`].
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct ProcRest {
    /// The budget node it charges, its own. It charges no other.
    pub(super) budget: BudgetId,
    /// Whether it is in the ready queue.
    pub(super) queued: bool,
    /// Whether it waits at one of its link ends, which say what for.
    on_links: bool,
    /// Whether it waits for the answer to one of its asks, which say so.
    on_asks: bool,
}

/// What a step declared, collected by its [`Env`](super::Env) and handed
/// to the core when the step returns `Pending`. Waits at link ends, for
/// room and for answers are registered as they are refused.
#[derive(Default)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
    /// [`Env::again`](super::Env::again) was called.
    pub(super) again: bool,
    /// Procs under this one the step ended, in the order it ended them,
    /// for the world to cancel once the step returns.
    pub(super) ended: Seq<ProcId, SPAWNED>,
    /// The first rule of its calls the step broke, for which the world
    /// ends the proc once the step returns.
    pub(super) misstep: Option<Misstep>,
}

#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl Declared {
    /// Notes that the step broke a rule, unless it broke one before.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        ensures *final(self) == (Declared {
            misstep: Some(match old(self).misstep { Some(first) => first, None => misstep }),
            ..*old(self)
        }),
    ))]
    pub(super) fn misstep(&mut self, misstep: Misstep) {
        if self.misstep.is_none() {
            self.misstep = Some(misstep);
        }
    }
}

/// Why [`Core::put`] handed a packet back, with the packet and the bytes
/// it needs.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub(super) enum Refused {
    /// The queue at the other end is full to the link's limit.
    Link { packet: Packet, need: usize },
    /// The link's paying node, `through`, has no room for it by the rule
    /// for room: the packet waits for room as `want`.
    Room {
        packet: Packet,
        need: usize,
        want: Want,
        through: BudgetId,
    },
}

/// What [`Core::take`] found at an end: a packet, or what
/// [`Core::take_paid`] gives, a packet with its charge.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub(super) enum Taken<T = Packet> {
    Packet(T),
    Empty,
    Closed,
}

/// Everything in a world but its state and its parts: the clock, the
/// procs, the ready queue, links, budgets, attachments, the asks in
/// flight, and the queues of waits for room.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub(super) struct Core {
    /// The time of the current or last step.
    pub(super) now: Instant,
    /// Counts the waits armed, to order wakes at one time and waits for
    /// room.
    pub(super) arming: u64,
    /// The procs, found by wake and by parent.
    pub(super) procs: PairedArena<ProcKeyed, ProcRest, PROCS>,
    /// Procs to step, each at most once.
    pub(super) ready: Fifo<ProcId, PROCS>,
    /// The links, found by the owners of their ends and by paying node.
    pub(super) links: PairedArena<Link, Ends, LINKS>,
    pub(super) budgets: Budgets,
    /// The root of the budget tree, whose limit is `usize::MAX`.
    pub(super) root: BudgetId,
    pub(super) attachments: Arena<Attached, ATTACHMENTS>,
    /// The asks, found by the proc that asked.
    pub(super) asks: IndexedArena<Asked, ASKS>,
    /// The procs waiting to post to each inbox the inbox has no room for,
    /// by inbox and then age, with what each one's packet needs, found
    /// also by the proc that waits.
    pub(super) posts: IndexedTable<PostKey, Poster, PROCS>,
    /// The blocks of memory the world keeps bytes in, and what pays for
    /// each.
    pub(super) buffers: super::buffers::Buffers,
}

// A walk over every attachment that found none called a name finds that
// none is (`Core::attached_as`).
#[cfg(all(verus_keep_ghost, verus_world))]
verus! {
    broadcast use verus_proofs::none_named;
}

/// Puts `id` on the ready queue, unless it is there already or gone.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
    ensures old(procs).paired() ==> final(procs).paired(),
        final(procs).keyed_arena() == old(procs).keyed_arena(),
        verus_proofs::queued_kept(*old(procs), old(ready)@)
            ==> verus_proofs::queued_kept(*final(procs), final(ready)@),
        verus_proofs::readied(*old(procs), *final(procs)),
))]
#[allow(
    clippy::collapsible_if,
    reason = "Verus reads no `let` in a chain of conditions"
)]
fn ready_in(
    procs: &mut PairedArena<ProcKeyed, ProcRest, PROCS>,
    ready: &mut Fifo<ProcId, PROCS>,
    id: ProcId,
) {
    #[cfg(all(verus_keep_ghost, verus_world))]
    let before = verus_exec_expr!(Ghost((*procs, *ready)));
    if let Some(rest) = procs.rest_mut(id.0) {
        if !rest.queued {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queue_pushed(before@.1@, id); }
            rest.queued = true;
            ready.push_back(id);
        }
    }
    #[cfg(all(verus_keep_ghost, verus_world))]
    proof! {
        if verus_proofs::queued_kept(before@.0, before@.1@) {
            verus_proofs::requeued(before@.0, *procs, before@.1@, ready@, id);
        }
    }
}

/// Whether `need` more bytes fit beside the `held` a queue holds under its
/// `limit`. A sum past what a count can hold does not fit.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
    ensures result == (held + need <= limit)
))]
fn fits_under(held: usize, need: usize, limit: usize) -> bool {
    match held.checked_add(need) {
        Some(both) => both <= limit,
        None => false,
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl Core {
    /// A core at `now` with no procs, links, attachments or asks, and a
    /// budget tree of its root alone, with `skips` as its room skip bound.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result.kept(), result.now == now,
    ))]
    pub(super) fn new(now: Instant, skips: usize) -> Core {
        let (budgets, root) = Budgets::new(skips);
        let made = Core {
            now,
            arming: 0,
            procs: PairedArena::new(),
            ready: Fifo::new(),
            links: PairedArena::new(),
            budgets,
            root,
            attachments: Arena::new(),
            asks: IndexedArena::new(),
            posts: IndexedTable::new(),
            buffers: super::buffers::Buffers::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::new_kept(made); }
        made
    }
}

impl Core {
    /// The rule the explorer has taken out, if any, which the budget tree
    /// keeps.
    #[cfg(feature = "explore")]
    pub(super) fn mutation(&self) -> super::Mutation {
        self.budgets.mutation()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).arming < u64::MAX,
        ensures result == old(self).arming,
            *final(self) == (Core { arming: (old(self).arming + 1) as u64, ..*old(self) }),
    ))]
    fn next_arming(&mut self) -> u64 {
        let arming = self.arming;
        self.arming += 1;
        arming
    }

    /// Whether the world may arm another wait: it numbers at most
    /// `u64::MAX` of them.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == (self.arming < u64::MAX),
    ))]
    pub(super) fn arming_left(&self) -> bool {
        self.arming < u64::MAX
    }

    /// The links' arena, if it is full.
    pub(super) fn links_full(&self) -> Option<super::Arena> {
        self.links.is_full().then_some(super::Arena::Links)
    }

    /// The asks' arena, if it is full.
    pub(super) fn asks_full(&self) -> Option<super::Arena> {
        self.asks.is_full().then_some(super::Arena::Asks)
    }

    /// The budget nodes' arena, if it is full.
    pub(super) fn nodes_full(&self) -> Option<super::Arena> {
        self.budgets.is_full().then_some(super::Arena::BudgetNodes)
    }

    /// The arena among the budget nodes', the links' and the attachments'
    /// that is full, if one is: an attachment from outside the world needs
    /// a place in each, but it takes the attachments' place of a stale one
    /// it `replaces`.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == verus_proofs::outside_full(*self, replaces),
    ))]
    pub(super) fn outside_full(&self, replaces: bool) -> Option<super::Arena> {
        if self.budgets.is_full() {
            Some(super::Arena::BudgetNodes)
        } else if self.links.is_full() {
            Some(super::Arena::Links)
        } else if !replaces && self.attachments.is_full() {
            Some(super::Arena::Attachments)
        } else {
            None
        }
    }

    /// The arena among the procs' and the budget nodes' that is full, if
    /// one is: a new proc needs a place in each.
    pub(super) fn procs_full(&self) -> Option<super::Arena> {
        if self.procs.is_full() {
            Some(super::Arena::Procs)
        } else if self.budgets.is_full() {
            Some(super::Arena::BudgetNodes)
        } else {
            None
        }
    }

    // Procs.

    /// A new proc under `parent`, or at the root, with a budget node of
    /// its own under `charges`, or else its parent's node, or else the
    /// root. It is not ready until its part is in place.
    ///
    /// # Panics
    ///
    /// If `parent` names a proc that has retired.
    pub(super) fn add_proc(&mut self, parent: Option<ProcId>, charges: Option<BudgetId>) -> ProcId {
        let above = match (charges, parent) {
            (Some(node), _) => node,
            (None, Some(parent)) => {
                self.procs
                    .rest(parent.0)
                    .expect("the parent of a new proc has not retired")
                    .budget
            }
            (None, None) => self.root,
        };
        let budget = self.budgets.add(Some(above), usize::MAX);
        self.budgets.hold(budget, true);
        ProcId(self.procs.insert(
            ProcKeyed { parent, wake: None },
            ProcRest {
                budget,
                queued: false,
                on_links: false,
                on_asks: false,
            },
        ))
    }

    /// Whether `id` names a proc that has not retired.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == (self.procs.keyed_arena().resolve(id.0) is Some),
    ))]
    pub(super) fn is_live(&self, id: ProcId) -> bool {
        self.procs.get(id.0).is_some()
    }

    /// The budget node `id` charges, if it has not retired.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result.is_some() == self.has_proc(id),
    ))]
    pub(super) fn budget_of(&self, id: ProcId) -> Option<BudgetId> {
        Some(self.procs.rest(id.0)?.budget)
    }

    /// Whether a proc that has not retired charges `node` or a node under
    /// it.
    pub(super) fn charged(&self, node: BudgetId) -> bool {
        self.budgets.held(node)
    }

    /// `id`'s children, in the order of their ids.
    pub(super) fn children(&self, id: ProcId) -> Seq<ProcId, PROCS> {
        let mut children = Seq::new();
        for (child, _) in self.procs.matching(ProcKey::Parent(id)) {
            children.push(ProcId(child));
        }
        children
    }

    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        ensures old(self).kept() ==> final(self).kept(),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
            *final(self) == (Core { procs: final(self).procs, ready: final(self).ready, ..*old(self) }),
            final(self).now == old(self).now,
            verus_proofs::readied(old(self).procs, final(self).procs),
    ))]
    pub(super) fn ready(&mut self, id: ProcId) {
        ready_in(&mut self.procs, &mut self.ready, id);
    }

    /// Takes the next proc to step off the ready queue, skipping procs
    /// that retired after they were queued.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { procs: final(self).procs, ready: final(self).ready, ..*old(self) }),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn next_ready(&mut self) -> Option<ProcId> {
        let unqueue = !without!(self, KeepsQueued);
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant unqueue, self.kept(),
                *self == (Core { procs: self.procs, ready: self.ready, ..*old(self) }),
                self.procs.keyed_arena() == old(self).procs.keyed_arena(),
        ))]
        for _ in 0..self.ready.len() {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queue_popped(self.ready@); }
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost((self.procs, self.ready@)));
            let id = self.ready.pop_front()?;
            if let Some(rest) = self.procs.rest_mut(id.0) {
                if unqueue {
                    rest.queued = false;
                }
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! { assert(!self.ready@.contains(id)); verus_proofs::requeued(before@.0, self.procs, before@.1, self.ready@, id); }
                return Some(id);
            }
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::requeued(before@.0, self.procs, before@.1, self.ready@, id); }
        }
        None
    }

    /// Readies every proc whose wake time is at or before `now`, in time
    /// and then arming order, taking each wake out.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
    ))]
    pub(super) fn fire(&mut self, now: Instant) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); ProcKeyed::keys_compare(); }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), fictionet_buf::indexed_specs::ordered::<ProcKey>(),
                vstd::laws_eq::obeys_concrete_eq::<[Option<ProcKey>; 2]>(),
        ))]
        for _ in 0..self.procs.len() {
            let Some((ProcKey::Wake(at, _), id, &proc)) = self.procs.first() else {
                break;
            };
            if at > now {
                break;
            }
            self.procs.replace(id, ProcKeyed { wake: None, ..proc });
            if !without!(self, FireSkipsReady) {
                self.ready(ProcId(id));
            }
        }
    }

    /// The earliest wake time of any proc.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires self.procs.paired(),
        ensures result == self.first_wake_spec(),
    ))]
    pub(super) fn first_wake(&self) -> Option<Instant> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); }
        match self.procs.first() {
            Some((ProcKey::Wake(at, _), _, _)) => Some(at),
            _ => None,
        }
    }

    // Room.
    //
    // Bytes that fit go through, and bytes refused wait: a charge to a
    // proc's own node, and a packet counted against its link's paying
    // node, alike. The waits are one queue in `Budgets`, which holds the
    // rule for reservations against starvation. A release readies the
    // waits whose bytes fit together in the room there is, oldest first:
    // each wait's bytes beside those of the older waits already readied,
    // so that a readied wait is one whose bytes still go through when it
    // steps, unless a charge that came first takes the room. A readied
    // wait that steps without taking its room readies the next. A proc's
    // own timer ends any wait.

    /// Whether `wait`'s bytes would go through beside the bytes `promised`
    /// to older readied waits: its packet's link has closed, so that the
    /// packet would be dropped, or its node admits the bytes beside them
    /// by the rule for room.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires self.kept(),
    ))]
    fn goes(&self, wait: &Wait, promised: &Promised) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_live(self.holdings(), self.root); }
        let closed = match wait.want.link() {
            Some(link) => match self.links.rest(link) {
                Some(ends) => !ends.open(),
                None => true,
            },
            None => false,
        };
        closed
            || match wait.want {
                Want::Admit => {
                    self.budgets
                        .admits_in(Some(wait.by), wait.through, wait.need, promised)
                }
                Want::Charge | Want::Send(_) | Want::Post(_) => {
                    self.budgets
                        .admits_beside(Some(wait.by), wait.through, wait.need, promised)
                }
            }
    }

    /// Whether a proc is in the ready queue.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    fn queued(&self, id: ProcId) -> bool {
        match self.procs.rest(id.0) {
            Some(rest) => rest.queued,
            None => false,
        }
    }

    /// Whether the wait for room armed at `armed` goes through beside the
    /// older waits that share a node with it and whose procs are ready:
    /// the rule by which a release readies waits.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires self.kept(),
    ))]
    pub(super) fn wait_goes(&self, armed: u64) -> bool {
        let Some(&wait) = self.budgets.wait_at(armed) else {
            return false;
        };
        let promised = self.promised_before(wait.by, wait.through, armed);
        self.goes(&wait, &promised)
    }

    /// The bytes promised to the waits of procs other than `by` that are
    /// ready, share a node with `node` and were armed before `armed`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    fn promised_before(&self, by: ProcId, node: BudgetId, armed: u64) -> Promised {
        let mut promised = Promised::new();
        let sharing = self.budgets.waiting(node);
        for at in 0..sharing.len() {
            let older = *sharing.get(at).expect("within the length");
            if older >= armed {
                break;
            }
            let Some(&before) = self.budgets.wait_at(older) else {
                continue;
            };
            if before.by != by && self.queued(before.by) {
                self.budgets.promise(&before, &mut promised);
            }
        }
        promised
    }

    /// Whether `id`, waiting to charge `bytes`, would be readied now by
    /// the rule for room: the bytes fit beside those of the older waits
    /// ahead of its own whose procs are ready, and beside those of every
    /// such wait if it has none. False for a retired proc.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires self.kept(),
    ))]
    pub(super) fn room_fits(&self, id: ProcId, bytes: usize) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_live(self.holdings(), self.root); }
        let Some(proc) = self.procs.rest(id.0) else {
            return false;
        };
        let armed = match self.budgets.wait_for(id, Want::Charge) {
            Some((armed, _)) => armed,
            None => u64::MAX,
        };
        let promised = self.promised_before(id, proc.budget, armed);
        self.budgets
            .admits_beside(Some(id), proc.budget, bytes, &promised)
    }

    /// The bytes `id` waits to charge to its own node, if a charge was
    /// refused.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires self.kept(),
    ))]
    #[allow(
        clippy::manual_map,
        reason = "Verus reads a match, and not a closure passed to map"
    )]
    pub(super) fn charge_wait(&self, id: ProcId) -> Option<usize> {
        match self.budgets.wait_for(id, Want::Charge) {
            Some((_, wait)) => Some(wait.need),
            None => None,
        }
    }

    /// A charge of `bytes` to `id`'s own node, if it goes through by the
    /// rule for room. A proc that waited to charge waits no more.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).budgets.charges_room(),
        ensures final(self).kept(),
            match result {
                Some(charge) => old(self).own_node(id) is Some
                    && super::budget::verus_proofs::records(charge, old(self).own_node(id)->0, bytes)
                    && final(self).budgets.holds(charge)
                    && old(self).paid(*final(self)),
                None => *final(self) == *old(self),
            },
    ))]
    pub(super) fn charge(&mut self, id: ProcId, bytes: usize) -> Option<super::Charge> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            self.budgets.tracks_live(self.holdings(), self.root);
            self.budgets.tracks_kept(self.holdings(), self.root);
            self.budgets.kept_parts();
        }
        let node = self.procs.rest(id.0)?.budget;
        if !self.budgets.admits(Some(id), node, bytes) {
            #[cfg(feature = "explore")]
            if without!(self, RefusalKeepsCount) {
                self.budgets.keep_refused(node, bytes);
            }
            return None;
        }
        let charge = self.budgets.charge(node, bytes)?;
        #[cfg(all(verus_keep_ghost, verus_world))]
        let charged = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            Budgets::recorded(charge, node, bytes);
            old(self).charge_kept(charged@, charge);
        }
        if bytes > 0 {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { self.budgets.tracks_kept(self.holdings(), self.root); }
            self.budgets.passed(id, node, None);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { charged@.rewaited(*self); }
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let passed = verus_exec_expr!(Ghost(*self));
        self.served(id, Want::Charge);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            if passed@ == charged@ {
                charged@.roomed_same();
            }
            charged@.roomed_on(passed@, *self);
            old(self).paid_roomed(charged@, *self, charge);
        }
        Some(charge)
    }

    /// A charge of `bytes` by `id` to `node`, a node under its own that it
    /// made, if it goes through by the rule for room, as
    /// [`charge`](Self::charge) to its own node does. `None` for a node
    /// that has retired.
    ///
    /// Verus leaves it out: it is `charge` with the node named, and takes
    /// `charge`'s contract once that is stated over a node.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub(super) fn charge_in(
        &mut self,
        id: ProcId,
        node: BudgetId,
        bytes: usize,
    ) -> Option<super::Charge> {
        if !self.budgets.contains(node) || !self.budgets.admits(Some(id), node, bytes) {
            return None;
        }
        let charge = self.budgets.charge(node, bytes)?;
        if bytes > 0 {
            self.budgets.passed(id, node, None);
        }
        self.served(id, Want::Charge);
        Some(charge)
    }

    /// Makes `charge`, a charge the tree holds on `id`'s own node or a node
    /// under it, stand for `bytes`. Fewer are given back, and whoever waits
    /// for that room is readied. More go through by the rule for room, as a
    /// charge of the difference does: false, with nothing changed, if they
    /// do not.
    pub(super) fn resize(&mut self, id: ProcId, charge: &mut super::Charge, bytes: usize) -> bool {
        let held = charge.bytes();
        if bytes <= held {
            if let Some(node) = self.budgets.shrink(charge, held - bytes) {
                self.rooms_freed(node);
            }
            return true;
        }
        let node = charge.node();
        let more = bytes - held;
        if !self.budgets.admits(Some(id), node, more) || !self.budgets.grow(charge, more) {
            return false;
        }
        self.budgets.passed(id, node, None);
        self.served(id, Want::Charge);
        true
    }

    /// Moves `charge`, which the tree holds, to `to`, a node that is
    /// there, if the nodes it newly counts in have the room
    /// ([`Budgets::shift`]): false, with nothing changed, if not. It asks
    /// no rule for room and readies no proc. Its caller asks first whether
    /// every node admits its share ([`Budgets::admits_group`]), and says
    /// after what went through ([`admitted`](Self::admitted)).
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).budgets.holds(*old(charge)),
            old(self).budgets.lookup(to) is Some,
        ensures final(self).kept(),
            *final(self) == (Core { budgets: final(self).budgets, ..*old(self) }),
            result ==> final(self).budgets.holds(*final(charge))
                && super::budget::verus_proofs::records(*final(charge), to, old(charge).bytes_of()),
            !result ==> *final(charge) == *old(charge),
    ))]
    pub(super) fn shift(&mut self, charge: &mut super::Charge, to: BudgetId) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).shift_ready(*charge); }
        let moved = self.budgets.shift(charge, to);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).shift_kept(*self, *old(charge), *charge, to, moved); }
        moved
    }

    /// Notes that a group went to `to`, admitted by `me` or by no proc:
    /// the charges of `moved`, each by the node it left and its bytes,
    /// moved there, beside what was charged anew. `short_of` is the first
    /// node that counted all of the group already
    /// ([`Budgets::admits_group`]). The waits the bytes passed have been
    /// passed once more, `me` waits to admit no more, and whoever waits
    /// for the room the moved charges left is readied.
    pub(super) fn admitted(
        &mut self,
        me: Option<ProcId>,
        to: BudgetId,
        short_of: Option<BudgetId>,
        moved: &Promised,
    ) {
        if let Some(me) = me {
            self.budgets.passed(me, to, short_of);
            self.served(me, Want::Admit);
        }
        for place in 0..moved.len() {
            let &(from, bytes) = moved.get(place).expect("within the length");
            if bytes > 0 && self.budgets.contains(from) {
                self.rooms_freed(from);
            }
        }
    }

    /// Ends `id`'s wait for room for `want`, if it waits: its bytes went
    /// through.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
    ))]
    fn served(&mut self, id: ProcId, want: Want) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); }
        if let Some((armed, _)) = self.budgets.wait_for(id, want) {
            self.end_wait(armed);
        }
    }

    /// Ends the wait for room armed at `armed`, and gives the waits behind
    /// it the room it held: any reservation, and, if its proc was ready,
    /// the bytes promised to it.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
            final(self).arming == old(self).arming,
    ))]
    fn end_wait(&mut self, armed: u64) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_kept(self.holdings(), self.root); }
        let ended = self.budgets.unwait(armed);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let unwaited = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).rewaited(unwaited@); }
        if let Some((wait, freed)) = ended {
            self.reservations_freed(&freed);
            #[cfg(all(verus_keep_ghost, verus_world))]
            let freed = verus_exec_expr!(Ghost(*self));
            if self.budgets.contains(wait.through) {
                self.rooms_freed(wait.through);
            }
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! {
                if *self == freed@ {
                    freed@.roomed_same();
                }
                unwaited@.roomed_on(freed@, *self);
                old(self).roomed_on(unwaited@, *self);
            }
        }
    }

    /// Ends every wait for room of `id`'s.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
    ))]
    fn end_waits(&mut self, id: ProcId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); self.budgets.tracks_kept(self.holdings(), self.root); }
        let mut ended: Seq<u64, WAITS> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (armed, _) in self.budgets.waits_of(id) {
            ended.push(armed);
        }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).roomed(*self),
        ))]
        for at in 0..ended.len() {
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost(*self));
            self.end_wait(*ended.get(at).expect("within the length"));
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).roomed_on(before@, *self); }
        }
    }

    /// Readies the waits that room held for a reservation at each of
    /// `nodes` may now serve.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
            final(self).arming == old(self).arming,
    ))]
    fn reservations_freed(&mut self, nodes: &Seq<BudgetId, NODES>) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).roomed(*self), self.arming == old(self).arming,
        ))]
        for at in 0..nodes.len() {
            let node = *nodes.get(at).expect("within the length");
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost(*self));
            if self.budgets.contains(node) {
                self.rooms_freed(node);
            }
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! {
                if *self == before@ {
                    before@.roomed_same();
                }
                old(self).roomed_on(before@, *self);
            }
        }
    }

    /// Readies every wait for room that bytes freed at `node` may serve:
    /// each wait under a node with a limit at or above it whose bytes now
    /// go through, oldest first.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
            final(self).arming == old(self).arming,
    ))]
    fn rooms_freed(&mut self, node: BudgetId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); }
        let waiting = self.budgets.waiting(node);
        // What the readied waits older than the next one will take, as the
        // walk goes: every wait that shares a node with the next is in
        // this list, so the walk asks what `wait_goes` asks.
        let mut promised = Promised::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).roomed(*self), self.arming == old(self).arming,
        ))]
        for at in 0..waiting.len() {
            let armed = *waiting.get(at).expect("within the length");
            let Some(&wait) = self.budgets.wait_at(armed) else {
                continue;
            };
            let queued = self.queued(wait.by);
            if queued || self.goes(&wait, &promised) {
                if !queued {
                    #[cfg(all(verus_keep_ghost, verus_world))]
                    let before = verus_exec_expr!(Ghost(*self));
                    self.ready(wait.by);
                    #[cfg(all(verus_keep_ghost, verus_world))]
                    proof! { before@.readied_roomed(*self); old(self).roomed_on(before@, *self); }
                }
                self.budgets.promise(&wait, &mut promised);
            }
        }
    }

    /// Notes that `id`, in a step of it, was refused `need` bytes for
    /// `want`, counted against `through`, and waits for that room. Its wait
    /// for the same keeps its age, and any reservation it holds: refused
    /// again in the same step, it waits for the smaller of the two needs,
    /// and in a later step, for the new one. The proc is readied at once if
    /// the bytes would go through already.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(), old(self).arming < u64::MAX,
        ensures final(self).kept(), old(self).roomed(*final(self)),
    ))]
    pub(super) fn wait_room(&mut self, id: ProcId, want: Want, through: BudgetId, need: usize) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); self.budgets.tracks_kept(self.holdings(), self.root); }
        if !self.is_live(id) {
            return;
        }
        let armed = match self.budgets.wait_for(id, want) {
            Some((armed, wait)) if wait.through == through => {
                let need = if wait.asked {
                    wait.need.min(need)
                } else {
                    need
                };
                let freed = self.budgets.renew(armed, need);
                #[cfg(all(verus_keep_ghost, verus_world))]
                let renewed = verus_exec_expr!(Ghost(*self));
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! { old(self).rewaited(renewed@); }
                self.reservations_freed(&freed);
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! { old(self).roomed_on(renewed@, *self); }
                armed
            }
            found => {
                if let Some((armed, _)) = found {
                    self.end_wait(armed);
                }
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! {
                    if *self == *old(self) {
                        old(self).roomed_same();
                    }
                }
                let armed = self.next_arming();
                #[cfg(all(verus_keep_ghost, verus_world))]
                let ended = verus_exec_expr!(Ghost(*self));
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! { self.budgets.tracks_kept(self.holdings(), self.root); }
                self.budgets.wait(
                    armed,
                    Wait {
                        by: id,
                        want,
                        through,
                        need,
                        asked: true,
                    },
                );
                #[cfg(all(verus_keep_ghost, verus_world))]
                proof! { ended@.rewaited(*self); old(self).roomed_on(ended@, *self); }
                armed
            }
        };
        if self.wait_goes(armed) {
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost(*self));
            self.ready(id);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { before@.readied_roomed(*self); old(self).roomed_on(before@, *self); }
        }
    }

    /// Forgets what `id` waits for at its ends and for answers, and its
    /// wake: it is about to be stepped, or retired. Its waits for room it
    /// keeps, each with its age and any reservation, until its bytes go
    /// through or a step of it ends without asking for that room again.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).unwaited(*final(self)),
    ))]
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); ProcKeyed::keys_compare(); }
        let keeps_arming = without!(self, KeepsArming);
        let Some(&keyed) = self.procs.get(id.0) else {
            return;
        };
        let Some(rest) = self.procs.rest_mut(id.0) else {
            return;
        };
        let (on_links, on_asks) = (rest.on_links, rest.on_asks);
        rest.on_links = false;
        rest.on_asks = false;
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(old(self).procs, self.procs, self.ready@, id); }
        // The wake is a key: it is put back only when there is one to take.
        if keyed.wake.is_some() && !keeps_arming {
            self.procs.replace(
                id.0,
                ProcKeyed {
                    wake: None,
                    ..keyed
                },
            );
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let unwoken = verus_exec_expr!(Ghost(*self));
        self.clear_posts(id);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let unposted = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).unwaited_on(unwoken@, unposted@); }
        if on_links {
            self.clear_ends(id);
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let unlinked = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            if on_links {
                old(self).unwaited_on(unposted@, unlinked@);
            }
        }
        if on_asks {
            self.clear_asks(id);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).unwaited_on(unlinked@, *self); }
        }
    }

    /// Takes `id` out of every inbox's line of posters. Each post is
    /// looked up afresh as the last goes, so that no list is made: a proc
    /// waits to post to few inboxes.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).unwaited(*final(self)),
    ))]
    fn clear_posts(&mut self, id: ProcId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); PostKey::ordered(); }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).unwaited(*self),
                fictionet_buf::indexed_specs::ordered::<ProcId>(),
                fictionet_buf::indexed_specs::ordered::<PostKey>(),
        ))]
        for _ in 0..self.posts.len() {
            let Some((at, _)) = self.posts.matching(id).next() else {
                break;
            };
            self.posts.remove(&at);
            // It may have been readied for room it will not use: the
            // posters behind it get their turn at that room.
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost(*self));
            self.ready_posters(at.link);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).unwaited_roomed(before@, *self); }
        }
    }

    /// Forgets what `id` waits for at each end it owns. Each end is
    /// changed where it is found, so that no list is made: this runs at
    /// every step of a proc that waited at a link.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).unwaited(*final(self)),
    ))]
    fn clear_ends(&mut self, id: ProcId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { LinkKey::ordered(); }
        self.links.change_matching(
            LinkKey::Owner(id),
            #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(done =>
                ensures verus_proofs::same_queue(old(ends).end_at(Side::Inside), final(ends).end_at(Side::Inside)),
                    verus_proofs::same_queue(old(ends).end_at(Side::Outside), final(ends).end_at(Side::Outside)),
            ))]
            |_link: Id<Link>, link: &Link, ends: &mut Ends| -> () {
                if link.owner(Side::Inside) == Some(id) {
                    ends.end_mut(Side::Inside).unwait();
                }
                if link.owner(Side::Outside) == Some(id) {
                    ends.end_mut(Side::Outside).unwait();
                }
            },
        );
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            assert forall|link: Id<Link>| (#[trigger] self.links.rest_at(link) is Some)
                == (old(self).links.rest_at(link) is Some) by {
                self.links.both_parts(link);
                old(self).links.both_parts(link);
            }
            verus_proofs::queues_kept(old(self).links, self.links);
        }
    }

    /// Forgets that `id` waits for the answer to any ask. Each ask is
    /// looked up afresh as the last is cleared, so that no list is made.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).unwaited(*final(self)),
    ))]
    fn clear_asks(&mut self, id: ProcId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).unwaited(*self),
                fictionet_buf::indexed_specs::ordered::<ProcId>(),
                vstd::laws_eq::obeys_concrete_eq::<[Option<ProcId>; 1]>(),
        ))]
        for _ in 0..self.asks.len() {
            let Some((ask, asked)) = self.waited_ask(id) else {
                break;
            };
            self.asks.replace(
                ask,
                Asked {
                    waited: false,
                    ..asked
                },
            );
        }
    }

    /// An ask of `id`'s that it waits for the answer to, if it waits for
    /// any.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires self.kept(),
    ))]
    fn waited_ask(&self, id: ProcId) -> Option<(Id<Asked>, Asked)> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (ask, asked) in self.asks.matching(id) {
            if asked.waited {
                return Some((ask, *asked));
            }
        }
        None
    }

    /// The link ends `id` owns, found by each end's owner.
    fn owned(&self, id: ProcId) -> Seq<LinkEnd, ENDS> {
        let mut owned = Seq::new();
        for (link, of) in self.links.matching(LinkKey::Owner(id)) {
            for side in [Side::Inside, Side::Outside] {
                if of.owner(side) == Some(id) {
                    owned.push(LinkEnd { link, side });
                }
            }
        }
        owned
    }

    /// Forgets what the owner of `end` waits for there.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { links: final(self).links, ..*old(self) }),
            final(self).links.keyed_arena() == old(self).links.keyed_arena(),
            verus_proofs::queues_same(old(self).links, final(self).links, end.link),
    ))]
    fn unwait_at(&mut self, end: LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.links));
        if let Some(ends) = self.links.rest_mut(end.link) {
            ends.end_mut(end.side).unwait();
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::queues_unchanged(before@, self.links, end.link); }
    }

    /// Registers what `id` declared in a step that returned `Pending`,
    /// and readies it at once if it asked to go again. Of its waits for
    /// room, those the step did not ask for again end. False if the step
    /// asked for a wake once the world had armed the most it numbers: no
    /// wake is armed then, and the rest is registered.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core {
                arming: final(self).arming, procs: final(self).procs, ready: final(self).ready,
                budgets: final(self).budgets, ..*old(self) }),
    ))]
    pub(super) fn install(&mut self, id: ProcId, wake: Option<Instant>, again: bool) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); ProcKeyed::keys_compare(); }
        let Some(&keyed) = self.procs.get(id.0) else {
            return true;
        };
        // Without its rule, a wake armed again keeps the number of the wake
        // the step began with, which `clear_waits` left in place.
        let kept = if without!(self, KeepsArming) {
            keyed.wake
        } else {
            None
        };
        let mut armed = true;
        let wake = match (wake, kept) {
            (Some(at), Some(kept)) => Some(Wake {
                at,
                arming: kept.arming,
            }),
            (Some(at), None) => {
                if self.arming_left() {
                    Some(Wake {
                        at,
                        arming: self.next_arming(),
                    })
                } else {
                    armed = false;
                    None
                }
            }
            (None, _) => None,
        };
        if wake.is_some() || kept.is_some() {
            self.procs.replace(id.0, ProcKeyed { wake, ..keyed });
        }
        // The bytes promised to its waits while it was ready are no longer
        // promised: the waits behind them may now go.
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_kept(self.holdings(), self.root); }
        let mut through: Seq<BudgetId, NODES> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (_, wait) in self.budgets.waits_of(id) {
            through.push(wait.through);
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let waited = verus_exec_expr!(Ghost(*self));
        let freed = self.budgets.settle(id);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { waited@.rewaited(*self); }
        self.reservations_freed(&freed);
        self.reservations_freed(&through);
        if again {
            self.ready(id);
        }
        armed
    }

    /// Notes that `id`, which found `end` empty, waits for a packet there.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { links: final(self).links, procs: final(self).procs, ..*old(self) }),
            final(self).links.keyed_arena() == old(self).links.keyed_arena(),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn wait_recv(&mut self, id: ProcId, end: LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let links = verus_exec_expr!(Ghost(self.links));
        if let Some(ends) = self.links.rest_mut(end.link) {
            ends.end_mut(end.side).recv_wait = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::queues_unchanged(links@, self.links, end.link); }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.procs));
        if let Some(rest) = self.procs.rest_mut(id.0) {
            rest.on_links = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(before@, self.procs, self.ready@, id); }
    }

    /// Notes that `id`, refused a packet that needs `need` bytes because
    /// the queue at the other end of `end` is full to the link's limit,
    /// waits for that queue to have room. A take from it readies `id`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { links: final(self).links, procs: final(self).procs, ..*old(self) }),
            final(self).links.keyed_arena() == old(self).links.keyed_arena(),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn wait_send(&mut self, id: ProcId, end: LinkEnd, need: usize) {
        self.unwait_at(end);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let links = verus_exec_expr!(Ghost(self.links));
        if let Some(ends) = self.links.rest_mut(end.link) {
            ends.end_mut(end.side).send_wait = Some(need);
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::queues_unchanged(links@, self.links, end.link); }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.procs));
        if let Some(rest) = self.procs.rest_mut(id.0) {
            rest.on_links = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(before@, self.procs, self.ready@, id); }
    }

    /// Notes that `id` waits for the other end of `end` to take a packet
    /// from its queue: the send-wait with no packet refused. A take there
    /// readies `id`, as a close of the link does. What else it waits for
    /// at `end`, such as a packet sent to it, it still waits for.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { links: final(self).links, procs: final(self).procs, ..*old(self) }),
            final(self).links.keyed_arena() == old(self).links.keyed_arena(),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn wait_taken(&mut self, id: ProcId, end: LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let links = verus_exec_expr!(Ghost(self.links));
        if let Some(ends) = self.links.rest_mut(end.link) {
            ends.end_mut(end.side).take_wait = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::queues_unchanged(links@, self.links, end.link); }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.procs));
        if let Some(rest) = self.procs.rest_mut(id.0) {
            rest.on_links = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(before@, self.procs, self.ready@, id); }
    }

    /// Notes that `id`, refused a packet that needs `need` bytes because
    /// the inbox `end` posts to is full to its limit, waits in the inbox's
    /// line of posters. A take from the inbox readies the oldest posters
    /// whose packets fit.
    pub(super) fn wait_post(&mut self, id: ProcId, end: LinkEnd, need: usize) {
        let armed = self.next_arming();
        if self.links.get(end.link).is_some() {
            self.posts.insert(
                PostKey {
                    link: end.link,
                    armed,
                },
                Poster { by: id, need },
            );
        }
    }

    /// Readies the procs waiting to post to the inbox `link`, oldest
    /// first, as many as the room under its limit now takes: the first
    /// whose packet does not fit, and those after it, wait on. Room in the
    /// paying node is waited for as a charge's is ([`wait_room`](Self::wait_room)).
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
            final(self).arming == old(self).arming, final(self).budgets == old(self).budgets,
    ))]
    fn ready_posters(&mut self, link: Id<Link>) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); PostKey::ordered(); }
        let (Some(of), Some(ends)) = (self.links.get(link), self.links.rest(link)) else {
            return;
        };
        let held = ends.end(Side::Inside).held;
        let mut left = match of.limit {
            Some(limit) => limit.saturating_sub(held),
            None => usize::MAX,
        };
        let mut fit: Seq<ProcId, PROCS> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (_, poster) in self.posts.range(PostKey::all_of(link)) {
            if poster.need > left {
                break;
            }
            left -= poster.need;
            fit.push(poster.by);
        }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), old(self).roomed(*self),
                self.arming == old(self).arming, self.budgets == old(self).budgets,
        ))]
        for at in 0..fit.len() {
            #[cfg(all(verus_keep_ghost, verus_world))]
            let before = verus_exec_expr!(Ghost(*self));
            self.ready(*fit.get(at).expect("within the length"));
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { before@.readied_roomed(*self); old(self).roomed_on(before@, *self); }
        }
    }

    /// Notes that `id` waits for the answer to `ask`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), *final(self) == (Core { asks: final(self).asks, procs: final(self).procs, ..*old(self) }),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn wait_answer(&mut self, id: ProcId, ask: AskId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        if let Some(&asked) = self.asks.get(ask.0) {
            self.asks.replace(
                ask.0,
                Asked {
                    waited: true,
                    ..asked
                },
            );
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.procs));
        if let Some(rest) = self.procs.rest_mut(id.0) {
            rest.on_asks = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(before@, self.procs, self.ready@, id); }
    }

    /// Takes out `id`'s bookkeeping once its part is done or cancelled and
    /// its children are retired: its wake and waits, its waits for room
    /// and any reservation, its link ends, which close, its budget node and
    /// the nodes under it, and its asks.
    pub(super) fn retire_proc(&mut self, id: ProcId) {
        self.clear_waits(id);
        self.end_waits(id);
        let Some((_, proc)) = self.procs.remove(id.0) else {
            return;
        };
        // Without its rule, the slot keeps its generation, so the next proc
        // put there has this one's id. Renumbered at every retirement, no
        // live proc's id has a generation past zero, so the ids the core
        // holds stay good.
        if without!(self, ReusesIds) {
            self.procs.renumber();
        }
        // Its ends close and belong to no proc, so that no end names an id
        // that is gone.
        if !without!(self, EndsLeftOpen) {
            let owned = self.owned(id);
            for at in 0..owned.len() {
                let end = *owned.get(at).expect("within the length");
                self.close(end);
                self.hand_over(end, None);
            }
        }
        self.budgets.hold(proc.budget, false);
        self.retire_budget(proc.budget);
        let mut asked: Seq<Id<Asked>, ASKS> = Seq::new();
        for (ask, _) in self.asks.matching(id) {
            asked.push(ask);
        }
        for at in 0..asked.len() {
            self.asks.remove(*asked.get(at).expect("within the length"));
        }
    }

    /// The number of procs that have not retired.
    pub(super) fn live(&self) -> usize {
        self.procs.len()
    }

    // Keys.

    /// The basis to read this core's times and ids by.
    pub(super) fn basis(&self) -> Basis {
        Basis::new(
            self.now,
            Lives::of(self.procs.iter().map(|(id, _, _)| id)),
            Lives::of(self.links.iter().map(|(id, ..)| id)),
            self.budgets.lives(),
            Lives::of(self.attachments.iter().map(|(id, _)| id)),
            Lives::of(self.asks.iter().map(|(id, _)| id)),
            self.budgets.charge_places(),
        )
        .with_buffers(self.buffers.lives())
    }

    /// Reads every time and id in the core by `basis`, and renumbers the
    /// arming numbers on wakes and waits for room and to post to their
    /// order, so that how many waits were armed before them is forgotten
    /// and only which came first is kept. The queues of waits are read the
    /// same way, entry by entry. The arenas find their values by what the
    /// values say once read, with nothing more to do here.
    pub(super) fn rebase(&mut self, basis: &mut Basis) {
        basis.time(&mut self.now);
        let mut order: Seq<u64, { 2 * PROCS + WAITS }> = Seq::new();
        let note = |order: &mut Seq<u64, { 2 * PROCS + WAITS }>, arming: u64| {
            let at = order.partition_point(|&before| before < arming);
            if order.get(at) != Some(&arming) {
                order.insert(at, arming);
            }
        };
        for (_, proc, _) in self.procs.iter() {
            if let Some(wake) = proc.wake {
                note(&mut order, wake.arming);
            }
        }
        for (&PostKey { armed, .. }, _) in self.posts.iter() {
            note(&mut order, armed);
        }
        for (armed, _) in self.budgets.waits() {
            note(&mut order, armed);
        }
        let rank = |arming: u64| order.partition_point(|&before| before < arming) as u64;
        self.arming = order.len() as u64;

        let mut procs: Seq<Id<ProcKeyed>, PROCS> = Seq::new();
        for (id, _, _) in self.procs.iter() {
            procs.push(id);
        }
        for at in 0..procs.len() {
            let id = *procs.get(at).expect("within the length");
            let mut proc = *self.procs.get(id).expect("listed above");
            if let Some(parent) = &mut proc.parent {
                basis.proc(parent);
            }
            if let Some(wake) = &mut proc.wake {
                basis.time(&mut wake.at);
                wake.arming = rank(wake.arming);
            }
            self.procs.replace(id, proc);
            if let Some(rest) = self.procs.rest_mut(id) {
                basis.budget(&mut rest.budget);
            }
        }
        for _ in 0..self.ready.len() {
            let mut id = self.ready.pop_front().expect("within the length");
            basis.proc(&mut id);
            self.ready.push_back(id);
        }

        let mut links: Seq<Id<Link>, LINKS> = Seq::new();
        for (id, ..) in self.links.iter() {
            links.push(id);
        }
        for at in 0..links.len() {
            let id = *links.get(at).expect("within the length");
            let mut link = *self.links.get(id).expect("listed above");
            basis.budget(&mut link.payer);
            if let Some(attachment) = &mut link.attachment {
                basis.attachment(attachment);
            }
            for side in [Side::Inside, Side::Outside] {
                if let Some(mut owner) = link.owner(side) {
                    basis.proc(&mut owner);
                    link = link.owned_by(side, Some(owner));
                }
            }
            self.links.replace(id, link);
        }

        self.budgets.rebase(basis, rank);
        basis.budget(&mut self.root);

        let mut attachments: Seq<Id<Attached>, ATTACHMENTS> = Seq::new();
        for (id, _) in self.attachments.iter() {
            attachments.push(id);
        }
        for at in 0..attachments.len() {
            let id = *attachments.get(at).expect("within the length");
            let attached = self.attachments.get_mut(id).expect("listed above");
            basis.link(&mut attached.link);
        }

        let mut asks: Seq<Id<Asked>, ASKS> = Seq::new();
        for (id, _) in self.asks.iter() {
            asks.push(id);
        }
        for at in 0..asks.len() {
            let id = *asks.get(at).expect("within the length");
            let mut ask = *self.asks.get(id).expect("listed above");
            basis.proc(&mut ask.by);
            self.asks.replace(id, ask);
        }

        let mut posts: Seq<(PostKey, Poster), PROCS> = Seq::new();
        while let Some(post) = self.posts.pop_first() {
            posts.push(post);
        }
        for at in 0..posts.len() {
            let (PostKey { mut link, armed }, mut poster) =
                *posts.get(at).expect("within the length");
            basis.link(&mut link);
            basis.proc(&mut poster.by);
            self.posts.insert(
                PostKey {
                    link,
                    armed: rank(armed),
                },
                poster,
            );
        }
        self.buffers.rebase(basis);
    }

    /// Sets the generations of every arena to zero, once every id into
    /// them has been read by a [`Basis`].
    pub(super) fn renumber(&mut self) {
        self.procs.renumber();
        self.links.renumber();
        self.budgets.renumber();
        self.attachments.renumber();
        self.asks.renumber();
        self.buffers.renumber();
    }

    // Links.

    /// A new link, each of whose queues holds at most `limit` bytes if
    /// there is a limit, and whose queued packets count against `payer`,
    /// or the root. Both ends hold nothing and belong to no proc.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).links.keyed_arena().has_room(),
            payer is Some ==> old(self).budgets.node_map().contains_key(payer->0.identity()),
        ensures final(self).kept(),
            result == verus_proofs::ends_of(result.0.link),
            verus_proofs::linked(*old(self), *final(self), result.0.link, Link {
                limit,
                owners: [None, None],
                payer: match payer { Some(payer) => payer, None => old(self).root },
                inbox: false,
                attachment: None,
            }),
    ))]
    pub(super) fn link(
        &mut self,
        limit: Option<usize>,
        payer: Option<BudgetId>,
    ) -> (LinkEnd, LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_live(self.holdings(), self.root); }
        let payer = match payer {
            Some(payer) => payer,
            None => self.root,
        };
        self.add_link(Link::new(limit, payer, false))
    }

    /// A new inbox: a link whose first end its reader reads, and whose
    /// second end any proc may send through. It holds at most `limit`
    /// bytes if there is a limit, and what it holds counts against
    /// `payer`, the reader's node.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).links.keyed_arena().has_room(),
            old(self).budgets.node_map().contains_key(payer.identity()),
        ensures final(self).kept(),
            result == verus_proofs::ends_of(result.0.link),
            verus_proofs::linked(*old(self), *final(self), result.0.link, Link {
                limit, owners: [None, None], payer, inbox: true, attachment: None,
            }),
    ))]
    pub(super) fn inbox(&mut self, limit: Option<usize>, payer: BudgetId) -> (LinkEnd, LinkEnd) {
        self.add_link(Link::new(limit, payer, true))
    }

    /// Puts in `made`, a link no proc owns an end of, with both ends
    /// holding nothing, and gives its two ends.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).links.keyed_arena().has_room(),
            old(self).budgets.node_map().contains_key(made.payer.identity()),
            made.owner_at(Side::Inside) is None, made.owner_at(Side::Outside) is None,
        ensures final(self).kept(),
            result == verus_proofs::ends_of(result.0.link),
            verus_proofs::linked(*old(self), *final(self), result.0.link, made),
    ))]
    fn add_link(&mut self, made: Link) -> (LinkEnd, LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { LinkKey::ordered(); }
        let link = self.links.insert(made, Ends::new());
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::linked_kept(before@, *self, link, made); }
        (
            LinkEnd {
                link,
                side: Side::Inside,
            },
            LinkEnd {
                link,
                side: Side::Outside,
            },
        )
    }

    /// Whether `end` is the end of an inbox that any proc posts through.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == self.posts_to(end),
    ))]
    pub(super) fn is_post(&self, end: LinkEnd) -> bool {
        match (end.side, self.links.get(end.link)) {
            (Side::Outside, Some(link)) => link.inbox,
            _ => false,
        }
    }

    /// Whether `end` is open.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    pub(super) fn is_open(&self, end: LinkEnd) -> bool {
        match self.links.rest(end.link) {
            Some(ends) => ends.end(end.side).open,
            None => false,
        }
    }

    /// Makes `end` belong to `to`, or closes it if `to` has retired.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
    ))]
    pub(super) fn give(&mut self, end: LinkEnd, to: ProcId) {
        if !self.is_open(end) {
            return;
        }
        if !self.is_live(to) {
            self.close(end);
            return;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.procs.both_parts(to.0); }
        self.hand_over(end, Some(to));
    }

    /// Makes `end` belong to `to`, or to no proc. What its last owner
    /// waited for there, at the end and for room to send from it, is its
    /// own, and ends with the handing over: no wait and no reservation is
    /// left behind on an end its proc no longer holds.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(), to is Some ==> old(self).has_proc(to->0),
        ensures final(self).kept(), old(self).handed(*final(self), end, to),
    ))]
    pub(super) fn hand_over(&mut self, end: LinkEnd, to: Option<ProcId>) {
        self.unwait_at(end);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let unwaited = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { unwaited@.roomed_same(); }
        let Some(&link) = self.links.get(end.link) else {
            return;
        };
        if let Some(owner) = link.owner(end.side) {
            self.served(owner, Want::Send(end));
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let served = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { LinkKey::ordered(); Link::keys_compare(); }
        self.links.replace(end.link, link.owned_by(end.side, to));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::relinked_kept(served@, *self, end.link); }
    }

    /// Whether `id` may take `end`: it belongs to no proc or to `id`
    /// already, or its link is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == self.takes(id, end),
    ))]
    pub(super) fn may_take(&self, id: ProcId, end: LinkEnd) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); reveal(vstd::laws_eq::obeys_concrete_eq); }
        match self.links.get(end.link) {
            Some(link) => match link.owner(end.side) {
                Some(owner) => owner == id,
                None => true,
            },
            None => true,
        }
    }

    /// Makes `end` belong to no proc, forgetting what its owner waited for
    /// there: it no longer closes when that proc retires.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).handed(*final(self), end, None),
    ))]
    pub(super) fn let_go(&mut self, end: LinkEnd) {
        self.hand_over(end, None);
    }

    /// The proc that waits to receive at `end`, if one does: its owner,
    /// once a receive there found nothing.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    pub(super) fn recv_waiter(&self, end: LinkEnd) -> Option<ProcId> {
        let waits = self.links.rest(end.link)?.end(end.side).recv_wait;
        if waits {
            self.links.get(end.link)?.owner(end.side)
        } else {
            None
        }
    }

    /// Whether proc `id` is under proc `above`: a child of it, or of a proc
    /// under it.
    pub(super) fn is_under(&self, id: ProcId, above: ProcId) -> bool {
        let mut at = id;
        for _ in 0..self.procs.len() {
            let Some(parent) = self.procs.get(at.0).and_then(|proc| proc.parent) else {
                return false;
            };
            if parent == above {
                return true;
            }
            at = parent;
        }
        false
    }

    /// Whether `id` may use `end`: it is `id`'s, or its link is gone, so
    /// that it is closed to everyone.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == self.uses(id, end),
    ))]
    pub(super) fn may_use(&self, id: ProcId, end: LinkEnd) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); reveal(vstd::laws_eq::obeys_concrete_eq); }
        match self.links.get(end.link) {
            Some(link) => match link.owner(end.side) {
                Some(owner) => owner == id,
                None => false,
            },
            None => true,
        }
    }

    /// The next packet sent to `at`. It no longer counts against the link
    /// or its paying node.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(taken =>
        requires old(self).kept(),
        ensures final(self).kept(), old(self).took(*final(self), at, taken),
    ))]
    pub(super) fn take(&mut self, at: LinkEnd) -> Taken {
        let Some((link, ends)) = self.links.parts_mut(at.link) else {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, at.link); }
            return Taken::Closed;
        };
        let (open, payer, inbox) = (ends.open(), link.payer, link.inbox);
        let end = ends.end_mut(at.side);
        let Some(Queued { packet, counted }) = end.inbox.pop_front() else {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, at.link); }
            return if open { Taken::Empty } else { Taken::Closed };
        };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            verus_proofs::queued_front(old(self).links.rest_at(at.link)->0.end_at(at.side).inbox@);
            old(self).end_refundable(at, counted);
        }
        end.held -= counted;
        let freed = self.budgets.uncount_held(payer, counted);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).recounted_kept(*self, at, counted, true); }
        self.after_take(at, inbox, payer, freed);
        Taken::Packet(packet)
    }

    /// The next packet sent to `at`, as [`take`](Self::take) gives it, for
    /// `by` to keep: what the queue counted for it against the link's
    /// paying node is counted against `by`'s own node instead, as a charge
    /// `by` holds. The queue's count is given back before the charge is
    /// tried, so bytes that move within one node's subtree always go
    /// through. If the charge would not, nothing changes and nothing is
    /// readied: the packet stays at the front, and `Err` gives the bytes it
    /// needs.
    pub(super) fn take_paid(
        &mut self,
        by: ProcId,
        at: LinkEnd,
    ) -> Result<Taken<(Packet, super::Charge)>, usize> {
        let (payer, inbox, counted) = match (self.links.get(at.link), self.links.rest(at.link)) {
            (Some(link), Some(ends)) => match ends.end(at.side).inbox.front() {
                Some(queued) => (link.payer, link.inbox, queued.counted),
                None if ends.open() => return Ok(Taken::Empty),
                None => return Ok(Taken::Closed),
            },
            _ => return Ok(Taken::Closed),
        };
        let freed = self.budgets.uncount_held(payer, counted);
        let charge = self.charge(by, counted);
        // Without its rule, a refused packet is read all the same.
        if charge.is_none() && !without!(self, PaidTakeDrops) {
            let back = self.budgets.count_held(payer, counted);
            assert!(back, "a queue's count fits again where it was");
            return Err(counted);
        }
        let end = self
            .links
            .rest_mut(at.link)
            .expect("found above")
            .end_mut(at.side);
        let Queued { packet, .. } = end.inbox.pop_front().expect("found above");
        end.held -= counted;
        self.after_take(at, inbox, payer, freed);
        match charge {
            Some(charge) => Ok(Taken::Packet((packet, charge))),
            None => Err(counted),
        }
    }

    /// Readies, after a take at `at` of a link whose paying node is
    /// `payer`, whoever waits for the room it left: the posters to an
    /// inbox, or the proc that sends to `at`, and the waits for room in
    /// `payer` if the take `freed` some there.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
    ))]
    fn after_take(&mut self, at: LinkEnd, inbox: bool, payer: BudgetId, freed: bool) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); }
        if inbox {
            self.ready_posters(at.link);
        } else if !without!(self, TakeSkipsSender) {
            self.ready_sender(at);
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let readied = verus_exec_expr!(Ghost(*self));
        if freed {
            self.rooms_freed(payer);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).roomed_on(readied@, *self); }
        }
    }

    /// Readies the owner of the other end of `to`'s link, after a take at
    /// `to`, if it waits to send to `to` and its packet fits under the
    /// link's limit now, or if it waits for a take there.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).roomed(*final(self)),
    ))]
    fn ready_sender(&mut self, to: LinkEnd) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).roomed_same(); }
        let from = LinkEnd {
            link: to.link,
            side: to.side.other(),
        };
        let (Some(link), Some(ends)) = (self.links.get(to.link), self.links.rest(to.link)) else {
            return;
        };
        let Some(owner) = link.owner(from.side) else {
            return;
        };
        let at = ends.end(from.side);
        let takes = at.take_wait && !without!(self, TakeSkipsTaker);
        let sends = match at.send_wait {
            Some(need) => self.fits_link(from, need),
            None => false,
        };
        if takes || sends {
            self.ready(owner);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).readied_roomed(*self); }
        }
    }

    /// Sends `packet`, by `by`, from `from` to the other end of its link.
    /// `cost` is what it counts ([`cost`]). It is dropped if the link is
    /// closed, or if it is larger than the link's whole limit. It is
    /// handed back, with what it needs and why, if the other end's queue
    /// has no room for it under the link's limit, or the link's paying
    /// node has none by the rule for room, which counts a packet as it
    /// counts a charge.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
    ))]
    pub(super) fn put(
        &mut self,
        by: ProcId,
        from: LinkEnd,
        packet: Packet,
        cost: Option<usize>,
    ) -> Result<(), Refused> {
        let (Some(link), Some(ends)) = (self.links.get(from.link), self.links.rest(from.link))
        else {
            return Ok(());
        };
        if !ends.open() {
            return Ok(());
        }
        let to = LinkEnd {
            link: from.link,
            side: from.side.other(),
        };
        let need = match (link.limit, cost) {
            (Some(limit), Some(need)) => {
                if need > limit {
                    return Ok(());
                }
                if !fits_under(ends.end(to.side).held, need, limit) {
                    if without!(self, FullLinkDrops) {
                        return Ok(());
                    }
                    return Err(Refused::Link { packet, need });
                }
                need
            }
            (Some(_), None) => return Ok(()),
            (None, Some(need)) => need,
            (None, None) => usize::MAX,
        };
        let through = link.payer;
        let want = if link.inbox && matches!(from.side, Side::Outside) {
            Want::Post(from.link)
        } else {
            Want::Send(from)
        };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            self.budgets.tracks_kept(self.holdings(), self.root);
            self.budgets.kept_parts();
        }
        if !self.budgets.admits(Some(by), through, need) {
            return Err(Refused::Room {
                packet,
                need,
                want,
                through,
            });
        }
        if let Err(packet) = self.queue(to, packet, need) {
            return Err(Refused::Room {
                packet,
                need,
                want,
                through,
            });
        }
        if need > 0 {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { self.budgets.tracks_kept(self.holdings(), self.root); }
            #[cfg(all(verus_keep_ghost, verus_world))]
            let queued = verus_exec_expr!(Ghost(*self));
            self.budgets.passed(by, through, None);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { queued@.rewaited(*self); }
        }
        self.served(by, want);
        Ok(())
    }

    /// Counts `counted` bytes against the paying node of `to`'s link,
    /// queues `packet` for `to` with that count, and readies the proc
    /// waiting to read it. The packet is handed back, and nothing changes,
    /// if the paying node has no room for the count. It is dropped if the
    /// link is gone or the end has closed: a closed end holds no packet.
    /// The caller has checked that the count fits under the link's limit,
    /// if it has one.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(), old(self).fits_limit(to, counted),
        ensures final(self).kept(),
    ))]
    fn queue(&mut self, to: LinkEnd, packet: Packet, counted: usize) -> Result<(), Packet> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_kept(self.holdings(), self.root); self.budgets.kept_parts(); }
        let Some((link, ends)) = self.links.parts_mut(to.link) else {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, to.link); }
            return Ok(());
        };
        let (payer, owner) = (link.payer, link.owner(to.side));
        if !ends.end(to.side).open {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, to.link); }
            return Ok(());
        }
        if !self.budgets.count_held(payer, counted) {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, to.link); }
            return Err(packet);
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            old(self).end_countable(self.budgets, to, counted);
            verus_proofs::queued_pushed(
                old(self).links.rest_at(to.link)->0.end_at(to.side).inbox@, Queued { packet, counted });
        }
        let end = ends.end_mut(to.side);
        end.held += counted;
        end.inbox.push_back(Queued { packet, counted });
        let reader = if end.recv_wait { owner } else { None };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).recounted_kept(*self, to, counted, false); }
        if let Some(reader) = reader {
            self.ready(reader);
        }
        Ok(())
    }

    /// Whether a packet that needs `need` would be taken if sent from
    /// `from` now by a proc that does not wait for room, or would be
    /// dropped because the link has closed: it fits under the link's limit,
    /// and its paying node admits it by the rule for room.
    pub(super) fn fits(&self, from: LinkEnd, need: usize) -> bool {
        self.fits_link(from, need)
            && match (self.links.get(from.link), self.links.rest(from.link)) {
                (Some(link), Some(ends)) => {
                    !ends.open() || self.budgets.admits(None, link.payer, need)
                }
                _ => true,
            }
    }

    /// Whether a packet that needs `need` fits under the limit of the link
    /// `from` sends on, or would be dropped because the link has closed.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
    fn fits_link(&self, from: LinkEnd, need: usize) -> bool {
        let (Some(link), Some(ends)) = (self.links.get(from.link), self.links.rest(from.link))
        else {
            return true;
        };
        if !ends.open() {
            return true;
        }
        match link.limit {
            Some(limit) => fits_under(ends.end(from.side.other()).held, need, limit),
            None => true,
        }
    }

    /// Closes `end`, and with it the link both ways. The packets queued
    /// for `end` are lost, and the owner of either end that waits there is
    /// readied, as is every proc that waits for room to send or post on
    /// the link, whose packet would now be dropped. The end stays its
    /// owner's, which reads [`Closed`] from it.
    /// A link both of whose ends are closed is taken out, and its ends
    /// belong to no one. An end closed already stays as it is.
    ///
    /// [`Closed`]: super::Closed
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), final(self).attachments == old(self).attachments,
    ))]
    pub(super) fn close(&mut self, end: LinkEnd) {
        // An inbox's post end belongs to no proc, so none closes it: it
        // closes with the reader's end.
        if self.shut(end) {
            self.shut(LinkEnd {
                link: end.link,
                side: Side::Outside,
            });
        }
    }

    /// Closes `end` alone, as [`close`](Self::close) says. Whether it was
    /// open and is the reader's end of an inbox, whose post end closes
    /// with it.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), final(self).attachments == old(self).attachments,
    ))]
    fn shut(&mut self, end: LinkEnd) -> bool {
        let (skips_owner, skips_peer) = (
            without!(self, CloseSkipsOwner),
            without!(self, CloseSkipsPeer),
        );
        let Some((link, ends)) = self.links.parts_mut(end.link) else {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, end.link); }
            return false;
        };
        let (payer, inside, outside) = (
            link.payer,
            link.owner(Side::Inside),
            link.owner(Side::Outside),
        );
        let reads = link.inbox && matches!(end.side, Side::Inside);
        let (inside_waits, outside_waits) = (
            ends.end(Side::Inside).waited(),
            ends.end(Side::Outside).waited(),
        );
        let both = !ends.end(end.side.other()).open;
        let at = ends.end_mut(end.side);
        if !at.open {
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::queues_unchanged(old(self).links, self.links, end.link); }
            return false;
        }
        let held = at.held;
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).end_refundable(end, held); }
        at.open = false;
        at.inbox = Fifo::new();
        at.held = 0;
        // What the end held goes back to the link's paying node as the
        // end stops counting it.
        let freed = self.budgets.uncount_held(payer, held);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            assert(verus_proofs::queued_bytes(vstd::seq::Seq::<Queued>::empty()) == 0);
            old(self).recounted_kept(*self, end, held, true);
        }
        if both {
            self.remove_link(end.link);
        }
        let (skips_inside, skips_outside) = match end.side {
            Side::Inside => (skips_owner, skips_peer),
            Side::Outside => (skips_peer, skips_owner),
        };
        if inside_waits && !skips_inside {
            if let Some(owner) = inside {
                self.ready(owner);
            }
        }
        if outside_waits && !skips_outside {
            if let Some(owner) = outside {
                self.ready(owner);
            }
        }
        self.ready_senders(end.link);
        if freed {
            self.rooms_freed(payer);
        }
        reads
    }

    /// Readies every proc that waits for room to send or post on `link`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), final(self).attachments == old(self).attachments,
    ))]
    fn ready_senders(&mut self, link: Id<Link>) {
        let mut senders: Seq<ProcId, WAITS> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (_, wait) in self.budgets.waits_on(link) {
            senders.push(wait.by);
        }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), self.attachments == old(self).attachments,
        ))]
        for at in 0..senders.len() {
            self.ready(*senders.get(at).expect("within the length"));
        }
    }

    /// Takes out a link both of whose ends are closed, with the waits to
    /// post to it. Whoever waited to send on it, at an end or to post to
    /// an inbox, is readied, to find it gone.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
            old(self).links.rest_at(id) is Some ==> forall|side: Side|
                !(#[trigger] old(self).links.rest_at(id)->0.end_at(side)).open,
        ensures final(self).kept(), final(self).attachments == old(self).attachments,
    ))]
    fn remove_link(&mut self, id: Id<Link>) {
        let (Some(link), Some(ends)) = (self.links.get(id), self.links.rest(id)) else {
            return;
        };
        let inside = if ends.end(Side::Inside).sends() {
            link.owner(Side::Inside)
        } else {
            None
        };
        let outside = if ends.end(Side::Outside).sends() {
            link.owner(Side::Outside)
        } else {
            None
        };
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { LinkKey::ordered(); PostKey::ordered(); ProcKey::ordered(); }
        self.links.remove(id);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::unlinked_kept(*old(self), *self, id); }
        if let Some(owner) = inside {
            self.ready(owner);
        }
        if let Some(owner) = outside {
            self.ready(owner);
        }
        let mut posters: Seq<(u64, ProcId), PROCS> = Seq::new();
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(walk =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&walk.iter),
        ))]
        for (key, poster) in self.posts.range(PostKey::all_of(id)) {
            posters.push((key.armed, poster.by));
        }
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
            invariant self.kept(), self.attachments == old(self).attachments,
                fictionet_buf::indexed_specs::ordered::<ProcId>(),
                fictionet_buf::indexed_specs::ordered::<PostKey>(),
        ))]
        for at in 0..posters.len() {
            let (armed, who) = *posters.get(at).expect("within the length");
            self.posts.remove(&PostKey { link: id, armed });
            self.ready(who);
        }
    }

    // Budgets.

    /// Gives `charge` back, and readies whoever waits for the room it
    /// frees. A charge of nothing, or one whose node has retired, frees
    /// none. The charge must be [`returnable`](Budgets::returnable).
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
            old(self).budgets.lookup(charge.node_of()) is None || old(self).budgets.holds(charge),
        ensures final(self).kept(), !final(self).budgets.holds(charge), old(self).paid(*final(self)),
    ))]
    pub(super) fn release(&mut self, charge: super::Charge) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let held = verus_exec_expr!(Ghost(charge));
        self.budgets.let_go_of(&charge);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let let_go = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).let_go_ready(let_go@, held@); }
        let freed = self.budgets.release(charge);
        #[cfg(all(verus_keep_ghost, verus_world))]
        let released = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { old(self).release_kept(let_go@, released@, held@, freed.is_some()); }
        if let Some(node) = freed {
            self.rooms_freed(node);
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { old(self).paid_roomed(released@, *self, held@); }
        }
    }

    /// Folds `from` into `into`, two charges the tree holds on one node:
    /// `into` stands for the bytes of both, and `from` is held no more. No
    /// node's count changes, so no room is freed and no proc is readied.
    /// False, with nothing changed, if the tree does not hold both as two
    /// charges on one node.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(),
        ensures final(self).kept(),
            *final(self) == (Core { budgets: final(self).budgets, ..*old(self) }),
            result ==> old(self).budgets.absorbed(final(self).budgets, *old(into), *from, *final(into)),
            !result ==> *final(self) == *old(self) && *final(into) == *old(into),
    ))]
    pub(super) fn absorb(&mut self, into: &mut super::Charge, from: &super::Charge) -> bool {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(*into));
        let absorbed = self.budgets.absorb(into, from);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            if absorbed {
                old(self).absorb_kept(*self, before@, *from, *into);
            }
        }
        absorbed
    }

    /// A new budget node of at most `limit` bytes under `parent`, or under
    /// the root.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).budgets.can_add(),
            match parent {
                Some(parent) => old(self).budgets.node_map().contains_key(parent.identity()),
                None => true,
            },
        ensures final(self).kept(),
            *final(self) == (Core { budgets: final(self).budgets, ..*old(self) }),
            final(self).budgets.added_node(old(self).budgets, result, limit,
                Some(match parent { Some(parent) => parent, None => old(self).root })),
            final(self).budgets.node_map().contains_key(result.identity()),
    ))]
    pub(super) fn add_budget(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { self.budgets.tracks_live(self.holdings(), self.root); }
        let parent = parent.unwrap_or(self.root);
        let node = self.budgets.add(Some(parent), limit);
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            assert(self.holdings() == before@.holdings());
            self.budgets.added_live(before@.budgets, node, limit, Some(parent));
            Budgets::add_tracks(before@.budgets, self.budgets, self.holdings(), self.root, node, limit, parent);
        }
        node
    }

    /// Retires `node` and every node under it. A link paid for by one of
    /// them, an attachment's and an inbox's included, is paid for by the
    /// root from now on, which takes on what its queues hold. A wait for
    /// room that names one of them ends, with any reservation it held, and
    /// its proc is readied: a packet's next try counts against the root.
    ///
    /// Verus leaves it out until the contract on `Budgets::end_waits`
    /// lands (group 3 in `verification/verus/README.md`).
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub(super) fn retire_budget(&mut self, node: BudgetId) {
        let parent = self.budgets.parent(node);
        let mut moved: Seq<Id<Link>, LINKS> = Seq::new();
        let gone = self.budgets.under(node);
        for at in 0..gone.len() {
            let gone = *gone.get(at).expect("within the length");
            for (link, _) in self.links.matching(LinkKey::Payer(gone)) {
                moved.push(link);
            }
        }
        let retired = self.budgets.end_waits(&gone);
        self.budgets.let_go_of_all(&gone);
        self.budgets.retire(node, &gone);
        self.retire_buffers();
        // Their procs try again, against the root.
        for at in 0..retired.waiters.len() {
            self.ready(*retired.waiters.get(at).expect("within the length"));
        }
        let root = self.root;
        for at in 0..moved.len() {
            let id = *moved.get(at).expect("within the length");
            let (Some(&link), Some(ends)) = (self.links.get(id), self.links.rest(id)) else {
                continue;
            };
            let held = ends.end(Side::Inside).held + ends.end(Side::Outside).held;
            self.links.replace(
                id,
                Link {
                    payer: root,
                    ..link
                },
            );
            self.budgets.count_at_root(root, held);
        }
        self.reservations_freed(&retired.freed);
        if let Some(parent) = parent {
            self.rooms_freed(parent);
        }
    }

    // Attachments.

    /// The attachment called `name`, if one is.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires self.attachments.valid(),
        ensures verus_proofs::named(self.attachments, name@, result),
    ))]
    pub(super) fn attached_as(&self, name: &str) -> Option<AttachId> {
        #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(progress =>
            invariant vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&progress.iter),
                self.attachments.iteration_from(progress.seq(), 0),
                forall|k: int| 0 <= k < progress.index() ==> (#[trigger] progress.seq()[k]).1.name@ != name@,
            ensures verus_proofs::named(self.attachments, name@, None),
        ))]
        for (id, attached) in self.attachments.iter() {
            if attached.name.as_str().eq(name) {
                return Some(AttachId(id));
            }
        }
        None
    }

    /// A new attachment called `name`, whose largest packet is `mtu`
    /// bytes, paid for by `payer`: its link holds nothing, and both of its
    /// ends belong to no proc. Refused, with nothing changed, if the name
    /// is empty or longer than 255 bytes, if an attachment has it, or if
    /// the links' or the attachments' arena is full.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        requires old(self).kept(), old(self).budgets.node_map().contains_key(payer.identity()),
        ensures final(self).kept(),
            verus_proofs::attach_done(*old(self), *final(self), name, mtu, payer, result),
    ))]
    pub(super) fn attach(
        &mut self,
        name: &str,
        mtu: u16,
        payer: BudgetId,
    ) -> Result<AttachId, AttachError> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            self.budgets.tracks_live(self.holdings(), self.root);
            self.budgets.lookup_map(payer);
        }
        assert!(
            self.budgets.contains(payer),
            "an attachment is paid for by a budget node that is there"
        );
        if name.is_empty() || name.len() > 255 {
            return Err(AttachError::BadName);
        }
        if self.attached_as(name).is_some() {
            return Err(AttachError::Taken);
        }
        if self.links.is_full() {
            return Err(AttachError::ArenaFull(super::Arena::Links));
        }
        if self.attachments.is_full() {
            return Err(AttachError::ArenaFull(super::Arena::Attachments));
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { LinkKey::ordered(); Link::keys_compare(); }
        let link = self
            .links
            .insert(Link::new(None, payer, false), Ends::new());
        let id = AttachId(self.attachments.insert(Attached {
            name: name.to_owned(),
            mtu,
            link,
            refused: None,
            dropped: 0,
        }));
        let made = *self.links.get(link).expect("the link was just made");
        self.links.replace(
            link,
            Link {
                attachment: Some(id),
                ..made
            },
        );
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! {
            let key = (link.slot_index(), link.slot_generation());
            assert(self.links.keyed_arena().values() =~= before@.links.keyed_arena().values()
                .insert(key, verus_proofs::attachment_link(id, payer)));
            verus_proofs::attach_kept(before@, *self, name, mtu, payer, id);
        }
        Ok(id)
    }

    /// Detaches attachment `id`, as [`World::detach`](super::World::detach)
    /// says: the attachment is gone, and the others are as they were.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(),
            final(self).attachments.resolve(id.0) is None,
            forall|other: AttachId| other.0.slot_index() != id.0.slot_index() ==>
                final(self).attachments.resolve(other.0) == old(self).attachments.resolve(other.0),
    ))]
    pub(super) fn detach(&mut self, id: AttachId) {
        let Some(attached) = self.attachments.get(id.0) else {
            return;
        };
        let link = attached.link;
        // Frames for the outside are lost, and give back their room. The
        // frames that came in stay for world code to read, counted against
        // the node that paid for them until they are read.
        self.close(LinkEnd {
            link,
            side: Side::Outside,
        });
        if let Some(&of) = self.links.get(link) {
            #[cfg(all(verus_keep_ghost, verus_world))]
            let closed = verus_exec_expr!(Ghost(*self));
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { LinkKey::ordered(); Link::keys_compare(); }
            self.links.replace(
                link,
                Link {
                    attachment: None,
                    ..of
                },
            );
            #[cfg(all(verus_keep_ghost, verus_world))]
            proof! { verus_proofs::relinked_kept(closed@, *self, link); }
        }
        self.attachments.remove(id.0);
    }

    /// The world's end of an attachment's link.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(result =>
        ensures result == match self.attachments.resolve(id.0) {
            Some(attached) => Some(LinkEnd { link: attached.link, side: Side::Inside }),
            None => None,
        },
    ))]
    pub(super) fn end(&self, id: AttachId) -> Option<LinkEnd> {
        let attached = self.attachments.get(id.0)?;
        Some(LinkEnd {
            link: attached.link,
            side: Side::Inside,
        })
    }

    pub(super) fn mtu(&self, id: AttachId) -> Option<u16> {
        Some(self.attachments.get(id.0)?.mtu)
    }

    pub(super) fn input(&mut self, input: Input) -> Result<(), Input> {
        let Input::Packet { attachment, frame } = input;
        let Some(attached) = self.attachments.get(attachment.0) else {
            return Ok(());
        };
        let refused = attached.refused;
        let inside = LinkEnd {
            link: attached.link,
            side: Side::Inside,
        };
        let Some(payer) = self.links.get(inside.link).map(|link| link.payer) else {
            return Err(Input::Packet { attachment, frame });
        };
        if !self.is_open(inside) {
            return Err(Input::Packet { attachment, frame });
        }
        if refused.is_some_and(|need| self.budgets.room(payer) < need) {
            return Err(Input::Packet { attachment, frame });
        }
        let need = cost(&frame).unwrap_or(usize::MAX);
        if need > self.budgets.whole(payer) {
            // It could never fit: dropped and counted, as a link drops a
            // packet larger than its limit, so the frames behind it go on.
            let attached = self
                .attachments
                .get_mut(attachment.0)
                .expect("looked up above");
            attached.dropped += 1;
            return Ok(());
        }
        let queued = self.queue(inside, frame, need);
        let attached = self
            .attachments
            .get_mut(attachment.0)
            .expect("looked up above");
        match queued {
            Ok(()) => {
                attached.refused = None;
                Ok(())
            }
            Err(frame) => {
                attached.refused = Some(need);
                Err(Input::Packet { attachment, frame })
            }
        }
    }

    pub(super) fn wants(&self, id: AttachId) -> bool {
        let Some(attached) = self.attachments.get(id.0) else {
            return false;
        };
        let inside = LinkEnd {
            link: attached.link,
            side: Side::Inside,
        };
        let Some(link) = self.links.get(attached.link) else {
            return false;
        };
        self.is_open(inside)
            && attached
                .refused
                .is_none_or(|need| self.budgets.room(link.payer) >= need)
    }

    /// How many frames attachment `id` sent in that were larger than the
    /// whole limit of the node that pays for them, and were dropped.
    pub(super) fn dropped(&self, id: AttachId) -> Option<u64> {
        Some(self.attachments.get(id.0)?.dropped)
    }

    pub(super) fn egress(&mut self, id: AttachId) -> Option<Packet> {
        let attached = self.attachments.get(id.0)?;
        let outside = LinkEnd {
            link: attached.link,
            side: Side::Outside,
        };
        match self.take(outside) {
            Taken::Packet(frame) => Some(frame),
            Taken::Empty | Taken::Closed => None,
        }
    }

    pub(super) fn has_egress(&self, id: AttachId) -> bool {
        self.attachments
            .get(id.0)
            .and_then(|attached| self.links.rest(attached.link))
            .is_some_and(|ends| !ends.end(Side::Outside).inbox.is_empty())
    }

    // Asks.

    pub(super) fn ask(&mut self, by: ProcId) -> AskId {
        AskId(self.asks.insert(Asked {
            by,
            answered: false,
            waited: false,
        }))
    }

    /// The asks whose answers have not come, in the order of their slots.
    pub(super) fn asks_in_flight(&self) -> impl Iterator<Item = AskId> + '_ {
        self.asks
            .iter()
            .filter(|(_, ask)| !ask.answered)
            .map(|(id, _)| AskId(id))
    }

    /// Notes that ask `id` was answered, and readies its proc if it waits.
    pub(super) fn answer(&mut self, id: AskId) {
        let Some(&ask) = self.asks.get(id.0) else {
            return;
        };
        if ask.answered {
            return;
        }
        self.asks.replace(
            id.0,
            Asked {
                answered: true,
                ..ask
            },
        );
        let (waited, by) = (ask.waited, ask.by);
        if waited {
            self.ready(by);
        }
    }

    /// Takes ask `id` out, answered or not, whichever proc made it: for an
    /// ask kept by something outside the procs' steps when that goes
    /// away. An ask the core no longer keeps is passed over.
    pub(super) fn forget_kept(&mut self, id: AskId) {
        let Some(&ask) = self.asks.get(id.0) else {
            return;
        };
        self.forget(ask.by, id);
    }

    /// How many asks proc `by` keeps, answered or not.
    pub(super) fn asks_of(&self, by: ProcId) -> usize {
        self.asks.iter().filter(|(_, ask)| ask.by == by).count()
    }

    /// Takes ask `id` out, answered or not, if `by` made it.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), *final(self) == (Core { asks: final(self).asks, ..*old(self) }),
    ))]
    pub(super) fn forget(&mut self, by: ProcId, id: AskId) {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        let made = match self.asks.get(id.0) {
            Some(ask) => ask.by == by,
            None => false,
        };
        if made {
            self.asks.remove(id.0);
        }
    }

    /// Whether ask `id` was answered, taking it out if it was. `None` if
    /// the core keeps no such ask.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), *final(self) == (Core { asks: final(self).asks, ..*old(self) }),
    ))]
    pub(super) fn answered(&mut self, id: AskId) -> Option<bool> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        let answered = self.asks.get(id.0)?.answered;
        if answered {
            self.asks.remove(id.0);
        }
        Some(answered)
    }

    /// Makes ask `id` of `by`'s wait for its next answer, under the same
    /// id: an answer that came is taken, and `by` waits for the next one.
    /// Whether the answer had come; `None` if the core keeps no such ask.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), *final(self) == (Core { asks: final(self).asks, procs: final(self).procs, ..*old(self) }),
            final(self).procs.keyed_arena() == old(self).procs.keyed_arena(),
    ))]
    pub(super) fn ask_again(&mut self, by: ProcId, id: AskId) -> Option<bool> {
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { ProcKey::ordered(); Asked::keys_compare(); }
        let asked = *self.asks.get(id.0)?;
        // The ask is written only when a field of it changes; the proc's
        // flag is in its rest, changed in place.
        if asked.answered || !asked.waited {
            self.asks.replace(
                id.0,
                Asked {
                    answered: false,
                    waited: true,
                    ..asked
                },
            );
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        let before = verus_exec_expr!(Ghost(self.procs));
        if let Some(rest) = self.procs.rest_mut(by.0) {
            rest.on_asks = true;
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { verus_proofs::rest_changed(before@, self.procs, self.ready@, by); }
        Some(asked.answered)
    }

    #[cfg(test)]
    pub(super) fn room(&self, node: BudgetId) -> usize {
        self.budgets.room(node)
    }
}

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
#[path = "../../verification/verus/world/core.rs"]
pub(super) mod verus_proofs;
