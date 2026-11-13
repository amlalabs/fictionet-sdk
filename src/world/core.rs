//! The core: everything in a world but its state and its procs' parts. It
//! has no type parameter: it is ids, integers and packets.
//!
//! What the core looks up often it keeps in tables: the wakes in time
//! order, the line of waits for room at each node with a limit, and who
//! owns each link end, each child proc, each ask and each paid link. A
//! table is a `BTreeMap` in a normal build and an array it scans under
//! Kani, so no call walks every proc or every link in a normal build, and
//! the code is the same text in both.

use std::ops::RangeInclusive;

use fictionet_buf::{Arena, Audit, Fifo, Fork, Id, Seq, Table};

use super::ask::{AskId, Asked};
use super::attach::{AttachId, Attached, Input};
use super::basis::{Basis, Lives};
use super::budget::{BudgetId, Budgets};
use super::link::{Link, LinkEnd, SendWait, Side, cost};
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
/// ready queue, its wake, its place in a line for room, and the procs a
/// scan lists are bounded by it.
pub(super) const PROCS: usize = 2;

/// Budget nodes: the root, a limited node, and two procs' own nodes.
pub(super) const NODES: usize = 4;

/// Links: no harness makes one, and one keeps the type usable.
pub(super) const LINKS: usize = 1;

/// Packets queued at one end of a link: no harness queues one.
pub(super) const QUEUED: usize = 1;

/// Attachments: no harness attaches a sandbox.
pub(super) const ATTACHMENTS: usize = 1;

/// Asks in flight: no harness asks.
pub(super) const ASKS: usize = 1;

/// Procs one step spawns: no harness spawns one in a step.
pub(super) const SPAWNED: usize = 1;

/// Link ends, two to a link.
const ENDS: usize = 2 * LINKS;

/// Places in the lines for room: a waiting proc stands in the line of each
/// limited node that refused it, and the room harness's waiter in one.
const LINED: usize = PROCS;

/// Makes `table` again with every entry read by `read`: for the indexes,
/// whose keys change order when a basis reads them.
pub(super) fn reread<K: Ord + Copy, V: Copy, const N: usize>(
    table: &mut Table<K, V, N>,
    mut read: impl FnMut(&mut K, &mut V),
) {
    let mut entries: Seq<(K, V), N> = Seq::new();
    for (&key, &value) in table.iter() {
        entries.push((key, value));
    }
    *table = Table::new();
    for at in 0..entries.len() {
        let (mut key, mut value) = *entries.get(at).expect("within the length");
        read(&mut key, &mut value);
        table.insert(key, value);
    }
}

/// Adds `id` to `procs` unless it is there: a proc is readied, or lined
/// up again, once.
fn once(procs: &mut Seq<ProcId, PROCS>, id: ProcId) {
    if !procs.iter().any(|&listed| listed == id) {
        procs.push(id);
    }
}

/// The name of a proc: a part a world runs, spawned with
/// [`World::spawn`](super::World::spawn) or [`Env::spawn`](super::Env::spawn).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub struct ProcId(pub(super) Id<Proc>);

impl ProcId {
    /// The slot the proc sits in, where the world keeps its part.
    pub(super) fn index(self) -> usize {
        self.0.index()
    }
}

/// A place in a table keyed by an owner and what it owns: below
/// everything the owner owns, at one thing, or above everything. A table
/// so keyed lists what one owner owns as a range, from its `Low` to its
/// `High`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub(super) enum Mark<T> {
    Low,
    At(T),
    High,
}

/// Every key of `owner` in a table keyed by an owner and a [`Mark`].
pub(super) fn of<A: Copy, T>(owner: A) -> RangeInclusive<(A, Mark<T>)> {
    (owner, Mark::Low)..=(owner, Mark::High)
}

/// Every key of `node` in a line keyed by a node and an age.
fn line_of(node: BudgetId) -> RangeInclusive<(BudgetId, u64)> {
    (node, 0)..=(node, u64::MAX)
}

/// A proc's wake time, with the number of wakes armed before it, which
/// orders wakes at one time.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
pub(super) struct Wake {
    pub(super) at: Instant,
    pub(super) arming: u64,
}

/// A proc's wait for room in its own budget node: the bytes the charge it
/// was refused needs, armed after `armed` other waits, so that of the
/// waits for room in one node, the oldest is readied first.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
pub(super) struct Room {
    pub(super) need: usize,
    armed: u64,
}

/// What the core keeps of a proc: everything that belongs to it but its
/// part, which the world keeps at the same index, and its link ends, each
/// of which names it as its owner. Nothing in it is a list.
#[derive(Fork, PartialEq, Eq, Hash)]
pub(super) struct Proc {
    parent: Option<ProcId>,
    /// The budget node it charges, its own. It charges no other, so it
    /// waits for room in one node at most.
    pub(super) budget: BudgetId,
    /// Whether it is in the ready queue.
    pub(super) queued: bool,
    /// Its one wake time, if it armed one.
    pub(super) wake: Option<Wake>,
    /// Its wait for room in its node, if a charge was refused.
    pub(super) room: Option<Room>,
    /// Whether it waits at one of its link ends, which say what for.
    on_links: bool,
    /// Whether it waits for the answer to one of its asks, which say so.
    on_asks: bool,
    /// Whether it waits to post to an inbox, which its entries in the
    /// posting table say.
    on_posts: bool,
}

/// What a step declared, collected by its [`Env`](super::Env) and handed
/// to the core when the step returns `Pending`. Waits at link ends, for
/// room and for answers are registered as they are refused.
#[derive(Default)]
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
    /// A charge was refused, so the proc waits for room.
    pub(super) room: bool,
    /// [`Env::again`](super::Env::again) was called.
    pub(super) again: bool,
    /// The step changed something in the world.
    pub(super) worked: bool,
}

/// What became of a packet [`Core::put`] took.
pub(super) enum Put {
    /// It is queued for the other end.
    Queued,
    /// It was dropped: the link is closed, or the packet is larger than
    /// the link's whole limit.
    Dropped,
}

/// What [`Core::take`] found at an end.
pub(super) enum Taken {
    Packet(Packet),
    Empty,
    Closed,
}

/// Everything in a world but its state and its parts: the clock, the
/// procs, the ready queue, links, budgets, attachments, the asks in
/// flight, and the tables that find what the core looks up.
#[derive(Fork, PartialEq, Eq, Hash)]
pub(super) struct Core {
    /// The time of the current or last step.
    pub(super) now: Instant,
    /// Counts the waits armed, to order wakes at one time and waits for
    /// room.
    arming: u64,
    pub(super) procs: Arena<Proc, PROCS>,
    /// Procs to step, each at most once.
    pub(super) ready: Fifo<ProcId, PROCS>,
    pub(super) links: Arena<Link, LINKS>,
    pub(super) budgets: Budgets,
    /// The root of the budget tree, which never refuses.
    root: BudgetId,
    pub(super) attachments: Arena<Attached, ATTACHMENTS>,
    pub(super) asks: Arena<Asked, ASKS>,
    /// Every proc's wake, by time and then arming: the earliest first.
    pub(super) wakes: Table<(Instant, u64), ProcId, PROCS>,
    /// The line of procs waiting for room at each node with a limit, by
    /// node and then age: a proc waits in the line of each limited node
    /// that refused it, for want of room or behind an older wait there.
    lines: Table<(BudgetId, u64), ProcId, LINED>,
    /// The procs waiting for room to send, by each limited node at or
    /// above the paying node of the link they send on, and then age: who
    /// waits, the end it sends from, and what its packet needs.
    sends: Table<(BudgetId, u64), (ProcId, LinkEnd, usize), { ENDS + PROCS }>,
    /// The procs waiting to post to each inbox, by inbox and then age,
    /// with what each one's packet needs.
    pub(super) posts: Table<(Id<Link>, u64), (ProcId, usize), PROCS>,
    /// The posts each proc waits to make, by proc and age: the inbox's
    /// end it posts through.
    posting: Table<(ProcId, Mark<u64>), LinkEnd, PROCS>,
    /// The link ends each proc owns.
    owned: Table<(ProcId, Mark<LinkEnd>), (), ENDS>,
    /// Each proc's children.
    children: Table<(ProcId, Mark<ProcId>), (), PROCS>,
    /// Each proc's asks.
    asked: Table<(ProcId, Mark<AskId>), (), ASKS>,
    /// The links each budget node pays for.
    paid: Table<(BudgetId, Mark<Id<Link>>), (), LINKS>,
}

/// Puts `id` on the ready queue, unless it is there already or gone.
fn ready_in(procs: &mut Arena<Proc, PROCS>, ready: &mut Fifo<ProcId, PROCS>, id: ProcId) {
    if let Some(proc) = procs.get_mut(id.0)
        && !proc.queued
    {
        proc.queued = true;
        ready.push_back(id);
    }
}

impl Core {
    pub(super) fn new() -> Core {
        let (budgets, root) = Budgets::new();
        Core {
            now: Instant::ZERO,
            arming: 0,
            procs: Arena::new(),
            ready: Fifo::new(),
            links: Arena::new(),
            budgets,
            root,
            attachments: Arena::new(),
            asks: Arena::new(),
            wakes: Table::new(),
            lines: Table::new(),
            sends: Table::new(),
            posts: Table::new(),
            posting: Table::new(),
            owned: Table::new(),
            children: Table::new(),
            asked: Table::new(),
            paid: Table::new(),
        }
    }

    fn next_arming(&mut self) -> u64 {
        let arming = self.arming;
        self.arming += 1;
        arming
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
                    .get(parent.0)
                    .expect("the parent of a new proc has not retired")
                    .budget
            }
            (None, None) => self.root,
        };
        let budget = self.budgets.add(Some(above), usize::MAX);
        self.budgets.hold(budget, true);
        let id = ProcId(self.procs.insert(Proc {
            parent,
            budget,
            queued: false,
            wake: None,
            room: None,
            on_links: false,
            on_asks: false,
            on_posts: false,
        }));
        if let Some(parent) = parent {
            self.children.insert((parent, Mark::At(id)), ());
        }
        id
    }

    /// Whether `id` names a proc that has not retired.
    pub(super) fn is_live(&self, id: ProcId) -> bool {
        self.procs.get(id.0).is_some()
    }

    /// The budget node `id` charges, if it has not retired.
    pub(super) fn budget_of(&self, id: ProcId) -> Option<BudgetId> {
        Some(self.procs.get(id.0)?.budget)
    }

    /// Whether a proc that has not retired charges `node` or a node under
    /// it.
    pub(super) fn charged(&self, node: BudgetId) -> bool {
        self.budgets.held(node)
    }

    /// `id`'s children, in the order of their ids.
    pub(super) fn children(&self, id: ProcId) -> Seq<ProcId, PROCS> {
        let mut children = Seq::new();
        for (&(_, child), ()) in self.children.range(of(id)) {
            if let Mark::At(child) = child {
                children.push(child);
            }
        }
        children
    }

    pub(super) fn ready(&mut self, id: ProcId) {
        ready_in(&mut self.procs, &mut self.ready, id);
    }

    /// Takes the next proc to step off the ready queue, skipping procs
    /// that retired after they were queued.
    pub(super) fn next_ready(&mut self) -> Option<ProcId> {
        for _ in 0..self.ready.len() {
            let id = self.ready.pop_front()?;
            if let Some(proc) = self.procs.get_mut(id.0) {
                proc.queued = false;
                return Some(id);
            }
        }
        None
    }

    /// Readies every proc whose wake time is at or before `now`, in time
    /// and then arming order, taking each wake out.
    pub(super) fn fire(&mut self, now: Instant) {
        for _ in 0..self.wakes.len() {
            let Some((&(at, _), _)) = self.wakes.first() else {
                break;
            };
            if at > now {
                break;
            }
            let (_, id) = self.wakes.pop_first().expect("looked at above");
            if let Some(proc) = self.procs.get_mut(id.0) {
                proc.wake = None;
            }
            self.ready(id);
        }
    }

    /// The earliest wake time of any proc.
    pub(super) fn first_wake(&self) -> Option<Instant> {
        self.wakes.first().map(|(&(at, _), _)| at)
    }

    /// Readies whoever waits for room that the release of bytes at `node`
    /// may have freed: in the line of each limited node at or above it,
    /// the proc at the front, if no older wait stands ahead of it in the
    /// line of any node its charge needs room in and its charge fits; and
    /// the owner of each end waiting there to send whose packet fits. A
    /// proc further back waits for those ahead of it, so room in a node
    /// goes in the order procs came. A proc at the front that is still
    /// refused moves to the lines of the nodes that refuse it now, so the
    /// release that frees them readies it.
    fn rooms_freed(&mut self, node: BudgetId) {
        let limited = self.budgets.limited(node);
        let mut fit: Seq<ProcId, PROCS> = Seq::new();
        let mut refused: Seq<ProcId, PROCS> = Seq::new();
        for at in 0..limited.len() {
            let line = *limited.get(at).expect("within the length");
            if let Some((_, &id)) = self.lines.range(line_of(line)).next()
                && let Some(proc) = self.procs.get(id.0)
                && let Some(room) = proc.room
            {
                if self.first_in_line(id) && self.budgets.room(proc.budget) >= room.need {
                    once(&mut fit, id);
                } else {
                    once(&mut refused, id);
                }
            }
            for (_, &(who, end, need)) in self.sends.range(line_of(line)) {
                if self.fits(end, need) {
                    once(&mut fit, who);
                }
            }
        }
        for at in 0..fit.len() {
            self.ready(*fit.get(at).expect("within the length"));
        }
        for at in 0..refused.len() {
            self.line_up(*refused.get(at).expect("within the length"));
        }
    }

    /// Whether `id`, waiting for room, has no older wait ahead of it in
    /// the line of any node its charge needs room in.
    fn first_in_line(&self, id: ProcId) -> bool {
        let Some(proc) = self.procs.get(id.0) else {
            return false;
        };
        let Some(room) = proc.room else {
            return false;
        };
        !self.behind_at(proc.budget, Some(room.armed))
    }

    /// Whether a charge to `node` by a proc that has waited since `armed`,
    /// or not at all, must wait behind an older wait in the line of a
    /// limited node at or above it.
    fn behind_at(&self, node: BudgetId, armed: Option<u64>) -> bool {
        let limited = self.budgets.limited(node);
        (0..limited.len()).any(|at| {
            let line = *limited.get(at).expect("within the length");
            self.lines
                .range(line_of(line))
                .next()
                .is_some_and(|(&(_, first), _)| armed.is_none_or(|armed| first < armed))
        })
    }

    /// The limited nodes at or above `node` that refuse a charge of `need`
    /// bytes by a proc that has waited since `armed`, or not at all: those
    /// with no room for it, and those in whose line an older wait stands.
    /// A wait holds back only charges that need room in a node that
    /// refused it, so one full node does not hold back its siblings while
    /// the nodes above them have room. A charge larger than the whole
    /// limit is refused by none of them: it waits, and holds no one back.
    fn refusing(&self, node: BudgetId, need: usize, armed: Option<u64>) -> Seq<BudgetId, NODES> {
        let mut refusing = Seq::new();
        if need > self.budgets.whole(node) {
            return refusing;
        }
        let limited = self.budgets.limited(node);
        for at in 0..limited.len() {
            let line = *limited.get(at).expect("within the length");
            let older = self
                .lines
                .range(line_of(line))
                .next()
                .is_some_and(|(&(_, first), _)| armed.is_none_or(|armed| first < armed));
            if older || !self.budgets.has_room(line, need) {
                refusing.push(line);
            }
        }
        refusing
    }

    /// Whether a charge of `bytes` by `id` would go through now, by the
    /// rule [`charge`](Self::charge) applies. False for a retired proc.
    pub(super) fn room_fits(&self, id: ProcId, bytes: usize) -> bool {
        let Some(proc) = self.procs.get(id.0) else {
            return false;
        };
        self.budgets.room(proc.budget) >= bytes
            && self
                .refusing(proc.budget, bytes, proc.room.map(|room| room.armed))
                .is_empty()
    }

    /// A charge of `bytes` to `id`'s own node, if every node it needs
    /// room in has it and no older wait stands in their lines. A proc that
    /// waited and gets its charge waits no more, and the next in line is
    /// readied if its charge fits.
    pub(super) fn charge(&mut self, id: ProcId, bytes: usize) -> Option<super::Charge> {
        let proc = self.procs.get(id.0)?;
        let node = proc.budget;
        if !self
            .refusing(node, bytes, proc.room.map(|room| room.armed))
            .is_empty()
        {
            return None;
        }
        let charge = self.budgets.charge(node, bytes)?;
        if self.leave_line(id) {
            self.rooms_freed(node);
        }
        Some(charge)
    }

    /// Takes `id` out of the lines it waits in for room. True if it waited.
    fn leave_line(&mut self, id: ProcId) -> bool {
        let Some(proc) = self.procs.get_mut(id.0) else {
            return false;
        };
        let Some(room) = proc.room.take() else {
            return false;
        };
        let node = proc.budget;
        let limited = self.budgets.limited(node);
        for at in 0..limited.len() {
            let line = *limited.get(at).expect("within the length");
            self.lines.remove(&(line, room.armed));
        }
        true
    }

    /// Puts `id`, waiting for room, in the lines of the nodes that refuse
    /// its charge now, and in no others, keeping its age.
    fn line_up(&mut self, id: ProcId) {
        let Some(proc) = self.procs.get(id.0) else {
            return;
        };
        let (node, Some(room)) = (proc.budget, proc.room) else {
            return;
        };
        self.leave_line(id);
        let refusing = self.refusing(node, room.need, Some(room.armed));
        for at in 0..refusing.len() {
            let line = *refusing.get(at).expect("within the length");
            self.lines.insert((line, room.armed), id);
        }
        let proc = self.procs.get_mut(id.0).expect("looked up above");
        proc.room = Some(room);
    }

    /// Forgets what `id` waits for at its ends and for answers, and its
    /// wake: it is about to be stepped, or retired. Its wait for room it
    /// keeps, so it keeps its place in line, until it gets its charge or a
    /// step of it ends without asking for one.
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        let Some(proc) = self.procs.get_mut(id.0) else {
            return;
        };
        let wake = proc.wake.take();
        let on_links = std::mem::take(&mut proc.on_links);
        let on_asks = std::mem::take(&mut proc.on_asks);
        let on_posts = std::mem::take(&mut proc.on_posts);
        if let Some(wake) = wake {
            self.wakes.remove(&(wake.at, wake.arming));
        }
        if on_posts {
            let mut mine: Seq<(u64, LinkEnd), PROCS> = Seq::new();
            for (&(_, armed), &end) in self.posting.range(of(id)) {
                if let Mark::At(armed) = armed {
                    mine.push((armed, end));
                }
            }
            for at in 0..mine.len() {
                let (armed, end) = *mine.get(at).expect("within the length");
                self.unpost(id, armed, end);
                // It may have been readied for room it will not use: the
                // posters behind it get their turn at that room.
                self.ready_posters(end.link);
            }
        }
        if on_links {
            let mut mine: Seq<LinkEnd, ENDS> = Seq::new();
            for (&(_, end), ()) in self.owned.range(of(id)) {
                if let Mark::At(end) = end {
                    mine.push(end);
                }
            }
            for at in 0..mine.len() {
                self.unwait_at(*mine.get(at).expect("within the length"));
            }
        }
        if on_asks {
            let mut mine: Seq<AskId, ASKS> = Seq::new();
            for (&(_, ask), ()) in self.asked.range(of(id)) {
                if let Mark::At(ask) = ask {
                    mine.push(ask);
                }
            }
            for at in 0..mine.len() {
                let ask = *mine.get(at).expect("within the length");
                if let Some(ask) = self.asks.get_mut(ask.0) {
                    ask.waited = false;
                }
            }
        }
    }

    /// Forgets what the owner of `end` waits for there.
    fn unwait_at(&mut self, end: LinkEnd) {
        let Some(link) = self.links.get_mut(end.link) else {
            return;
        };
        let payer = link.payer;
        let at = link.end_mut(end.side);
        at.recv_wait = false;
        if let Some(wait) = at.send_wait.take() {
            let limited = self.budgets.limited(payer);
            for at in 0..limited.len() {
                let line = *limited.get(at).expect("within the length");
                self.sends.remove(&(line, wait.armed));
            }
        }
    }

    /// Registers what `id` declared in a step that returned `Pending`,
    /// and readies it at once if it asked to go again.
    pub(super) fn install(&mut self, id: ProcId, declared: Declared) {
        if !self.is_live(id) {
            return;
        }
        if let Some(at) = declared.wake {
            let wake = Wake {
                at,
                arming: self.next_arming(),
            };
            self.wakes.insert((wake.at, wake.arming), id);
            let proc = self.procs.get_mut(id.0).expect("checked above");
            proc.wake = Some(wake);
        }
        // A proc that asked for no charge this step leaves the line.
        let left = !declared.room && self.leave_line(id);
        if declared.again {
            self.ready(id);
        }
        if left {
            let node = self.procs.get(id.0).expect("checked above").budget;
            self.rooms_freed(node);
        }
    }

    /// Notes that `id`, which found `end` empty, waits for a packet there.
    pub(super) fn wait_recv(&mut self, id: ProcId, end: LinkEnd) {
        if let Some(link) = self.links.get_mut(end.link) {
            link.end_mut(end.side).recv_wait = true;
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.on_links = true;
        }
    }

    /// Notes that `id`, refused room for a packet that needs `need` bytes
    /// at the other end of `end`, waits for that room, in the send lines
    /// of the limited nodes at or above the link's paying node.
    pub(super) fn wait_send(&mut self, id: ProcId, end: LinkEnd, need: usize) {
        self.unwait_at(end);
        let armed = self.next_arming();
        let Some(link) = self.links.get_mut(end.link) else {
            return;
        };
        let payer = link.payer;
        link.end_mut(end.side).send_wait = Some(SendWait { need, armed });
        let limited = self.budgets.limited(payer);
        for at in 0..limited.len() {
            let line = *limited.get(at).expect("within the length");
            self.sends.insert((line, armed), (id, end, need));
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.on_links = true;
        }
    }

    /// Notes that `id`, refused room for a packet that needs `need` bytes
    /// in the inbox `end` posts to, waits for that room: in the inbox's
    /// line of posters, and in the send lines of the limited nodes at or
    /// above the inbox's paying node.
    pub(super) fn wait_post(&mut self, id: ProcId, end: LinkEnd, need: usize) {
        let armed = self.next_arming();
        let Some(link) = self.links.get(end.link) else {
            return;
        };
        let payer = link.payer;
        self.posts.insert((end.link, armed), (id, need));
        self.posting.insert((id, Mark::At(armed)), end);
        let limited = self.budgets.limited(payer);
        for at in 0..limited.len() {
            let line = *limited.get(at).expect("within the length");
            self.sends.insert((line, armed), (id, end, need));
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.on_posts = true;
        }
    }

    /// Forgets the post `id` waited to make since `armed`, through `end`.
    fn unpost(&mut self, id: ProcId, armed: u64, end: LinkEnd) {
        self.posting.remove(&(id, Mark::At(armed)));
        self.posts.remove(&(end.link, armed));
        if let Some(link) = self.links.get(end.link) {
            let limited = self.budgets.limited(link.payer);
            for at in 0..limited.len() {
                let line = *limited.get(at).expect("within the length");
                self.sends.remove(&(line, armed));
            }
        }
    }

    /// Readies the procs waiting to post to the inbox `link`, oldest
    /// first, as many as the room now there takes: the first whose packet
    /// does not fit, and those after it, wait on.
    fn ready_posters(&mut self, link: Id<Link>) {
        let Some(of) = self.links.get(link) else {
            return;
        };
        let held = of.end(Side::Inside).held;
        let mut left = of
            .limit
            .map_or(usize::MAX, |limit| limit.saturating_sub(held))
            .min(self.budgets.room(of.payer));
        let mut fit: Seq<ProcId, PROCS> = Seq::new();
        for (_, &(who, need)) in self.posts.range((link, 0)..=(link, u64::MAX)) {
            if need > left {
                break;
            }
            left -= need;
            fit.push(who);
        }
        for at in 0..fit.len() {
            self.ready(*fit.get(at).expect("within the length"));
        }
    }

    /// Notes that `id`, refused a charge of `need` bytes, waits for that
    /// room in its node, in its place in line if it waited already.
    /// Refused twice in one step, it waits for the smaller, and is readied
    /// when that fits. `again` is whether it was refused before in this
    /// step.
    pub(super) fn wait_room(&mut self, id: ProcId, need: usize, again: bool) {
        let Some(proc) = self.procs.get(id.0) else {
            return;
        };
        let before = proc.room;
        let need = match before {
            Some(room) if again => room.need.min(need),
            _ => need,
        };
        let armed = match before {
            Some(room) => room.armed,
            None => self.next_arming(),
        };
        let proc = self.procs.get_mut(id.0).expect("looked up above");
        proc.room = Some(Room { need, armed });
        self.line_up(id);
    }

    /// Notes that `id` waits for the answer to `ask`.
    pub(super) fn wait_answer(&mut self, id: ProcId, ask: AskId) {
        if let Some(ask) = self.asks.get_mut(ask.0) {
            ask.waited = true;
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.on_asks = true;
        }
    }

    /// Takes out `id`'s bookkeeping once its part is done or cancelled and
    /// its children are retired: its wake and waits, its place in line,
    /// its link ends, which close, its budget node and the nodes under it,
    /// and its asks.
    pub(super) fn retire_proc(&mut self, id: ProcId) {
        self.clear_waits(id);
        self.leave_line(id);
        let Some(proc) = self.procs.remove(id.0) else {
            return;
        };
        if let Some(parent) = proc.parent {
            self.children.remove(&(parent, Mark::At(id)));
        }
        let mut owned: Seq<LinkEnd, ENDS> = Seq::new();
        for (&(_, end), ()) in self.owned.range(of(id)) {
            if let Mark::At(end) = end {
                owned.push(end);
            }
        }
        for at in 0..owned.len() {
            let end = *owned.get(at).expect("within the length");
            self.close(end);
            self.owned.remove(&(id, Mark::At(end)));
        }
        self.budgets.hold(proc.budget, false);
        self.retire_budget(proc.budget);
        let mut asked: Seq<AskId, ASKS> = Seq::new();
        for (&(_, ask), ()) in self.asked.range(of(id)) {
            if let Mark::At(ask) = ask {
                asked.push(ask);
            }
        }
        for at in 0..asked.len() {
            let ask = *asked.get(at).expect("within the length");
            self.asks.remove(ask.0);
            self.asked.remove(&(id, Mark::At(ask)));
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
            Lives::of(self.procs.iter().map(|(id, _)| id)),
            Lives::of(self.links.iter().map(|(id, _)| id)),
            self.budgets.lives(),
            Lives::of(self.attachments.iter().map(|(id, _)| id)),
            Lives::of(self.asks.iter().map(|(id, _)| id)),
        )
    }

    /// Reads every time and id in the core by `basis`, and renumbers the
    /// arming numbers on wakes and waits for room and to post to their
    /// order, so that how many waits were armed before them is forgotten
    /// and only which came first is kept. The indexes are read the same
    /// way, entry by entry.
    pub(super) fn rebase(&mut self, basis: &mut Basis) {
        basis.time(&mut self.now);
        let mut order: Seq<u64, { 2 * PROCS + ENDS }> = Seq::new();
        let note = |order: &mut Seq<u64, { 2 * PROCS + ENDS }>, arming: u64| {
            let at = order.partition_point(|&before| before < arming);
            if order.get(at) != Some(&arming) {
                order.insert(at, arming);
            }
        };
        for (_, proc) in self.procs.iter() {
            if let Some(wake) = proc.wake {
                note(&mut order, wake.arming);
            }
            if let Some(room) = proc.room {
                note(&mut order, room.armed);
            }
        }
        for (_, link) in self.links.iter() {
            for side in [Side::Inside, Side::Outside] {
                if let Some(wait) = link.end(side).send_wait {
                    note(&mut order, wait.armed);
                }
            }
        }
        for (&(_, armed), _) in self.posts.iter() {
            note(&mut order, armed);
        }
        let rank = |arming: u64| order.partition_point(|&before| before < arming) as u64;
        self.arming = order.len() as u64;

        let mut procs: Seq<Id<Proc>, PROCS> = Seq::new();
        for (id, _) in self.procs.iter() {
            procs.push(id);
        }
        for at in 0..procs.len() {
            let id = *procs.get(at).expect("within the length");
            let proc = self.procs.get_mut(id).expect("listed above");
            if let Some(parent) = &mut proc.parent {
                basis.proc(parent);
            }
            basis.budget(&mut proc.budget);
            if let Some(wake) = &mut proc.wake {
                basis.time(&mut wake.at);
                wake.arming = rank(wake.arming);
            }
            if let Some(room) = &mut proc.room {
                room.armed = rank(room.armed);
            }
        }
        for _ in 0..self.ready.len() {
            let mut id = self.ready.pop_front().expect("within the length");
            basis.proc(&mut id);
            self.ready.push_back(id);
        }

        let mut links: Seq<Id<Link>, LINKS> = Seq::new();
        for (id, _) in self.links.iter() {
            links.push(id);
        }
        for at in 0..links.len() {
            let id = *links.get(at).expect("within the length");
            let link = self.links.get_mut(id).expect("listed above");
            basis.budget(&mut link.payer);
            if let Some(attachment) = &mut link.attachment {
                basis.attachment(attachment);
            }
            for side in [Side::Inside, Side::Outside] {
                let end = link.end_mut(side);
                if let Some(owner) = &mut end.owner {
                    basis.proc(owner);
                }
                if let Some(wait) = &mut end.send_wait {
                    wait.armed = rank(wait.armed);
                }
            }
        }

        self.budgets.rebase(basis);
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
            let ask = self.asks.get_mut(id).expect("listed above");
            basis.proc(&mut ask.by);
        }

        reread(&mut self.wakes, |(at, arming), proc| {
            basis.time(at);
            *arming = rank(*arming);
            basis.proc(proc);
        });
        reread(&mut self.lines, |(node, armed), proc| {
            basis.budget(node);
            *armed = rank(*armed);
            basis.proc(proc);
        });
        reread(&mut self.sends, |(node, armed), (proc, end, _)| {
            basis.budget(node);
            *armed = rank(*armed);
            basis.proc(proc);
            basis.end(end);
        });
        reread(&mut self.posts, |(link, armed), (proc, _)| {
            basis.link(link);
            *armed = rank(*armed);
            basis.proc(proc);
        });
        reread(&mut self.posting, |(proc, armed), end| {
            basis.proc(proc);
            if let Mark::At(armed) = armed {
                *armed = rank(*armed);
            }
            basis.end(end);
        });
        reread(&mut self.owned, |(proc, end), ()| {
            basis.proc(proc);
            if let Mark::At(end) = end {
                basis.end(end);
            }
        });
        reread(&mut self.children, |(parent, child), ()| {
            basis.proc(parent);
            if let Mark::At(child) = child {
                basis.proc(child);
            }
        });
        reread(&mut self.asked, |(proc, ask), ()| {
            basis.proc(proc);
            if let Mark::At(ask) = ask {
                basis.ask(ask);
            }
        });
        reread(&mut self.paid, |(node, link), ()| {
            basis.budget(node);
            if let Mark::At(link) = link {
                basis.link(link);
            }
        });
    }

    /// Sets the generations of every arena to zero, once every id into
    /// them has been read by a [`Basis`].
    pub(super) fn renumber(&mut self) {
        self.procs.renumber();
        self.links.renumber();
        self.budgets.renumber();
        self.attachments.renumber();
        self.asks.renumber();
    }

    // Links.

    /// A new link, each of whose queues holds at most `limit` bytes if
    /// there is a limit, and whose queued packets count against `payer`,
    /// or the root.
    pub(super) fn link(
        &mut self,
        limit: Option<usize>,
        payer: Option<BudgetId>,
    ) -> (LinkEnd, LinkEnd) {
        let payer = payer.unwrap_or(self.root);
        let link = self.links.insert(Link::new(limit, payer, false));
        self.paid.insert((payer, Mark::At(link)), ());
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

    /// A new inbox: a link whose first end its reader reads, and whose
    /// second end any proc may send through. It holds at most `limit`
    /// bytes if there is a limit, and what it holds counts against
    /// `payer`, the reader's node.
    pub(super) fn inbox(&mut self, limit: Option<usize>, payer: BudgetId) -> (LinkEnd, LinkEnd) {
        let link = self.links.insert(Link::new(limit, payer, true));
        self.paid.insert((payer, Mark::At(link)), ());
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
    pub(super) fn is_post(&self, end: LinkEnd) -> bool {
        end.side == Side::Outside && self.links.get(end.link).is_some_and(|link| link.inbox)
    }

    /// Whether `end` is open.
    pub(super) fn is_open(&self, end: LinkEnd) -> bool {
        self.links
            .get(end.link)
            .is_some_and(|link| link.end(end.side).open)
    }

    /// Makes `end` belong to `to`, or closes it if `to` has retired.
    pub(super) fn give(&mut self, end: LinkEnd, to: ProcId) {
        if !self.is_open(end) {
            return;
        }
        if !self.is_live(to) {
            self.close(end);
            return;
        }
        // What the last owner waited for here is its own.
        self.unwait_at(end);
        if let Some(link) = self.links.get_mut(end.link) {
            let at = link.end_mut(end.side);
            if let Some(before) = at.owner.replace(to) {
                self.owned.remove(&(before, Mark::At(end)));
            }
            self.owned.insert((to, Mark::At(end)), ());
        }
    }

    /// Whether `id` may use `end`: it is `id`'s, or its link is gone, so
    /// that it is closed to everyone.
    pub(super) fn may_use(&self, id: ProcId, end: LinkEnd) -> bool {
        self.links
            .get(end.link)
            .is_none_or(|link| link.end(end.side).owner == Some(id))
    }

    /// The next packet sent to `at`. It no longer counts against the link
    /// or its paying node.
    pub(super) fn take(&mut self, at: LinkEnd) -> Taken {
        let Some(link) = self.links.get_mut(at.link) else {
            return Taken::Closed;
        };
        let (open, payer, inbox) = (link.open(), link.payer, link.inbox);
        let end = link.end_mut(at.side);
        let Some(packet) = end.inbox.pop_front() else {
            return if open { Taken::Empty } else { Taken::Closed };
        };
        let held = cost(&packet).expect("a queued packet was counted");
        end.held -= held;
        let freed = self.budgets.uncount_held(payer, held);
        if inbox {
            self.ready_posters(at.link);
        } else {
            self.ready_sender(at);
        }
        if freed {
            self.rooms_freed(payer);
        }
        Taken::Packet(packet)
    }

    /// Readies the owner of the other end of `to`'s link if it waits to
    /// send to `to` and its packet fits now.
    fn ready_sender(&mut self, to: LinkEnd) {
        let from = LinkEnd {
            link: to.link,
            side: to.side.other(),
        };
        let Some(link) = self.links.get(to.link) else {
            return;
        };
        let end = link.end(from.side);
        if let (Some(owner), Some(SendWait { need, .. })) = (end.owner, end.send_wait)
            && self.fits(from, need)
        {
            self.ready(owner);
        }
    }

    /// Sends `packet` from `from` to the other end of its link. It is
    /// dropped if the link is closed, or if it is larger than the link's
    /// whole limit. It is handed back, with what it needs, if the other
    /// end's queue has no room for it now: room under the link's limit, if
    /// it has one, and room in the link's paying node.
    pub(super) fn put(&mut self, from: LinkEnd, packet: Packet) -> Result<Put, (Packet, usize)> {
        let Some(link) = self.links.get(from.link) else {
            return Ok(Put::Dropped);
        };
        if !link.open() {
            return Ok(Put::Dropped);
        }
        let to = LinkEnd {
            link: from.link,
            side: from.side.other(),
        };
        let need = cost(&packet);
        let need = match link.limit {
            Some(limit) => {
                let Some(need) = need.filter(|&need| need <= limit) else {
                    return Ok(Put::Dropped);
                };
                if link.end(to.side).held + need > limit {
                    return Err((packet, need));
                }
                need
            }
            None => need.unwrap_or(usize::MAX),
        };
        if !self.budgets.count_held(link.payer, need) {
            return Err((packet, need));
        }
        self.queue(to, packet, need);
        Ok(Put::Queued)
    }

    /// Queues `packet` for `to`, counted as `counted` bytes, and readies
    /// the procs waiting to read it.
    fn queue(&mut self, to: LinkEnd, packet: Packet, counted: usize) {
        let Core {
            links,
            procs,
            ready,
            ..
        } = self;
        let Some(link) = links.get_mut(to.link) else {
            return;
        };
        let end = link.end_mut(to.side);
        end.held += counted;
        end.inbox.push_back(packet);
        if let (Some(owner), true) = (end.owner, end.recv_wait) {
            ready_in(procs, ready, owner);
        }
    }

    /// Whether a packet that needs `need` would fit if sent from `from`
    /// now, or would be dropped because the link has closed.
    pub(super) fn fits(&self, from: LinkEnd, need: usize) -> bool {
        let Some(link) = self.links.get(from.link) else {
            return true;
        };
        if !link.open() {
            return true;
        }
        link.limit
            .is_none_or(|limit| link.end(from.side.other()).held + need <= limit)
            && self.budgets.room(link.payer) >= need
    }

    /// Closes `end`, and with it the link both ways. The packets queued
    /// for `end` are lost, and the owner of either end that waits there is
    /// readied. The end stays its owner's, which reads [`Closed`] from it.
    /// A link both of whose ends are closed is taken out, and its ends
    /// belong to no one. False if `end` was closed already, which changes
    /// nothing.
    ///
    /// [`Closed`]: super::Closed
    pub(super) fn close(&mut self, end: LinkEnd) -> bool {
        let Some(link) = self.links.get_mut(end.link) else {
            return false;
        };
        let payer = link.payer;
        let at = link.end_mut(end.side);
        if !at.open {
            return false;
        }
        at.open = false;
        for _ in 0..at.inbox.len() {
            at.inbox.pop_front();
        }
        let held = std::mem::take(&mut at.held);
        let waiting = [Side::Inside, Side::Outside].map(|side| {
            let at = link.end(side);
            at.owner.filter(|_| at.waited())
        });
        // An inbox's post end belongs to no proc, so none closes it: it
        // closes with the reader's end.
        let post = (link.inbox && end.side == Side::Inside).then_some(LinkEnd {
            link: end.link,
            side: Side::Outside,
        });
        if !link.end(end.side.other()).open {
            self.remove_link(end.link);
        }
        for owner in waiting.into_iter().flatten() {
            self.ready(owner);
        }
        if self.budgets.uncount_held(payer, held) {
            self.rooms_freed(payer);
        }
        if let Some(post) = post {
            self.close(post);
        }
        true
    }

    /// Takes out a link both of whose ends are closed, with its entries
    /// in the tables: who owns its ends, what waits there to send, and
    /// which node pays for it.
    fn remove_link(&mut self, id: Id<Link>) {
        // Whoever waited to send on it, at an end or to post to an inbox,
        // is readied, to find it gone.
        let mut waiting: Seq<ProcId, { ENDS + PROCS }> = Seq::new();
        self.forget_sends(id, &mut waiting);
        for side in [Side::Inside, Side::Outside] {
            let end = LinkEnd { link: id, side };
            let owner = self.links.get(id).and_then(|link| link.end(side).owner);
            if let Some(owner) = owner {
                self.owned.remove(&(owner, Mark::At(end)));
            }
        }
        if let Some(link) = self.links.remove(id) {
            self.paid.remove(&(link.payer, Mark::At(id)));
        }
        for at in 0..waiting.len() {
            self.ready(*waiting.get(at).expect("within the length"));
        }
    }

    // Budgets.

    /// Gives `charge` back, and readies whoever waits for the room. True if
    /// that freed room: false for a charge of nothing, or one whose node
    /// has retired.
    pub(super) fn release(&mut self, charge: super::Charge) -> bool {
        match self.budgets.release(charge) {
            Some(node) => {
                self.rooms_freed(node);
                true
            }
            None => false,
        }
    }

    /// A new budget node of at most `limit` bytes under `parent`, or under
    /// the root.
    pub(super) fn add_budget(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        self.budgets.add(Some(parent.unwrap_or(self.root)), limit)
    }

    /// Retires `node` and every node under it. A link paid for by one of
    /// them, an attachment's and an inbox's included, is paid for by the
    /// root from now on, which takes on what its queues hold, and whoever
    /// waited to send on it is readied, since the root has room. No proc
    /// waits for room in one of them: a proc waits only in its own node,
    /// which retires with it.
    pub(super) fn retire_budget(&mut self, node: BudgetId) {
        let parent = self.budgets.parent(node);
        let gone = self.budgets.under(node);
        // The links they pay for. Their waits to send leave the lines of
        // the nodes above first, while those can still be found from them.
        let mut moved: Seq<Id<Link>, LINKS> = Seq::new();
        for at in 0..gone.len() {
            let gone = *gone.get(at).expect("within the length");
            let mut paid: Seq<Id<Link>, LINKS> = Seq::new();
            for (&(_, link), ()) in self.paid.range(of(gone)) {
                if let Mark::At(link) = link {
                    paid.push(link);
                }
            }
            for at in 0..paid.len() {
                let link = *paid.get(at).expect("within the length");
                self.paid.remove(&(gone, Mark::At(link)));
                moved.push(link);
            }
        }
        let mut waiting: Seq<ProcId, { ENDS + PROCS }> = Seq::new();
        for at in 0..moved.len() {
            let link = *moved.get(at).expect("within the length");
            self.forget_sends(link, &mut waiting);
        }
        self.budgets.retire(node);
        let root = self.root;
        for at in 0..moved.len() {
            let id = *moved.get(at).expect("within the length");
            let Some(link) = self.links.get_mut(id) else {
                continue;
            };
            link.payer = root;
            let held = link.end(Side::Inside).held + link.end(Side::Outside).held;
            self.budgets.count_at_root(root, held);
            self.paid.insert((root, Mark::At(id)), ());
        }
        for at in 0..waiting.len() {
            self.ready(*waiting.get(at).expect("within the length"));
        }
        if let Some(parent) = parent {
            self.rooms_freed(parent);
        }
    }

    /// Forgets every wait to send on `link`, at its ends and to post to it,
    /// and lists the procs that waited in `waiting`.
    fn forget_sends<const N: usize>(&mut self, link: Id<Link>, waiting: &mut Seq<ProcId, N>) {
        for side in [Side::Inside, Side::Outside] {
            let end = LinkEnd { link, side };
            if let Some(of) = self.links.get(link)
                && of.end(side).send_wait.is_some()
                && let Some(owner) = of.end(side).owner
            {
                waiting.push(owner);
            }
            self.unwait_at(end);
        }
        let mut posters: Seq<(u64, ProcId), PROCS> = Seq::new();
        for (&(_, armed), &(who, _)) in self.posts.range((link, 0)..=(link, u64::MAX)) {
            posters.push((armed, who));
        }
        let end = LinkEnd {
            link,
            side: Side::Outside,
        };
        for at in 0..posters.len() {
            let (armed, who) = *posters.get(at).expect("within the length");
            self.unpost(who, armed, end);
            waiting.push(who);
        }
    }

    // Attachments.

    pub(super) fn attach(
        &mut self,
        name: &str,
        mtu: u16,
        payer: BudgetId,
    ) -> Result<AttachId, AttachError> {
        assert!(
            self.budgets.contains(payer),
            "an attachment is paid for by a budget node that is there"
        );
        if name.is_empty() || name.len() > 255 {
            return Err(AttachError::BadName);
        }
        if self
            .attachments
            .iter()
            .any(|(_, attached)| attached.name == name)
        {
            return Err(AttachError::Taken);
        }
        let link = self.links.insert(Link::new(None, payer, false));
        self.paid.insert((payer, Mark::At(link)), ());
        let id = AttachId(self.attachments.insert(Attached {
            name: name.to_owned(),
            mtu,
            link,
            refused: None,
            dropped: 0,
        }));
        self.links
            .get_mut(link)
            .expect("the link was just made")
            .attachment = Some(id);
        Ok(id)
    }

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
        if let Some(link) = self.links.get_mut(link) {
            link.attachment = None;
        }
        self.attachments.remove(id.0);
    }

    /// The world's end of an attachment's link.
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
        let whole = self.budgets.whole(payer);
        let fits = need <= whole && self.budgets.count_held(payer, need);
        let attached = self
            .attachments
            .get_mut(attachment.0)
            .expect("looked up above");
        if need > whole {
            // It could never fit: dropped and counted, as a link drops a
            // packet larger than its limit, so the frames behind it go on.
            attached.dropped += 1;
            return Ok(());
        }
        if !fits {
            attached.refused = Some(need);
            return Err(Input::Packet { attachment, frame });
        }
        attached.refused = None;
        self.queue(inside, frame, need);
        Ok(())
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
            .and_then(|attached| self.links.get(attached.link))
            .is_some_and(|link| !link.end(Side::Outside).inbox.is_empty())
    }

    // Asks.

    pub(super) fn ask(&mut self, by: ProcId) -> AskId {
        let id = AskId(self.asks.insert(Asked {
            by,
            answered: false,
            waited: false,
        }));
        self.asked.insert((by, Mark::At(id)), ());
        id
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
        let Some(ask) = self.asks.get_mut(id.0) else {
            return;
        };
        if ask.answered {
            return;
        }
        ask.answered = true;
        if ask.waited {
            let by = ask.by;
            self.ready(by);
        }
    }

    /// Whether ask `id` was answered, taking it out if it was. `None` if
    /// the core keeps no such ask.
    pub(super) fn answered(&mut self, id: AskId) -> Option<bool> {
        let ask = self.asks.get(id.0)?;
        let (answered, by) = (ask.answered, ask.by);
        if answered {
            self.asks.remove(id.0);
            self.asked.remove(&(by, Mark::At(id)));
        }
        Some(answered)
    }

    #[cfg(test)]
    pub(super) fn room(&self, node: BudgetId) -> usize {
        self.budgets.room(node)
    }
}
