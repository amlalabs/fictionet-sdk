//! The core: everything in a world but its state and its procs' parts. It
//! has no type parameter: it is ids, integers and packets.

use fictionet_buf::{Arena, Audit, Fifo, Fork, Id, Seq};
#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

use super::ask::{AskId, Asked};
use super::attach::{AttachId, Attached, Input};
use super::basis::{Basis, Lives};
use super::budget::{BudgetId, Budgets};
use super::link::{Link, LinkEnd, SendWait, Side, cost};
use crate::time::Instant;
use crate::{AttachError, Packet};

// Proof sizes. Each container in the core is an array of a fixed number of
// places under Kani and grows as it needs in every other build, where these
// numbers mean nothing. Each is the fewest places the core's own harnesses
// fill: one proc stepped once, which is the claim they check, with the root
// node and the proc's own. A harness that needs more fails loudly when a
// container fills, and raises the number here. A list the core makes while
// it works is as long as what it lists can be.

/// Procs: the step and `wake_at` harnesses run one. Each proc's part, its
/// place in the ready queue, and the procs a scan lists are bounded by it.
pub(super) const PROCS: usize = 1;

/// Budget nodes: the root and the one proc's own node.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_world, verus_budget)),
    vstd::prelude::verus_verify
)]
pub(super) const NODES: usize = 2;

/// Links: neither harness makes one, and one keeps the type usable.
pub(super) const LINKS: usize = 1;

/// Packets queued at one end of a link: neither harness queues one.
pub(super) const QUEUED: usize = 1;

/// Attachments: neither harness attaches a sandbox.
pub(super) const ATTACHMENTS: usize = 1;

/// Asks in flight: neither harness asks.
pub(super) const ASKS: usize = 1;

/// Procs one step spawns: the harnesses' proc spawns none.
pub(super) const SPAWNED: usize = 1;

/// Link ends, two to a link.
const ENDS: usize = 2 * LINKS;

/// The name of a proc: a part a world runs, spawned with
/// [`World::spawn`](super::World::spawn) or [`Env::spawn`](super::Env::spawn).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
pub struct ProcId(pub(super) Id<Proc>);

impl ProcId {
    /// The slot the proc sits in, where the world keeps its part.
    pub(super) fn index(self) -> usize {
        self.0.index()
    }
}

/// A proc's wake time, with the number of wakes armed before it, which
/// orders wakes at one time.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
pub(super) struct Wake {
    pub(super) at: Instant,
    arming: u64,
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
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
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
}

/// What a step declared, collected by its [`Env`](super::Env) and handed
/// to the core when the step returns `Pending`. Waits at link ends, for
/// room and for answers are registered as they are refused.
#[derive(Default)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
    /// A charge was refused, so the proc waits for room.
    pub(super) room: bool,
    /// [`Env::again`](super::Env::again) was called.
    pub(super) again: bool,
    /// The step changed something in the world.
    pub(super) worked: bool,
    /// Procs under this one the step ended, in the order it ended them,
    /// for the world to cancel once the step returns.
    pub(super) ended: Seq<ProcId, SPAWNED>,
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
/// procs, the ready queue, links, budgets, attachments, and the asks in
/// flight.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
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
    /// The root of the budget tree, whose limit is `usize::MAX`.
    root: BudgetId,
    pub(super) attachments: Arena<Attached, ATTACHMENTS>,
    pub(super) asks: Arena<Asked, ASKS>,
    /// The rule the explorer has taken out, if any.
    #[cfg(feature = "explore")]
    pub(super) mutation: super::Mutation,
}

/// Puts `id` on the ready queue, unless it is there already or gone.
#[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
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
            #[cfg(feature = "explore")]
            mutation: super::Mutation::None,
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
        ProcId(self.procs.insert(Proc {
            parent,
            budget,
            queued: false,
            wake: None,
            room: None,
            on_links: false,
            on_asks: false,
        }))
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
        self.procs
            .iter()
            .any(|(_, proc)| proc.budget == node || self.budgets.is_under(proc.budget, node))
    }

    /// `id`'s children, in the order of their slots.
    pub(super) fn children(&self, id: ProcId) -> Seq<ProcId, PROCS> {
        let mut children = Seq::new();
        for (child, proc) in self.procs.iter() {
            if proc.parent == Some(id) {
                children.push(ProcId(child));
            }
        }
        children
    }

    pub(super) fn ready(&mut self, id: ProcId) {
        ready_in(&mut self.procs, &mut self.ready, id);
    }

    /// Takes the next proc to step off the ready queue, skipping procs
    /// that retired after they were queued.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
    pub(super) fn next_ready(&mut self) -> Option<ProcId> {
        let unqueue = !without!(self, KeepsQueued);
        for _ in 0..self.ready.len() {
            let id = self.ready.pop_front()?;
            if let Some(proc) = self.procs.get_mut(id.0) {
                if unqueue {
                    proc.queued = false;
                }
                return Some(id);
            }
        }
        None
    }

    /// Readies every proc whose wake time is at or before `now`, in time
    /// and then arming order, taking each wake out.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
    pub(super) fn fire(&mut self, now: Instant) {
        let mut due: Seq<(Instant, u64, ProcId), PROCS> = Seq::new();
        for (id, proc) in self.procs.iter() {
            if let Some(Wake { at, arming }) = proc.wake
                && at <= now
            {
                let place = due.partition_point(|&(time, order, _)| (time, order) < (at, arming));
                due.insert(place, (at, arming, ProcId(id)));
            }
        }
        for place in 0..due.len() {
            let (.., id) = *due.get(place).expect("within the length");
            if let Some(proc) = self.procs.get_mut(id.0) {
                proc.wake = None;
            }
            if !without!(self, FireSkipsReady) {
                self.ready(id);
            }
        }
    }

    /// The earliest wake time of any proc.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
    pub(super) fn first_wake(&self) -> Option<Instant> {
        self.procs
            .iter()
            .filter_map(|(_, proc)| proc.wake.map(|wake| wake.at))
            .min()
    }

    /// Readies, oldest wait first, every proc waiting for room that now
    /// has room for the bytes it needs: a proc refused a charge, when its
    /// node has room for it, and the owner of an attachment's world end
    /// refused a send, when the node that pays for the attachment has.
    fn rooms_freed(&mut self) {
        // Procs waiting to charge, oldest first. Each is readied only if
        // its charge fits and no older one it competes with waits: room in
        // a node goes to the procs waiting for it in the order they came.
        let mut waiting: Seq<(u64, ProcId, BudgetId, usize), PROCS> = Seq::new();
        for (id, proc) in self.procs.iter() {
            if let Some(Room { need, armed }) = proc.room {
                let place = waiting.partition_point(|&(before, ..)| before < armed);
                waiting.insert(place, (armed, ProcId(id), proc.budget, need));
            }
        }
        let mut fit: Seq<ProcId, { PROCS + ENDS }> = Seq::new();
        for place in 0..waiting.len() {
            let (_, id, node, need) = *waiting.get(place).expect("within the length");
            let first = (0..place).all(|before| {
                let &(_, _, other, other_need) = waiting.get(before).expect("within the length");
                !self.blocks(other, other_need, node)
            });
            if first && self.budgets.room(node) >= need {
                fit.push(id);
            }
        }
        // Owners of ends refused room to send, whose packets fit now.
        for (link, of) in self.links.iter() {
            for side in [Side::Inside, Side::Outside] {
                let end = of.end(side);
                if let (Some(owner), Some(SendWait { need, .. })) = (end.owner, end.send_wait)
                    && self.fits(LinkEnd { link, side }, need)
                {
                    fit.push(owner);
                }
            }
        }
        for place in 0..fit.len() {
            self.ready(*fit.get(place).expect("within the length"));
        }
    }

    /// Whether a proc that waits for `need` bytes in node `waits` holds a
    /// charge to `node` back: the two compete for room, and its charge can
    /// fit at all. A charge larger than the whole limit waits, but holds no
    /// one back.
    fn blocks(&self, waits: BudgetId, need: usize, node: BudgetId) -> bool {
        need <= self.budgets.whole(waits) && self.budgets.compete(waits, node)
    }

    /// Whether `id` must wait behind an older proc for room: one that
    /// waits for room it competes for, and that has waited longer than
    /// `id`, if `id` waits too.
    fn behind(&self, id: ProcId) -> bool {
        let Some(me) = self.procs.get(id.0) else {
            return false;
        };
        let mine = me.room.map(|room| room.armed);
        self.procs.iter().any(|(other, proc)| {
            ProcId(other) != id
                && proc.room.is_some_and(|room| {
                    mine.is_none_or(|mine| room.armed < mine)
                        && self.blocks(proc.budget, room.need, me.budget)
                })
        })
    }

    /// A charge of `bytes` to `id`'s own node, if it has room and no older
    /// proc waits for that room. A proc that waited and gets its charge
    /// waits no more, and the next in line is readied if its charge fits.
    pub(super) fn charge(&mut self, id: ProcId, bytes: usize) -> Option<super::Charge> {
        if self.behind(id) {
            return None;
        }
        let proc = self.procs.get(id.0)?;
        let charge = self.budgets.charge(proc.budget, bytes)?;
        if let Some(proc) = self.procs.get_mut(id.0)
            && proc.room.take().is_some()
        {
            self.rooms_freed();
        }
        Some(charge)
    }

    /// Forgets what `id` waits for at its ends and for answers: it is
    /// about to be stepped, or retired. Its wait for room it keeps, so it
    /// keeps its place in line, until it gets its charge or a step of it
    /// ends without asking for one.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        let keeps_arming = without!(self, KeepsArming);
        let Some(proc) = self.procs.get_mut(id.0) else {
            return;
        };
        if !keeps_arming {
            proc.wake = None;
        }
        let on_links = std::mem::take(&mut proc.on_links);
        let on_asks = std::mem::take(&mut proc.on_asks);
        if on_links {
            let mut mine: Seq<LinkEnd, ENDS> = Seq::new();
            for (link, of) in self.links.iter() {
                for side in [Side::Inside, Side::Outside] {
                    if of.end(side).owner == Some(id) && of.end(side).waited() {
                        mine.push(LinkEnd { link, side });
                    }
                }
            }
            for at in 0..mine.len() {
                let end = *mine.get(at).expect("within the length");
                self.unwait_at(end);
            }
        }
        if on_asks {
            let mut mine: Seq<_, ASKS> = Seq::new();
            for (ask, of) in self.asks.iter() {
                if of.by == id && of.waited {
                    mine.push(ask);
                }
            }
            for at in 0..mine.len() {
                let ask = *mine.get(at).expect("within the length");
                if let Some(ask) = self.asks.get_mut(ask) {
                    ask.waited = false;
                }
            }
        }
    }

    /// Forgets what the owner of `end` waits for there.
    fn unwait_at(&mut self, end: LinkEnd) {
        if let Some(link) = self.links.get_mut(end.link) {
            let at = link.end_mut(end.side);
            at.recv_wait = false;
            at.send_wait = None;
        }
    }

    /// Registers what `id` declared in a step that returned `Pending`,
    /// and readies it at once if it asked to go again.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::verify)]
    pub(super) fn install(&mut self, id: ProcId, declared: Declared) {
        if !self.is_live(id) {
            return;
        }
        // Without its rule, a wake armed again keeps the number of the wake
        // the step began with, which `clear_waits` left in place.
        let kept = if without!(self, KeepsArming) {
            self.procs
                .get(id.0)
                .and_then(|proc| proc.wake)
                .map(|wake| wake.arming)
        } else {
            None
        };
        let wake = declared.wake.map(|at| Wake {
            at,
            arming: kept.unwrap_or_else(|| self.next_arming()),
        });
        let proc = self.procs.get_mut(id.0).expect("checked above");
        proc.wake = wake;
        // A proc that asked for no charge this step leaves the line.
        let left = !declared.room && proc.room.take().is_some();
        if declared.again {
            self.ready(id);
        }
        if left {
            self.rooms_freed();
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
    /// at the other end of `end`, waits for that room.
    pub(super) fn wait_send(&mut self, id: ProcId, end: LinkEnd, need: usize) {
        let armed = self.next_arming();
        if let Some(link) = self.links.get_mut(end.link) {
            link.end_mut(end.side).send_wait = Some(SendWait { need, armed });
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.on_links = true;
        }
    }

    /// Notes that `id`, refused a charge of `need` bytes, waits for that
    /// room in its node, in its place in line if it waited already.
    /// Refused twice in one step, it waits for the smaller, and is readied
    /// when that fits. `again` is whether it was refused before in this
    /// step.
    pub(super) fn wait_room(&mut self, id: ProcId, need: usize, again: bool) {
        let armed = self.next_arming();
        if let Some(proc) = self.procs.get_mut(id.0) {
            let need = match proc.room {
                Some(room) if again => room.need.min(need),
                _ => need,
            };
            let armed = proc.room.map_or(armed, |room| room.armed);
            proc.room = Some(Room { need, armed });
        }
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
    /// its children are retired: its wake and waits, its link ends, which
    /// close, its budget node and the nodes under it, and its asks.
    pub(super) fn retire_proc(&mut self, id: ProcId) {
        self.clear_waits(id);
        let Some(proc) = self.procs.remove(id.0) else {
            return;
        };
        let mut owned: Seq<LinkEnd, ENDS> = Seq::new();
        for (link, of) in self.links.iter() {
            for side in [Side::Inside, Side::Outside] {
                if of.end(side).owner == Some(id) {
                    owned.push(LinkEnd { link, side });
                }
            }
        }
        if !without!(self, EndsLeftOpen) {
            for at in 0..owned.len() {
                self.close(*owned.get(at).expect("within the length"));
            }
        }
        self.retire_budget(proc.budget);
        let mut asked: Seq<_, ASKS> = Seq::new();
        for (ask, of) in self.asks.iter() {
            if of.by == id {
                asked.push(ask);
            }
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
            Lives::of(self.procs.iter().map(|(id, _)| id)),
            Lives::of(self.links.iter().map(|(id, _)| id)),
            self.budgets.lives(),
            Lives::of(self.attachments.iter().map(|(id, _)| id)),
            Lives::of(self.asks.iter().map(|(id, _)| id)),
        )
    }

    /// Reads every time and id in the core by `basis`, and renumbers the
    /// arming numbers on wakes and waits for room to their order, so that
    /// how many waits were armed before them is forgotten and only which
    /// came first is kept.
    pub(super) fn rebase(&mut self, basis: &mut Basis) {
        basis.time(&mut self.now);
        let mut order: Seq<u64, { PROCS + ENDS }> = Seq::new();
        let note = |order: &mut Seq<u64, { PROCS + ENDS }>, arming: u64| {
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
        let link = self.links.insert(Link::new(limit, payer, None));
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
        if let Some(link) = self.links.get_mut(end.link) {
            let at = link.end_mut(end.side);
            // What the last owner waited for here is its own.
            at.recv_wait = false;
            at.send_wait = None;
            at.owner = Some(to);
        }
    }

    /// Makes `end`, which belongs to no proc or to `to` already, belong to
    /// `to`. What `to` waited for there is forgotten. A closed end stays
    /// closed. Panics on an end another proc owns: only an end's owner
    /// uses it.
    pub(super) fn adopt(&mut self, end: LinkEnd, to: ProcId) {
        if let Some(link) = self.links.get_mut(end.link) {
            let at = link.end_mut(end.side);
            assert!(
                at.owner.is_none() || at.owner == Some(to),
                "a proc takes only an end that belongs to no proc or to it"
            );
            at.recv_wait = false;
            at.send_wait = None;
            at.owner = Some(to);
        }
    }

    /// Makes `end` belong to no proc, forgetting what its owner waited for
    /// there: it no longer closes when that proc retires.
    pub(super) fn let_go(&mut self, end: LinkEnd) {
        if let Some(link) = self.links.get_mut(end.link) {
            let at = link.end_mut(end.side);
            at.recv_wait = false;
            at.send_wait = None;
            at.owner = None;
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
        let (open, payer) = (link.open(), link.payer);
        let end = link.end_mut(at.side);
        let Some(packet) = end.inbox.pop_front() else {
            return if open { Taken::Empty } else { Taken::Closed };
        };
        let held = cost(&packet).expect("a queued packet was counted");
        end.held -= held;
        let freed = self.budgets.uncount_held(payer, held);
        self.ready_sender(at);
        if freed {
            self.rooms_freed();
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
    /// A link both of whose ends are closed is taken out. False if `end`
    /// was closed already, which changes nothing.
    ///
    /// [`Closed`]: super::Closed
    pub(super) fn close(&mut self, end: LinkEnd) -> bool {
        let (skips_owner, skips_peer) = (
            without!(self, CloseSkipsOwner),
            without!(self, CloseSkipsPeer),
        );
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
        let skipped = |side: Side| {
            if side == end.side {
                skips_owner
            } else {
                skips_peer
            }
        };
        let waiting = [Side::Inside, Side::Outside].map(|side| {
            let at = link.end(side);
            at.owner.filter(|_| at.waited() && !skipped(side))
        });
        if !link.end(end.side.other()).open {
            self.links.remove(end.link);
        }
        for owner in waiting.into_iter().flatten() {
            self.ready(owner);
        }
        if self.budgets.uncount_held(payer, held) {
            self.rooms_freed();
        }
        true
    }

    // Budgets.

    /// Gives `charge` back, and readies whoever waits for the room. True if
    /// that freed room: false for a charge of nothing, or one whose node
    /// has retired.
    pub(super) fn release(&mut self, charge: super::Charge) -> bool {
        let freed = self.budgets.release(charge);
        if freed {
            self.rooms_freed();
        }
        freed
    }

    /// A new budget node of at most `limit` bytes under `parent`, or under
    /// the root.
    pub(super) fn add_budget(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        self.budgets.add(Some(parent.unwrap_or(self.root)), limit)
    }

    /// Retires `node` and every node under it. A link paid for by one of
    /// them, an attachment's included, is paid for by the root from now
    /// on, which takes on what its queues hold. No proc waits for room in
    /// one of them: a proc waits only in its own node, which retires with
    /// it.
    pub(super) fn retire_budget(&mut self, node: BudgetId) {
        let gone = self.budgets.retire(node);
        if gone.is_empty() {
            return;
        }
        let mut moved: Seq<_, LINKS> = Seq::new();
        for (id, link) in self.links.iter() {
            if gone.iter().any(|&gone| gone == link.payer) {
                moved.push(id);
            }
        }
        for at in 0..moved.len() {
            let id = *moved.get(at).expect("within the length");
            let Some(link) = self.links.get_mut(id) else {
                continue;
            };
            link.payer = self.root;
            let held = link.end(Side::Inside).held + link.end(Side::Outside).held;
            self.budgets.count_at_root(self.root, held);
        }
        self.rooms_freed();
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
        let link = self.links.insert(Link::new(None, payer, None));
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
        let answered = self.asks.get(id.0)?.answered;
        if answered {
            self.asks.remove(id.0);
        }
        Some(answered)
    }

    #[cfg(test)]
    pub(super) fn room(&self, node: BudgetId) -> usize {
        self.budgets.room(node)
    }
}
