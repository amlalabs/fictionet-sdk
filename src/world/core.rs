//! The core: everything in a world but its state and its procs' parts. It
//! has no type parameter: it is ids, integers and packets.

use fictionet_buf::{Arena, Audit, Fifo, Fork, Id, Seq};

use super::ask::{AskId, Asked};
use super::attach::{AttachId, Attached, Input};
use super::budget::{BudgetId, Budgets};
use super::link::{Link, LinkEnd, SendWait, Side, cost};
use crate::time::Instant;
use crate::{AttachError, Packet};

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

/// A proc's wake time, with the number of wakes armed before it, which
/// orders wakes at one time.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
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
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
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
/// procs, the ready queue, links, budgets, attachments, and the asks in
/// flight.
#[derive(Fork, PartialEq, Eq, Hash)]
pub(super) struct Core {
    /// The time of the current or last step.
    pub(super) now: Instant,
    /// Counts the waits armed, to order wakes at one time and waits for
    /// room.
    arming: u64,
    pub(super) procs: Arena<Proc>,
    /// Procs to step, each at most once.
    pub(super) ready: Fifo<ProcId>,
    pub(super) links: Arena<Link>,
    pub(super) budgets: Budgets,
    /// The root of the budget tree, which never refuses.
    root: BudgetId,
    pub(super) attachments: Arena<Attached>,
    pub(super) asks: Arena<Asked>,
}

/// Puts `id` on the ready queue, unless it is there already or gone.
fn ready_in(procs: &mut Arena<Proc>, ready: &mut Fifo<ProcId>, id: ProcId) {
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
    pub(super) fn children(&self, id: ProcId) -> Seq<ProcId> {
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
        let mut due: Seq<(Instant, u64, ProcId)> = Seq::new();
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
            self.ready(id);
        }
    }

    /// The earliest wake time of any proc.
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
        let mut fit: Seq<(u64, ProcId)> = Seq::new();
        for (id, proc) in self.procs.iter() {
            if let Some(Room { need, armed }) = proc.room
                && self.budgets.room(proc.budget) >= need
            {
                let place = fit.partition_point(|&(before, _)| before < armed);
                fit.insert(place, (armed, ProcId(id)));
            }
        }
        for (_, attached) in self.attachments.iter() {
            let Some(link) = self.links.get(attached.link) else {
                continue;
            };
            let end = link.end(Side::Inside);
            if let (Some(owner), Some(SendWait { need, armed })) = (end.owner, end.send_wait)
                && self.budgets.room(attached.payer) >= need
            {
                let place = fit.partition_point(|&(before, _)| before < armed);
                fit.insert(place, (armed, owner));
            }
        }
        for place in 0..fit.len() {
            let (_, id) = *fit.get(place).expect("within the length");
            self.ready(id);
        }
    }

    /// Forgets what `id` waits for: it is about to be stepped, or retired.
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        let Some(proc) = self.procs.get_mut(id.0) else {
            return;
        };
        proc.wake = None;
        proc.room = None;
        let on_links = std::mem::take(&mut proc.on_links);
        let on_asks = std::mem::take(&mut proc.on_asks);
        if on_links {
            let mut mine = Seq::new();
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
            let mut mine = Seq::new();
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
    pub(super) fn install(&mut self, id: ProcId, declared: Declared) {
        if !self.is_live(id) {
            return;
        }
        let wake = declared.wake.map(|at| Wake {
            at,
            arming: self.next_arming(),
        });
        let proc = self.procs.get_mut(id.0).expect("checked above");
        proc.wake = wake;
        if declared.again {
            self.ready(id);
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
    /// room in its node. Refused twice in one step, it waits for the
    /// smaller, and is readied when that fits.
    pub(super) fn wait_room(&mut self, id: ProcId, need: usize) {
        let armed = self.next_arming();
        if let Some(proc) = self.procs.get_mut(id.0) {
            let need = proc.room.map_or(need, |room| room.need.min(need));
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
        let mut owned = Seq::new();
        for (link, of) in self.links.iter() {
            for side in [Side::Inside, Side::Outside] {
                if of.end(side).owner == Some(id) {
                    owned.push(LinkEnd { link, side });
                }
            }
        }
        for at in 0..owned.len() {
            self.close(*owned.get(at).expect("within the length"));
        }
        self.retire_budget(proc.budget);
        let mut asked = Seq::new();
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

    // Links.

    pub(super) fn link(
        &mut self,
        limit: Option<usize>,
        attachment: Option<AttachId>,
    ) -> (LinkEnd, LinkEnd) {
        let link = self.links.insert(Link::new(limit, attachment));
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

    /// Whether `id` may use `end`: it is `id`'s, or its link is gone, so
    /// that it is closed to everyone.
    pub(super) fn may_use(&self, id: ProcId, end: LinkEnd) -> bool {
        self.links
            .get(end.link)
            .is_none_or(|link| link.end(end.side).owner == Some(id))
    }

    /// The budget node that pays for what the queues of `link` hold, for
    /// an attachment's link.
    fn payer(&self, link: Id<Link>) -> Option<BudgetId> {
        let attachment = self.links.get(link)?.attachment?;
        Some(self.attachments.get(attachment.0)?.payer)
    }

    /// The next packet sent to `at`.
    pub(super) fn take(&mut self, at: LinkEnd) -> Taken {
        let payer = self.payer(at.link);
        let Some(link) = self.links.get_mut(at.link) else {
            return Taken::Closed;
        };
        let open = link.open();
        let counts = link.counts();
        let end = link.end_mut(at.side);
        let Some(packet) = end.inbox.pop_front() else {
            return if open { Taken::Empty } else { Taken::Closed };
        };
        let mut freed = false;
        if counts {
            let held = cost(&packet).expect("a queued packet was counted");
            end.held -= held;
            if let Some(payer) = payer {
                freed = self.budgets.uncount_held(payer, held);
            }
        }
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
    /// end's queue has no room for it now: on a link with a limit, room
    /// under the limit, and toward an attachment, room in the budget node
    /// that pays for the attachment's frames.
    pub(super) fn put(&mut self, from: LinkEnd, packet: Packet) -> Result<Put, (Packet, usize)> {
        let payer = self.payer(from.link);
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
        let mut counted = 0;
        if let Some(payer) = payer {
            let need = cost(&packet).unwrap_or(usize::MAX);
            if !self.budgets.count_held(payer, need) {
                return Err((packet, need));
            }
            counted = need;
        } else if let Some(limit) = link.limit {
            let Some(need) = cost(&packet).filter(|&need| need <= limit) else {
                return Ok(Put::Dropped);
            };
            if link.end(to.side).held + need > limit {
                return Err((packet, need));
            }
            counted = need;
        }
        self.queue(to, packet, counted);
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
        if let Some(payer) = self.payer(from.link) {
            return self.budgets.room(payer) >= need;
        }
        link.limit
            .is_none_or(|limit| link.end(from.side.other()).held + need <= limit)
    }

    /// Closes `end`, and with it the link both ways. The packets queued
    /// for `end` are lost, and the owner of either end that waits there is
    /// readied. The end stays its owner's, which reads [`Closed`] from it.
    /// A link both of whose ends are closed is taken out. False if `end`
    /// was closed already, which changes nothing.
    ///
    /// [`Closed`]: super::Closed
    pub(super) fn close(&mut self, end: LinkEnd) -> bool {
        let payer = self.payer(end.link);
        let Some(link) = self.links.get_mut(end.link) else {
            return false;
        };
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
        if !link.end(end.side.other()).open {
            self.links.remove(end.link);
        }
        for owner in waiting.into_iter().flatten() {
            self.ready(owner);
        }
        if payer.is_some_and(|payer| self.budgets.uncount_held(payer, held)) {
            self.rooms_freed();
        }
        true
    }

    // Budgets.

    /// A charge of `bytes` to `node`, if it has room.
    pub(super) fn charge(&mut self, node: BudgetId, bytes: usize) -> Option<super::Charge> {
        self.budgets.charge(node, bytes)
    }

    /// Gives `charge` back, and readies whoever waits for the room.
    pub(super) fn release(&mut self, charge: super::Charge) {
        if self.budgets.release(charge) {
            self.rooms_freed();
        }
    }

    /// A new budget node of at most `limit` bytes under `parent`, or under
    /// the root.
    pub(super) fn add_budget(&mut self, parent: Option<BudgetId>, limit: usize) -> BudgetId {
        self.budgets.add(Some(parent.unwrap_or(self.root)), limit)
    }

    /// Retires `node` and every node under it. An attachment paid by one
    /// of them is paid by the root from now on, which takes on what its
    /// queues hold. No proc waits for room in one of them: a proc waits
    /// only in its own node, which retires with it.
    pub(super) fn retire_budget(&mut self, node: BudgetId) {
        let gone = self.budgets.retire(node);
        if gone.is_empty() {
            return;
        }
        let was_gone = |node: BudgetId| gone.iter().any(|&gone| gone == node);
        let mut moved = Seq::new();
        for (id, attached) in self.attachments.iter() {
            if was_gone(attached.payer) {
                moved.push(id);
            }
        }
        for at in 0..moved.len() {
            let id = *moved.get(at).expect("within the length");
            let Some(attached) = self.attachments.get_mut(id) else {
                continue;
            };
            attached.payer = self.root;
            let held = self.links.get(attached.link).map_or(0, |link| {
                link.end(Side::Inside).held + link.end(Side::Outside).held
            });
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
        let link = self.links.insert(Link::new(None, None));
        let id = AttachId(self.attachments.insert(Attached {
            name: name.to_owned(),
            mtu,
            link,
            payer,
            refused: None,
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
        let (link, payer) = (attached.link, attached.payer);
        // Frames for the outside are lost, and give back their room.
        self.close(LinkEnd {
            link,
            side: Side::Outside,
        });
        // Frames that came in stay for world code to read, and no longer
        // count against the node that paid for them.
        if let Some(link) = self.links.get_mut(link) {
            link.attachment = None;
            let held = std::mem::take(&mut link.end_mut(Side::Inside).held);
            if self.budgets.uncount_held(payer, held) {
                self.rooms_freed();
            }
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
        let (payer, refused) = (attached.payer, attached.refused);
        let inside = LinkEnd {
            link: attached.link,
            side: Side::Inside,
        };
        if !self.is_open(inside) {
            return Err(Input::Packet { attachment, frame });
        }
        if refused.is_some_and(|need| self.budgets.room(payer) < need) {
            return Err(Input::Packet { attachment, frame });
        }
        let need = cost(&frame).unwrap_or(usize::MAX);
        let fits = self.budgets.count_held(payer, need);
        let attached = self
            .attachments
            .get_mut(attachment.0)
            .expect("looked up above");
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
        self.is_open(inside)
            && attached
                .refused
                .is_none_or(|need| self.budgets.room(attached.payer) >= need)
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
