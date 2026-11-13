//! The core: everything in a world but its parts and its typed values.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fictionet_buf::{Arena, Audit, Budget, Fork, Held, Id};

use super::ask::Asked;
use super::attach::{AttachId, Attached, Input};
use super::budget::{BudgetId, Budgets};
use super::link::{Link, LinkEnd, Side, cost};
use crate::entropy::Stream;
use crate::time::Instant;
use crate::{AttachError, Packet, Seed};

/// The name of a proc: a part a world runs, spawned with
/// [`World::spawn`](super::World::spawn) or [`Env::spawn`](super::Env::spawn).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub struct ProcId(Id<Proc>);

/// What the core keeps of a proc. Its part is kept beside the core, by
/// the world, which knows its kind.
#[derive(Fork)]
pub(super) struct Proc {
    parent: Option<ProcId>,
    /// Its children, in the order they were spawned.
    children: Vec<ProcId>,
    /// The budget node it charges.
    budget: BudgetId,
    /// Whether it is in the ready queue.
    queued: bool,
    /// What it declared the last time it returned `Pending`.
    waits: Waits,
    /// The link ends that belong to it.
    ends: BTreeSet<LinkEnd>,
}

/// What a proc waits for, as the core has it registered.
#[derive(Default, Fork)]
struct Waits {
    /// Its entry in the wake set.
    wake: Option<(Instant, u64)>,
    /// Ends it waits to read from.
    recv: Vec<LinkEnd>,
    /// Ends it waits to send from.
    send: Vec<LinkEnd>,
    /// Asks whose replies it waits for.
    replies: Vec<u64>,
}

/// What a step declared, collected by its [`Env`](super::Env) and handed
/// to the core when the step returns `Pending`.
#[derive(Default)]
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
    /// Ends that had nothing to read.
    pub(super) recv: Vec<LinkEnd>,
    /// Ends that refused a send, with what the packet needed.
    pub(super) send: Vec<(LinkEnd, usize)>,
    /// Budget nodes that refused a charge, with what it needed.
    pub(super) rooms: Vec<(BudgetId, usize)>,
    /// Asks whose replies had not come.
    pub(super) replies: Vec<u64>,
    /// [`Env::again`](super::Env::again) was called.
    pub(super) again: bool,
    /// The step took a packet or reply, handed the world something, or
    /// took or gave back a charge.
    pub(super) worked: bool,
}

/// Why [`Core::put`] handed a packet back, with what it needs.
pub(super) enum Refused {
    /// The link's limit has no room for this many more bytes.
    Limit(usize),
    /// The budget node paying for an attachment's frames has no room for
    /// this many bytes.
    Room(BudgetId, usize),
}

/// What [`Core::take`] found at an end.
pub(super) enum Taken {
    Packet(Packet),
    Empty,
    Closed,
}

/// Everything in a world but its parts and typed values: the clock, the
/// procs' bookkeeping, the wake set and the ready queue, links, budgets,
/// attachments, the entropy stream, and the asks in flight.
#[derive(Fork)]
pub(super) struct Core {
    /// The time of the current or last step.
    pub(super) now: Instant,
    /// Counts the wakes armed, to order wakes at one time.
    arming: u64,
    procs: Arena<Proc>,
    /// One entry per proc at most: `(time, arming, proc)`.
    wakes: BTreeSet<(Instant, u64, ProcId)>,
    /// Procs to step, each at most once.
    pub(super) ready: VecDeque<ProcId>,
    links: Arena<Link>,
    pub(super) budgets: Budgets,
    /// The root of the budget tree, which never refuses.
    root: BudgetId,
    attachments: Arena<Attached>,
    pub(super) entropy: Stream,
    /// Procs waiting for room in a budget node, with what they need.
    rooms: BTreeMap<ProcId, Vec<(BudgetId, usize)>>,
    /// Asks whose replies have not been read, by number.
    pub(super) asks: BTreeMap<u64, Asked>,
    next_ask: u64,
}

/// Puts `id` on the ready queue, unless it is there already or gone.
fn ready_in(procs: &mut Arena<Proc>, ready: &mut VecDeque<ProcId>, id: ProcId) {
    if let Some(proc) = procs.get_mut(id.0)
        && !proc.queued
    {
        proc.queued = true;
        ready.push_back(id);
    }
}

impl Core {
    pub(super) fn new(seed: Seed) -> Core {
        let (budgets, root) = Budgets::new();
        Core {
            now: Instant::ZERO,
            arming: 0,
            procs: Arena::new(),
            wakes: BTreeSet::new(),
            ready: VecDeque::new(),
            links: Arena::new(),
            budgets,
            root,
            attachments: Arena::new(),
            entropy: Stream::new(seed),
            rooms: BTreeMap::new(),
            asks: BTreeMap::new(),
            next_ask: 0,
        }
    }

    // Procs.

    /// A new proc under `parent`, or at the root, with a budget node that
    /// charges `charges`, or else its parent's node, or else the root. It
    /// is not ready until its part is in place.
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
        let budget = self.budgets.share(above);
        let id = ProcId(self.procs.insert(Proc {
            parent,
            children: Vec::new(),
            budget,
            queued: false,
            waits: Waits::default(),
            ends: BTreeSet::new(),
        }));
        if let Some(parent) = parent.and_then(|parent| self.procs.get_mut(parent.0)) {
            parent.children.push(id);
        }
        id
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

    /// `id`'s children, in spawn order, if it has not retired.
    pub(super) fn children(&self, id: ProcId) -> Option<&[ProcId]> {
        Some(&self.procs.get(id.0)?.children)
    }

    pub(super) fn ready(&mut self, id: ProcId) {
        ready_in(&mut self.procs, &mut self.ready, id);
    }

    /// Takes the next proc to step off the ready queue, skipping procs
    /// that retired after they were queued.
    pub(super) fn next_ready(&mut self) -> Option<ProcId> {
        while let Some(id) = self.ready.pop_front() {
            if let Some(proc) = self.procs.get_mut(id.0) {
                proc.queued = false;
                return Some(id);
            }
        }
        None
    }

    /// Readies every proc whose wake time is at or before `now`, in time
    /// and then arming order, taking each entry out.
    pub(super) fn fire(&mut self, now: Instant) {
        while let Some(&(at, arming, id)) = self.wakes.first()
            && at <= now
        {
            self.wakes.pop_first();
            if let Some(proc) = self.procs.get_mut(id.0)
                && proc.waits.wake == Some((at, arming))
            {
                proc.waits.wake = None;
            }
            self.ready(id);
        }
    }

    /// Readies every proc waiting for room that now has it.
    pub(super) fn poll_rooms(&mut self) {
        let Core {
            rooms,
            budgets,
            procs,
            ready,
            ..
        } = self;
        for (&id, wants) in rooms.iter() {
            if wants.iter().any(|&(node, need)| budgets.room(node) >= need) {
                ready_in(procs, ready, id);
            }
        }
    }

    /// Whether a proc waiting for room has it now.
    pub(super) fn room_now(&self) -> bool {
        self.rooms.values().any(|wants| {
            wants
                .iter()
                .any(|&(node, need)| self.budgets.room(node) >= need)
        })
    }

    /// The earliest wake time in the set.
    pub(super) fn first_wake(&self) -> Option<Instant> {
        self.wakes.first().map(|&(at, ..)| at)
    }

    /// Forgets what `id` declared: it is about to be stepped, or retired.
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        let Some(proc) = self.procs.get_mut(id.0) else {
            return;
        };
        let waits = std::mem::take(&mut proc.waits);
        if let Some((at, arming)) = waits.wake {
            self.wakes.remove(&(at, arming, id));
        }
        for end in waits.recv {
            if let Some(link) = self.links.get_mut(end.link) {
                link.end_mut(end.side)
                    .readers
                    .retain(|&reader| reader != id);
            }
        }
        for end in waits.send {
            // A sender waits on room in the other end's queue.
            if let Some(link) = self.links.get_mut(end.link) {
                link.end_mut(end.side.other())
                    .senders
                    .retain(|&sender| sender != id);
            }
        }
        self.rooms.remove(&id);
        for number in waits.replies {
            if let Some(ask) = self.asks.get_mut(&number) {
                ask.waited = false;
            }
        }
    }

    /// Registers what `id` declared in a step that returned `Pending`,
    /// and readies it at once if something it waits for is already there.
    pub(super) fn install(&mut self, id: ProcId, declared: Declared) {
        let mut now = declared.again;
        let mut waits = Waits::default();
        if let Some(at) = declared.wake {
            let arming = self.arming;
            self.arming += 1;
            self.wakes.insert((at, arming, id));
            waits.wake = Some((at, arming));
        }
        for end in declared.recv {
            if let Some(link) = self.links.get_mut(end.link) {
                let open = link.open();
                let at = link.end_mut(end.side);
                at.readers.push(id);
                now |= !at.inbox.is_empty() || !open;
            } else {
                now = true;
            }
            waits.recv.push(end);
        }
        for (end, need) in declared.send {
            now |= self.fits(end, need);
            if let Some(link) = self.links.get_mut(end.link) {
                link.end_mut(end.side.other()).senders.push(id);
            }
            waits.send.push(end);
        }
        if !declared.rooms.is_empty() {
            now |= declared
                .rooms
                .iter()
                .any(|&(node, need)| self.budgets.room(node) >= need);
            self.rooms.insert(id, declared.rooms);
        }
        for number in declared.replies {
            if let Some(ask) = self.asks.get_mut(&number) {
                ask.waited = true;
                now |= ask.answered;
            }
            waits.replies.push(number);
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.waits = waits;
        }
        if now {
            self.ready(id);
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
        for end in proc.ends {
            self.close(end);
        }
        self.retire_budget(proc.budget);
        if let Some(parent) = proc.parent.and_then(|parent| self.procs.get_mut(parent.0)) {
            parent.children.retain(|&child| child != id);
        }
        self.asks.retain(|_, ask| ask.by != id);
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

    /// Makes `end` belong to `id`, unless it is closed.
    pub(super) fn claim(&mut self, end: LinkEnd, id: ProcId) {
        let Some(link) = self.links.get_mut(end.link) else {
            return;
        };
        let at = link.end_mut(end.side);
        if !at.open || at.owner == Some(id) {
            return;
        }
        if let Some(before) = at.owner.replace(id)
            && let Some(proc) = self.procs.get_mut(before.0)
        {
            proc.ends.remove(&end);
        }
        if let Some(proc) = self.procs.get_mut(id.0) {
            proc.ends.insert(end);
        }
    }

    /// The next packet sent to `at`.
    pub(super) fn take(&mut self, at: LinkEnd) -> Taken {
        let Some(link) = self.links.get_mut(at.link) else {
            return Taken::Closed;
        };
        let limited = link.limit.is_some();
        let open = link.open();
        let end = link.end_mut(at.side);
        let Some(packet) = end.inbox.pop_front() else {
            return if open { Taken::Empty } else { Taken::Closed };
        };
        if limited {
            end.held -= cost(&packet).expect("a queued packet was counted");
        }
        for &sender in &end.senders {
            ready_in(&mut self.procs, &mut self.ready, sender);
        }
        Taken::Packet(packet)
    }

    /// Sends `packet` from `from` to the other end of its link. It is
    /// dropped if the link is closed, or if it is larger than the link's
    /// whole limit. It is handed back, with what it needs, if the other
    /// end's queue has no room for it now: on a link with a limit, room
    /// under the limit, and toward an attachment, room in the budget that
    /// pays for the attachment's frames.
    pub(super) fn put(
        &mut self,
        from: LinkEnd,
        mut packet: Packet,
    ) -> Result<(), (Packet, Refused)> {
        let Some(link) = self.links.get_mut(from.link) else {
            return Ok(());
        };
        if !link.open() {
            return Ok(());
        }
        let to = from.side.other();
        let mut counted = 0;
        if let (Some(attachment), Side::Outside) = (link.attachment, to) {
            let payer = self
                .attachments
                .get(attachment.0)
                .map_or(self.root, |attached| attached.payer);
            let Some(budget) = self.budgets.budget(payer) else {
                return Ok(());
            };
            if !packet.repay(budget) {
                let need = packet.chunk().capacity();
                return Err((packet, Refused::Room(payer, need)));
            }
        } else if let Some(limit) = link.limit {
            let Some(cost) = cost(&packet).filter(|&cost| cost <= limit) else {
                return Ok(());
            };
            if link.end(to).held + cost > limit {
                return Err((packet, Refused::Limit(cost)));
            }
            counted = cost;
        }
        let end = link.end_mut(to);
        end.held += counted;
        end.inbox.push_back(packet);
        for &reader in &end.readers {
            ready_in(&mut self.procs, &mut self.ready, reader);
        }
        Ok(())
    }

    /// Whether a packet that needs `need` would fit if sent from `from`
    /// now, or would be dropped because the link has closed.
    fn fits(&self, from: LinkEnd, need: usize) -> bool {
        let Some(link) = self.links.get(from.link) else {
            return true;
        };
        if !link.open() {
            return true;
        }
        let to = from.side.other();
        if let (Some(attachment), Side::Outside) = (link.attachment, to) {
            let payer = self
                .attachments
                .get(attachment.0)
                .map_or(self.root, |attached| attached.payer);
            return self.budgets.room(payer) >= need;
        }
        link.limit
            .is_none_or(|limit| link.end(to).held + need <= limit)
    }

    /// Closes `end`, and with it the link both ways. The packets queued
    /// for `end` are lost, and every proc waiting on either end is readied.
    /// A link both of whose ends are closed is taken out.
    pub(super) fn close(&mut self, end: LinkEnd) {
        let Some(link) = self.links.get_mut(end.link) else {
            return;
        };
        let at = link.end_mut(end.side);
        if !at.open {
            return;
        }
        at.open = false;
        at.inbox.clear();
        at.held = 0;
        if let Some(owner) = at.owner.take()
            && let Some(proc) = self.procs.get_mut(owner.0)
        {
            proc.ends.remove(&end);
        }
        for side in [Side::Inside, Side::Outside] {
            let waiting = link.end(side);
            for &id in waiting.readers.iter().chain(&waiting.senders) {
                ready_in(&mut self.procs, &mut self.ready, id);
            }
        }
        let peer = end.peer();
        if !link.end(peer.side).open {
            self.links.remove(end.link);
        }
    }

    // Budgets.

    /// The count `node`'s charges go to.
    ///
    /// # Panics
    ///
    /// If the node has been retired.
    pub(super) fn budget(&self, node: BudgetId) -> &Budget {
        self.budgets
            .budget(node)
            .expect("a budget node is used only while it is there")
    }

    /// Retires `node` and every node under it. An attachment paid by one
    /// of them is paid by the root from now on, and a proc waiting for
    /// room in one of them is readied, to find out where it stands.
    pub(super) fn retire_budget(&mut self, node: BudgetId) {
        let Core {
            budgets,
            attachments,
            root,
            rooms,
            procs,
            ready,
            ..
        } = self;
        budgets.retire(node, &mut |gone| {
            for (&id, wants) in rooms.iter() {
                if wants.iter().any(|&(node, _)| node == gone) {
                    ready_in(procs, ready, id);
                }
            }
            let paid: Vec<_> = attachments
                .iter()
                .filter(|(_, attached)| attached.payer == gone)
                .map(|(id, _)| id)
                .collect();
            for id in paid {
                if let Some(attached) = attachments.get_mut(id) {
                    attached.payer = *root;
                }
            }
        });
    }

    // Attachments.

    pub(super) fn attach(&mut self, name: &str, mtu: u16) -> Result<AttachId, AttachError> {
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
            payer: self.root,
            refused: None,
        }));
        self.links
            .get_mut(link)
            .expect("the link was just made")
            .attachment = Some(id);
        Ok(id)
    }

    pub(super) fn detach(&mut self, id: AttachId) {
        let Some(attached) = self.attachments.remove(id.0) else {
            return;
        };
        self.close(LinkEnd {
            link: attached.link,
            side: Side::Outside,
        });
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

    pub(super) fn pay_from(&mut self, id: AttachId, node: BudgetId) {
        if !self.budgets.contains(node) {
            return;
        }
        if let Some(attached) = self.attachments.get_mut(id.0) {
            attached.payer = node;
        }
    }

    pub(super) fn input(&mut self, input: Input) -> Result<(), Input> {
        let Input::Packet {
            attachment,
            mut frame,
        } = input;
        let Some(attached) = self.attachments.get_mut(attachment.0) else {
            return Ok(());
        };
        let budget = self
            .budgets
            .budget(attached.payer)
            .expect("an attachment's payer is a node that is there");
        if let Some(need) = attached.refused
            && budget.limit().saturating_sub(budget.used()) < need
        {
            return Err(Input::Packet { attachment, frame });
        }
        if !frame.repay(budget) {
            attached.refused = Some(frame.chunk().capacity());
            return Err(Input::Packet { attachment, frame });
        }
        attached.refused = None;
        let outside = LinkEnd {
            link: attached.link,
            side: Side::Outside,
        };
        // A frame for a closed link is lost, as any packet sent into one
        // is.
        let sent = self.put(outside, frame);
        debug_assert!(
            sent.is_ok(),
            "an attachment's link toward the world has no limit"
        );
        Ok(())
    }

    pub(super) fn wants(&self, id: AttachId) -> bool {
        let Some(attached) = self.attachments.get(id.0) else {
            return false;
        };
        attached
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
            // The frame leaves the world: its charge goes back now, and
            // the proc waiting for that room is readied.
            Taken::Packet(frame) => {
                let frame = Packet::new(frame.into_vec());
                self.poll_rooms();
                Some(frame)
            }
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

    pub(super) fn new_ask(&mut self, by: ProcId) -> u64 {
        let number = self.next_ask;
        self.next_ask += 1;
        self.asks.insert(
            number,
            Asked {
                by,
                answered: false,
                waited: false,
            },
        );
        number
    }

    /// Notes that the reply to ask `number` came, and readies its proc if
    /// it waits. False if the ask is not wanted any more, or its reply
    /// came already.
    pub(super) fn answered(&mut self, number: u64) -> bool {
        let Some(ask) = self.asks.get_mut(&number).filter(|ask| !ask.answered) else {
            return false;
        };
        ask.answered = true;
        if ask.waited {
            let by = ask.by;
            self.ready(by);
        }
        true
    }

    pub(super) fn audit(&self, held: &mut Held) {
        self.links.audit(held);
    }

    #[cfg(test)]
    pub(super) fn wake_entries(&self, id: ProcId) -> usize {
        self.wakes.iter().filter(|&&(.., at)| at == id).count()
    }

    #[cfg(test)]
    pub(super) fn queued(&self, end: LinkEnd) -> usize {
        self.links
            .get(end.link)
            .map_or(0, |link| link.end(end.side).inbox.len())
    }

    #[cfg(test)]
    pub(super) fn is_open(&self, end: LinkEnd) -> bool {
        self.links
            .get(end.link)
            .is_some_and(|link| link.end(end.side).open)
    }
}
