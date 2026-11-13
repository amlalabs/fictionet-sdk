//! The core: everything in a world but its state and its procs' parts. It
//! has no type parameter: it is ids, integers and packets.

use fictionet_buf::{Arena, Audit, Fork, Id};

use super::ask::{AskId, Asked};
use super::attach::{AttachId, Attached, Input};
use super::budget::{BudgetId, Budgets};
use super::link::{Link, LinkEnd, Side, cost};
use super::store::{Fifo, Seq};
use crate::time::Instant;
use crate::{AttachError, Packet};

/// The name of a proc: a part a world runs, spawned with
/// [`World::spawn`](super::World::spawn) or [`Env::spawn`](super::Env::spawn).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub struct ProcId(Id<Proc>);

impl ProcId {
    /// The slot the proc sits in, where the world keeps its part.
    pub(super) fn index(self) -> usize {
        self.0.index()
    }
}

/// A proc's wake time, with the number of wakes armed before it, which
/// orders wakes at one time.
#[derive(Clone, Copy, Fork)]
struct Wake {
    at: Instant,
    arming: u64,
}

/// A proc's wait for room in a budget node: the bytes the charge it was
/// refused needs, and the number of waits armed before it, so the oldest
/// is readied first.
#[derive(Clone, Copy, Fork)]
struct Room {
    node: BudgetId,
    need: usize,
    arming: u64,
}

/// What the core keeps of a proc: everything that belongs to it but its
/// part, which the world keeps at the same index.
#[derive(Fork)]
pub(super) struct Proc {
    parent: Option<ProcId>,
    /// The budget node it charges, its own.
    budget: BudgetId,
    /// Whether it is in the ready queue.
    queued: bool,
    /// Its one wake time, if it armed one.
    wake: Option<Wake>,
    /// The room it waits for.
    rooms: Seq<Room>,
    /// The ends it waits to read from.
    recv: Seq<LinkEnd>,
    /// The ends it waits to send from.
    send: Seq<LinkEnd>,
    /// The asks whose answers it waits for.
    replies: Seq<AskId>,
    /// The link ends that belong to it, which close when it retires.
    ends: Seq<LinkEnd>,
}

/// What a step declared, collected by its [`Env`](super::Env) and handed
/// to the core when the step returns `Pending`.
#[derive(Default)]
pub(super) struct Declared {
    /// The earliest wake time asked for.
    pub(super) wake: Option<Instant>,
    /// Ends that had nothing to read.
    pub(super) recv: Seq<LinkEnd>,
    /// Ends that refused a send, with what the packet needs.
    pub(super) send: Seq<(LinkEnd, usize)>,
    /// Budget nodes that refused a charge, with what it needs.
    pub(super) rooms: Seq<(BudgetId, usize)>,
    /// Asks whose answers had not come.
    pub(super) replies: Seq<AskId>,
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

/// Everything in a world but its state and its parts: the clock, the
/// procs, the ready queue, links, budgets, attachments, and the asks in
/// flight.
#[derive(Fork)]
pub(super) struct Core {
    /// The time of the current or last step.
    pub(super) now: Instant,
    /// Counts the waits armed, to order wakes at one time and waits for
    /// room.
    arming: u64,
    procs: Arena<Proc>,
    /// Procs to step, each at most once.
    pub(super) ready: Fifo<ProcId>,
    links: Arena<Link>,
    pub(super) budgets: Budgets,
    /// The root of the budget tree, which never refuses.
    root: BudgetId,
    attachments: Arena<Attached>,
    asks: Arena<Asked>,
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

/// Takes the first item of `seq` that `matches` out, keeping the order of
/// the rest.
fn take_first<T: Copy>(seq: &mut Seq<T>, mut matches: impl FnMut(&T) -> bool) -> Option<T> {
    let at = (0..seq.len()).find(|&at| seq.get(at).is_some_and(&mut matches))?;
    let found = *seq.get(at).expect("within the length");
    for place in at + 1..seq.len() {
        let next = *seq.get(place).expect("within the length");
        *seq.get_mut(place - 1).expect("within the length") = next;
    }
    seq.pop();
    Some(found)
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
            rooms: Seq::new(),
            recv: Seq::new(),
            send: Seq::new(),
            replies: Seq::new(),
            ends: Seq::new(),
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
    /// has room for the bytes its charge needs.
    fn rooms_freed(&mut self) {
        if !self.budgets.anyone_waits() {
            return;
        }
        let mut fit: Seq<(u64, ProcId)> = Seq::new();
        for (id, proc) in self.procs.iter() {
            for room in proc.rooms.iter() {
                if self.budgets.room(room.node) >= room.need {
                    let place = fit.partition_point(|&(arming, _)| arming < room.arming);
                    fit.insert(place, (room.arming, ProcId(id)));
                }
            }
        }
        for place in 0..fit.len() {
            let (_, id) = *fit.get(place).expect("within the length");
            self.ready(id);
        }
    }

    /// Forgets what `id` declared: it is about to be stepped, or retired.
    pub(super) fn clear_waits(&mut self, id: ProcId) {
        let Core {
            procs,
            links,
            budgets,
            asks,
            ..
        } = self;
        let Some(proc) = procs.get_mut(id.0) else {
            return;
        };
        proc.wake = None;
        let rooms = std::mem::take(&mut proc.rooms);
        let recv = std::mem::take(&mut proc.recv);
        let send = std::mem::take(&mut proc.send);
        let replies = std::mem::take(&mut proc.replies);
        for room in rooms.iter() {
            budgets.unwait(room.node);
        }
        for end in recv.iter() {
            if let Some(link) = links.get_mut(end.link) {
                take_first(&mut link.end_mut(end.side).readers, |&reader| reader == id);
            }
        }
        for end in send.iter() {
            // A sender waits on room in the other end's queue.
            if let Some(link) = links.get_mut(end.link) {
                take_first(
                    &mut link.end_mut(end.side.other()).senders,
                    |&(sender, _)| sender == id,
                );
            }
        }
        for ask in replies.iter() {
            if let Some(ask) = asks.get_mut(ask.0) {
                ask.waited = false;
            }
        }
    }

    /// Registers what `id` declared in a step that returned `Pending`,
    /// and readies it at once if something it waits for is already there.
    pub(super) fn install(&mut self, id: ProcId, declared: Declared) {
        if !self.is_live(id) {
            return;
        }
        let mut now = declared.again;
        let wake = declared.wake.map(|at| Wake {
            at,
            arming: self.next_arming(),
        });
        for end in declared.recv.iter() {
            match self.links.get_mut(end.link) {
                Some(link) => {
                    let open = link.open();
                    let at = link.end_mut(end.side);
                    at.readers.push(id);
                    now |= !at.inbox.is_empty() || !open;
                }
                None => now = true,
            }
        }
        let mut send = Seq::new();
        for &(end, need) in declared.send.iter() {
            now |= self.fits(end, need);
            if let Some(link) = self.links.get_mut(end.link) {
                link.end_mut(end.side.other()).senders.push((id, need));
            }
            send.push(end);
        }
        let mut rooms = Seq::new();
        for &(node, need) in declared.rooms.iter() {
            self.budgets.wait(node);
            now |= self.budgets.room(node) >= need;
            rooms.push(Room {
                node,
                need,
                arming: self.next_arming(),
            });
        }
        for ask in declared.replies.iter() {
            match self.asks.get_mut(ask.0) {
                Some(ask) => {
                    ask.waited = true;
                    now |= ask.answered;
                }
                None => now = true,
            }
        }
        let proc = self.procs.get_mut(id.0).expect("checked above");
        proc.wake = wake;
        proc.rooms = rooms;
        proc.recv = declared.recv;
        proc.send = send;
        proc.replies = declared.replies;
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
        for at in 0..proc.ends.len() {
            self.close(*proc.ends.get(at).expect("within the length"));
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
        match self.procs.get_mut(to.0) {
            Some(proc) => proc.ends.push(end),
            None => {
                self.close(end);
            }
        }
    }

    /// Takes `end` from the proc it belongs to, `owner` if given, or else
    /// whichever proc it is. False if it did not belong to `owner`.
    pub(super) fn disown(&mut self, end: LinkEnd, owner: Option<ProcId>) -> bool {
        let owner = owner.or_else(|| {
            self.procs
                .iter()
                .find(|(_, proc)| proc.ends.iter().any(|&own| own == end))
                .map(|(id, _)| ProcId(id))
        });
        owner
            .and_then(|owner| self.procs.get_mut(owner.0))
            .is_some_and(|proc| take_first(&mut proc.ends, |&own| own == end).is_some())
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
        self.ready_senders(at);
        if freed {
            self.rooms_freed();
        }
        Taken::Packet(packet)
    }

    /// Readies the procs waiting to send to `to` whose packets fit now.
    fn ready_senders(&mut self, to: LinkEnd) {
        let from = LinkEnd {
            link: to.link,
            side: to.side.other(),
        };
        let mut fit = Seq::new();
        if let Some(link) = self.links.get(to.link) {
            for &(id, need) in link.end(to.side).senders.iter() {
                if self.fits(from, need) {
                    fit.push(id);
                }
            }
        }
        for at in 0..fit.len() {
            self.ready(*fit.get(at).expect("within the length"));
        }
    }

    /// Sends `packet` from `from` to the other end of its link. It is
    /// dropped if the link is closed, or if it is larger than the link's
    /// whole limit. It is handed back, with what it needs, if the other
    /// end's queue has no room for it now: on a link with a limit, room
    /// under the limit, and toward an attachment, room in the budget node
    /// that pays for the attachment's frames.
    pub(super) fn put(&mut self, from: LinkEnd, packet: Packet) -> Result<Put, (Packet, Refused)> {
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
                return Err((packet, Refused::Room(payer, need)));
            }
            counted = need;
        } else if let Some(limit) = link.limit {
            let Some(need) = cost(&packet).filter(|&need| need <= limit) else {
                return Ok(Put::Dropped);
            };
            if link.end(to.side).held + need > limit {
                return Err((packet, Refused::Limit(need)));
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
        for &reader in end.readers.iter() {
            ready_in(procs, ready, reader);
        }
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
        if let Some(payer) = self.payer(from.link) {
            return self.budgets.room(payer) >= need;
        }
        link.limit
            .is_none_or(|limit| link.end(from.side.other()).held + need <= limit)
    }

    /// Closes `end`, and with it the link both ways. The packets queued
    /// for `end` are lost, and every proc waiting on either end is readied.
    /// A link both of whose ends are closed is taken out. False if `end`
    /// was closed already, which changes nothing.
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
        let mut waiting = Seq::new();
        for side in [Side::Inside, Side::Outside] {
            let other = link.end(side);
            for &reader in other.readers.iter() {
                waiting.push(reader);
            }
            for &(sender, _) in other.senders.iter() {
                waiting.push(sender);
            }
        }
        if !link.end(end.side.other()).open {
            self.links.remove(end.link);
        }
        for at in 0..waiting.len() {
            self.ready(*waiting.get(at).expect("within the length"));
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
    /// queues hold, and a proc waiting for room in one of them is readied,
    /// to find out where it stands.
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
        let mut stranded = Seq::new();
        for (id, proc) in self.procs.iter() {
            if proc.rooms.iter().any(|room| was_gone(room.node)) {
                stranded.push(ProcId(id));
            }
        }
        for at in 0..stranded.len() {
            self.ready(*stranded.get(at).expect("within the length"));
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
