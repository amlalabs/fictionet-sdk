//! [`View`]: what a world's core holds, read from outside the world.

use super::budget::Want;
use super::core::{Core, PostKey, Poster};
use super::link::Side;
use fictionet_buf::Fork;

use super::{AskId, AttachId, BudgetId, LinkEnd, ProcId, Rebase, World};
use crate::time::Instant;

/// What the core of a world holds, read only: its procs with their wakes
/// and waits, the ready queue, the ends of its links, and the asks in
/// flight. It is for checks that read a world from outside it, such as
/// the explorer's, which state what must hold of a world in these terms.
/// Nothing here changes the world.
pub struct View<'w> {
    core: &'w Core,
}

/// A budget node, as the core keeps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeView {
    /// The node.
    pub id: BudgetId,
    /// The node above it, if it is not the root.
    pub parent: Option<BudgetId>,
    /// The most it holds.
    pub limit: usize,
    /// What it holds: what was charged to it and to the nodes under it.
    pub used: usize,
}

/// What the core keeps of one proc that has not retired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProcView {
    /// The proc.
    pub id: ProcId,
    /// The budget node it charges.
    pub budget: BudgetId,
    /// Whether it is in the ready queue.
    pub queued: bool,
    /// Its wake time, if it armed one.
    pub wake: Option<Instant>,
    /// The bytes it waits to charge to its node, if a charge was refused.
    pub room: Option<usize>,
}

/// A link, as the core keeps it: its two ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkView {
    /// The attachment whose link this is, for an attachment's link.
    pub attachment: Option<AttachId>,
    /// Whether it is an inbox: its first end is the reader's, and its
    /// second, the post end, belongs to no proc.
    pub inbox: bool,
    /// Its ends: the first made, which is the world's end of an
    /// attachment's link, and the second.
    pub ends: [EndView; 2],
}

/// One end of a link, as the core keeps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndView {
    /// The end, or `None` for an attachment's own end, which world code
    /// never holds.
    pub end: Option<LinkEnd>,
    /// The proc it belongs to, if any.
    pub owner: Option<ProcId>,
    /// Whether it is open.
    pub open: bool,
    /// How many packets sent to it wait to be read.
    pub queued: usize,
    /// The bytes they count against the node that pays for the link: each
    /// packet's capacity and [`PACKET_COST`](crate::PACKET_COST).
    pub held: usize,
    /// Whether its owner found it empty and waits for a packet.
    pub recv_wait: bool,
    /// The bytes its owner waits to send from it, if a send was refused
    /// for room.
    pub send_wait: Option<usize>,
    /// Whether its owner waits for the other end to take a packet from
    /// its queue ([`Env::wait_taken`](super::Env::wait_taken)).
    pub take_wait: bool,
}

/// A wait for room in a budget node: for a charge, or for a packet its
/// link's paying node had no room for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoomView {
    /// The proc that waits.
    pub by: ProcId,
    /// The node its bytes count against.
    pub through: BudgetId,
    /// The bytes it waits for.
    pub need: usize,
    /// The end its packet is sent from, for a wait to send on a link.
    pub from: Option<LinkEnd>,
    /// Whether its bytes would go through now beside those of the older
    /// readied waits ahead of it, by the core's own rule for room and
    /// reservations, or its packet's link has closed.
    pub goes: bool,
}

/// A proc that waits to post to an inbox that had no room for its packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PostView {
    /// The proc.
    pub by: ProcId,
    /// The inbox's post end it sends through.
    pub to: LinkEnd,
    /// The bytes its packet needs.
    pub need: usize,
}

/// What the core keeps of an ask.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AskView {
    /// The ask.
    pub id: AskId,
    /// The proc that asked.
    pub by: ProcId,
    /// Whether the answer has come.
    pub answered: bool,
    /// Whether the proc waits for it.
    pub waited: bool,
}

impl<S, P> World<S, P> {
    /// What the world's core holds, read only.
    pub fn view(&self) -> View<'_> {
        View { core: &self.core }
    }
}

impl<'w> View<'w> {
    /// A view of `core`, for a step's [`Env`](super::Env) in a test.
    #[cfg(test)]
    pub(super) fn of(core: &'w Core) -> View<'w> {
        View { core }
    }
}

impl<S: Fork + Rebase, P: Fork + Rebase> World<S, P> {
    /// A fork of the world read by its [`Basis`](super::Basis): every time in it taken
    /// relative to its clock, which reads [`Basis::origin`](super::Basis::origin), every id
    /// renumbered relative to the values it names, and the order of its
    /// wakes and waits for room kept without how many came before. Two
    /// worlds that differ only in when they are, or in how many values
    /// their arenas held before, have equal rebased forks, which is what a
    /// checker that merges such states keys them on. It is not a world to
    /// go on with.
    pub fn rebased(&self) -> World<S, P> {
        self.rebased_with(()).0
    }

    /// [`rebased`](Self::rebased), with `extra`, such as what a checker
    /// keeps of the world beside it, read by the same basis, so its times
    /// and ids match the world's.
    pub fn rebased_with<X: Rebase>(&self, mut extra: X) -> (World<S, P>, X) {
        let mut basis = self.core.basis();
        let mut world = self.fork();
        world.core.rebase(&mut basis);
        world.state.rebase(&mut basis);
        for at in 0..world.parts.len() {
            world
                .parts
                .get_mut(at)
                .expect("within the length")
                .rebase(&mut basis);
        }
        for _ in 0..world.missteps.len() {
            let mut misstep = world.missteps.pop_front().expect("within the length");
            misstep.rebase(&mut basis);
            world.missteps.push_back(misstep);
        }
        extra.rebase(&mut basis);
        world.core.renumber();
        (world, extra)
    }
}

impl<'w> View<'w> {
    /// The ready queue, front first. A proc that retired after it was
    /// queued stays in it until it reaches the front, where it is passed
    /// over and never stepped.
    pub fn ready(&self) -> impl Iterator<Item = ProcId> + 'w {
        self.core.ready.iter().copied()
    }

    /// Whether `id` names a proc that has not retired.
    pub fn is_live(&self, id: ProcId) -> bool {
        self.core.is_live(id)
    }

    /// Every proc that has not retired, in the order of their slots.
    pub fn procs(&self) -> impl Iterator<Item = ProcView> + 'w {
        self.core.procs.iter().map(|(id, keyed, rest)| ProcView {
            id: ProcId(id),
            budget: rest.budget,
            queued: rest.queued,
            wake: keyed.wake.map(|wake| wake.at),
            room: self.core.charge_wait(ProcId(id)),
        })
    }

    /// Every wait for room, for a charge or for a packet, oldest first.
    pub fn rooms(&self) -> impl Iterator<Item = RoomView> + 'w {
        let core = self.core;
        core.budgets.waits().map(move |(armed, wait)| RoomView {
            by: wait.by,
            through: wait.through,
            need: wait.need,
            from: match wait.want {
                Want::Send(end) => Some(end),
                Want::Charge | Want::Admit | Want::Post(_) => None,
            },
            goes: core.wait_goes(armed),
        })
    }

    /// Every link that is still there: one of whose ends is open.
    pub fn links(&self) -> impl Iterator<Item = LinkView> + 'w {
        self.core.links.iter().map(|(link, of, ends)| LinkView {
            attachment: of.attachment,
            inbox: of.inbox,
            ends: [Side::Inside, Side::Outside].map(|side| {
                let at = ends.end(side);
                let outside = of.attachment.is_some() && side == Side::Outside;
                EndView {
                    end: (!outside).then_some(LinkEnd { link, side }),
                    owner: of.owner(side),
                    open: at.open,
                    queued: at.inbox.len(),
                    held: at.held,
                    recv_wait: at.recv_wait,
                    send_wait: at.send_wait,
                    take_wait: at.take_wait,
                }
            }),
        })
    }

    /// Every wait to post to an inbox, by inbox and, within one, oldest
    /// first, which is the order its posters are readied in.
    pub fn posts(&self) -> impl Iterator<Item = PostView> + 'w {
        self.core
            .posts
            .iter()
            .map(|(&PostKey { link, .. }, &Poster { by, need })| PostView {
                by,
                to: LinkEnd {
                    link,
                    side: Side::Outside,
                },
                need,
            })
    }

    /// Every ask the core keeps: each until its proc learns it was
    /// answered, or retires.
    pub fn asks(&self) -> impl Iterator<Item = AskView> + 'w {
        self.core.asks.iter().map(|(id, ask)| AskView {
            id: AskId(id),
            by: ask.by,
            answered: ask.answered,
            waited: ask.waited,
        })
    }

    /// Every budget node that has not retired.
    pub fn nodes(&self) -> impl Iterator<Item = NodeView> + 'w {
        self.core
            .budgets
            .nodes()
            .map(|(id, parent, limit, used)| NodeView {
                id,
                parent,
                limit,
                used,
            })
    }

    /// Every buffer the world pays for: each block it keeps bytes in,
    /// with its one payer and the pieces of it held.
    pub fn buffers(&self) -> impl Iterator<Item = super::BufferView> + 'w {
        self.core.buffers.buffer_views()
    }

    /// Every receive window that is open or still pays for a buffer.
    pub fn windows(&self) -> impl Iterator<Item = super::WindowView> + 'w {
        self.core.buffers.window_views()
    }

    /// Every pool of blocks.
    pub fn pools(&self) -> impl Iterator<Item = super::PoolView> + 'w {
        self.core.buffers.pool_views()
    }

    /// Whether the buffer table holds nothing: what the end of a run
    /// checks, beside every node at zero.
    pub fn no_buffers(&self) -> bool {
        self.core.buffers.is_empty()
    }

    /// The bytes a charge to `node` may take now: the least room of the
    /// node and every node above it, and zero for a node that has retired.
    pub fn room(&self, node: BudgetId) -> usize {
        self.core.budgets.room(node)
    }

    /// Whether `id`, waiting to charge `need` bytes, would be readied now
    /// by the core's own rule: the bytes fit beside those of the older
    /// readied waits ahead of it, with the reservations. False for a
    /// retired proc, which cannot charge.
    pub fn room_fits(&self, id: ProcId, need: usize) -> bool {
        self.core.room_fits(id, need)
    }

    /// The proc whose wait for room holds the reservation of `node`, if
    /// one does.
    pub fn reserved(&self, node: BudgetId) -> Option<ProcId> {
        self.core.budgets.reservation(node)
    }

    /// Whether a packet that needs `need` bytes would be taken now if
    /// sent from `from`: it fits at the other end, or it would be dropped
    /// because the link has closed.
    pub fn fits(&self, from: LinkEnd, need: usize) -> bool {
        self.core.fits(from, need)
    }

    /// The budget node that pays for attachment `id`'s frames: its link's
    /// paying node.
    pub fn payer(&self, id: AttachId) -> Option<BudgetId> {
        let attached = self.core.attachments.get(id.0)?;
        Some(self.core.links.get(attached.link)?.payer)
    }
}
