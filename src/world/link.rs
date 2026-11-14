//! Links: two-ended packet queues kept in the world's arena.

use fictionet_buf::{Audit, Fifo, Fork, Id, Keys};

use super::core::QUEUED;
use super::{AttachId, BudgetId, ProcId};
use crate::Packet;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

/// One end of a link made by [`World::link`](super::World::link) or
/// [`Env::link`](super::Env::link). It is an id: copying it copies the
/// name, not the end.
///
/// A packet sent from one end comes out of the other, in order. Each
/// direction is its own queue, with the link's limit, if it has one.
///
/// An end belongs to the proc that made it with `Env::link`, or that it
/// was handed to with [`Env::give`](super::Env::give) or
/// [`World::give`](super::World::give), and only that proc uses it: a
/// proc that sends, receives, closes or hands on an end that is not its
/// own panics. The post end of an inbox, made by
/// [`Env::inbox`](super::Env::inbox), belongs to no proc: any proc sends
/// through it, and only through it. Retiring a proc closes the ends that
/// belong to it, and [`Env::close`](super::Env::close) closes one at
/// once. Closing an end closes the link both ways: the packets queued
/// for the closed end are lost, the other end reads what was already sent
/// to it and then [`Closed`], and packets sent either way after that are
/// dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub struct LinkEnd {
    pub(super) link: Id<Link>,
    pub(super) side: Side,
}

impl LinkEnd {
    /// The other end of its link.
    pub fn other(self) -> LinkEnd {
        LinkEnd {
            link: self.link,
            side: self.side.other(),
        }
    }

    /// The two ends a call that made no link returns: they name no link,
    /// and never will ([`Id::detached`]), so each reads [`Closed`], and a
    /// packet sent from either is dropped.
    pub(super) fn detached() -> (LinkEnd, LinkEnd) {
        let link = Id::detached();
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
}

/// Which end of a link: the two are alike, apart from an attachment's
/// link, whose [`Side::Outside`] end is the attachment's and is never
/// handed to world code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) enum Side {
    /// The first end made. On an attachment's link, the world's end.
    Inside,
    /// The second end made. On an attachment's link, the attachment's.
    Outside,
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Side {
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result != self
    ))]
    pub(super) fn other(self) -> Side {
        match self {
            Side::Inside => Side::Outside,
            Side::Outside => Side::Inside,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == verus_proofs::place(self)
    ))]
    fn index(self) -> usize {
        match self {
            Side::Inside => 0,
            Side::Outside => 1,
        }
    }
}

/// The link of a [`LinkEnd`] is closed, and every packet sent to that end
/// before it closed has been read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit, Fork)]
pub struct Closed;

impl std::fmt::Display for Closed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the link is closed")
    }
}

impl std::error::Error for Closed {}

/// A link's record: what it is, and who owns its ends. These are the parts
/// a link is found by, and they change seldom: an end handed on, or the
/// payer moving to the root. The queues that change with every packet are
/// its [`Ends`], beside it at the same id.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Link {
    /// The most each queue may hold, counted as [`cost`] of each packet.
    pub(super) limit: Option<usize>,
    /// The proc each end belongs to, if any, inside end first: the only
    /// proc that uses that end, and the end closes when that proc retires.
    pub(super) owners: [Option<ProcId>; 2],
    /// The budget node the packets queued either way count against: the
    /// node of the proc that made the link, the node that pays for an
    /// attachment, or the world's root for a link the world's owner made.
    pub(super) payer: BudgetId,
    /// Whether it is an inbox: its [`Side::Inside`] end belongs to the proc
    /// that reads it, and any proc may send through its [`Side::Outside`]
    /// end, which belongs to no proc.
    pub(super) inbox: bool,
    /// The attachment whose end is [`Side::Outside`], for an attachment's
    /// link.
    pub(super) attachment: Option<AttachId>,
}

/// The queues of a link, one toward each end, and what each end's owner
/// waits for there. They change in place, and name no key.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Ends {
    ends: [End; 2],
}

/// One end of a link: the packets sent toward it, and what its owner waits
/// for here. Only the owner uses an end, so the end needs no list of who
/// waits.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct End {
    /// Packets sent to this end, oldest first, each with what it counted.
    pub(super) inbox: Fifo<Queued, QUEUED>,
    /// What `inbox` holds, the sum of what its packets counted, against
    /// the link's limit and its paying node.
    pub(super) held: usize,
    /// Whether this end is still open.
    pub(super) open: bool,
    /// The owner found `inbox` empty and waits for a packet.
    pub(super) recv_wait: bool,
    /// The bytes of a packet the owner was refused because the queue at
    /// the other end is full to the link's limit: it waits for that room.
    /// Room in the link's paying node it waits for as a charge does, in the
    /// queue of waits for room.
    pub(super) send_wait: Option<usize>,
    /// The owner waits for the other end to take a packet from its queue,
    /// with no packet refused: a take there readies it.
    pub(super) take_wait: bool,
}

/// A packet queued at an end, with the bytes it counted against the link's
/// limit and its paying node when it was queued: its [`cost`], or, on a
/// link with no limit, `usize::MAX` for a packet whose cost a count cannot
/// hold. Taking it gives back what it counted.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Queued {
    pub(super) packet: Packet,
    pub(super) counted: usize,
}

// Verus reads the constructors' blocks: a contract on an associated
// function with no `self` needs a block it reads.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl End {
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result.inbox@ == vstd::seq::Seq::<Queued>::empty(), result.held == 0, result.open
    ))]
    fn new() -> End {
        End {
            inbox: Fifo::new(),
            held: 0,
            open: true,
            recv_wait: false,
            send_wait: None,
            take_wait: false,
        }
    }
}

impl End {
    /// Whether the owner waits for anything here.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
    pub(super) fn waited(&self) -> bool {
        self.recv_wait || self.sends()
    }

    /// Whether its owner waits to send from it, or for a take at the
    /// other end.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
    pub(super) fn sends(&self) -> bool {
        self.send_wait.is_some() || self.take_wait
    }

    /// Forgets everything the owner waits for here. The packets queued,
    /// what they count, and whether the end is open stay as they are.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(
        ensures final(self).inbox@ == old(self).inbox@, final(self).held == old(self).held,
            final(self).open == old(self).open,
            !final(self).recv_wait, final(self).send_wait is None, !final(self).take_wait,
    ))]
    pub(super) fn unwait(&mut self) {
        self.recv_wait = false;
        self.send_wait = None;
        self.take_wait = false;
    }
}

/// What a link is found by: the proc that owns one of its ends, or the
/// budget node that pays for it.
#[derive(Clone, Copy, Eq)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) enum LinkKey {
    Owner(ProcId),
    Payer(BudgetId),
}

// Link keys compare and order as the derive did: every owner before every
// payer, owners by proc id, payers by budget id. They are written out so
// that Verus checks them against their specification
// (`verification/verus/world/link.rs`).
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl PartialEq for LinkKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (LinkKey::Owner(owner), LinkKey::Owner(other_owner)) => owner == other_owner,
            (LinkKey::Payer(payer), LinkKey::Payer(other_payer)) => payer == other_payer,
            _ => false,
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl LinkKey {
    /// The order of two keys, which `cmp` and `partial_cmp` both give.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == verus_proofs::link_key_order(*self, *other)
    ))]
    fn order(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (LinkKey::Owner(owner), LinkKey::Owner(other_owner)) => owner.0.cmp(&other_owner.0),
            (LinkKey::Owner(_), LinkKey::Payer(_)) => std::cmp::Ordering::Less,
            (LinkKey::Payer(_), LinkKey::Owner(_)) => std::cmp::Ordering::Greater,
            (LinkKey::Payer(payer), LinkKey::Payer(other_payer)) => payer.0.cmp(&other_payer.0),
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Ord for LinkKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.order(other)
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for LinkKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.order(other))
    }
}

/// A link is found by each end's owner and by its [`Link::payer`], which
/// stay the one copy of who owns an end and who pays.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Link {
    type Key = LinkKey;
    type Keys = [Option<LinkKey>; 3];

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
            match self.owners[0] {
                Some(owner) => Some(LinkKey::Owner(owner)),
                None => None,
            },
            match self.owners[1] {
                Some(owner) => Some(LinkKey::Owner(owner)),
                None => None,
            },
            Some(LinkKey::Payer(self.payer)),
        ];
        #[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
        proof! { assert(keys =~= self.key_places()); }
        keys
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Link {
    /// A link whose ends belong to no proc yet.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == (Link { limit, owners: [None, None], payer, inbox, attachment: None })
    ))]
    pub(super) fn new(limit: Option<usize>, payer: BudgetId, inbox: bool) -> Link {
        Link {
            limit,
            owners: [None, None],
            payer,
            inbox,
            attachment: None,
        }
    }
}

impl Link {
    /// The proc the end at `side` belongs to, if any.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == self.owners[verus_proofs::place(side) as int]
    ))]
    pub(super) fn owner(&self, side: Side) -> Option<ProcId> {
        self.owners[side.index()]
    }

    /// This link with the end at `side` belonging to `owner`.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == (Link { owners: result.owners, ..self }),
            result.owner_at(side) == owner,
            forall|other: Side| other != side ==> result.owner_at(other) == self.owner_at(other),
    ))]
    pub(super) fn owned_by(self, side: Side, owner: Option<ProcId>) -> Link {
        let owners = match side {
            Side::Inside => [owner, self.owners[1]],
            Side::Outside => [self.owners[0], owner],
        };
        Link { owners, ..self }
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Ends {
    /// Two open, empty queues.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result.hold_nothing()
    ))]
    pub(super) fn new() -> Ends {
        Ends {
            ends: [End::new(), End::new()],
        }
    }
}

impl Ends {
    /// The end at `side`.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures *result == self.end_at(side)
    ))]
    pub(super) fn end(&self, side: Side) -> &End {
        &self.ends[side.index()]
    }

    /// The end at `side`, to change in place.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures *result == old(self).end_at(side), final(self).end_at(side) == *final(result),
            forall|other: Side| other != side ==> final(self).end_at(other) == old(self).end_at(other)
    ))]
    pub(super) fn end_mut(&mut self, side: Side) -> &mut End {
        &mut self.ends[side.index()]
    }

    /// Whether both ends are open.
    #[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_spec(result =>
        ensures result == (self.end_at(Side::Inside).open && self.end_at(Side::Outside).open)
    ))]
    pub(super) fn open(&self) -> bool {
        self.ends[0].open && self.ends[1].open
    }
}

/// What a queued packet counts against a link's limit and its paying
/// node: the memory it keeps alive and its place in the queue.
/// `None` past what a count can hold, which nothing has room for.
pub(super) fn cost(packet: &Packet) -> Option<usize> {
    crate::packet_queue::cost(packet)
}

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
#[path = "../../verification/verus/world/link.rs"]
mod verus_proofs;
