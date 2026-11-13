//! Links: two-ended packet queues kept in the world's arena.

use std::collections::VecDeque;

use fictionet_buf::{Audit, Fork, Id};

use super::{AttachId, ProcId};
use crate::Packet;

/// One end of a link made by [`World::link`](super::World::link) or
/// [`Env::link`](super::Env::link). It is an id: copying it copies the
/// name, not the end.
///
/// A packet sent from one end comes out of the other, in order. Each
/// direction is its own queue, with the link's limit, if it has one.
///
/// An end belongs to the proc that last sent or received through it.
/// Retiring a proc closes the ends that belong to it, and
/// [`Env::close`](super::Env::close) closes one at once. Closing an end
/// closes the link both ways: the packets queued for the closed end are
/// lost, the other end reads what was already sent to it and then
/// [`Closed`], and packets sent either way after that are dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub struct LinkEnd {
    pub(super) link: Id<Link>,
    pub(super) side: Side,
}

impl LinkEnd {
    /// The other end of the same link.
    pub fn peer(self) -> LinkEnd {
        LinkEnd {
            link: self.link,
            side: self.side.other(),
        }
    }
}

/// Which end of a link: the two are alike, apart from an attachment's
/// link, whose [`Side::Outside`] end is the attachment's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
pub(super) enum Side {
    /// The first end made. On an attachment's link, the world's end.
    Inside,
    /// The second end made. On an attachment's link, the attachment's.
    Outside,
}

impl Side {
    pub(super) fn other(self) -> Side {
        match self {
            Side::Inside => Side::Outside,
            Side::Outside => Side::Inside,
        }
    }

    fn index(self) -> usize {
        match self {
            Side::Inside => 0,
            Side::Outside => 1,
        }
    }
}

/// The link of a [`LinkEnd`] is closed, and every packet sent to that end
/// before it closed has been read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Audit, Fork)]
pub struct Closed;

impl std::fmt::Display for Closed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the link is closed")
    }
}

impl std::error::Error for Closed {}

/// A link: one queue toward each end, and who waits on each.
#[derive(Audit, Fork)]
pub(super) struct Link {
    /// The most each queue may hold, counted as
    /// [`PACKET_COST`](crate::PACKET_COST) plus each packet's capacity.
    pub(super) limit: Option<usize>,
    ends: [End; 2],
    /// The attachment whose end is [`Side::Outside`], for an attachment's
    /// link.
    pub(super) attachment: Option<AttachId>,
}

/// One end of a link: the packets sent toward it, and the procs that wait
/// to read them or to send more.
#[derive(Audit, Fork)]
pub(super) struct End {
    /// Packets sent to this end, oldest first.
    pub(super) inbox: VecDeque<Packet>,
    /// What `inbox` holds, counted against the limit, on a link with one.
    pub(super) held: usize,
    /// Whether this end is still open.
    pub(super) open: bool,
    /// The proc that last sent or received through this end.
    pub(super) owner: Option<ProcId>,
    /// Procs that found `inbox` empty and wait to read.
    pub(super) readers: Vec<ProcId>,
    /// Procs refused room in `inbox` that wait to send.
    pub(super) senders: Vec<ProcId>,
}

impl End {
    fn new() -> End {
        End {
            inbox: VecDeque::new(),
            held: 0,
            open: true,
            owner: None,
            readers: Vec::new(),
            senders: Vec::new(),
        }
    }
}

impl Link {
    pub(super) fn new(limit: Option<usize>, attachment: Option<AttachId>) -> Link {
        Link {
            limit,
            ends: [End::new(), End::new()],
            attachment,
        }
    }

    pub(super) fn end(&self, side: Side) -> &End {
        &self.ends[side.index()]
    }

    pub(super) fn end_mut(&mut self, side: Side) -> &mut End {
        &mut self.ends[side.index()]
    }

    /// Whether both ends are open.
    pub(super) fn open(&self) -> bool {
        self.ends.iter().all(|end| end.open)
    }
}

/// What a queued packet counts against a link's limit: the memory it
/// keeps alive and its place in the queue. `None` past what a count can
/// hold, which no limit has room for.
pub(super) fn cost(packet: &Packet) -> Option<usize> {
    crate::packet_queue::cost(packet)
}
