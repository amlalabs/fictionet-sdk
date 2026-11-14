//! Attachments: the world's side of a sandbox, and the inputs that reach
//! it.

use fictionet_buf::{Audit, Fork, Id};

use super::link::Link;
use crate::Packet;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

/// An attachment made by [`World::attach`](super::World::attach): a
/// sandbox's place in the world.
///
/// An attachment is a link with one end outside the world. Frames from
/// the sandbox come in through [`World::input`](super::World::input) and
/// are read from the world's end ([`World::end`](super::World::end)), and
/// what world code sends to that end waits inside the world until the
/// adapter pulls it with [`World::egress`](super::World::egress). Frames
/// waiting either way count against the budget node that pays for the
/// attachment, so a sandbox that does not read holds no more than that
/// node's room.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub struct AttachId(pub(super) Id<Attached>);

/// One whole frame, as a sandbox sent it or as it is sent to one: the IP
/// packet the attachment carries.
pub type Frame = Packet;

/// Something from outside the world, offered with
/// [`World::input`](super::World::input).
#[derive(Debug)]
pub enum Input {
    /// A frame a sandbox sent, from its attachment's ingress lane.
    Packet {
        /// The attachment it came through.
        attachment: AttachId,
        /// The frame.
        frame: Frame,
    },
}

/// What the world keeps of an attachment.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Attached {
    pub(super) name: String,
    pub(super) mtu: u16,
    /// The attachment's link. Its outside end is the attachment's, and its
    /// paying node pays for the attachment's frames both ways.
    pub(super) link: Id<Link>,
    /// What the frame it last refused needs, until a frame is admitted.
    pub(super) refused: Option<usize>,
    /// How many frames it sent in that were larger than the whole limit
    /// of the node that pays for them, which were dropped.
    pub(super) dropped: u64,
}
