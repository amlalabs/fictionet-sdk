//! [`Env`]: what a layer reaches in the step it runs in.

use std::ops::Range;

use fictionet_world::blocks::{Blocks, Piece, Refused};
use fictionet_world::time::Instant;
use fictionet_world::world::Room;

/// What a layer reaches in the step its proc runs it in: the time and
/// the proc's blocks. A layer asks for nothing here: when it next needs a
/// step is what [`Layer::deadline`](crate::Layer::deadline) returns, and
/// whether it has more to do now is what
/// [`Layer::advance`](crate::Layer::advance) returns. A proc makes one in
/// its step from its own [`Blocks`] and its world [`Env`](fictionet_world::world::Env)'s
/// room.
pub struct Env<'a> {
    blocks: &'a mut Blocks,
    room: Room<'a>,
}

impl<'a> Env<'a> {
    /// The environment of one step, over the proc's `blocks` and `room`.
    pub fn new(blocks: &'a mut Blocks, room: Room<'a>) -> Env<'a> {
        Env { blocks, room }
    }

    /// The world's time in this step.
    pub fn now(&self) -> Instant {
        self.room.now()
    }

    /// A block of `len` zeroed bytes, paid for before it is made. A
    /// refusal changes nothing and has told the world the proc waits for
    /// room: the layer keeps its input and answers
    /// [`Admit::Blocked`](crate::Admit::Blocked).
    pub fn take(&mut self, len: usize) -> Result<Piece, Refused> {
        self.blocks.take(&mut self.room, len)
    }

    /// A block holding a copy of `bytes`, as [`take`](Self::take).
    pub fn copy_of(&mut self, bytes: &[u8]) -> Result<Piece, Refused> {
        self.blocks.copy_of(&mut self.room, bytes)
    }

    /// Gives `piece` back. Its block is free for the next take once its
    /// last piece is back.
    pub fn give(&mut self, piece: Piece) {
        self.blocks.give(piece);
    }

    /// The bytes of `piece`.
    pub fn bytes(&self, piece: &Piece) -> &[u8] {
        self.blocks.bytes(piece)
    }

    /// The bytes of `piece` to change, when it is its block's only piece.
    pub fn bytes_mut(&mut self, piece: &mut Piece) -> Option<&mut [u8]> {
        self.blocks.bytes_mut(piece)
    }

    /// Another piece of the same block, over `range` of `piece`. It costs
    /// nothing. `None` when the range is not within the piece.
    pub fn share(&mut self, piece: &Piece, range: Range<usize>) -> Option<Piece> {
        self.blocks.share(piece, range)
    }

    /// Cuts `piece` at `at`: it keeps the front, and the rest is returned.
    pub fn split(&mut self, piece: &mut Piece, at: usize) -> Option<Piece> {
        self.blocks.split(piece, at)
    }
}
