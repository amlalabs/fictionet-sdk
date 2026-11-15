//! A packet: what a layer knows about it, and a short chain of buffers.
//!
//! The chain is what keeps a packet from being copied. A layer that adds a
//! header writes it into the first buffer's headroom, or puts a buffer of
//! its own in front. A layer that keeps bytes to send again shares them
//! and chains the share behind a header of its own.

use fictionet_derive::Fork;

use super::{AccountId, Backing, Buffer, Mem};
use crate::kind::Held;

/// The most buffers one packet chains.
pub const CHAIN: usize = 4;

/// Metadata of type `M` and up to [`CHAIN`] buffers, first to last. The
/// packet's bytes are the bytes of its buffers, joined in that order.
#[derive(Debug, PartialEq, Eq, Fork)]
pub struct Packet<M> {
    /// What the layers know about the packet without reading its bytes.
    pub meta: M,
    /// The buffers, with every `Some` before every `None`.
    #[fork]
    parts: [Option<Buffer>; CHAIN],
}

impl<M> Packet<M> {
    /// A packet with no buffers yet.
    pub fn new(meta: M) -> Self {
        Packet {
            meta,
            parts: [None, None, None, None],
        }
    }

    /// A packet of one buffer.
    pub fn of(meta: M, buffer: Buffer) -> Self {
        Packet {
            meta,
            parts: [Some(buffer), None, None, None],
        }
    }

    /// The buffers, first to last.
    #[inline]
    pub fn parts(&self) -> impl DoubleEndedIterator<Item = &Buffer> {
        self.parts.iter().flatten()
    }

    /// The buffers, first to last, to trim or to write into their room.
    #[inline]
    pub fn parts_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut Buffer> {
        self.parts.iter_mut().flatten()
    }

    /// How many buffers it chains.
    #[inline]
    pub fn count(&self) -> usize {
        self.parts().count()
    }

    /// The bytes of the packet: the sum over its buffers.
    #[inline]
    pub fn len(&self) -> usize {
        self.parts()
            .fold(0usize, |sum, part| sum.saturating_add(part.len()))
    }

    /// True when it has no bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.parts().all(Buffer::is_empty)
    }

    /// Puts a buffer in front of the others. Hands it back when the chain
    /// is full.
    pub fn push_front(&mut self, buffer: Buffer) -> Result<(), Buffer> {
        if self.parts.last().is_some_and(Option::is_some) {
            return Err(buffer);
        }
        self.parts.rotate_right(1);
        match self.parts.first_mut() {
            Some(first) => {
                *first = Some(buffer);
                Ok(())
            }
            None => Err(buffer),
        }
    }

    /// Puts a buffer behind the others. Hands it back when the chain is
    /// full.
    pub fn push_back(&mut self, buffer: Buffer) -> Result<(), Buffer> {
        match self.parts.iter_mut().find(|part| part.is_none()) {
            Some(place) => {
                *place = Some(buffer);
                Ok(())
            }
            None => Err(buffer),
        }
    }

    /// Takes the first buffer off the chain.
    pub fn pop_front(&mut self) -> Option<Buffer> {
        let first = self.parts.first_mut()?.take()?;
        self.parts.rotate_left(1);
        Some(first)
    }

    /// Takes the last buffer off the chain.
    pub fn pop_back(&mut self) -> Option<Buffer> {
        self.parts.iter_mut().rev().find_map(Option::take)
    }

    /// Gives every buffer back and returns the metadata.
    pub fn free<B: Backing>(self, mem: &mut Mem<B>) -> M {
        for part in self.parts.into_iter().flatten() {
            mem.free(part);
        }
        self.meta
    }
}

/// A packet crosses to another account whole: every buffer of its chain is
/// charged to the new holder, or none is.
impl<M> Held for Packet<M> {
    fn hand<B: Backing>(&self, mem: &mut Mem<B>, to: AccountId) -> bool {
        let mut from = [None; CHAIN];
        let mut moved = true;
        for (part, from) in self.parts().zip(from.iter_mut()) {
            match mem.holder(part) {
                Some(holder) if mem.shift(part, to) => *from = Some(holder),
                _ => {
                    moved = false;
                    break;
                }
            }
        }
        if moved {
            mem.serve();
            return true;
        }
        for (part, from) in self.parts.iter().zip(from).rev() {
            if let (Some(part), Some(holder)) = (part, from) {
                mem.shift(part, holder);
            }
        }
        false
    }
}
