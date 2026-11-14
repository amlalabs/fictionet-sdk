//! [`Bytes`], a view of bytes that pays for nothing, and [`Kept`], a piece
//! of a buffer a world pays for.

use std::ops::{Deref, Range};
use std::sync::Arc;

use crate::{Fork, Id};

/// A view of bytes in a block of memory: plain data that is cloned and
/// dropped freely, by code that only reads.
///
/// A view pays for nothing and holds nothing in any world. Parsers,
/// codecs and dissectors take one, or a `&[u8]`. A world that keeps the
/// bytes pays for their block and holds a [`Kept`] piece of it, through
/// the world's buffer table. A fork of a world shares the blocks: bytes
/// in a block are written only while one view of it exists
/// ([`Kept::get_mut`]), so no write reaches bytes another view, or
/// another world, can see.
#[derive(Clone)]
pub struct Bytes {
    block: Arc<[u8]>,
    start: u32,
    end: u32,
}

impl Bytes {
    /// A view of all of `bytes`, in a block of exactly their length. No
    /// world has paid for it: for input from outside a world, which the
    /// world pays for when it keeps it.
    pub fn new(bytes: impl Into<Arc<[u8]>>) -> Bytes {
        let block: Arc<[u8]> = bytes.into();
        let end = u32::try_from(block.len()).expect("a block is at most u32::MAX bytes");
        Bytes {
            block,
            start: 0,
            end,
        }
    }

    /// An empty view at `headroom` of a new zeroed block of `capacity`
    /// bytes. `None` if `headroom` is past the block's end.
    pub fn block(headroom: usize, capacity: usize) -> Option<Bytes> {
        if headroom > capacity {
            return None;
        }
        let at = u32::try_from(headroom).ok()?;
        u32::try_from(capacity).ok()?;
        Some(Bytes {
            block: std::iter::repeat_n(0, capacity).collect(),
            start: at,
            end: at,
        })
    }

    /// The bytes of the whole block: what a world that keeps any of it
    /// pays for.
    pub fn capacity(&self) -> usize {
        self.block.len()
    }

    /// The room before the first byte.
    pub fn headroom(&self) -> usize {
        self.start as usize
    }

    /// The room after the last byte.
    pub fn room(&self) -> usize {
        self.block.len() - self.end as usize
    }

    /// A view of `range` of these bytes.
    ///
    /// # Panics
    ///
    /// If `range` is not within the bytes.
    pub fn slice(&self, range: Range<usize>) -> Bytes {
        assert!(
            range.start <= range.end && range.end <= self.len(),
            "a slice lies within the bytes"
        );
        Bytes {
            block: self.block.clone(),
            start: self.start + range.start as u32,
            end: self.start + range.end as u32,
        }
    }

    /// Moves the start of the view `n` bytes on.
    ///
    /// # Panics
    ///
    /// If `n` is more than the bytes left.
    pub fn advance(&mut self, n: usize) {
        assert!(n <= self.len(), "an advance stays within the bytes");
        self.start += n as u32;
    }

    /// Takes the first `n` bytes off as a view of their own.
    ///
    /// # Panics
    ///
    /// If `n` is more than the bytes left.
    pub fn split_to(&mut self, n: usize) -> Bytes {
        let front = self.slice(0..n);
        self.advance(n);
        front
    }

    /// Whether `other` is a view of the same block.
    pub fn shares(&self, other: &Bytes) -> bool {
        Arc::ptr_eq(&self.block, &other.block)
    }

    /// Whether this is the one view of its block: no other piece, no
    /// view handed to a reader, and no fork of a world shares it. Only
    /// then are its bytes written in place.
    pub fn alone(&self) -> bool {
        Arc::strong_count(&self.block) == 1
    }

    /// The whole block, to write, if this is the one view of it.
    fn sole(&mut self) -> Option<&mut [u8]> {
        Arc::get_mut(&mut self.block)
    }

    /// The block itself, if this is the one view of it: for a pool that
    /// takes a block back to hand out again.
    pub fn into_block(self) -> Option<Arc<[u8]>> {
        let mut block = self.block;
        Arc::get_mut(&mut block).is_some().then_some(block)
    }

    /// An empty view at `headroom` of `block`, a block no other view is
    /// of. `None` if `headroom` is past its end.
    pub fn of_block(block: Arc<[u8]>, headroom: usize) -> Option<Bytes> {
        if headroom > block.len() {
            return None;
        }
        let at = u32::try_from(headroom).ok()?;
        u32::try_from(block.len()).ok()?;
        Some(Bytes {
            block,
            start: at,
            end: at,
        })
    }
}

impl Deref for Bytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.block[self.start as usize..self.end as usize]
    }
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

/// Two views are equal when their bytes are.
impl PartialEq for Bytes {
    fn eq(&self, other: &Bytes) -> bool {
        **self == **other
    }
}

impl Eq for Bytes {}

impl std::hash::Hash for Bytes {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

impl std::fmt::Debug for Bytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Bytes")
            .field("len", &self.len())
            .field("capacity", &self.capacity())
            .finish()
    }
}

/// A fork shares the block: no write reaches bytes two views can see.
impl Fork for Bytes {
    fn fork(&self) -> Bytes {
        self.clone()
    }
}

/// A buffer in a world's buffer table: a block of memory the world pays
/// for, by exactly one payer. The world keeps the table; this crate only
/// names its entries, so that code outside the world, such as the TCP
/// stack Fictionet vendors, can hold [`Kept`] pieces.
pub enum Buffer {}

/// The name of a buffer in a world's buffer table. Once the buffer's last
/// piece is let go, or its payer retires, the id names nothing.
pub type BufferId = Id<Buffer>;

/// A piece of a buffer that a world keeps: bytes, and the buffer in the
/// world's table that pays for their block.
///
/// It is plain data, as a charge in a world is. It has no `Drop`: a piece
/// that is dropped is not given back, and its buffer stays paid for until
/// its payer retires. It is not `Clone`: the table counts a buffer's
/// pieces, so a second piece is made by the world's `split` or `slice`,
/// and each piece is let go once, with the world's `let_go`. The table's
/// calls are on the world's `Room`.
///
/// It is [`Fork`] for one reason: a fork of a world forks the pieces its
/// procs and state hold together with its table.
#[must_use = "a kept piece is let go through the world, not dropped"]
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Kept {
    bytes: Bytes,
    buffer: BufferId,
}

impl Kept {
    /// A piece of `buffer` holding `bytes`: for the world's buffer table,
    /// which counts the piece it makes.
    pub fn from_parts(bytes: Bytes, buffer: BufferId) -> Kept {
        Kept { bytes, buffer }
    }

    /// The bytes and the buffer: for the world's buffer table, which
    /// stops counting the piece it takes apart.
    pub fn into_parts(self) -> (Bytes, BufferId) {
        (self.bytes, self.buffer)
    }

    /// The buffer that pays for the bytes.
    pub fn buffer(&self) -> BufferId {
        self.buffer
    }

    /// A view of the bytes, which pays for nothing: for code that reads
    /// them while this piece is kept.
    pub fn bytes(&self) -> &Bytes {
        &self.bytes
    }

    /// The bytes of the whole block.
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// The room before the first byte.
    pub fn headroom(&self) -> usize {
        self.bytes.headroom()
    }

    /// The room after the last byte.
    pub fn room(&self) -> usize {
        self.bytes.room()
    }

    /// Moves the start of the piece `n` bytes on. The buffer stays paid
    /// for whole.
    ///
    /// # Panics
    ///
    /// If `n` is more than the bytes left.
    pub fn advance(&mut self, n: usize) {
        self.bytes.advance(n);
    }

    /// The bytes, to write in place, if no other view of the block
    /// exists: no other piece in this world, no view handed to a reader,
    /// and no fork of the world that shares the block. `None` otherwise,
    /// and the world's `make_mut` copies.
    pub fn get_mut(&mut self) -> Option<&mut [u8]> {
        let (start, end) = (self.bytes.start as usize, self.bytes.end as usize);
        Some(&mut self.bytes.sole()?[start..end])
    }

    /// Grows the piece by `n` bytes at its front, into the headroom, and
    /// gives them to write: how a header goes in front of bytes already
    /// written. `None`, with nothing changed, if the headroom is less
    /// than `n` or another view of the block exists.
    pub fn prepend(&mut self, n: usize) -> Option<&mut [u8]> {
        let start = (self.bytes.start as usize).checked_sub(n)?;
        let block = Arc::get_mut(&mut self.bytes.block)?;
        self.bytes.start = start as u32;
        Some(&mut block[start..start + n])
    }

    /// Writes `bytes` after the last byte, into the room. `Err` with the
    /// room there is, and nothing changed, if they do not fit or another
    /// view of the block exists, which has no room to write in.
    pub fn extend_within(&mut self, bytes: &[u8]) -> Result<(), usize> {
        let (end, room) = (self.bytes.end as usize, self.bytes.room());
        if bytes.len() > room {
            return Err(room);
        }
        let Some(block) = self.bytes.sole() else {
            return Err(0);
        };
        block[end..end + bytes.len()].copy_from_slice(bytes);
        self.bytes.end = (end + bytes.len()) as u32;
        Ok(())
    }

    /// Hands the room after the last byte to `fill`, which says how many
    /// bytes it wrote, and grows the piece by that many. `None`, with
    /// `fill` not called, if another view of the block exists.
    ///
    /// # Panics
    ///
    /// If `fill` says it wrote more than the room it was given.
    pub fn fill(&mut self, fill: impl FnOnce(&mut [u8]) -> usize) -> Option<usize> {
        let end = self.bytes.end as usize;
        let room = &mut self.bytes.sole()?[end..];
        let wrote = fill(room);
        assert!(wrote <= room.len(), "a fill writes within its room");
        self.bytes.end = (end + wrote) as u32;
        Some(wrote)
    }
}

impl Deref for Kept {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsRef<[u8]> for Kept {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

/// A fork of a world forks its pieces with its buffer table: the piece
/// in the fork names the fork's buffer. Forking a piece in place, inside
/// one world, makes a second piece the table did not count.
impl Fork for Kept {
    fn fork(&self) -> Kept {
        Kept {
            bytes: self.bytes.clone(),
            buffer: self.buffer,
        }
    }
}
