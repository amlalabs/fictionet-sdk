//! [`Blocks`]: the memory of one proc, as a state machine.
//!
//! A proc that keeps bytes owns one `Blocks`, as a field, and every block
//! of bytes the proc keeps comes from it and goes back to it. It is the
//! only thing in the proc that allocates and frees, and the only thing
//! that changes the proc's charge in the world's budget tree. So what the
//! proc holds is always paid for, and the reason is one line: the charge
//! stands for exactly the blocks the `Blocks` holds, handed out or free.
//!
//! Its inputs are few. [`take`](Blocks::take) asks for a block of some
//! length, and gives a [`Piece`] of one or refuses, saying how many bytes
//! it had no room for. A refusal by the budget has already told the world
//! the proc waits for that room, so the proc returns `Pending` and asks
//! again when it is stepped. [`give`](Blocks::give) takes a piece back,
//! and its block becomes free once no piece of it is out.
//! [`shrink`](Blocks::shrink) frees the free blocks and gives their bytes
//! back to the budget. [`adopt`](Blocks::adopt) takes in bytes that
//! arrived with their charge, as a packet read with
//! [`Env::recv_paid`](crate::world::Env::recv_paid) does, and
//! [`part_with`](Blocks::part_with) lets a block leave, as the bytes of a
//! packet the proc sends: those two are the only ways payment for bytes
//! crosses from one proc to another, and both are a packet crossing a
//! link.
//!
//! # Where the bytes come from
//!
//! A `Blocks` is made over a [`Source`]. [`Heap`] is the host's allocator,
//! asked once the charge is in. [`Region`] is one fixed region of memory
//! taken when the proc is made, with no call to the host's allocator
//! after. The budget says whether bytes are allowed and the source says
//! whether they exist: with a region both must say yes.
//!
//! A layer inside the proc never allocates. It asks the proc's `Blocks`
//! for a block before it keeps bytes, and a limit of its own, such as the
//! most bytes one stream may hold, is a counter it checks before it asks.
//!
//! A `Blocks` is plain data: it has no `Drop`, shares nothing and holds no
//! pointer into itself, so it forks with its proc. A proc that ends gives
//! everything back with [`retire`](Blocks::retire), or is retired by the
//! world, which gives back what its node held.

mod source;

use std::collections::BTreeMap;
use std::ops::Range;

use fictionet_buf::Fork;

pub use self::source::{Heap, Region, Source, Span};
use crate::world::{Charge, Room};

/// The smallest block made. A take of fewer bytes gets a block this long.
const SMALLEST: usize = 64;

/// What each block costs beside its bytes: its place in the table of
/// blocks, the block and the count of its pieces.
pub const BLOCK_COST: usize = 3 * size_of::<usize>();

/// What a block of `capacity` bytes costs. `None` past what a count holds.
fn cost(capacity: usize) -> Option<usize> {
    capacity.checked_add(BLOCK_COST)
}

/// The capacity of the block a take of `len` bytes gets: the next power
/// of two, so that a block given back fits the next take of about its
/// size.
fn class(len: usize) -> Option<usize> {
    len.max(SMALLEST).checked_next_power_of_two()
}

/// One place in the table of blocks.
#[derive(Clone)]
enum Slot<B> {
    /// A block with `pieces` pieces of it out.
    Out { block: B, pieces: u32 },
    /// No block.
    Vacant,
}

/// Part of a block a [`Blocks`] handed out: plain data that names the
/// block and a range of its bytes. It is read and given back through the
/// `Blocks` it came from, and means nothing to any other.
#[must_use = "a piece is given back with Blocks::give, not dropped"]
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Piece {
    slot: u32,
    generation: u32,
    start: u32,
    end: u32,
}

impl Piece {
    /// How many bytes it is.
    pub fn len(&self) -> usize {
        (self.end - self.start) as usize
    }

    /// Whether it has no bytes.
    pub fn is_empty(&self) -> bool {
        self.start == self.end
    }
}

/// A fork of a piece names the same bytes in the fork of its `Blocks`.
impl Fork for Piece {
    fn fork(&self) -> Piece {
        Piece {
            slot: self.slot,
            generation: self.generation,
            start: self.start,
            end: self.end,
        }
    }
}

/// A take there was no room for: `need` more bytes, in the budget or in
/// the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    /// The bytes there was no room for.
    pub need: usize,
}

/// The memory of one proc. See the [module](self).
pub struct Blocks<S: Source = Heap> {
    source: S,
    /// The proc's one charge, for [`charged`](Self::charged) bytes.
    charge: Option<Charge>,
    slots: Vec<Slot<S::Block>>,
    /// How often each slot's block has gone, so a piece of a block that
    /// has gone names nothing.
    generations: Vec<u32>,
    vacant: Vec<u32>,
    /// Blocks given back and kept for the next take, by capacity.
    free: BTreeMap<usize, Vec<S::Block>>,
    /// What the blocks handed out cost.
    out: usize,
    /// What the free blocks cost.
    spare: usize,
}

impl Default for Blocks<Heap> {
    fn default() -> Blocks<Heap> {
        Blocks::over(Heap)
    }
}

impl Blocks<Heap> {
    /// Blocks from the host's allocator.
    pub fn new() -> Blocks<Heap> {
        Blocks::default()
    }
}

impl<S: Source> Blocks<S> {
    /// Blocks from `source`.
    pub fn over(source: S) -> Blocks<S> {
        Blocks {
            source,
            charge: None,
            slots: Vec::new(),
            generations: Vec::new(),
            vacant: Vec::new(),
            free: BTreeMap::new(),
            out: 0,
            spare: 0,
        }
    }

    /// The source.
    pub fn source(&self) -> &S {
        &self.source
    }

    /// What the proc is charged for its blocks: handed out and free.
    pub fn charged(&self) -> usize {
        self.out + self.spare
    }

    /// What the blocks handed out cost.
    pub fn out(&self) -> usize {
        self.out
    }

    /// What the free blocks cost.
    pub fn spare(&self) -> usize {
        self.spare
    }

    /// A block of `len` zeroed bytes: a free one if one fits, a new one
    /// otherwise, paid for before it is made. A refusal changes nothing.
    pub fn take(&mut self, room: &mut Room<'_>, len: usize) -> Result<Piece, Refused> {
        let refused = Refused { need: len };
        let end = u32::try_from(len).map_err(|_| refused)?;
        let capacity = class(len).ok_or(refused)?;
        let price = cost(capacity).ok_or(refused)?;
        let mut block = match self.free.get_mut(&capacity) {
            Some(blocks) => {
                let block = blocks
                    .pop()
                    .expect("a capacity is listed while it has a block");
                if blocks.is_empty() {
                    self.free.remove(&capacity);
                }
                self.spare -= price;
                block
            }
            None => {
                self.pay(room, price)?;
                match self.made(capacity) {
                    Some(block) => block,
                    None => {
                        self.settle(room);
                        return Err(Refused { need: price });
                    }
                }
            }
        };
        self.source.bytes_mut(&mut block)[..len].fill(0);
        self.out += price;
        Ok(self.place(block, end))
    }

    /// A block holding a copy of `bytes`, as [`take`](Self::take).
    pub fn copy_of(&mut self, room: &mut Room<'_>, bytes: &[u8]) -> Result<Piece, Refused> {
        let mut piece = self.take(room, bytes.len())?;
        self.bytes_mut(&mut piece)
            .expect("a piece just taken is its block's only one")
            .copy_from_slice(bytes);
        Ok(piece)
    }

    /// Takes in `bytes` that arrived with the charge `paid` for them, as
    /// a packet read with a paid receive: the charge joins the proc's
    /// one, and what it held past the block's cost goes back to the
    /// budget. Refused, with both handed back as they were, when the
    /// charge is too small and cannot grow, or the source has no room.
    pub fn adopt(
        &mut self,
        room: &mut Room<'_>,
        bytes: Box<[u8]>,
        mut paid: Charge,
    ) -> Result<Piece, (Box<[u8]>, Charge)> {
        let (Ok(end), Some(price)) = (u32::try_from(bytes.len()), cost(bytes.len())) else {
            return Err((bytes, paid));
        };
        if paid.bytes() < price && !room.resize(&mut paid, price) {
            return Err((bytes, paid));
        }
        let block = match self.source.adopt(bytes) {
            Ok(block) => block,
            Err(bytes) => return Err((bytes, paid)),
        };
        match &mut self.charge {
            None => self.charge = Some(paid),
            Some(charge) => {
                if let Err(paid) = room.absorb(charge, paid) {
                    return Err((self.source.part_with(block), paid));
                }
            }
        }
        self.out += price;
        self.settle(room);
        Ok(self.place(block, end))
    }

    /// Another piece of the same block, over `range` of `piece`. It costs
    /// nothing. `None` when the range is not within the piece, or the
    /// piece names no block.
    pub fn share(&mut self, piece: &Piece, range: Range<usize>) -> Option<Piece> {
        if range.start > range.end || range.end > piece.len() {
            return None;
        }
        let Some(Slot::Out { pieces, .. }) = self.slot_mut(piece) else {
            return None;
        };
        *pieces = pieces.checked_add(1)?;
        Some(Piece {
            slot: piece.slot,
            generation: piece.generation,
            start: piece.start + range.start as u32,
            end: piece.start + range.end as u32,
        })
    }

    /// Cuts `piece` at `at`: it keeps the front, and the rest is returned.
    pub fn split(&mut self, piece: &mut Piece, at: usize) -> Option<Piece> {
        let rest = self.share(piece, at..piece.len())?;
        piece.end = piece.start + at as u32;
        Some(rest)
    }

    /// The bytes of `piece`: none if it names no block.
    pub fn bytes(&self, piece: &Piece) -> &[u8] {
        match self.slot(piece) {
            Some(Slot::Out { block, .. }) => {
                &self.source.bytes(block)[piece.start as usize..piece.end as usize]
            }
            _ => &[],
        }
    }

    /// The bytes of `piece` to change, when it is its block's only piece.
    pub fn bytes_mut(&mut self, piece: &mut Piece) -> Option<&mut [u8]> {
        let (at, start, end) = (
            piece.slot as usize,
            piece.start as usize,
            piece.end as usize,
        );
        if self.generations.get(at) != Some(&piece.generation) {
            return None;
        }
        match self.slots.get_mut(at) {
            Some(Slot::Out { block, pieces: 1 }) => {
                Some(&mut self.source.bytes_mut(block)[start..end])
            }
            _ => None,
        }
    }

    /// Takes `piece` back. Once no piece of its block is out, the block
    /// is free for the next take of its size, with no change to the
    /// charge.
    pub fn give(&mut self, piece: Piece) {
        if let Some(block) = self.let_go(&piece) {
            let capacity = self.source.len(&block);
            self.out -= capacity + BLOCK_COST;
            if class(capacity) == Some(capacity) {
                self.spare += capacity + BLOCK_COST;
                self.free.entry(capacity).or_default().push(block);
            } else {
                self.source.give(block);
            }
        }
    }

    /// Lets the whole block of `piece` leave the proc, as the bytes of a
    /// packet it sends: the proc's charge shrinks by the block's cost.
    /// Handed back when `piece` is not the only piece of its whole block.
    pub fn part_with(&mut self, room: &mut Room<'_>, piece: Piece) -> Result<Box<[u8]>, Piece> {
        let whole = match self.slot(&piece) {
            Some(Slot::Out { block, pieces: 1 }) => {
                piece.start == 0 && piece.len() == self.source.len(block)
            }
            _ => false,
        };
        if !whole {
            return Err(piece);
        }
        let block = self
            .let_go(&piece)
            .expect("the sole piece of a block frees it");
        self.out -= self.source.len(&block) + BLOCK_COST;
        self.settle(room);
        Ok(self.source.part_with(block))
    }

    /// Gives the free blocks back to the source, and their bytes to the
    /// budget.
    pub fn shrink(&mut self, room: &mut Room<'_>) {
        self.spare_to_source();
        self.settle(room);
    }

    /// Ends it, giving the whole charge back.
    pub fn retire(mut self, room: &mut Room<'_>) {
        if let Some(charge) = self.charge.take() {
            room.release(charge);
        }
    }

    /// A new block of `capacity` bytes from the source. If the source has
    /// none, the free blocks go back to it first, since a fixed region may
    /// have the room in them.
    fn made(&mut self, capacity: usize) -> Option<S::Block> {
        self.source.take(capacity).or_else(|| {
            self.spare_to_source();
            self.source.take(capacity)
        })
    }

    /// Gives every free block back to the source. The charge still counts
    /// them until [`settle`](Self::settle).
    fn spare_to_source(&mut self) {
        for block in std::mem::take(&mut self.free).into_values().flatten() {
            self.source.give(block);
        }
        self.spare = 0;
    }

    /// Grows the charge by `more` bytes.
    fn pay(&mut self, room: &mut Room<'_>, more: usize) -> Result<(), Refused> {
        let refused = Refused { need: more };
        match &mut self.charge {
            Some(charge) => {
                let bytes = charge.bytes().checked_add(more).ok_or(refused)?;
                if room.resize(charge, bytes) {
                    Ok(())
                } else {
                    Err(refused)
                }
            }
            None => {
                self.charge = Some(room.charge(more).ok_or(refused)?);
                Ok(())
            }
        }
    }

    /// Brings the charge down to what the blocks cost now.
    fn settle(&mut self, room: &mut Room<'_>) {
        let bytes = self.charged();
        match self.charge.take() {
            Some(charge) if bytes == 0 => room.release(charge),
            Some(mut charge) => {
                let shrunk = room.resize(&mut charge, bytes);
                debug_assert!(shrunk, "a charge on the proc's own node shrinks");
                self.charge = Some(charge);
            }
            None => {}
        }
    }

    /// Puts `block` in the table and gives its first piece, `end` bytes.
    fn place(&mut self, block: S::Block, end: u32) -> Piece {
        let block = Slot::Out { block, pieces: 1 };
        let slot = match self.vacant.pop() {
            Some(slot) => {
                self.slots[slot as usize] = block;
                slot
            }
            None => {
                self.slots.push(block);
                self.generations.push(0);
                (self.slots.len() - 1) as u32
            }
        };
        Piece {
            slot,
            generation: self.generations[slot as usize],
            start: 0,
            end,
        }
    }

    fn slot(&self, piece: &Piece) -> Option<&Slot<S::Block>> {
        let at = piece.slot as usize;
        match self.slots.get(at) {
            Some(slot @ Slot::Out { .. }) if self.generations[at] == piece.generation => Some(slot),
            _ => None,
        }
    }

    fn slot_mut(&mut self, piece: &Piece) -> Option<&mut Slot<S::Block>> {
        let at = piece.slot as usize;
        match self.slots.get_mut(at) {
            Some(slot @ Slot::Out { .. }) if self.generations[at] == piece.generation => Some(slot),
            _ => None,
        }
    }

    /// Counts one piece of `piece`'s block back, and takes the block out
    /// of the table if that was its last.
    fn let_go(&mut self, piece: &Piece) -> Option<S::Block> {
        let at = piece.slot as usize;
        match self.slot_mut(piece)? {
            Slot::Out { pieces, .. } if *pieces > 1 => {
                *pieces -= 1;
                None
            }
            slot => {
                let Slot::Out { block, .. } = std::mem::replace(slot, Slot::Vacant) else {
                    unreachable!("a piece names only a place that holds a block")
                };
                // A place whose count of blocks is used up is not used
                // again, so a piece never names a later block.
                if let Some(next) = self.generations[at].checked_add(1) {
                    self.generations[at] = next;
                    self.vacant.push(piece.slot);
                }
                Some(block)
            }
        }
    }
}

/// A fork holds the same blocks with the same bytes, in a source of its
/// own, and the fork of each piece names the same bytes there.
impl<S: Source> Fork for Blocks<S> {
    fn fork(&self) -> Blocks<S> {
        Blocks {
            source: self.source.fork(),
            charge: self.charge.as_ref().map(Fork::fork),
            slots: self.slots.clone(),
            generations: self.generations.clone(),
            vacant: self.vacant.clone(),
            free: self.free.clone(),
            out: self.out,
            spare: self.spare,
        }
    }
}

#[cfg(test)]
mod tests;
