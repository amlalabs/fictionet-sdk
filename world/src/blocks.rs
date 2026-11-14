//! [`Blocks`]: the memory of one proc, as a state machine.
//!
//! A proc that keeps bytes owns one `Blocks`, as a field, and every block
//! of bytes the proc keeps comes from it and goes back to it. It is the
//! only thing in the proc that allocates and frees, and the only thing
//! that changes the proc's charge in the world's budget tree. So what the
//! proc holds is always paid for, and the proof of it is one line: the
//! charge stands for exactly the blocks the `Blocks` holds, handed out or
//! free.
//!
//! Its inputs are few. [`take`](Blocks::take) asks for a block of some
//! length, and gives a [`Piece`] of one or refuses, saying how many bytes
//! it had no room for; the refusal has already told the world the proc
//! waits for that room, so the proc returns `Pending` and asks again when
//! it is stepped. [`give`](Blocks::give) takes a piece back, and its block
//! becomes free once no piece of it is out. [`shrink`](Blocks::shrink)
//! frees the free blocks and gives their bytes back to the budget.
//! [`adopt`](Blocks::adopt) takes in bytes that arrived with their charge,
//! as a packet read with [`Env::recv_paid`](crate::world::Env::recv_paid)
//! does, and [`part_with`](Blocks::part_with) lets a block leave, as the
//! bytes of a packet the proc sends: those two are the only ways payment
//! for bytes crosses from one proc to another, and both are a packet
//! crossing a link.
//!
//! A layer inside the proc never allocates. It asks the proc's `Blocks`
//! for a block before it keeps bytes, and a limit of its own, such as the
//! most bytes one stream may hold, is a counter it checks before it asks.
//!
//! A `Blocks` is plain data: it has no `Drop`, shares nothing and holds no
//! pointer into itself, so it forks with its proc. A proc that ends gives
//! everything back with [`retire`](Blocks::retire), or is retired by the
//! world, which gives back what its node held.

use std::collections::BTreeMap;
use std::ops::Range;

use fictionet_buf::Fork;

use crate::world::{Charge, Room};

/// The smallest block. A block for a few bytes and a block for a header
/// are then the same size, and one can be used again for the other.
const SMALLEST: usize = 64;

/// What a block costs beside its bytes: its place in the table.
pub const BLOCK_COST: usize = size_of::<Slot>();

/// What one block is charged: its capacity and its place in the table.
/// `None` past what a count can hold, which no budget has room for.
fn cost(capacity: usize) -> Option<usize> {
    capacity.checked_add(BLOCK_COST)
}

/// The capacity of the block a request for `len` bytes is given: the next
/// power of two, so that blocks given back fit later requests of about
/// the same size. `None` past the largest power of two.
fn class(len: usize) -> Option<usize> {
    len.max(SMALLEST).checked_next_power_of_two()
}

/// One place in the table.
enum Slot {
    /// A block with pieces out.
    Out {
        bytes: Box<[u8]>,
        /// How many pieces of it are out. At least one.
        pieces: u32,
    },
    /// No block. The place is used again.
    Vacant,
}

/// A run of bytes in one block of a [`Blocks`]: what a layer keeps in
/// place of the bytes themselves. It is read through the `Blocks` it came
/// from, and goes back with [`Blocks::give`]. It is not `Clone`: a second
/// piece of the same block is made with [`Blocks::share`] or
/// [`Blocks::split`], so the `Blocks` knows of every piece.
#[must_use = "a piece is given back with Blocks::give, not dropped"]
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Piece {
    /// Its block's place in the table.
    slot: u32,
    /// Which block in that place: a place is used again, and a piece of
    /// the block that was there before names nothing.
    generation: u32,
    start: u32,
    end: u32,
}

impl Piece {
    /// How many bytes it is.
    pub fn len(&self) -> usize {
        (self.end - self.start) as usize
    }

    /// Whether it is no bytes.
    pub fn is_empty(&self) -> bool {
        self.start == self.end
    }
}

/// A piece forks as itself: it names a place in its proc's `Blocks`,
/// which forks with the same places.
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

/// Why a [`Blocks`] gave no block: the budget had no room for `need` more
/// bytes. The world has been told the proc waits for that room.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    /// The bytes there was no room for.
    pub need: usize,
}

/// The memory of one proc. See the [module](self).
#[derive(Default)]
pub struct Blocks {
    /// The proc's one charge, for every block here, out or free: `None`
    /// while there is none.
    charge: Option<Charge>,
    /// The table of blocks.
    slots: Vec<Slot>,
    /// Each place's generation: how many blocks have left it.
    generations: Vec<u32>,
    /// The vacant places, last vacated first.
    vacant: Vec<u32>,
    /// The free blocks, by capacity.
    free: BTreeMap<usize, Vec<Box<[u8]>>>,
    /// What the blocks with pieces out cost.
    out: usize,
    /// What the free blocks cost.
    spare: usize,
}

impl Blocks {
    /// A `Blocks` that holds nothing and is charged nothing.
    pub fn new() -> Blocks {
        Blocks::default()
    }

    /// The bytes the proc is charged for its blocks: what the blocks with
    /// pieces out cost, and what the free ones cost.
    pub fn charged(&self) -> usize {
        self.out + self.spare
    }

    /// What the blocks with pieces out cost.
    pub fn out(&self) -> usize {
        self.out
    }

    /// What the free blocks cost: what [`shrink`](Self::shrink) gives
    /// back.
    pub fn spare(&self) -> usize {
        self.spare
    }

    /// A piece of `len` zero bytes, in a block of its own. A free block of
    /// the right size is used again. Otherwise the charge grows by what a
    /// new block costs, and the block is allocated only once the charge is
    /// in. Refused, with nothing changed, when the budget has no room for
    /// it: the proc then waits for that room.
    pub fn take(&mut self, room: &mut Room<'_>, len: usize) -> Result<Piece, Refused> {
        let end = u32::try_from(len).map_err(|_| Refused { need: len })?;
        let capacity = class(len).ok_or(Refused { need: len })?;
        let price = cost(capacity).ok_or(Refused { need: len })?;
        let mut bytes = match self.free.get_mut(&capacity) {
            Some(blocks) => {
                let bytes = blocks
                    .pop()
                    .expect("a capacity is listed while it has a block");
                if blocks.is_empty() {
                    self.free.remove(&capacity);
                }
                self.spare -= price;
                bytes
            }
            None => {
                self.pay(room, price)?;
                vec![0; capacity].into_boxed_slice()
            }
        };
        bytes[..len].fill(0);
        self.out += price;
        Ok(self.place(bytes, end))
    }

    /// A piece that holds a copy of `bytes`, as [`take`](Self::take) makes
    /// one.
    pub fn copy_of(&mut self, room: &mut Room<'_>, bytes: &[u8]) -> Result<Piece, Refused> {
        let mut piece = self.take(room, bytes.len())?;
        self.bytes_mut(&mut piece)
            .expect("a piece just taken is its block's only one")
            .copy_from_slice(bytes);
        Ok(piece)
    }

    /// Takes in `bytes`, which arrived with `paid`, a charge on this
    /// proc's node for them: a packet's bytes, read with its charge
    /// ([`Env::recv_paid`](crate::world::Env::recv_paid)). The bytes become
    /// a block here, whole, and `paid` becomes part of the proc's one
    /// charge, which then stands for the block's cost as for any other.
    ///
    /// Refused, with both handed back as they were, when `paid` is less
    /// than the block costs and the budget has no room for the rest, or
    /// when `bytes` is longer than a piece can be: the proc waits for
    /// that room, or drops the packet and gives `paid` back.
    pub fn adopt(
        &mut self,
        room: &mut Room<'_>,
        bytes: Box<[u8]>,
        mut paid: Charge,
    ) -> Result<Piece, (Box<[u8]>, Charge)> {
        let (Ok(end), Some(price)) = (u32::try_from(bytes.len()), cost(bytes.len())) else {
            return Err((bytes, paid));
        };
        // `paid` must cover what the block costs before it joins the
        // proc's charge, so a refusal leaves both as they were.
        if paid.bytes() < price && !room.resize(&mut paid, price) {
            return Err((bytes, paid));
        }
        match &mut self.charge {
            None => self.charge = Some(paid),
            Some(charge) => {
                if let Err(paid) = room.absorb(charge, paid) {
                    return Err((bytes, paid));
                }
            }
        }
        // `paid` may have been more than the block costs: what is over
        // goes back.
        self.out += price;
        self.settle(room, self.charged());
        Ok(self.place(bytes, end))
    }

    /// Another piece of `piece`'s block: the bytes of `piece` in `range`,
    /// counted from the start of `piece`. `None` if `range` is not within
    /// `piece`, or `piece` is of no block here.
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

    /// Cuts `piece` in two at `at` bytes: `piece` keeps the bytes before
    /// it, and the piece returned is the rest. `None`, with `piece` whole,
    /// if `at` is past its end or it is of no block here.
    pub fn split(&mut self, piece: &mut Piece, at: usize) -> Option<Piece> {
        let rest = self.share(piece, at..piece.len())?;
        piece.end = piece.start + at as u32;
        Some(rest)
    }

    /// The bytes of `piece`. None, as an empty run, if it is of no block
    /// here.
    pub fn bytes(&self, piece: &Piece) -> &[u8] {
        match self.slot(piece) {
            Some(Slot::Out { bytes, .. }) => &bytes[piece.start as usize..piece.end as usize],
            _ => &[],
        }
    }

    /// The bytes of `piece`, to write, if it is its block's only piece:
    /// bytes another piece also reads are not written under it.
    pub fn bytes_mut(&mut self, piece: &mut Piece) -> Option<&mut [u8]> {
        let (start, end) = (piece.start as usize, piece.end as usize);
        match self.slot_mut(piece) {
            Some(Slot::Out { bytes, pieces: 1 }) => Some(&mut bytes[start..end]),
            _ => None,
        }
    }

    /// Takes `piece` back. Once no piece of its block is out, the block is
    /// free: kept, and still charged, for the next [`take`](Self::take)
    /// of its size, until [`shrink`](Self::shrink). The charge does not
    /// change, so giving a piece back never waits.
    pub fn give(&mut self, piece: Piece) {
        if let Some(bytes) = self.let_go(&piece) {
            let capacity = bytes.len();
            self.out -= capacity + BLOCK_COST;
            // Bytes taken in whole are whatever size they came in, and a
            // later request is given a block of its class only. A block
            // of no class is of no use to one, so it is freed now.
            if class(capacity) == Some(capacity) {
                self.spare += capacity + BLOCK_COST;
                self.free.entry(capacity).or_default().push(bytes);
            }
        }
    }

    /// Lets the block of `piece` leave the proc, whole: its bytes are
    /// handed over, and the proc's charge shrinks by what the block cost.
    /// It is how bytes go into a packet the proc sends, whose link counts
    /// them from then on. Only a block's sole piece that covers the whole
    /// block parts with it: any other is handed back.
    pub fn part_with(&mut self, room: &mut Room<'_>, piece: Piece) -> Result<Box<[u8]>, Piece> {
        let whole = match self.slot(&piece) {
            Some(Slot::Out { bytes, pieces: 1 }) => piece.start == 0 && piece.len() == bytes.len(),
            _ => false,
        };
        if !whole {
            return Err(piece);
        }
        let bytes = self
            .let_go(&piece)
            .expect("the sole piece of a block frees it");
        self.out -= bytes.len() + BLOCK_COST;
        self.settle(room, self.charged());
        Ok(bytes)
    }

    /// Frees every free block, and gives their bytes back to the budget.
    pub fn shrink(&mut self, room: &mut Room<'_>) {
        self.free.clear();
        self.spare = 0;
        self.settle(room, self.charged());
    }

    /// Ends the `Blocks`: every block is freed, whoever holds pieces of
    /// it, and the charge is given back. What a proc does with its
    /// `Blocks` when it is done or cancelled.
    pub fn retire(mut self, room: &mut Room<'_>) {
        if let Some(charge) = self.charge.take() {
            room.release(charge);
        }
    }

    /// Grows the charge by `more` bytes, or refuses, with the wait for
    /// that room declared.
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

    /// Brings the charge down to `bytes`, which it is at least: giving
    /// bytes back is never refused.
    fn settle(&mut self, room: &mut Room<'_>, bytes: usize) {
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

    /// Puts `bytes` in a place of the table, with one piece out: all of
    /// it up to `end`.
    fn place(&mut self, bytes: Box<[u8]>, end: u32) -> Piece {
        let block = Slot::Out { bytes, pieces: 1 };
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

    /// The place `piece` names, if its block is still there.
    fn slot(&self, piece: &Piece) -> Option<&Slot> {
        let at = piece.slot as usize;
        match self.slots.get(at) {
            Some(slot @ Slot::Out { .. }) if self.generations[at] == piece.generation => Some(slot),
            _ => None,
        }
    }

    /// The place `piece` names, to change, if its block is still there.
    fn slot_mut(&mut self, piece: &Piece) -> Option<&mut Slot> {
        let at = piece.slot as usize;
        match self.slots.get_mut(at) {
            Some(slot @ Slot::Out { .. }) if self.generations[at] == piece.generation => Some(slot),
            _ => None,
        }
    }

    /// Counts `piece` as no longer out. Gives its block's bytes, with the
    /// block's place vacated, if it was the last piece.
    fn let_go(&mut self, piece: &Piece) -> Option<Box<[u8]>> {
        let at = piece.slot as usize;
        match self.slot_mut(piece)? {
            Slot::Out { pieces, .. } if *pieces > 1 => {
                *pieces -= 1;
                None
            }
            slot => {
                let Slot::Out { bytes, .. } = std::mem::replace(slot, Slot::Vacant) else {
                    unreachable!("a piece names only a place that holds a block")
                };
                // A place whose generations have run out is not used
                // again, so no piece ever names a later block.
                if let Some(next) = self.generations[at].checked_add(1) {
                    self.generations[at] = next;
                    self.vacant.push(piece.slot);
                }
                Some(bytes)
            }
        }
    }
}

/// A fork copies every block, and its charge names the same bytes in the
/// fork's budget tree, which forks with its counts.
impl Fork for Blocks {
    fn fork(&self) -> Blocks {
        Blocks {
            charge: self.charge.as_ref().map(Fork::fork),
            slots: self
                .slots
                .iter()
                .map(|slot| match slot {
                    Slot::Out { bytes, pieces } => Slot::Out {
                        bytes: bytes.clone(),
                        pieces: *pieces,
                    },
                    Slot::Vacant => Slot::Vacant,
                })
                .collect(),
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
