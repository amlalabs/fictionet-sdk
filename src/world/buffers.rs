//! The buffer table: the blocks of memory a world keeps bytes in, each
//! paid for by exactly one payer, and the calls on a proc's [`Room`] that
//! keep, admit, split and let go of pieces of them.
//!
//! # Who pays
//!
//! Bytes a world keeps sit in a block, and the world's table has one
//! buffer for each block it keeps. A buffer has one payer at every
//! moment: a budget node, which holds a charge for the block's whole
//! capacity, or a [receive window](Room::window), whose one charge pays
//! for every buffer in it. What a proc holds of a buffer is a [`Kept`]
//! piece. The table counts each buffer's pieces, and the buffer is freed,
//! and its payer given the bytes back, when the last piece is
//! [let go](Room::let_go).
//!
//! Code that only reads takes a [`Bytes`] view ([`Kept::bytes`]), which
//! pays for nothing and is cloned and dropped freely.
//!
//! # Admission before allocation
//!
//! Every call that makes a block charges for it first and allocates only
//! once the charge is in: [`block`](Room::block),
//! [`copy_of`](Room::copy_of), [`take`](Room::take) and the copy an
//! [`admit`](Room::admit) makes. A charge that does not fit allocates
//! nothing and declares a wait for room, as [`Room::charge`] does.
//!
//! # When payment moves
//!
//! Payment moves only at [`admit`](Room::admit) and
//! [`admit_in`](Room::admit_in), which can refuse. The new payer is
//! charged before the old one is given anything back. A proc that takes a
//! piece from another proc to keep admits it:
//!
//! - Its node pays for the buffer already: nothing moves.
//! - The piece is the buffer's only one: its node is charged the block's
//!   capacity, and then the old payer is given it back.
//! - Other pieces share the buffer: the bytes are copied into a block of
//!   their own length, charged before it is made, and the piece of the
//!   old buffer is let go. The other pieces keep the old buffer and its
//!   payer.
//!
//! A bare [`Charge`] that passes from one proc to another moves the same
//! way, with [`admit_charge`](Room::admit_charge).
//!
//! Letting a piece go never moves payment, so a buffer is never held
//! across two budgets with one of them paying for the other: a holder
//! that keeps a piece it did not admit holds bytes its own node does not
//! pay for, and the audit of a world finds it.
//!
//! # Retiring
//!
//! Retiring a budget node, as a proc's retirement does for its own, gives
//! back what the node held and takes the buffers it paid for, its windows
//! and its pools out of the table. A piece of a buffer that is gone names
//! nothing: letting it go does nothing, and admitting it pays for its
//! block afresh. Credit such a buffer owed a window returns then. So a
//! proc that ends in the middle of anything leaks nothing, and no
//! teardown walks its buffers.
//!
//! # Windows and credit
//!
//! A [window](Room::window) is bytes a receiver paid for before it told
//! its peer it may send them. Bytes that arrive are copied into the
//! window ([`copy_in`](Room::copy_in)) with nothing charged, and refused
//! past what the window has left. A buffer made in a window owes the
//! window its bytes as credit, wherever its payment moves after: when its
//! last piece is let go, the credit is the window's again, and the
//! window's owner is rung to [take](Room::credit) it and tell the peer.
//! Credit returns once, at the last release, and not when payment moves.
//!
//! # Pools
//!
//! A [pool](Room::pool) keeps blocks of one size to hand out again. A
//! block taken from it is paid for by the taker's node, and by whoever
//! admits it after. When its last piece is let go it goes back to the
//! pool, whose node is charged for it before the last payer is given
//! anything back; if the pool's node has no room, the pool is full, or
//! another view of the block exists, the block is freed instead. So a
//! pool is a cache and never a limit, and a pooled block is paid for by
//! exactly one node at every moment.

use std::sync::Arc;

use fictionet_buf::{Arena, BufferId, Bytes, Fork, Id, Kept, Seq};

use super::basis::Lives;
use super::core::Core;
use super::env::Room;
use super::{Basis, BudgetId, Charge, Misstep, ProcId, Rebase};

#[cfg(all(verus_keep_ghost, verus_world))]
use vstd::prelude::*;

/// Buffers a Kani harness keeps: two, one a copy of the other's piece.
const BUFFERS: usize = 2;
/// Windows a Kani harness opens.
const WINDOWS: usize = 1;
/// Pools a Kani harness makes.
const POOLS: usize = 1;
/// Blocks a pool of a Kani harness keeps.
const IDLE: usize = 1;

/// A receive window in a world's buffer table ([`Room::window`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct WindowId(Id<Window>);

/// A pool of blocks in a world's buffer table ([`Room::pool`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct PoolId(Id<Pool>);

/// What pays for a buffer.
#[derive(Fork, PartialEq, Eq, Hash)]
enum Payer {
    /// A budget node, by this charge for the block's capacity.
    Node(Charge),
    /// A window, out of the bytes its one charge paid for.
    Window(WindowId),
}

/// Credit a buffer owes a window: returned when its last piece is let go.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
struct Credit {
    window: WindowId,
    bytes: usize,
}

/// One block of memory a world pays for.
#[derive(Fork, PartialEq, Eq, Hash)]
struct Buffer {
    payer: Payer,
    /// The bytes of the block: what its payer pays.
    capacity: usize,
    /// The pieces of it held in this world.
    pieces: u32,
    credit: Option<Credit>,
    /// The pool the block goes back to, while that pool is there.
    pool: Option<PoolId>,
}

/// A receive window: bytes its owner paid for ahead of the buffers made
/// in it.
#[derive(Fork, PartialEq, Eq, Hash)]
struct Window {
    /// Pays for every buffer in the window.
    paid: Charge,
    /// The proc rung when credit returns.
    owner: ProcId,
    /// The bytes of the buffers the window pays for now.
    used: usize,
    /// Credit returned that the owner has not taken.
    returned: usize,
    /// Whether its owner closed it: it goes once it pays for nothing.
    closed: bool,
}

/// A block a pool keeps, with the charge on the pool's node that pays for
/// it while it is there.
struct Idle {
    block: Arc<[u8]>,
    paid: Charge,
}

/// A fork shares the block: a pool hands out only a block no other view
/// is of, and makes a new one otherwise.
impl Fork for Idle {
    fn fork(&self) -> Idle {
        Idle {
            block: self.block.clone(),
            paid: self.paid.fork(),
        }
    }
}

/// What a kept block holds is not part of the world's state: only that
/// it is kept, and what pays for it.
impl PartialEq for Idle {
    fn eq(&self, other: &Idle) -> bool {
        self.paid == other.paid
    }
}

impl Eq for Idle {}

impl std::hash::Hash for Idle {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.paid.hash(state);
    }
}

/// Blocks of one size, kept to hand out again.
#[derive(Fork, PartialEq, Eq, Hash)]
struct Pool {
    /// The node that pays for the blocks kept here.
    node: BudgetId,
    /// The bytes of each block.
    slot: usize,
    /// The most blocks kept.
    most: usize,
    idle: Seq<Idle, IDLE>,
}

/// Every buffer, window and pool of a world: plain data beside the budget
/// tree, which forks with it.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(
    all(verus_keep_ghost, verus_world),
    verus_verify,
    verifier::external_body
)]
pub(super) struct Buffers {
    buffers: Arena<Buffer, BUFFERS>,
    windows: Arena<Window, WINDOWS>,
    pools: Arena<Pool, POOLS>,
}

/// A buffer, as the table keeps it: for a check that reads a world from
/// outside it ([`View::buffers`](super::View::buffers)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BufferView {
    /// The buffer.
    pub id: BufferId,
    /// The node that pays for it, or `None` for one a window pays for.
    pub node: Option<BudgetId>,
    /// The window that pays for it, or `None` for one a node pays for.
    pub window: Option<WindowId>,
    /// The bytes of its block.
    pub capacity: usize,
    /// The pieces of it held in the world.
    pub pieces: u32,
    /// The credit it owes a window, with the window.
    pub credit: Option<(WindowId, usize)>,
}

/// A window, as the table keeps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindowView {
    /// The window.
    pub id: WindowId,
    /// The node its charge counts against.
    pub node: BudgetId,
    /// The bytes it paid for.
    pub size: usize,
    /// The bytes of the buffers it pays for now.
    pub used: usize,
    /// Credit returned that its owner has not taken.
    pub returned: usize,
}

/// A pool, as the table keeps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolView {
    /// The pool.
    pub id: PoolId,
    /// The node that pays for the blocks it keeps.
    pub node: BudgetId,
    /// The bytes of each block.
    pub slot: usize,
    /// The blocks it keeps now.
    pub idle: usize,
    /// The bytes its node is charged for them.
    pub paid: usize,
}

// Verus reads the table as an opaque value: the core's contracts say only
// that calls which do not touch it leave it as it was.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl Buffers {
    /// A table of nothing.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external_body)]
    pub(super) fn new() -> Buffers {
        Buffers {
            buffers: Arena::new(),
            windows: Arena::new(),
            pools: Arena::new(),
        }
    }
}

impl Buffers {
    /// Whether the table holds nothing: what the end of a run checks,
    /// beside every node at zero.
    pub(super) fn is_empty(&self) -> bool {
        self.buffers.is_empty() && self.windows.is_empty() && self.pools.is_empty()
    }

    /// The slots of the three arenas, for a [`Basis`].
    pub(super) fn lives(&self) -> [Lives; 3] {
        [
            Lives::of(self.buffers.iter().map(|(id, _)| id)),
            Lives::of(self.windows.iter().map(|(id, _)| id)),
            Lives::of(self.pools.iter().map(|(id, _)| id)),
        ]
    }

    /// Reads every id in the table by `basis`.
    pub(super) fn rebase(&mut self, basis: &mut Basis) {
        let ids: Vec<Id<Buffer>> = self.buffers.iter().map(|(id, _)| id).collect();
        for id in ids {
            let buffer = self.buffers.get_mut(id).expect("listed above");
            match &mut buffer.payer {
                Payer::Node(charge) => charge.rebase(basis),
                Payer::Window(window) => window.rebase(basis),
            }
            if let Some(credit) = &mut buffer.credit {
                credit.window.rebase(basis);
            }
            if let Some(pool) = &mut buffer.pool {
                pool.rebase(basis);
            }
        }
        let ids: Vec<Id<Window>> = self.windows.iter().map(|(id, _)| id).collect();
        for id in ids {
            let window = self.windows.get_mut(id).expect("listed above");
            window.paid.rebase(basis);
            basis.proc(&mut window.owner);
        }
        let ids: Vec<Id<Pool>> = self.pools.iter().map(|(id, _)| id).collect();
        for id in ids {
            let pool = self.pools.get_mut(id).expect("listed above");
            basis.budget(&mut pool.node);
            for at in 0..pool.idle.len() {
                pool.idle
                    .get_mut(at)
                    .expect("within the length")
                    .paid
                    .rebase(basis);
            }
        }
    }

    /// Sets the generations of the three arenas to zero, once every id
    /// into them has been read by a [`Basis`].
    pub(super) fn renumber(&mut self) {
        self.buffers.renumber();
        self.windows.renumber();
        self.pools.renumber();
    }

    /// The buffers, for a [`View`](super::View).
    pub(super) fn buffer_views(&self) -> impl Iterator<Item = BufferView> + '_ {
        self.buffers.iter().map(|(id, buffer)| {
            let (node, window) = match &buffer.payer {
                Payer::Node(charge) => (Some(charge.node()), None),
                Payer::Window(window) => (None, Some(*window)),
            };
            BufferView {
                id: id.cast(),
                node,
                window,
                capacity: buffer.capacity,
                pieces: buffer.pieces,
                credit: buffer.credit.map(|credit| (credit.window, credit.bytes)),
            }
        })
    }

    /// The windows, for a [`View`](super::View).
    pub(super) fn window_views(&self) -> impl Iterator<Item = WindowView> + '_ {
        self.windows.iter().map(|(id, window)| WindowView {
            id: WindowId(id),
            node: window.paid.node(),
            size: window.paid.bytes(),
            used: window.used,
            returned: window.returned,
        })
    }

    /// The pools, for a [`View`](super::View).
    pub(super) fn pool_views(&self) -> impl Iterator<Item = PoolView> + '_ {
        self.pools.iter().map(|(id, pool)| PoolView {
            id: PoolId(id),
            node: pool.node,
            slot: pool.slot,
            idle: pool.idle.len(),
            paid: pool.idle.iter().map(|idle| idle.paid.bytes()).sum(),
        })
    }
}

impl Rebase for WindowId {
    fn rebase(&mut self, basis: &mut Basis) {
        basis.window(&mut self.0);
    }
}

impl Rebase for PoolId {
    fn rebase(&mut self, basis: &mut Basis) {
        basis.pool(&mut self.0);
    }
}

/// A piece names its buffer. Its bytes are not ids.
impl Rebase for Kept {
    fn rebase(&mut self, basis: &mut Basis) {
        let (bytes, mut buffer) = std::mem::replace(self, unkept()).into_parts();
        let mut id: Id<Buffer> = buffer.cast();
        basis.buffer(&mut id);
        buffer = id.cast();
        *self = Kept::from_parts(bytes, buffer);
    }
}

/// A piece of nothing, to stand where a piece is taken out for a moment.
fn unkept() -> Kept {
    Kept::from_parts(Bytes::new(Vec::new()), Id::detached())
}

impl Basis {
    /// Renumbers a buffer's id.
    fn buffer(&mut self, id: &mut Id<Buffer>) {
        *id = self.relabel_buffer(0, *id);
    }

    /// Renumbers a window's id.
    fn window(&mut self, id: &mut Id<Window>) {
        *id = self.relabel_buffer(1, *id);
    }

    /// Renumbers a pool's id.
    fn pool(&mut self, id: &mut Id<Pool>) {
        *id = self.relabel_buffer(2, *id);
    }
}

impl Core {
    /// Takes out of the table what nodes that have retired paid for:
    /// their windows with the buffers in them, their buffers, and their
    /// pools with the blocks they kept. Retiring the nodes gave the bytes
    /// back already. Credit a buffer that goes owed a window that is
    /// still there returns to it, as at the buffer's last release.
    pub(super) fn retire_buffers(&mut self) {
        let mut windows: Vec<Id<Window>> = Vec::new();
        for (id, window) in self.buffers.windows.iter() {
            if !self.budgets.contains(window.paid.node()) {
                windows.push(id);
            }
        }
        for id in windows {
            self.buffers.windows.remove(id);
        }
        let mut buffers: Vec<Id<Buffer>> = Vec::new();
        for (id, buffer) in self.buffers.buffers.iter() {
            let paid = match &buffer.payer {
                Payer::Node(charge) => self.budgets.contains(charge.node()),
                Payer::Window(window) => self.buffers.windows.get(window.0).is_some(),
            };
            if !paid {
                buffers.push(id);
            }
        }
        for id in buffers {
            let buffer = self.buffers.buffers.remove(id).expect("listed above");
            if let Some(credit) = buffer.credit {
                self.return_credit(credit);
            }
        }
        let mut pools: Vec<Id<Pool>> = Vec::new();
        for (id, pool) in self.buffers.pools.iter() {
            if !self.budgets.contains(pool.node) {
                pools.push(id);
            }
        }
        for id in pools {
            self.buffers.pools.remove(id);
        }
    }

    /// Gives `payer` back the `capacity` bytes it paid for a buffer: the
    /// bytes are gone, or another payer has paid for them.
    fn unpay(&mut self, payer: Payer, capacity: usize) {
        match payer {
            Payer::Node(charge) => self.give_back(charge),
            Payer::Window(id) => self.leave_window(id, capacity),
        }
    }

    /// Returns `credit` to its window, if the window is there, and rings
    /// the window's owner to take it.
    fn return_credit(&mut self, credit: Credit) {
        if let Some(window) = self.buffers.windows.get_mut(credit.window.0) {
            window.returned += credit.bytes;
            let owner = window.owner;
            self.ready(owner);
        }
    }

    /// Gives back a charge the table held, if its node is still there.
    fn give_back(&mut self, charge: Charge) {
        if self.budgets.holds_charge(&charge) {
            self.release(charge);
        }
    }

    /// The window `id` pays for `capacity` bytes fewer. A closed window
    /// that now pays for nothing goes, and its charge is given back.
    fn leave_window(&mut self, id: WindowId, capacity: usize) {
        let Some(window) = self.buffers.windows.get_mut(id.0) else {
            return;
        };
        window.used -= capacity;
        if window.closed && window.used == 0 {
            let window = self.buffers.windows.remove(id.0).expect("found above");
            self.give_back(window.paid);
        }
    }

    /// A charge of `bytes` to `node` for the table itself, with no proc
    /// that waits: `None` if the bytes do not fit, by the rule for room.
    fn pay_from(&mut self, node: BudgetId, bytes: usize) -> Option<Charge> {
        if self.budgets.charges_full()
            || !self.budgets.contains(node)
            || !self.budgets.admits(None, node, bytes)
        {
            return None;
        }
        self.budgets.charge(node, bytes)
    }

    /// One piece of `buffer` fewer. At the last, the buffer goes: its
    /// block back to its pool if the pool takes it, and freed if not, and
    /// then its payer is given the bytes back and its credit returns.
    fn drop_piece(&mut self, bytes: Bytes, buffer: BufferId) {
        let id: Id<Buffer> = buffer.cast();
        let Some(entry) = self.buffers.buffers.get_mut(id) else {
            return;
        };
        if entry.pieces > 1 {
            entry.pieces -= 1;
            return;
        }
        let entry = self.buffers.buffers.remove(id).expect("found above");
        // The pool pays for a block it keeps before the last payer is
        // given anything back, and a block that is freed is freed before,
        // so the bytes are paid for at every moment they exist.
        let payer = match entry.pool {
            Some(pool) => self.recycle(pool, bytes, entry.payer),
            None => {
                drop(bytes);
                Some(entry.payer)
            }
        };
        if let Some(payer) = payer {
            self.unpay(payer, entry.capacity);
        }
        if let Some(credit) = entry.credit {
            self.return_credit(credit);
        }
    }

    /// Hands the block of `bytes`, which `payer` paid for, back to
    /// `pool`, if the pool is there, has a place, and no other view of
    /// the block exists. A block the pool's own node paid for stays paid
    /// for by the same charge, and nothing moves. For another, the pool's
    /// node is charged first. The block is freed if the pool does not
    /// take it or its node has no room. Returns the payer, unless its
    /// charge now pays for the block in the pool.
    fn recycle(&mut self, pool: PoolId, bytes: Bytes, payer: Payer) -> Option<Payer> {
        let Some((node, slot)) = self
            .buffers
            .pools
            .get(pool.0)
            .filter(|pool| pool.idle.len() < pool.most)
            .map(|pool| (pool.node, pool.slot))
        else {
            return Some(payer);
        };
        let Some(block) = bytes.into_block() else {
            return Some(payer);
        };
        let (paid, payer) = match payer {
            Payer::Node(charge) if charge.node() == node && charge.bytes() == slot => {
                (charge, None)
            }
            payer => match self.pay_from(node, slot) {
                Some(paid) => (paid, Some(payer)),
                None => return Some(payer),
            },
        };
        self.buffers
            .pools
            .get_mut(pool.0)
            .expect("found above")
            .idle
            .push(Idle { block, paid });
        payer
    }
}

impl Room<'_> {
    /// A charge of `bytes` for a block the table is about to keep, as
    /// [`charge`](Self::charge): `None`, with a wait for room declared, if
    /// it does not fit.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the table holds the most buffers it can:
    /// `None`, and no wait. And as [`charge`](Self::charge).
    fn pay(&mut self, bytes: usize) -> Option<Charge> {
        if self.core().buffers.buffers.is_full() {
            self.misstep(Misstep::ArenaFull(super::Arena::Buffers));
            return None;
        }
        self.charge(bytes)
    }

    /// Puts a new buffer in the table, with one piece, which holds
    /// `bytes`.
    fn enter(&mut self, bytes: Bytes, payer: Payer, credit: Option<Credit>) -> Kept {
        let buffer = Buffer {
            payer,
            capacity: bytes.capacity(),
            pieces: 1,
            credit,
            pool: None,
        };
        let id = self.core().buffers.buffers.insert(buffer);
        Kept::from_parts(bytes, id.cast())
    }

    /// Keeps `bytes`, which no world pays for yet, such as input from
    /// outside the world: this proc's node is charged the capacity of
    /// their block, and the block is a buffer of the world from then on,
    /// with the piece returned as its one piece. `Err` with the bytes,
    /// and a wait for room declared, if the charge does not fit.
    ///
    /// Each call makes a buffer of its own. Keep a block once, and
    /// [`split`](Self::split) the piece.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the table or the charges' arena is full:
    /// `Err`, and no wait. [`Misstep::ArmingMaximum`] as
    /// [`charge`](Self::charge).
    pub fn keep(&mut self, bytes: Bytes) -> Result<Kept, Bytes> {
        match self.pay(bytes.capacity()) {
            Some(charge) => Ok(self.enter(bytes, Payer::Node(charge), None)),
            None => Err(bytes),
        }
    }

    /// A new zeroed block of `capacity` bytes, paid for by this proc's
    /// node before it is made, as an empty piece at `headroom`: bytes are
    /// written after it ([`Kept::extend_within`], [`Kept::fill`]) and
    /// before it ([`Kept::prepend`]). `None`, with nothing allocated and a
    /// wait for room declared, if the charge does not fit. `None`, with
    /// nothing declared, if `headroom` is past `capacity` or `capacity`
    /// is more than `u32::MAX`, the most a block holds.
    ///
    /// # Missteps
    ///
    /// As [`keep`](Self::keep).
    pub fn block(&mut self, headroom: usize, capacity: usize) -> Option<Kept> {
        if headroom > capacity || u32::try_from(capacity).is_err() {
            return None;
        }
        let charge = self.pay(capacity)?;
        let bytes = Bytes::block(headroom, capacity).expect("checked above");
        Some(self.enter(bytes, Payer::Node(charge), None))
    }

    /// A copy of `bytes` in a new block of exactly their length, paid for
    /// by this proc's node before it is made. `None`, with nothing
    /// allocated and a wait for room declared, if the charge does not
    /// fit, and `None` with nothing declared for more than `u32::MAX`
    /// bytes.
    ///
    /// # Missteps
    ///
    /// As [`keep`](Self::keep).
    pub fn copy_of(&mut self, bytes: &[u8]) -> Option<Kept> {
        u32::try_from(bytes.len()).ok()?;
        let charge = self.pay(bytes.len())?;
        Some(self.enter(Bytes::new(bytes), Payer::Node(charge), None))
    }

    /// Makes this proc's node pay for the bytes of `kept`: what a proc
    /// does with a piece it takes from another proc and keeps. See
    /// [the module](self#when-payment-moves) for the three cases. `Err`
    /// with the piece, unchanged, and a wait for room declared, if this
    /// proc's node has no room: nothing was copied, and the old payer
    /// still pays.
    ///
    /// A piece of a buffer that is gone, because its payer retired, is
    /// kept afresh, as [`keep`](Self::keep) keeps its bytes.
    ///
    /// # Missteps
    ///
    /// As [`keep`](Self::keep).
    pub fn admit(&mut self, kept: Kept) -> Result<Kept, Kept> {
        let (me, id) = (self.node(), kept.buffer().cast());
        let found = self.core().buffers.buffers.get(id).map(|buffer| {
            let mine = matches!(&buffer.payer, Payer::Node(charge) if charge.node() == me);
            (mine, buffer.pieces, buffer.capacity)
        });
        let Some((mine, pieces, capacity)) = found else {
            let (bytes, buffer) = kept.into_parts();
            return self
                .keep(bytes)
                .map_err(|bytes| Kept::from_parts(bytes, buffer));
        };
        if mine {
            return Ok(kept);
        }
        if pieces > 1 {
            let Some(copy) = self.copy_of(&kept) else {
                return Err(kept);
            };
            self.let_go(kept);
            return Ok(copy);
        }
        let Some(charge) = self.pay(capacity) else {
            return Err(kept);
        };
        let core = self.core();
        let buffer = core.buffers.buffers.get_mut(id).expect("found above");
        let old = std::mem::replace(&mut buffer.payer, Payer::Node(charge));
        // The buffer keeps the credit it owes: that returns at its last
        // release, not when its payment moves.
        core.unpay(old, capacity);
        Ok(kept)
    }

    /// [`admit`](Self::admit) for a bare charge, such as one for what a
    /// layer keeps beside its bytes: makes this proc's node pay for what
    /// `charge` stands for, by the same rule. What a proc does with a
    /// charge it takes from another proc, in its own step. A charge its
    /// node holds already comes back as it is. Otherwise its node is
    /// charged the same bytes first, and then the old charge is given
    /// back to its node, whichever proc's that is. `Err` with the charge,
    /// unchanged, and a wait for room declared, if this proc's node has
    /// no room: the old payer still pays. A charge whose node has retired
    /// stands for bytes nothing pays for, and is paid for afresh.
    ///
    /// # Missteps
    ///
    /// As [`charge`](Self::charge).
    pub fn admit_charge(&mut self, charge: Charge) -> Result<Charge, Charge> {
        if charge.node() == self.node() {
            return Ok(charge);
        }
        let Some(paid) = self.charge(charge.bytes()) else {
            return Err(charge);
        };
        self.core().give_back(charge);
        Ok(paid)
    }

    /// Takes the first `at` bytes of `kept` off as a piece of their own,
    /// of the same buffer: the table counts one piece more, and nothing is
    /// charged.
    ///
    /// # Panics
    ///
    /// If `at` is more than the bytes of the piece.
    pub fn split(&mut self, kept: &mut Kept, at: usize) -> Kept {
        let front = self.slice(kept, 0..at);
        kept.advance(at);
        front
    }

    /// A second piece of the buffer of `kept`, holding `range` of its
    /// bytes: the table counts one piece more, and nothing is charged.
    ///
    /// # Panics
    ///
    /// If `range` is not within the bytes of the piece.
    pub fn slice(&mut self, kept: &Kept, range: std::ops::Range<usize>) -> Kept {
        let bytes = kept.bytes().slice(range);
        if let Some(buffer) = self.core().buffers.buffers.get_mut(kept.buffer().cast()) {
            buffer.pieces = buffer
                .pieces
                .checked_add(1)
                .expect("a buffer has fewer than 2^32 pieces");
        }
        Kept::from_parts(bytes, kept.buffer())
    }

    /// Lets go of a piece. At a buffer's last piece the block is freed,
    /// or goes back to its pool, and then its payer is given the bytes
    /// back, whoever waits for that room is readied, and credit the
    /// buffer owed a window returns to it. Any proc lets go of any piece:
    /// payment does not move, so the payer pays until the last piece
    /// goes, wherever that piece is held.
    pub fn let_go(&mut self, kept: Kept) {
        let (bytes, buffer) = kept.into_parts();
        self.core().drop_piece(bytes, buffer);
    }

    /// The bytes of `kept` to write in place. If another view of the
    /// block exists, in this world or a fork of it, they are first copied
    /// into a block of their own length, paid for by this proc's node
    /// before it is made, and the piece of the old buffer is let go.
    /// `None`, with the piece unchanged and a wait for room declared, if
    /// that charge does not fit.
    ///
    /// # Missteps
    ///
    /// As [`keep`](Self::keep).
    pub fn make_mut<'k>(&mut self, kept: &'k mut Kept) -> Option<&'k mut [u8]> {
        if kept.get_mut().is_none() {
            let copy = self.copy_of(kept)?;
            self.let_go(std::mem::replace(kept, copy));
        }
        kept.get_mut()
    }

    /// Opens a receive window of `bytes`, paid for by this proc's node
    /// now, before the proc tells a peer it may send them. `None`, with a
    /// wait for room declared, if the charge does not fit. This proc is
    /// the window's owner: it is rung when credit returns.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the table holds the most windows it can,
    /// or the charges' arena is full: `None`, and no wait.
    /// [`Misstep::ArmingMaximum`] as [`charge`](Self::charge).
    pub fn window(&mut self, bytes: usize) -> Option<WindowId> {
        if self.core().buffers.windows.is_full() {
            self.misstep(Misstep::ArenaFull(super::Arena::Buffers));
            return None;
        }
        let paid = self.charge(bytes)?;
        let owner = self.me();
        let window = Window {
            paid,
            owner,
            used: 0,
            returned: 0,
            closed: false,
        };
        Some(WindowId(self.core().buffers.windows.insert(window)))
    }

    /// A copy of `bytes` in a new block of exactly their length, in
    /// `window`, which paid for it already: nothing is charged, and the
    /// buffer owes the window its bytes as credit. `None`, with nothing
    /// allocated and nothing declared, if the window has fewer bytes
    /// left, as when a peer sends more than it was told it may, or the
    /// window is closed or gone.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the table holds the most buffers it can:
    /// `None`.
    pub fn copy_in(&mut self, window: WindowId, bytes: &[u8]) -> Option<Kept> {
        self.reserve_in(window, bytes.len())?;
        let credit = Credit {
            window,
            bytes: bytes.len(),
        };
        Some(self.enter(Bytes::new(bytes), Payer::Window(window), Some(credit)))
    }

    /// Counts `bytes` more as paid for by `window`, if it is open and has
    /// them left and the table has a place for a buffer.
    fn reserve_in(&mut self, window: WindowId, bytes: usize) -> Option<()> {
        u32::try_from(bytes).ok()?;
        if self.core().buffers.buffers.is_full() {
            self.misstep(Misstep::ArenaFull(super::Arena::Buffers));
            return None;
        }
        let window = self.core().buffers.windows.get_mut(window.0)?;
        if window.closed || window.paid.bytes() - window.used < bytes {
            return None;
        }
        window.used += bytes;
        Some(())
    }

    /// Puts the bytes of `kept` in `window`, which pays for them from
    /// then on, so that what paid for them before is given them back:
    /// what a receiver does with bytes it takes into a window it lent. A
    /// buffer the window pays for already stays as it is. Otherwise the
    /// bytes are copied into a block of their own length in the window,
    /// as [`copy_in`](Self::copy_in) copies them, and the piece of the
    /// old buffer is let go, so the window pays for the bytes and no
    /// spare room. `Err` with the piece, unchanged, if the window has
    /// fewer bytes left or is closed or gone.
    ///
    /// # Missteps
    ///
    /// As [`copy_in`](Self::copy_in).
    pub fn admit_in(&mut self, window: WindowId, kept: Kept) -> Result<Kept, Kept> {
        let paid_by_it = self
            .core()
            .buffers
            .buffers
            .get(kept.buffer().cast())
            .is_some_and(|buffer| matches!(buffer.payer, Payer::Window(payer) if payer == window));
        if paid_by_it {
            return Ok(kept);
        }
        let Some(copy) = self.copy_in(window, &kept) else {
            return Err(kept);
        };
        self.let_go(kept);
        Ok(copy)
    }

    /// Takes the credit returned to `window` since the last take: the
    /// bytes of the buffers made in it whose last piece was let go. The
    /// owner tells its peer it may send that many more.
    pub fn credit(&mut self, window: WindowId) -> usize {
        match self.core().buffers.windows.get_mut(window.0) {
            Some(window) => std::mem::take(&mut window.returned),
            None => 0,
        }
    }

    /// Closes `window`: nothing more is put in it. Its charge is given
    /// back now if it pays for no buffer, and otherwise once the last
    /// buffer it pays for goes.
    pub fn close_window(&mut self, window: WindowId) {
        let core = self.core();
        let Some(entry) = core.buffers.windows.get_mut(window.0) else {
            return;
        };
        entry.closed = true;
        core.leave_window(window, 0);
    }

    /// A pool of blocks of `slot` bytes, which keeps at most `most` of
    /// them, each paid for by this proc's node while it is kept. Making a
    /// pool charges nothing.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the table holds the most pools it can: an
    /// id of no pool, from which [`take`](Self::take) makes a new block
    /// each time.
    pub fn pool(&mut self, slot: usize, most: usize) -> PoolId {
        if self.core().buffers.pools.is_full() {
            self.misstep(Misstep::ArenaFull(super::Arena::Buffers));
            return PoolId(Id::detached());
        }
        let node = self.node();
        PoolId(self.core().buffers.pools.insert(Pool {
            node,
            slot,
            most,
            idle: Seq::new(),
        }))
    }

    /// A block of `pool`'s size as an empty piece at `headroom`, paid for
    /// by this proc's node before the pool lets go of it: one the pool
    /// kept, if it has one that no other view is of, and a new one if
    /// not. A block the pool keeps for this proc's own node comes with
    /// the charge that pays for it already, so nothing is charged and the
    /// take is never refused for room. When its last piece is let go it goes back to the pool.
    /// `None`, with a wait for room declared, if the charge does not fit,
    /// and `None` with nothing declared if `headroom` is past the block's
    /// size or the pool is gone.
    ///
    /// # Missteps
    ///
    /// As [`keep`](Self::keep).
    pub fn take(&mut self, pool: PoolId, headroom: usize) -> Option<Kept> {
        let slot = self.core().buffers.pools.get(pool.0)?.slot;
        if headroom > slot || u32::try_from(slot).is_err() {
            return None;
        }
        if self.core().buffers.buffers.is_full() {
            self.misstep(Misstep::ArenaFull(super::Arena::Buffers));
            return None;
        }
        // A block the pool keeps for this proc's own node is paid for
        // already, by the charge that goes with it: nothing moves.
        let me = self.node();
        let own = self
            .core()
            .buffers
            .pools
            .get_mut(pool.0)
            .filter(|pool| pool.node == me)
            .and_then(|pool| pool.idle.pop());
        let (charge, kept) = match own {
            Some(Idle { block, paid }) => (paid, Some(block)),
            None => {
                let charge = self.pay(slot)?;
                let core = self.core();
                let kept = core
                    .buffers
                    .pools
                    .get_mut(pool.0)
                    .and_then(|pool| pool.idle.pop())
                    .map(|Idle { block, paid }| {
                        // The taker has paid, so the pool's charge goes.
                        core.give_back(paid);
                        block
                    });
                (charge, kept)
            }
        };
        // A block a fork of the world shares is left to the fork, and a
        // new one made: the charge is the same either way.
        let bytes = kept
            .filter(|block| Arc::strong_count(block) == 1)
            .and_then(|block| Bytes::of_block(block, headroom))
            .or_else(|| Bytes::block(headroom, slot))
            .expect("checked above");
        let kept = self.enter(bytes, Payer::Node(charge), None);
        if let Some(buffer) = self.core().buffers.buffers.get_mut(kept.buffer().cast()) {
            buffer.pool = Some(pool);
        }
        Some(kept)
    }

    /// Ends `pool`: the blocks it keeps are freed, and its node is given
    /// back what it paid for them. Blocks taken from it are freed by
    /// their last piece.
    pub fn close_pool(&mut self, pool: PoolId) {
        let core = self.core();
        let Some(mut pool) = core.buffers.pools.remove(pool.0) else {
            return;
        };
        while let Some(Idle { block, paid }) = pool.idle.pop() {
            drop(block);
            core.give_back(paid);
        }
    }
}

/// A cancel lets go of a piece a step holds.
impl super::GiveBack for Kept {
    fn give_back<S, P>(self, env: &mut super::Env<'_, S, P>) {
        env.room().let_go(self);
    }
}

#[cfg(test)]
mod tests;
