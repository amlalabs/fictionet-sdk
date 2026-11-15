//! A table that draws from the allocator: a row of values that grows by
//! asking the allocator and is charged to an account as a plain count.
//!
//! An `Each`'s table, a timer heap and a reassembly queue are rows of
//! values. None of them names a capacity. A table grows while its account
//! has room, and when it has none the value that did not fit is handed
//! back.

use alloc::vec::Vec;
use core::mem::size_of;

use fictionet_derive::Fork;

use super::{AccountId, Backing, Mem};

/// The values a table makes room for the first time it grows.
const FIRST: usize = 4;

/// A row of values charged to one account.
///
/// Closing the account gives the charge back with everything else the
/// account holds, so a table that goes away with its account is simply
/// dropped. A table that goes away before its account is given back with
/// [`Table::free`].
///
/// A table of plain values is `Clone`. A table of values that hold
/// buffers is copied only with its world, by [`Fork`](crate::Fork).
#[derive(Clone, Debug, Fork)]
pub struct Table<T> {
    #[fork]
    items: Vec<T>,
    account: AccountId,
    /// The values the account has been charged room for.
    room: usize,
}

impl<T> Table<T> {
    /// An empty table charged to `account`. Charges nothing yet.
    pub fn new(account: AccountId) -> Self {
        Table {
            items: Vec::new(),
            account,
            room: 0,
        }
    }

    /// The account charged for the table.
    #[inline]
    pub fn account(&self) -> AccountId {
        self.account
    }

    /// The values in the table.
    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// True when the table has no values.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The bytes the account is charged for the table.
    #[inline]
    pub fn charged(&self) -> usize {
        self.room.saturating_mul(size_of::<T>())
    }

    /// The values, in order.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.items
    }

    /// The values, in order, to change or reorder in place.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.items
    }

    /// Doubles the room. False, with nothing changed, when the account has
    /// no room for it or the heap has none.
    fn grow<B: Backing>(&mut self, mem: &mut Mem<B>) -> bool {
        let more = self.room.max(FIRST);
        let Some(bytes) = more.checked_mul(size_of::<T>()) else {
            return false;
        };
        let Some(room) = self.room.checked_add(more) else {
            return false;
        };
        if !mem.charge(self.account, bytes) {
            return false;
        }
        let missing = room.saturating_sub(self.items.len());
        if self.items.try_reserve_exact(missing).is_err() {
            mem.release(self.account, bytes);
            return false;
        }
        self.room = room;
        true
    }

    /// Adds a value at the end. Hands it back when the account has no room
    /// for the table to grow.
    #[inline]
    pub fn push<B: Backing>(&mut self, mem: &mut Mem<B>, value: T) -> Result<(), T> {
        if self.items.len() >= self.room && !self.grow(mem) {
            return Err(value);
        }
        self.items.push(value);
        Ok(())
    }

    /// Takes the last value.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }

    /// Takes the value at `index` and puts the last value in its place.
    #[inline]
    pub fn swap_remove(&mut self, index: usize) -> Option<T> {
        if index < self.items.len() {
            Some(self.items.swap_remove(index))
        } else {
            None
        }
    }

    /// Ends the table before its account ends: drops its values and gives
    /// the charge back.
    pub fn free<B: Backing>(self, mem: &mut Mem<B>) {
        mem.release(self.account, self.charged());
    }
}
