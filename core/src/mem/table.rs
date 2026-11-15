//! A table that draws from the allocator: a row of values whose storage
//! is a holding of its account.
//!
//! A table of connections, a timer heap and a reassembly queue are rows of
//! values. None of them names a capacity. A table grows while its account
//! has room, and when it has none the value that did not fit is handed
//! back.

use alloc::vec::Vec;
use core::mem::size_of;

use crate::fork::{Fork, Forking};

use super::{AccountId, Mem, Store};

/// The values a table makes room for the first time it grows.
const FIRST: usize = 4;

/// A row of values whose room one account pays for.
///
/// Closing the account gives the storage back with everything else the
/// account holds, so a table that goes away with its account is simply
/// dropped. A table that goes away before its account is given back with
/// [`Table::free`].
///
/// A table is not `Clone`: a second table has its own storage, which
/// someone pays for. [`Table::copy`] makes one and charges for it. A
/// table is copied without a charge only with its world, by
/// [`Fork`](crate::Fork).
#[derive(Debug)]
pub struct Table<T> {
    items: Vec<T>,
    /// The account the table was made for. It pays for the table's first
    /// room, and the holder of that storage pays from then on.
    account: AccountId,
    /// The storage the holder pays for, once the table has room.
    store: Option<Store>,
    /// The values the holder has been charged room for.
    room: usize,
}

impl<T> Table<T> {
    /// An empty table charged to `account`. Charges nothing yet.
    pub fn new(account: AccountId) -> Self {
        Table {
            items: Vec::new(),
            account,
            store: None,
            room: 0,
        }
    }

    /// The account the table was made for.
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

    /// The bytes the table's holder is charged for it.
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

    /// The storage the holder pays for, once the table has room.
    #[inline]
    pub(super) fn store(&self) -> Option<&Store> {
        self.store.as_ref()
    }

    /// Charges the holder for `bytes` more of storage. False, with
    /// nothing changed, when it has no room.
    fn pay(&mut self, mem: &mut Mem, bytes: usize) -> bool {
        match &self.store {
            Some(store) => mem.store_more(store, bytes),
            None => {
                self.store = mem.store(self.account, bytes);
                self.store.is_some()
            }
        }
    }

    /// Doubles the room. False, with nothing changed, when the holder has
    /// no room for it or the heap has none.
    fn grow(&mut self, mem: &mut Mem) -> bool {
        let more = self.room.max(FIRST);
        let Some(bytes) = more.checked_mul(size_of::<T>()) else {
            return false;
        };
        let Some(room) = self.room.checked_add(more) else {
            return false;
        };
        if !self.pay(mem, bytes) {
            return false;
        }
        let missing = room.saturating_sub(self.items.len());
        if self.items.try_reserve_exact(missing).is_err() {
            if let Some(store) = &self.store {
                mem.store_less(store, bytes);
            }
            return false;
        }
        self.room = room;
        true
    }

    /// Makes room for one more value, so the next [`Table::push`] takes
    /// it. False, with nothing changed, when the holder has no room for
    /// the table to grow.
    #[inline]
    pub fn reserve(&mut self, mem: &mut Mem) -> bool {
        self.items.len() < self.room || self.grow(mem)
    }

    /// Adds a value at the end. Hands it back when the holder has no room
    /// for the table to grow.
    #[inline]
    pub fn push(&mut self, mem: &mut Mem, value: T) -> Result<(), T> {
        if !self.reserve(mem) {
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
    /// the storage back.
    pub fn free(self, mem: &mut Mem) {
        if let Some(store) = self.store {
            mem.store_free(store);
        }
    }
}

impl<T: Clone> Table<T> {
    /// A second table with the same values and the same room, held by the
    /// account that holds this one and charged to it. Nothing, with
    /// nothing changed, when that account has no room or the heap has
    /// none.
    pub fn copy(&self, mem: &mut Mem) -> Option<Table<T>> {
        let Some(store) = &self.store else {
            return Some(Table::new(self.account));
        };
        let account = mem.holder_of(store.record, store.life)?;
        let mut items = Vec::new();
        items.try_reserve_exact(self.room).ok()?;
        let store = mem.store(account, self.charged())?;
        items.extend_from_slice(&self.items);
        Some(Table {
            items,
            account,
            store: Some(store),
            room: self.room,
        })
    }
}

/// The copy of a table that the copy of its world holds: each value
/// forked, and the same storage id, which in the copy of the memory names
/// the copy's own charge.
impl<T: Fork> Fork for Table<T> {
    fn fork(&self, forking: &Forking) -> Self {
        let mut items = Vec::new();
        let mut at = 0usize;
        while let Some(value) = self.items.get(at) {
            items.push(value.fork(forking));
            at = at.saturating_add(1);
        }
        Table {
            items,
            account: self.account,
            store: self.store.as_ref().map(|store| store.fork(forking)),
            room: self.room,
        }
    }
}
