//! The rows, the index that finds a keyed row, and the timers, all on the
//! caller's memory.
//!
//! Every lookup is one hash and a walk of one bucket's chain; every timer
//! is a heap entry. Nothing here walks the rows, so no operation costs more
//! as the tables grow, beyond the heap's logarithm.

use fictionet_core::pool::{FreeList, Id, Pool, Slot};

use crate::rows::{Armed, Body, Row};

/// What a keyed row is found by: its kind and its address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    Neighbor(u128),
    Arp(u32),
    Own4(u32),
    Destination(u128),
    Address(u128),
    Member4(u32),
    Member6(u128),
    Group(u64),
}

impl Key {
    /// The kind's number and the address, for the hash.
    const fn parts(self) -> (u64, u128) {
        match self {
            Self::Neighbor(a) => (1, a),
            Self::Arp(a) => (2, a as u128),
            Self::Own4(a) => (3, a as u128),
            Self::Destination(a) => (4, a),
            Self::Address(a) => (5, a),
            Self::Member4(a) => (6, a as u128),
            Self::Member6(a) => (7, a),
            Self::Group(a) => (8, a as u128),
        }
    }

    /// The key of a keyed row.
    pub const fn of<P>(body: &Body<P>) -> Option<Self> {
        match body {
            Body::Neighbor(n) => Some(Self::Neighbor(n.address)),
            Body::Arp(a) => Some(Self::Arp(a.address)),
            Body::Own4(a) => Some(Self::Own4(*a)),
            Body::Destination(d) => Some(Self::Destination(d.address)),
            Body::Address(a) => Some(Self::Address(a.address)),
            Body::Member(fictionet_core::Address::V4(a)) => {
                Some(Self::Member4(u32::from_be_bytes(*a)))
            }
            Body::Member(fictionet_core::Address::V6(a)) => {
                Some(Self::Member6(u128::from_be_bytes(*a)))
            }
            Body::Group(mac, _) => Some(Self::Group(crate::groups::mac_number(*mac))),
            _ => None,
        }
    }
}

/// One heap entry: a row's timer as it was armed.
#[derive(Clone, Copy, Debug)]
pub struct Timer {
    due: u64,
    stamp: u64,
    row: Id,
}

impl Timer {
    /// Whether `self` fires before `other`: the earlier moment, and of two
    /// at one moment, the one armed first.
    const fn before(&self, other: &Self) -> bool {
        self.due < other.due || (self.due == other.due && self.stamp < other.stamp)
    }
}

/// The rows, their index and their timers.
pub struct Table<P, R, X, T> {
    rows: FreeList<Row<P>, R>,
    /// Rows not in use.
    free: usize,
    /// The index: for each bucket, the first row of its chain.
    buckets: X,
    /// How far a hash is shifted right to give a bucket; 64 with one
    /// bucket.
    shift: u32,
    /// The secret hash keys.
    keys: [u64; 4],
    /// A heap of timer entries, earliest first, in its first `timed`
    /// places.
    timers: T,
    timed: usize,
    /// The number of the next arming.
    stamp: u64,
    /// A timer was armed, stopped or freed since the last `settle`, so the
    /// heap's top may be an entry no row waits for.
    unsettled: bool,
}

/// The bits of a power of two less one: its base-2 logarithm.
const fn bits(width: usize) -> u32 {
    let mut count = 0;
    let mut left = width;
    while left > 1 {
        left /= 2;
        count += 1;
    }
    count
}

/// The number of the bucket `hash` falls in, from its top bits.
const fn bucket(hash: u64, shift: u32) -> usize {
    if shift >= 64 {
        0
    } else {
        (hash >> shift) as usize
    }
}

impl<P, R, X, T> Table<P, R, X, T>
where
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    /// A table on the caller's memory: `rows`; `buckets`, a power of two
    /// of them, at least one per row; `timers`, at least two per row, so
    /// that clearing out entries no row is waiting for always makes room.
    /// `None` when the memory is not that.
    pub fn new(slots: R, mut buckets: X, mut timers: T, keys: [u64; 4]) -> Option<Self> {
        let count = slots.as_ref().len();
        let width = buckets.as_ref().len();
        if count == 0 || !width.is_power_of_two() || width < count {
            return None;
        }
        if timers.as_ref().len() / 2 < count {
            return None;
        }
        let mut at = 0;
        while at < width {
            let _ = buckets.as_mut()[at].take();
            at += 1;
        }
        at = 0;
        while at < timers.as_ref().len() {
            let _ = timers.as_mut()[at].take();
            at += 1;
        }
        Some(Self {
            rows: FreeList::new(slots),
            free: count,
            buckets,
            shift: 64 - bits(width),
            keys: [keys[0], keys[1] | 1, keys[2], keys[3] | 1],
            timers,
            timed: 0,
            stamp: 0,
            unsettled: false,
        })
    }

    /// Rows not in use.
    pub const fn free(&self) -> usize {
        self.free
    }

    pub fn get(&self, id: Id) -> Option<&Row<P>> {
        self.rows.get(&id)
    }

    pub fn get_mut(&mut self, id: Id) -> Option<&mut Row<P>> {
        self.rows.get_mut(&id)
    }

    /// Puts `body` in a free row that no chain or timer names yet. `None`,
    /// and `body` is dropped, when no row is free.
    pub fn add(&mut self, body: Body<P>) -> Option<Id> {
        let row = Row {
            chain: None,
            timer: None,
            body,
        };
        match self.rows.take(row) {
            Ok(id) => {
                self.free -= 1;
                Some(id)
            }
            Err(_) => None,
        }
    }

    /// Frees a row no chain names, and gives what it held.
    pub fn remove(&mut self, id: Id) -> Option<Body<P>> {
        match self.rows.give(id) {
            Some(row) => {
                self.free += 1;
                self.unsettled = true;
                Some(row.body)
            }
            None => None,
        }
    }

    const fn hash(&self, key: Key) -> usize {
        let (kind, address) = key.parts();
        let low = address as u64;
        let high = (address >> 64) as u64;
        let mixed = (low ^ self.keys[0]).wrapping_mul(self.keys[1])
            ^ (high ^ self.keys[2]).wrapping_mul(self.keys[3])
            ^ kind;
        let folded = (mixed ^ (mixed >> 31)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        bucket(folded, self.shift)
    }

    /// The row keyed `key`.
    pub fn find(&self, key: Key) -> Option<Id> {
        let mut at = self.buckets.as_ref()[self.hash(key)];
        while let Some(id) = at {
            let Some(row) = self.rows.get(&id) else {
                return None;
            };
            match Key::of(&row.body) {
                Some(found) => {
                    if found == key {
                        return Some(id);
                    }
                }
                None => return None,
            }
            at = row.chain;
        }
        None
    }

    /// Puts `body`, a keyed row whose key no row has, in a free row and in
    /// the index. `None`, and `body` is dropped, when no row is free.
    pub fn add_keyed(&mut self, body: Body<P>) -> Option<Id> {
        let Some(key) = Key::of(&body) else {
            return None;
        };
        let bucket = self.hash(key);
        let head = self.buckets.as_ref()[bucket];
        let Some(id) = self.add(body) else {
            return None;
        };
        if let Some(row) = self.rows.get_mut(&id) {
            row.chain = head;
        }
        self.buckets.as_mut()[bucket] = Some(id);
        Some(id)
    }

    /// Takes the keyed row `id` out of the index and frees it.
    pub fn remove_keyed(&mut self, id: Id) -> Option<Body<P>> {
        let (key, after) = match self.rows.get(&id) {
            Some(row) => match Key::of(&row.body) {
                Some(key) => (key, row.chain),
                None => return None,
            },
            None => return None,
        };
        let bucket = self.hash(key);
        let mut before: Option<Id> = None;
        let mut at = self.buckets.as_ref()[bucket];
        while let Some(here) = at {
            if here == id {
                break;
            }
            before = Some(here);
            at = match self.rows.get(&here) {
                Some(row) => row.chain,
                None => None,
            };
        }
        match before {
            None => self.buckets.as_mut()[bucket] = after,
            Some(previous) => {
                if let Some(row) = self.rows.get_mut(&previous) {
                    row.chain = after;
                }
            }
        }
        self.remove(id)
    }

    /// Arms the timer of row `id` for `due`, in place of any armed before.
    pub fn arm(&mut self, id: Id, due: u64) {
        let stamp = self.stamp;
        let Some(row) = self.rows.get_mut(&id) else {
            return;
        };
        if let Some(armed) = row.timer
            && armed.due == due
        {
            return;
        }
        row.timer = Some(Armed { due, stamp });
        self.stamp += 1;
        self.unsettled = true;
        if self.timed == self.timers.as_ref().len() {
            self.compact();
        }
        self.push(Timer {
            due,
            stamp,
            row: id,
        });
    }

    /// Stops the timer of row `id`.
    pub fn disarm(&mut self, id: Id) {
        if let Some(row) = self.rows.get_mut(&id) {
            row.timer = None;
        }
        self.unsettled = true;
    }

    /// Whether `entry` is the arming its row waits for.
    fn live(&self, entry: &Timer) -> bool {
        match self.rows.get(&entry.row) {
            Some(row) => match row.timer {
                Some(armed) => armed.due == entry.due && armed.stamp == entry.stamp,
                None => false,
            },
            None => false,
        }
    }

    /// The row whose timer fires first, at or before `now`, with its
    /// moment. Its timer is then stopped.
    pub fn due(&mut self, now: u64) -> Option<(u64, Id)> {
        while self.timed > 0 {
            let Some(top) = self.entry(0) else {
                return None;
            };
            if top.due > now {
                return None;
            }
            self.pop();
            if self.live(&top) {
                self.disarm(top.row);
                return Some((top.due, top.row));
            }
        }
        None
    }

    /// Drops heap entries no row waits for from the top, so the top is the
    /// next timer to fire.
    pub fn settle(&mut self) {
        if !self.unsettled {
            return;
        }
        self.unsettled = false;
        while self.timed > 0 {
            let Some(top) = self.entry(0) else {
                return;
            };
            if self.live(&top) {
                return;
            }
            self.pop();
        }
    }

    /// When the next timer fires, once `settle` has run.
    pub fn next(&self) -> Option<u64> {
        if self.timed == 0 {
            return None;
        }
        match self.entry(0) {
            Some(top) => Some(top.due),
            None => None,
        }
    }

    /// The row whose timer fires next, with its moment, once `settle` has
    /// run.
    pub fn first(&self) -> Option<(u64, Id)> {
        if self.timed == 0 {
            return None;
        }
        match self.entry(0) {
            Some(top) => Some((top.due, top.row)),
            None => None,
        }
    }

    fn entry(&self, at: usize) -> Option<Timer> {
        self.timers.as_ref()[at]
    }

    fn earlier(&self, a: usize, b: usize) -> bool {
        match (self.entry(a), self.entry(b)) {
            (Some(x), Some(y)) => x.before(&y),
            _ => false,
        }
    }

    fn swap(&mut self, a: usize, b: usize) {
        self.timers.as_mut().swap(a, b);
    }

    fn push(&mut self, entry: Timer) {
        let mut at = self.timed;
        self.timers.as_mut()[at] = Some(entry);
        self.timed += 1;
        while at > 0 {
            let parent = (at - 1) / 2;
            if !self.earlier(at, parent) {
                return;
            }
            self.swap(at, parent);
            at = parent;
        }
    }

    fn pop(&mut self) {
        if self.timed == 0 {
            return;
        }
        self.timed -= 1;
        let last = self.timed;
        self.swap(0, last);
        let _ = self.timers.as_mut()[last].take();
        self.sink(0);
    }

    fn sink(&mut self, from: usize) {
        let mut at = from;
        loop {
            let left = 2 * at + 1;
            if left >= self.timed {
                return;
            }
            let right = left + 1;
            let child = if right < self.timed && self.earlier(right, left) {
                right
            } else {
                left
            };
            if !self.earlier(child, at) {
                return;
            }
            self.swap(child, at);
            at = child;
        }
    }

    /// Drops every entry no row waits for, then rebuilds the heap. Each
    /// row waits for at most one entry, so at least half the heap is free
    /// after it.
    fn compact(&mut self) {
        let mut kept = 0;
        let mut at = 0;
        while at < self.timed {
            if let Some(entry) = self.entry(at)
                && self.live(&entry)
            {
                self.timers.as_mut()[kept] = Some(entry);
                kept += 1;
            }
            at += 1;
        }
        at = kept;
        while at < self.timed {
            let _ = self.timers.as_mut()[at].take();
            at += 1;
        }
        self.timed = kept;
        at = kept / 2;
        while at > 0 {
            at -= 1;
            self.sink(at);
        }
    }
}
