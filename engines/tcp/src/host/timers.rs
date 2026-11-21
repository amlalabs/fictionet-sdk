//! The timer table: each record's next deadline, in a hierarchical timing
//! wheel threaded through the records (`Row::timer`).
//!
//! Deadlines are milliseconds. The wheel has eleven levels of 64 lists; a
//! deadline sits at the level of the highest six-bit group in which it
//! differs from the wheel's cursor, in the list of its own group there.
//! Arming and disarming a deadline is one step; finding the earliest
//! occupied list is one step per level; a deadline moves down a level at
//! most eleven times in its life. None of it depends on how many records
//! there are, and nothing walks the connections.
//!
//! Invariant: every deadline in the wheel is at or after the cursor, agrees
//! with it above its level's group, and its group is after the cursor's at
//! that level (at level 0, at or after). So the lowest occupied list of the
//! lowest occupied level holds the earliest deadlines, and its start is at
//! or before every deadline in the wheel.

use fictionet_core::pool::Pool;

use super::rows::{Links, Row, Timer};
use crate::receive::trailing_zeros;

/// Bits per level.
const BITS: u64 = 6;
/// Lists per level.
const WIDTH: usize = 64;
/// Levels: eleven groups of six bits cover a 64-bit deadline.
const LEVELS: usize = 11;
/// Lists in all.
const LISTS: usize = WIDTH * LEVELS;

/// The level and list a deadline `at` sits in, against `cursor`.
const fn place(at: u64, cursor: u64) -> usize {
    let differ = at ^ cursor;
    let level = if differ == 0 {
        0
    } else {
        (63 - differ.leading_zeros() as u64) / BITS
    };
    let slot = (at >> (level * BITS)) & 63;
    (level as usize) * WIDTH + slot as usize
}

/// `cursor` with its bits below level `level + 1` cleared.
const fn above(cursor: u64, level: u64) -> u64 {
    let shift = (level + 1) * BITS;
    if shift >= 64 {
        0
    } else {
        (cursor >> shift) << shift
    }
}

/// The timer table.
#[derive(Debug)]
pub struct Wheel<H> {
    /// No deadline in the wheel is before this. It only moves forward,
    /// and never past the latest time a deadline was taken at.
    cursor: u64,
    /// The head of each list.
    heads: [Option<H>; LISTS],
    /// Bit `s` of word `l`: list `s` of level `l` is not empty.
    occupied: [u64; LEVELS],
    /// Bit `l`: level `l` has a list that is not empty.
    levels: u64,
}

impl<H: Copy> Wheel<H> {
    /// An empty table. Not `const`: `core::array::from_fn` fills the heads
    /// with no `Option` clone, which `[None; LISTS]` would translate to.
    #[must_use]
    #[allow(
        clippy::missing_const_for_fn,
        reason = "core::array::from_fn is not const; [None; LISTS] translates to the Option clone axiom."
    )]
    pub fn new() -> Self {
        Self {
            cursor: 0,
            heads: core::array::from_fn(|_| None),
            occupied: [0; LEVELS],
            levels: 0,
        }
    }

    /// Empties the table. The records keep stale links, which `arm`
    /// overwrites.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "core::array::from_fn is not const; [None; LISTS] translates to the Option clone axiom."
    )]
    pub fn clear(&mut self) {
        self.heads = core::array::from_fn(|_| None);
        self.occupied = [0; LEVELS];
        self.levels = 0;
    }

    /// Marks list `list` occupied or not.
    const fn mark(&mut self, list: usize, occupied: bool) {
        let level = list / WIDTH;
        let bit = 1u64 << (list % WIDTH);
        if occupied {
            self.occupied[level] |= bit;
        } else {
            self.occupied[level] &= !bit;
        }
        let mask = 1u64 << level;
        if self.occupied[level] == 0 {
            self.levels &= !mask;
        } else {
            self.levels |= mask;
        }
    }

    /// Puts record `id`, whose deadline is `at`, at the head of list `list`.
    fn link<C, P: Pool<Row<C, H>, Handle = H>>(
        &mut self,
        rows: &mut P,
        id: H,
        at: u64,
        list: usize,
    ) {
        let head = self.heads[list];
        match rows.get_mut(&id) {
            Some(row) => {
                row.timer = Some(Timer {
                    at,
                    place: list,
                    links: Links {
                        prev: None,
                        next: head,
                    },
                });
            }
            None => return,
        }
        if let Some(first) = head {
            if let Some(row) = rows.get_mut(&first) {
                if let Some(timer) = &mut row.timer {
                    timer.links.prev = Some(id);
                }
            }
        }
        self.heads[list] = Some(id);
        self.mark(list, true);
    }

    /// Takes record `id` out of the table.
    pub fn disarm<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let timer = match rows.get_mut(&id) {
            Some(row) => match row.timer.take() {
                Some(timer) => timer,
                None => return,
            },
            None => return,
        };
        match timer.links.prev {
            Some(before) => {
                if let Some(row) = rows.get_mut(&before) {
                    if let Some(t) = &mut row.timer {
                        t.links.next = timer.links.next;
                    }
                }
            }
            None => {
                self.heads[timer.place] = timer.links.next;
                if timer.links.next.is_none() {
                    self.mark(timer.place, false);
                }
            }
        }
        if let Some(after) = timer.links.next {
            if let Some(row) = rows.get_mut(&after) {
                if let Some(t) = &mut row.timer {
                    t.links.prev = timer.links.prev;
                }
            }
        }
    }

    /// Sets record `id`'s deadline to `at`, or takes it out with `None`. A
    /// deadline before the cursor is due at the cursor.
    pub fn arm<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H, at: Option<u64>) {
        let current = match rows.get(&id) {
            Some(row) => match &row.timer {
                Some(timer) => Some(timer.at),
                None => None,
            },
            None => return,
        };
        let at = match at {
            Some(t) => {
                if t < self.cursor {
                    Some(self.cursor)
                } else {
                    Some(t)
                }
            }
            None => None,
        };
        if let (Some(old), Some(new)) = (current, at) {
            if old == new {
                return;
            }
        }
        self.disarm(rows, id);
        if let Some(t) = at {
            self.link(rows, id, t, place(t, self.cursor));
        }
    }

    /// The lowest occupied list of the lowest occupied level, and the
    /// moment it starts: no deadline in the table is earlier.
    fn first(&self) -> Option<(usize, u64)> {
        if self.levels == 0 {
            return None;
        }
        let level = trailing_zeros(self.levels) as usize;
        if level >= LEVELS {
            return None;
        }
        let slot = trailing_zeros(self.occupied[level]);
        let start = above(self.cursor, level as u64) | (slot << (level as u64 * BITS));
        Some((level * WIDTH + slot as usize, start))
    }

    /// A moment at or before every deadline in the table, and the earliest
    /// deadline itself when it is in the lowest level: `None` when the
    /// table is empty.
    #[must_use]
    pub fn earliest(&self) -> Option<u64> {
        match self.first() {
            Some((_, start)) => Some(start),
            None => None,
        }
    }

    /// Moves every record of list `list`, which has come, to the lists
    /// below it.
    fn cascade<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, list: usize) {
        let mut at = self.heads[list];
        self.heads[list] = None;
        self.mark(list, false);
        loop {
            let Some(id) = at else {
                return;
            };
            let deadline = match rows.get_mut(&id) {
                Some(row) => match row.timer.take() {
                    Some(timer) => {
                        at = timer.links.next;
                        timer.at
                    }
                    None => return,
                },
                None => return,
            };
            self.link(rows, id, deadline, place(deadline, self.cursor));
        }
    }

    /// The first record of list `list`, taken out of the table.
    fn take_head<C, P: Pool<Row<C, H>, Handle = H>>(
        &mut self,
        rows: &mut P,
        list: usize,
    ) -> Option<H> {
        let head = self.heads[list];
        if let Some(id) = head {
            self.disarm(rows, id);
        }
        head
    }

    /// A record whose deadline is at or before `now`, taken out of the
    /// table, or `None` when there is none.
    pub fn due<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, now: u64) -> Option<H> {
        loop {
            let Some((list, start)) = self.first() else {
                return None;
            };
            if start > now {
                return None;
            }
            self.cursor = start;
            if list < WIDTH {
                // Level 0: every deadline in the list is `start`.
                return self.take_head(rows, list);
            }
            self.cascade(rows, list);
        }
    }
}

impl<H: Copy> Default for Wheel<H> {
    fn default() -> Self {
        Self::new()
    }
}
