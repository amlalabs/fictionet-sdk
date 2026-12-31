//! The pools' addresses, each with what keeps it from a new client, on
//! two lists per pool: the free addresses no binding records, and the free
//! addresses some binding records (an expired or released lease, kept for
//! its client while others are free, RFC 2131 section 2.2). A free address
//! is not marked not available, not leased live and not held for an offer.
//! The server keeps the marks as its tables change, so the first free
//! address of a pool is found in a constant number of steps, not by
//! testing each address of the pool against every table.
//!
//! The places arena holds one row per pool address, pool by pool in
//! address order, then two list heads per pool. Each list is circular and
//! doubly linked through the heads: a row joins or leaves a list in a
//! constant number of steps.

use super::config::PoolRow;

/// Which list a place is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Standing {
    /// On no list: not free, or a list head.
    Off,
    /// Free, and no binding records it.
    Fresh,
    /// Free, and some binding records it.
    Reused,
}

/// One pool address, or a list head.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    address: u32,
    prev: usize,
    next: usize,
    standing: Standing,
    declined: bool,
    held: bool,
    /// Binding rows that are a live lease of the address.
    live: usize,
    /// Binding rows, live or kept, that record the address.
    recorded: usize,
}

impl Place {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        address: 0,
        prev: 0,
        next: 0,
        standing: Standing::Off,
        declined: false,
        held: false,
        live: 0,
        recorded: 0,
    };
}

/// A change to what keeps an address from a new client.
#[derive(Clone, Copy, Debug)]
pub(super) enum Mark {
    Declined,
    Undeclined,
    Held,
    Unheld,
    Live,
    Unlive,
    Recorded,
    Unrecorded,
}

/// Where an address's place is: its pool and its row.
#[derive(Clone, Copy, Debug)]
pub(super) struct Found {
    pub pool: usize,
    pub row: usize,
}

/// The place of `a`, when a pool leases it.
pub(super) fn find(pools: &[PoolRow], a: u32) -> Option<Found> {
    let mut base = 0;
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if p.first <= p.last {
            if (p.first <= a) & (a <= p.last) {
                return Some(Found {
                    pool: i,
                    row: base + (a - p.first) as usize,
                });
            }
            base += (p.last - p.first) as usize + 1;
        }
        i += 1;
    }
    None
}

/// The head of pool `pool`'s list of fresh addresses; the list of reused
/// ones is the row after it. `heads` is the first head's row.
const fn fresh_head(heads: usize, pool: usize) -> usize {
    heads + 2 * pool
}

/// Whether two standings are one.
const fn same_standing(a: Standing, b: Standing) -> bool {
    match a {
        Standing::Off => matches!(b, Standing::Off),
        Standing::Fresh => matches!(b, Standing::Fresh),
        Standing::Reused => matches!(b, Standing::Reused),
    }
}

/// The list place `p` belongs on.
const fn standing_of(p: &Place) -> Standing {
    if p.declined | p.held | (p.live != 0) {
        return Standing::Off;
    }
    if p.recorded == 0 {
        Standing::Fresh
    } else {
        Standing::Reused
    }
}

/// Takes row `i` off its list.
fn unlink(places: &mut [Place], i: usize) {
    let prev = places[i].prev;
    let next = places[i].next;
    places[prev].next = next;
    places[next].prev = prev;
    places[i].prev = i;
    places[i].next = i;
}

/// Puts row `i` last on the list whose head is row `head`.
fn append(places: &mut [Place], head: usize, i: usize) {
    let last = places[head].prev;
    places[i].prev = last;
    places[i].next = head;
    places[last].next = i;
    places[head].prev = i;
}

/// Moves the place at `found` to the list its marks put it on.
fn settle(places: &mut [Place], heads: usize, found: Found) {
    let i = found.row;
    let want = standing_of(&places[i]);
    let now = places[i].standing;
    if same_standing(want, now) {
        return;
    }
    if !matches!(now, Standing::Off) {
        unlink(places, i);
    }
    let head = fresh_head(heads, found.pool);
    match want {
        Standing::Fresh => append(places, head, i),
        Standing::Reused => append(places, head + 1, i),
        Standing::Off => {}
    }
    places[i].standing = want;
}

/// One less, not below zero.
const fn less(n: usize) -> usize {
    if n == 0 { 0 } else { n - 1 }
}

/// Applies `mark` to row `i`, leaving its list as it is.
fn bump(places: &mut [Place], i: usize, mark: Mark) {
    let p = places[i];
    match mark {
        Mark::Declined => places[i].declined = true,
        Mark::Undeclined => places[i].declined = false,
        Mark::Held => places[i].held = true,
        Mark::Unheld => places[i].held = false,
        Mark::Live => places[i].live = p.live + 1,
        Mark::Unlive => places[i].live = less(p.live),
        Mark::Recorded => places[i].recorded = p.recorded + 1,
        Mark::Unrecorded => places[i].recorded = less(p.recorded),
    }
}

/// Applies `mark` to the place of `a`, and moves it to its list. Nothing
/// for an address no pool leases.
pub(super) fn mark(places: &mut [Place], pools: &[PoolRow], heads: usize, a: u32, mark: Mark) {
    if let Some(found) = find(pools, a) {
        bump(places, found.row, mark);
        settle(places, heads, found);
    }
}

/// The first address of the list whose head is row `head`.
fn first_of(places: &[Place], head: usize) -> Option<u32> {
    let i = places[head].next;
    if i == head {
        None
    } else {
        Some(places[i].address)
    }
}

/// A free address of pool `pool`: one no binding records, else one some
/// binding records.
pub(super) fn take(places: &[Place], heads: usize, pool: usize) -> Option<u32> {
    let head = fresh_head(heads, pool);
    match first_of(places, head) {
        Some(a) => Some(a),
        None => first_of(places, head + 1),
    }
}

/// Row `i` holding `address`, on no list and with no marks.
fn clear(places: &mut [Place], i: usize, address: u32) {
    places[i] = Place {
        address,
        prev: i,
        next: i,
        standing: Standing::Off,
        declined: false,
        held: false,
        live: 0,
        recorded: 0,
    };
}

/// Every place of `pools` with no marks, and every list empty.
pub(super) fn reset(places: &mut [Place], pools: &[PoolRow], heads: usize) {
    let mut base = 0;
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if p.first <= p.last {
            let mut a = p.first;
            while a < p.last {
                clear(places, base + (a - p.first) as usize, a);
                a += 1;
            }
            clear(places, base + (p.last - p.first) as usize, p.last);
            base += (p.last - p.first) as usize + 1;
        }
        clear(places, fresh_head(heads, i), 0);
        clear(places, fresh_head(heads, i) + 1, 0);
        i += 1;
    }
}

/// Applies `mark` to the place of `a`, leaving lists as they are.
pub(super) fn note(places: &mut [Place], pools: &[PoolRow], a: u32, mark: Mark) {
    if let Some(found) = find(pools, a) {
        bump(places, found.row, mark);
    }
}

/// Puts every place of `pools` on the list its marks put it on, in
/// address order.
pub(super) fn link_all(places: &mut [Place], pools: &[PoolRow], heads: usize) {
    let mut base = 0;
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if p.first <= p.last {
            let count = (p.last - p.first) as usize + 1;
            let mut row = 0;
            while row < count {
                settle(
                    places,
                    heads,
                    Found {
                        pool: i,
                        row: base + row,
                    },
                );
                row += 1;
            }
            base += count;
        }
        i += 1;
    }
}
