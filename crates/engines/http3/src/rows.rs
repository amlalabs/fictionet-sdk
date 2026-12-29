//! Stream rows in the spec's order (`streamIds`), each in a slot that does
//! not move while the row lives, found by identity in logarithmic time.
//!
//! The spec lists live streams in the order they arrived and erases one in
//! place when it retires; the engine's choice of row to retire, and the order
//! of closure notices, follow that list. Moving whole rows to keep the order
//! would copy every later row on each retirement, so the rows stay in their
//! slots and only a small array of slot numbers keeps the order.
//!
//! Every event names its stream, so finding a row by identity is on every
//! event's path. A scan of the live rows costs one comparison per row. The
//! index instead keeps the live identities in ascending order beside each
//! one's position in the spec's order, and `find` is a binary search: at
//! most one comparison per bit of `N`, whatever identities the peer chooses.
//! Adding and removing a row move the index entries above it by one place.

/// At most `N` rows, each a stream identity and its value. `order` is a
/// permutation of the slots: its first `live` entries are the slots of the
/// live rows in the spec's order, the rest are the free slots. The first
/// `live` entries of `keys` are the live identities in ascending order, no
/// two equal, and `places[k]` is the position in `order` of the row holding
/// `keys[k]`.
#[derive(Clone)]
pub struct Rows<V, const N: usize> {
    ids: [u64; N],
    values: [V; N],
    order: [usize; N],
    keys: [u64; N],
    places: [usize; N],
    live: usize,
}

impl<V: Copy, const N: usize> Rows<V, N> {
    /// No rows. `blank` fills the free slots and is never read.
    pub fn new(blank: V) -> Self {
        let mut order = [0; N];
        let mut slot = 0;
        while slot < N {
            order[slot] = slot;
            slot += 1;
        }
        Self {
            ids: [0; N],
            values: [blank; N],
            order,
            keys: [0; N],
            places: [0; N],
            live: 0,
        }
    }

    /// The number of live rows.
    pub fn len(&self) -> usize {
        self.live
    }

    /// The first index entry whose identity is not below `id`, or `len`.
    fn lower_bound(&self, id: u64) -> usize {
        let mut low = 0;
        let mut high = self.live;
        while low < high {
            let middle = low + (high - low) / 2;
            if self.keys[middle] < id {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    /// The position in order of the row holding `id`.
    pub fn find(&self, id: u64) -> Option<usize> {
        let at = self.lower_bound(id);
        if at < self.live {
            if self.keys[at] == id {
                return Some(self.places[at]);
            }
        }
        None
    }

    /// The identity of the row at position `at`, which is below `len`.
    pub fn id(&self, at: usize) -> u64 {
        self.ids[self.order[at]]
    }

    /// The value of the row at position `at`, which is below `len`.
    pub fn get(&self, at: usize) -> V {
        self.values[self.order[at]]
    }

    /// Replaces the value of the row at position `at`, which is below `len`.
    pub fn set(&mut self, at: usize, value: V) {
        let slot = self.order[at];
        self.values[slot] = value;
    }

    /// Adds a row after every live row. A full table refuses it and nothing
    /// changes. `id` is not the identity of a live row.
    pub fn push(&mut self, id: u64, value: V) -> bool {
        if self.live >= N {
            return false;
        }
        let slot = self.order[self.live];
        self.ids[slot] = id;
        self.values[slot] = value;
        let key = self.lower_bound(id);
        shift_up(&mut self.keys, key, self.live);
        shift_up(&mut self.places, key, self.live);
        self.keys[key] = id;
        self.places[key] = self.live;
        self.live += 1;
        true
    }

    /// Removes the row at position `at`; the later rows keep their order.
    /// A position at or past `len` changes nothing.
    pub fn remove(&mut self, at: usize) {
        if at >= self.live {
            return;
        }
        let slot = self.order[at];
        let key = self.lower_bound(self.ids[slot]);
        shift_down(&mut self.keys, key, self.live);
        shift_down(&mut self.places, key, self.live);
        renumber(&mut self.places, at, self.live - 1);
        shift_down(&mut self.order, at, self.live);
        self.order[self.live - 1] = slot;
        self.live -= 1;
    }

    /// Removes every row.
    pub fn clear(&mut self) {
        self.live = 0;
    }
}

/// Moves the entries `at + 1 .. live` of `items` down one place.
fn shift_down<T: Copy, const N: usize>(items: &mut [T; N], at: usize, live: usize) {
    let mut next = at;
    while next + 1 < live {
        let later = items[next + 1];
        items[next] = later;
        next += 1;
    }
}

/// Moves the entries `at .. live` of `items` up one place, `live` below
/// `N`.
fn shift_up<T: Copy, const N: usize>(items: &mut [T; N], at: usize, live: usize) {
    let mut next = live;
    while next > at {
        let earlier = items[next - 1];
        items[next] = earlier;
        next -= 1;
    }
}

/// Lowers by one every one of the first `live` positions that is above
/// `at`: the rows after a removed one move down one place.
fn renumber<const N: usize>(places: &mut [usize; N], at: usize, live: usize) {
    let mut next = 0;
    while next < live {
        let place = places[next];
        if place > at {
            places[next] = place - 1;
        }
        next += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::Rows;
    use std::vec::Vec;

    /// Every operation agrees with a list of (identity, value) pairs, for
    /// every capacity up to four and every sequence of operations of length
    /// five drawn from push, set, remove (at each position) and clear. The
    /// pushed identities arrive out of ascending order, so the index moves
    /// entries on both sides of each new one.
    #[test]
    fn agrees_with_a_list() {
        fn check<const N: usize>() {
            // Operation codes: 0..3 push, 4..7 remove at, 8..11 set at, 12 clear.
            let codes = 13u32;
            let total = codes.pow(5);
            for case in 0..total {
                let mut rows = Rows::<u32, N>::new(0);
                let mut list: Vec<(u64, u32)> = Vec::new();
                let mut code = case;
                let mut pushes = 0u64;
                for _ in 0..5 {
                    let op = code % codes;
                    code /= codes;
                    match op {
                        0..=3 => {
                            pushes += 1;
                            let fresh = 1000 - 100 * u64::from(op) + pushes;
                            let took = rows.push(fresh, op);
                            assert_eq!(took, list.len() < N);
                            if took {
                                list.push((fresh, op));
                            }
                        }
                        4..=7 => {
                            let at = (op - 4) as usize;
                            rows.remove(at);
                            if at < list.len() {
                                list.remove(at);
                            }
                        }
                        8..=11 => {
                            let at = (op - 8) as usize;
                            if at < list.len() {
                                rows.set(at, op);
                                list[at].1 = op;
                            }
                        }
                        _ => {
                            rows.clear();
                            list.clear();
                        }
                    }
                    assert_eq!(rows.len(), list.len());
                    for (at, (id, value)) in list.iter().enumerate() {
                        assert_eq!(rows.id(at), *id);
                        assert_eq!(rows.get(at), *value);
                        assert_eq!(rows.find(*id), Some(at));
                        let near = id + 50;
                        if list.iter().all(|(other, _)| *other != near) {
                            assert_eq!(rows.find(near), None);
                        }
                    }
                    assert_eq!(rows.find(7), None);
                }
            }
        }
        check::<0>();
        check::<1>();
        check::<2>();
        check::<3>();
        check::<4>();
    }
}
