//! Stream rows in the spec's order (`streamIds`), each in a slot that does
//! not move while the row lives.
//!
//! The spec lists live streams in the order they arrived and erases one in
//! place when it retires; the engine's choice of row to retire, and the order
//! of closure notices, follow that list. Moving whole rows to keep the order
//! would copy every later row on each retirement, so the rows stay in their
//! slots and only a small array of slot numbers keeps the order.

/// At most `N` rows, each a stream identity and its value. `order` is a
/// permutation of the slots: its first `live` entries are the slots of the
/// live rows in the spec's order, the rest are the free slots.
pub struct Rows<V, const N: usize> {
    ids: [u64; N],
    values: [V; N],
    order: [usize; N],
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
            live: 0,
        }
    }

    /// The number of live rows.
    pub fn len(&self) -> usize {
        self.live
    }

    /// The position in order of the row holding `id`, scanning the live
    /// rows only.
    pub fn find(&self, id: u64) -> Option<usize> {
        let mut at = 0;
        while at < self.live {
            if self.ids[self.order[at]] == id {
                return Some(at);
            }
            at += 1;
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
    /// changes.
    pub fn push(&mut self, id: u64, value: V) -> bool {
        if self.live >= N {
            return false;
        }
        let slot = self.order[self.live];
        self.ids[slot] = id;
        self.values[slot] = value;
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
        shift_down(&mut self.order, at, self.live);
        self.order[self.live - 1] = slot;
        self.live -= 1;
    }

    /// Removes every row.
    pub fn clear(&mut self) {
        self.live = 0;
    }
}

/// Moves the entries `at + 1 .. live` of `order` down one place.
fn shift_down<const N: usize>(order: &mut [usize; N], at: usize, live: usize) {
    let mut next = at;
    while next + 1 < live {
        let later = order[next + 1];
        order[next] = later;
        next += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::Rows;
    use std::vec::Vec;

    /// Every operation agrees with a list of (identity, value) pairs, for
    /// every capacity up to four and every sequence of operations of length
    /// five drawn from push, set, remove (at each position) and clear.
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
                let mut fresh = 100u64;
                for _ in 0..5 {
                    let op = code % codes;
                    code /= codes;
                    match op {
                        0..=3 => {
                            fresh += 1;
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
