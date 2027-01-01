//! A fixed number of rows, each vacant or holding a key and its value.

/// A test on keys, for `Table::find`.
pub trait Matches<K> {
    /// Whether `key` passes the test.
    fn matches(&self, key: &K) -> bool;
}

/// One step of `Table::fold`: what `acc` becomes after a row holding `key`
/// and `value`.
pub trait Fold<K, V, A> {
    /// The accumulator after this row.
    fn row(&self, acc: A, key: &K, value: &V) -> A;
}

/// `N` rows, each vacant or holding a key and its value.
///
/// Nothing grows: an
/// insert into a full table is refused and hands the entry back. Rows are
/// named by their position, which stays the same until the row is removed.
/// The table does not look at keys on insert, so two rows can hold the same
/// key; a caller that wants one row per key finds before it inserts.
#[derive(Debug)]
pub struct Table<K, V, const N: usize> {
    rows: [Option<(K, V)>; N],
}

impl<K: Clone, V: Clone, const N: usize> Clone for Table<K, V, N> {
    fn clone(&self) -> Self {
        Self {
            rows: core::array::from_fn(|at| match &self.rows[at] {
                Some((key, value)) => Some((key.clone(), value.clone())),
                None => None,
            }),
        }
    }
}

impl<K, V, const N: usize> Default for Table<K, V, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V, const N: usize> Table<K, V, N> {
    /// Take fixed rows as they are, without searching for vacant rows.
    pub const fn from_rows(rows: [Option<(K, V)>; N]) -> Self {
        Self { rows }
    }

    /// A table with every row vacant.
    #[must_use]
    pub fn new() -> Self {
        Self {
            rows: core::array::from_fn(|_| None),
        }
    }

    /// The first row whose key `wanted` matches.
    pub fn find<M: Matches<K>>(&self, wanted: &M) -> Option<usize> {
        let mut at = 0;
        while at < N {
            let found = match &self.rows[at] {
                Some((key, _)) => wanted.matches(key),
                None => false,
            };
            if found {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// `start` carried through every row that holds an entry, first row
    /// first, in one pass.
    // Proved: `TableProofs.fold_spec`.
    pub fn fold<A, F: Fold<K, V, A>>(&self, step: &F, start: A) -> A {
        let mut acc = start;
        let mut at = 0;
        while at < N {
            acc = match &self.rows[at] {
                Some((key, value)) => step.row(acc, key, value),
                None => acc,
            };
            at += 1;
        }
        acc
    }

    /// The first vacant row.
    pub const fn vacant(&self) -> Option<usize> {
        let mut at = 0;
        while at < N {
            if self.rows[at].is_none() {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The key in row `at`.
    pub const fn key(&self, at: usize) -> Option<&K> {
        if at >= N {
            return None;
        }
        match &self.rows[at] {
            Some((key, _)) => Some(key),
            None => None,
        }
    }

    /// The value in row `at`.
    pub const fn get(&self, at: usize) -> Option<&V> {
        if at >= N {
            return None;
        }
        match &self.rows[at] {
            Some((_, value)) => Some(value),
            None => None,
        }
    }

    /// The value in row `at`, to change in place. The key stays.
    pub const fn get_mut(&mut self, at: usize) -> Option<&mut V> {
        if at >= N {
            return None;
        }
        match &mut self.rows[at] {
            Some((_, value)) => Some(value),
            None => None,
        }
    }

    /// Puts the entry in the first vacant row and returns that row, or hands
    /// the entry back when no row is vacant.
    ///
    /// # Errors
    ///
    /// Returns `(key, value)` when every row holds an entry.
    pub fn insert(&mut self, key: K, value: V) -> Result<usize, (K, V)> {
        match self.vacant() {
            Some(at) => {
                self.rows[at] = Some((key, value));
                Ok(at)
            }
            None => Err((key, value)),
        }
    }

    /// Makes row `at` vacant and returns what it held.
    pub const fn remove(&mut self, at: usize) -> Option<(K, V)> {
        if at >= N {
            return None;
        }
        self.rows[at].take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Is(u16);
    impl Matches<u16> for Is {
        fn matches(&self, key: &u16) -> bool {
            *key == self.0
        }
    }

    #[test]
    fn a_full_table_refuses_and_a_removed_row_is_reused() {
        let mut table: Table<u16, u32, 2> = Table::new();
        assert_eq!(table.insert(7, 70), Ok(0));
        assert_eq!(table.insert(9, 90), Ok(1));
        assert_eq!(table.insert(11, 110), Err((11, 110)));
        assert_eq!(table.find(&Is(9)), Some(1));
        assert_eq!(table.remove(0), Some((7, 70)));
        assert_eq!(table.find(&Is(7)), None);
        assert_eq!(table.insert(11, 110), Ok(0));
        assert_eq!(table.key(0), Some(&11));
    }

    #[test]
    fn changing_one_row_leaves_the_others() {
        let mut table: Table<u16, u32, 3> = Table::new();
        for key in 0..3 {
            assert!(table.insert(key, 0).is_ok());
        }
        if let Some(value) = table.get_mut(1) {
            *value = 5;
        }
        assert_eq!(table.get(0), Some(&0));
        assert_eq!(table.get(1), Some(&5));
        assert_eq!(table.get(2), Some(&0));
        assert_eq!(table.get(3), None);
    }
}
