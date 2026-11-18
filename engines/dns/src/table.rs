//! Ordered fixed tables: the first `count` rows hold the entries in order.
//! Removal keeps the order of the rest (the spec's `List.filter`), and a
//! search reads rows in order (the spec's `List.any`). Each is written once,
//! generic over the row test, so it is translated and proved once.

use crate::{Attempt, Connection, Endpoint, Open, Pending};

/// A test on rows of type `T`.
pub trait Test<T> {
    fn test(&self, row: &T) -> bool;
}

/// Whether one of the first `count` rows passes `test`.
pub fn any<T, K: Test<T>, const N: usize>(rows: &[T; N], count: usize, test: &K) -> bool {
    let mut at = 0;
    while at < count {
        if at < N {
            if test.test(&rows[at]) {
                return true;
            }
        }
        at += 1;
    }
    false
}

/// Remove the rows among the first `count` that pass `test`, keeping the
/// order of the rest; the new count.
pub fn remove<T: Copy, K: Test<T>, const N: usize>(
    rows: &mut [T; N],
    count: usize,
    test: &K,
) -> usize {
    let mut kept = 0;
    let mut at = 0;
    while at < count {
        if at < N {
            let row = rows[at];
            if !test.test(&row) {
                rows[kept] = row;
                kept += 1;
            }
        }
        at += 1;
    }
    kept
}

/// The connection with this key.
pub struct KeyIs(pub u64);

impl Test<Connection> for KeyIs {
    fn test(&self, row: &Connection) -> bool {
        row.key == self.0
    }
}

/// A pending open from `local` to `remote`.
pub struct Between {
    pub local: Endpoint,
    pub remote: Endpoint,
}

impl Test<Open> for Between {
    fn test(&self, row: &Open) -> bool {
        if !row.local.same(&self.local) {
            return false;
        }
        row.remote.same(&self.remote)
    }
}

/// A transmission on TCP connection `key`.
pub struct OnTcp(pub u64);

impl Test<Attempt> for OnTcp {
    fn test(&self, row: &Attempt) -> bool {
        row.route.is_tcp(self.0)
    }
}

/// An endpoint equal to this one.
pub struct SameEndpoint(pub Endpoint);

impl Test<Endpoint> for SameEndpoint {
    fn test(&self, row: &Endpoint) -> bool {
        row.same(&self.0)
    }
}

/// A lookup with this handle.
pub struct HandleIs(pub u64);

impl<const S: usize, const A: usize> Test<Pending<S, A>> for HandleIs {
    fn test(&self, row: &Pending<S, A>) -> bool {
        row.request.handle == self.0
    }
}
