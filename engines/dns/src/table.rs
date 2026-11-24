//! Ordered fixed tables: the first `count` rows hold the entries in order.
//! Removal keeps the order of the rest (the spec's `List.filter`), and a
//! search reads rows in order (the spec's `List.any`). Each is written once,
//! generic over the row test, so it is translated and proved once. The
//! queues (outputs and held questions) get the same two operations (`drop_where`,
//! `queue_any`).

use crate::{Address, Asked, Attempt, Connection, Endpoint, Open, Pending, Queued, Route};
use fictionet_core::Queue;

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

/// An endpoint on this port.
pub struct OnPort(pub u16);

impl Test<Endpoint> for OnPort {
    fn test(&self, row: &Endpoint) -> bool {
        row.port == self.0
    }
}

/// An endpoint whose address is none of the first `count` of `unicast`.
pub struct Foreign<const P: usize> {
    pub unicast: [Address; P],
    pub count: usize,
}

impl<const P: usize> Test<Endpoint> for Foreign<P> {
    fn test(&self, row: &Endpoint) -> bool {
        !any(&self.unicast, self.count, &AddressOf(*row))
    }
}

/// The address of this endpoint.
pub struct AddressOf(pub Endpoint);

impl Test<Address> for AddressOf {
    fn test(&self, row: &Address) -> bool {
        row.is_of(&self.0)
    }
}

/// A lookup with this handle.
pub struct HandleIs(pub u64);

impl<const S: usize, const A: usize> Test<Pending<S, A>> for HandleIs {
    fn test(&self, row: &Pending<S, A>) -> bool {
        row.request.handle == self.0
    }
}

/// An output that writes on connection `key` (`Output.uses`).
pub struct Uses(pub u64);

impl<B> Test<Queued<B>> for Uses {
    fn test(&self, row: &Queued<B>) -> bool {
        row.uses(self.0)
    }
}

/// A held question on connection `key` (`outstanding`, `loseConnection`).
impl<B> Test<Asked<B>> for Uses {
    fn test(&self, row: &Asked<B>) -> bool {
        row.route.is_tcp(self.0)
    }
}

/// This port.
pub struct PortIs(pub u16);

impl Test<u16> for PortIs {
    fn test(&self, row: &u16) -> bool {
        *row == self.0
    }
}

/// An open whose deadline has passed at this clock.
pub struct Expired(pub u64);

impl Test<Open> for Expired {
    fn test(&self, row: &Open) -> bool {
        row.deadline <= self.0
    }
}

/// An open to this server.
pub struct OpeningTo(pub Endpoint);

impl Test<Open> for OpeningTo {
    fn test(&self, row: &Open) -> bool {
        row.remote.same(&self.0)
    }
}

/// A connection this endpoint opened to this server.
pub struct ClientTo(pub Endpoint);

impl Test<Connection> for ClientTo {
    fn test(&self, row: &Connection) -> bool {
        if !row.client {
            return false;
        }
        row.remote.same(&self.0)
    }
}

/// A transmission on this route with this ID.
pub struct Transmission {
    pub route: Route,
    pub id: u16,
}

impl Test<Attempt> for Transmission {
    fn test(&self, row: &Attempt) -> bool {
        if row.id != self.id {
            return false;
        }
        row.route.same(&self.route)
    }
}

/// A lookup with a transmission on this route with this ID.
impl<const S: usize, const A: usize> Test<Pending<S, A>> for Transmission {
    fn test(&self, row: &Pending<S, A>) -> bool {
        any(&row.attempts, row.attempt_count, self)
    }
}

/// A UDP transmission from this local port.
pub struct FromPort(pub u16);

impl Test<Attempt> for FromPort {
    fn test(&self, row: &Attempt) -> bool {
        match row.route {
            Route::Udp { local, .. } => local.port == self.0,
            Route::Tcp { .. } => false,
        }
    }
}

/// A lookup, the one about to send included, with a UDP transmission in
/// flight from `port` (RFC 5452 section 9.2: "Use multiple different source
/// ports simultaneously in case of multiple outstanding queries", which
/// two attempts of one lookup are).
pub struct PortTaken {
    pub port: u16,
}

impl<const S: usize, const A: usize> Test<Pending<S, A>> for PortTaken {
    fn test(&self, row: &Pending<S, A>) -> bool {
        any(&row.attempts, row.attempt_count, &FromPort(self.port))
    }
}

/// A lookup with a transmission on connection `key`.
impl<const S: usize, const A: usize> Test<Pending<S, A>> for OnTcp {
    fn test(&self, row: &Pending<S, A>) -> bool {
        any(&row.attempts, row.attempt_count, self)
    }
}

/// A queued query of one of this lookup's transmissions in flight: the
/// same route and ID (`clearQueries`).
impl<B, const S: usize, const A: usize> Test<Queued<B>> for Pending<S, A> {
    fn test(&self, row: &Queued<B>) -> bool {
        match row {
            Queued::Query { route, id, .. } => {
                let key = Transmission {
                    route: *route,
                    id: *id,
                };
                any(&self.attempts, self.attempt_count, &key)
            }
            Queued::Connect { .. } => false,
            Queued::Close { .. } => false,
            Queued::Failed { .. } => false,
            Queued::Respond { .. } => false,
        }
    }
}

/// Keep the queued items `test` does not pick, in order.
pub fn drop_where<T, K: Test<T>, const N: usize>(queue: &mut Queue<T, N>, test: &K) {
    let mut left = queue.len();
    while left > 0 {
        match queue.pop() {
            Some(item) => {
                if !test.test(&item) {
                    let _ = queue.push(item);
                }
            }
            None => {}
        }
        left -= 1;
    }
}

/// Take out the first queued item `test` picks, if any; the others keep
/// their order. The queue goes round once.
pub fn take_where<T, K: Test<T>, const N: usize>(queue: &mut Queue<T, N>, test: &K) -> Option<T> {
    let mut taken = None;
    let mut left = queue.len();
    while left > 0 {
        match queue.pop() {
            Some(item) => taken = keep_or_take(queue, test, item, taken),
            None => {}
        }
        left -= 1;
    }
    taken
}

/// One item of `take_where`: it becomes the taken one when it is the
/// first `test` picks, and goes back otherwise.
fn keep_or_take<T, K: Test<T>, const N: usize>(
    queue: &mut Queue<T, N>,
    test: &K,
    item: T,
    taken: Option<T>,
) -> Option<T> {
    match taken {
        Some(first) => {
            let _ = queue.push(item);
            Some(first)
        }
        None => {
            if test.test(&item) {
                Some(item)
            } else {
                let _ = queue.push(item);
                None
            }
        }
    }
}

/// A held question with this handle that has not expired at `now`.
pub struct LiveHandle {
    pub handle: u64,
    pub now: u64,
}

impl<B> Test<Asked<B>> for LiveHandle {
    fn test(&self, row: &Asked<B>) -> bool {
        (row.handle == self.handle) & (self.now < row.deadline)
    }
}

/// Whether a queued item is one `test` picks. The queue goes round once
/// and keeps its order.
pub fn queue_any<T, K: Test<T>, const N: usize>(queue: &mut Queue<T, N>, test: &K) -> bool {
    let mut found = false;
    let mut left = queue.len();
    while left > 0 {
        match queue.pop() {
            Some(item) => {
                found = found | test.test(&item);
                let _ = queue.push(item);
            }
            None => {}
        }
        left -= 1;
    }
    found
}
