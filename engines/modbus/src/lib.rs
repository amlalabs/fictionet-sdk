#![no_std]
#![forbid(unsafe_code)]
// Aeneas emits axioms for integer TryFrom. Transaction indices come from
// a 16-row table and fit in the identifier field.
#![allow(clippy::cast_possible_truncation)]
// Aeneas leaves Option::map_or and Option::map_or_else opaque.
#![allow(clippy::option_if_let_else)]
//! Connection state for the Modbus TCP messaging module.

use fictionet_core::{Matches, Table};

/// A TCP connection has one role for its entire lifetime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// Initiates Modbus transactions on this connection.
    Client,
    /// Handles requests received on this connection.
    Server,
}

/// The address and ports assigned by TCP management.
#[derive(Clone, Copy, Debug)]
pub struct Connection {
    /// Monotonically increasing handle given by TCP management.
    pub id: u64,
    /// Remote address as represented by TCP management.
    pub remote: u64,
    /// Port on the local host.
    pub local_port: u16,
    /// Port on the remote host.
    pub remote_port: u16,
    /// Modbus role assigned for this connection's lifetime.
    pub role: Role,
}

struct Handle(u64);

impl Matches<u64> for Handle {
    fn matches(&self, key: &u64) -> bool {
        self.0 == *key
    }
}

/// Live TCP connections and the newest handle admitted.
///
/// Closed rows are reusable. The newest handle prevents an old one from being
/// admitted again. Every `u64` handle is usable once, `u64::MAX` included.
pub struct Connections<const C: usize> {
    /// Newest handle ever admitted, including after it closes.
    pub newest: Option<u64>,
    /// Live rows keyed by their connection handles.
    pub rows: Table<u64, Connection, C>,
}

impl<const C: usize> Default for Connections<C> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const C: usize> Connections<C> {
    /// Start with no live connections.
    #[must_use]
    pub fn new() -> Self {
        Self {
            newest: None,
            rows: Table::new(),
        }
    }

    /// Register a handle newer than every admitted one when the connection
    /// table has room. TCP management supplies its role, endpoint and port
    /// policy.
    pub fn opened(&mut self, connection: Connection) -> bool {
        let fresh = match self.newest {
            Some(newest) => newest < connection.id,
            None => true,
        };
        if !fresh {
            return false;
        }
        match self.rows.insert(connection.id, connection) {
            Ok(_) => {
                self.newest = Some(connection.id);
                true
            }
            Err(_) => false,
        }
    }

    /// Retire one live connection and release its table row.
    pub fn closed(&mut self, id: u64) -> bool {
        let Some(at) = self.rows.find(&Handle(id)) else {
            return false;
        };
        self.rows.remove(at).is_some()
    }
}

/// One client request retained until its reply, failure, or close. `sent`
/// records that TCP management has taken the request: only then can a
/// response match it [TCP 4.4.1.3].
pub struct Pending<Q> {
    /// Request retained for matching the eventual response.
    pub request: Q,
    /// Whether TCP management has taken the request.
    pub sent: bool,
}

/// At most sixteen outstanding client transactions, each keyed by its
/// connection. The table row itself is the transaction identifier.
/// Identifier sixteen remains free when full.
pub struct ClientPending<Q> {
    rows: Table<u64, Pending<Q>, 16>,
}

impl<Q> Default for ClientPending<Q> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Q> ClientPending<Q> {
    /// Starts with no pending client requests.
    #[must_use]
    pub fn new() -> Self {
        Self { rows: Table::new() }
    }

    /// A globally free identifier is also free on the requested connection.
    pub const fn fresh_tid(&self, _connection: u64) -> u16 {
        match self.rows.vacant() {
            Some(at) => at as u16,
            None => 16,
        }
    }

    /// Retain a request on its connection, not yet sent, and return its
    /// transaction identifier.
    pub fn reserve(&mut self, connection: u64, request: Q) -> Option<u16> {
        match self.rows.insert(
            connection,
            Pending {
                request,
                sent: false,
            },
        ) {
            Ok(at) => Some(at as u16),
            Err(_) => None,
        }
    }

    /// TCP management has taken the request with this identifier.
    pub const fn sent(&mut self, tid: u16) -> bool {
        match self.rows.get_mut(tid as usize) {
            Some(pending) => {
                pending.sent = true;
                true
            }
            None => false,
        }
    }

    /// Whether a response on `connection` with `tid` answers a pending
    /// request: one on that same connection that has been sent [TCP 4.4.1.3].
    const fn matched(&self, connection: u64, tid: u16) -> bool {
        self.holds(tid as usize, connection) && self.was_sent(tid as usize)
    }

    /// Whether row `at` holds a transaction on `connection`.
    const fn holds(&self, at: usize, connection: u64) -> bool {
        match self.rows.key(at) {
            Some(key) => *key == connection,
            None => false,
        }
    }

    /// Whether row `at` holds a transaction that has been sent.
    const fn was_sent(&self, at: usize) -> bool {
        match self.rows.get(at) {
            Some(pending) => pending.sent,
            None => false,
        }
    }

    /// The request a response on `connection` with `tid` answers, to read
    /// the response against. Any other response is unmatched.
    pub const fn matching(&self, connection: u64, tid: u16) -> Option<&Q> {
        if !self.matched(connection, tid) {
            return None;
        }
        match self.rows.get(tid as usize) {
            Some(pending) => Some(&pending.request),
            None => None,
        }
    }

    /// Retire the transaction a response completes and return its request.
    /// An unmatched response changes nothing.
    pub fn complete(&mut self, connection: u64, tid: u16) -> Option<Q> {
        if !self.matched(connection, tid) {
            return None;
        }
        match self.rows.remove(tid as usize) {
            Some((_, pending)) => Some(pending.request),
            None => None,
        }
    }

    /// Retire one transaction of a closed connection and return its
    /// identifier and request for the negative confirmation. Repeat until
    /// `None`: each transaction is returned once, and other connections'
    /// transactions stay.
    pub fn close_next(&mut self, connection: u64) -> Option<(u16, Q)> {
        match self.rows.find(&Handle(connection)) {
            Some(at) => match self.rows.remove(at) {
                Some((_, pending)) => Some((at as u16, pending.request)),
                None => None,
            },
            None => None,
        }
    }

    /// Release a transaction identifier after a local failure or
    /// cancellation.
    pub fn release(&mut self, tid: u16) -> bool {
        self.rows.remove(tid as usize).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admission_reuses_capacity_but_never_reuses_a_handle() {
        let mut connections: Connections<2> = Connections::new();
        let first = Connection {
            id: 4,
            remote: 9,
            local_port: 502,
            remote_port: 1030,
            role: Role::Server,
        };
        assert!(connections.opened(first));
        assert!(!connections.opened(first));
        let mut second = first;
        second.id = 8;
        assert!(connections.opened(second));
        let mut third = first;
        third.id = 9;
        assert!(!connections.opened(third));
        assert!(connections.closed(4));
        assert!(!connections.closed(4));
        assert!(!connections.opened(first));
        assert!(connections.opened(third));
        assert_eq!(connections.rows.get(0).unwrap().id, 9);
        assert_eq!(connections.rows.get(1).unwrap().id, 8);
    }

    #[test]
    fn the_last_handle_is_admitted_once() {
        let mut connections: Connections<2> = Connections::new();
        let last = Connection {
            id: u64::MAX,
            remote: 0,
            local_port: 502,
            remote_port: 1030,
            role: Role::Server,
        };
        assert!(connections.opened(last));
        assert!(connections.closed(u64::MAX));
        assert!(!connections.opened(last));
        let mut older = last;
        older.id = 7;
        assert!(!connections.opened(older));
    }

    #[test]
    fn client_identifiers_stay_free_across_connections_and_reuse() {
        let mut pending = ClientPending::new();
        for id in 0_u16..16 {
            let connection = u64::from(id);
            let tid = pending.fresh_tid(connection);
            assert_eq!(pending.reserve(connection, id), Some(tid));
            assert_eq!(tid, id);
        }
        assert_eq!(pending.fresh_tid(3), 16);
        assert_eq!(pending.reserve(3, 20), None);
        assert!(pending.release(4));
        assert!(!pending.release(4));
        assert_eq!(pending.fresh_tid(3), 4);
        assert_eq!(pending.reserve(3, 21), Some(4));
    }

    #[test]
    fn only_a_sent_request_on_its_connection_matches() {
        let mut pending = ClientPending::new();
        let tid = pending.reserve(7, 70).unwrap();
        assert_eq!(pending.matching(7, tid), None);
        assert_eq!(pending.complete(7, tid), None);
        assert!(pending.sent(tid));
        assert_eq!(pending.matching(8, tid), None);
        assert_eq!(pending.complete(8, tid), None);
        assert_eq!(pending.matching(7, tid), Some(&70));
        assert_eq!(pending.complete(7, tid), Some(70));
        assert_eq!(pending.complete(7, tid), None);
    }

    #[test]
    fn closing_returns_each_transaction_once_and_keeps_other_connections() {
        let mut pending = ClientPending::new();
        let first = pending.reserve(1, 10).unwrap();
        let other = pending.reserve(2, 20).unwrap();
        let second = pending.reserve(1, 11).unwrap();
        assert_eq!(pending.close_next(1), Some((first, 10)));
        assert_eq!(pending.close_next(1), Some((second, 11)));
        assert_eq!(pending.close_next(1), None);
        assert!(pending.sent(other));
        assert_eq!(pending.complete(2, other), Some(20));
    }
}
