#![no_std]
//! Connection state for the Modbus TCP messaging module.

use fictionet_core::{Matches, Table};

/// A TCP connection has one role for its entire lifetime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Client,
    Server,
}

/// The address and ports assigned by TCP management.
#[derive(Clone, Copy, Debug)]
pub struct Connection {
    pub id: u64,
    pub remote: u64,
    pub local_port: u16,
    pub remote_port: u16,
    pub role: Role,
}

struct Handle(u64);

impl Matches<u64> for Handle {
    fn matches(&self, key: &u64) -> bool {
        self.0 == *key
    }
}

/// Live TCP connections and the next fresh handle. Closed rows are reusable,
/// while the high-water mark prevents an old handle from being admitted again.
pub struct Connections<const C: usize> {
    pub next_connection: u64,
    pub rows: Table<u64, Connection, C>,
}

impl<const C: usize> Default for Connections<C> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const C: usize> Connections<C> {
    /// Start with no live connections.
    pub fn new() -> Self {
        Self {
            next_connection: 0,
            rows: Table::new(),
        }
    }

    /// Register a fresh TCP handle when the connection table has room.
    /// TCP management supplies its role, endpoint and port policy.
    pub fn opened(&mut self, connection: Connection) -> bool {
        if connection.id < self.next_connection {
            return false;
        }
        if connection.id == u64::MAX {
            return false;
        }
        match self.rows.insert(connection.id, connection) {
            Ok(_) => {
                self.next_connection = connection.id + 1;
                true
            }
            Err(_) => false,
        }
    }

    /// Retire one live connection and release its table row.
    pub fn closed(&mut self, id: u64) -> bool {
        let at = match self.rows.find(&Handle(id)) {
            Some(at) => at,
            None => return false,
        };
        self.rows.remove(at).is_some()
    }
}

/// One client request retained until its reply, failure, or close.
pub struct Pending<Q> {
    pub connection: u64,
    pub request: Q,
}

/// At most sixteen outstanding client transactions. The table row itself
/// is the transaction identifier. Identifier sixteen remains free when full.
pub struct ClientPending<Q> {
    rows: Table<(), Pending<Q>, 16>,
}

impl<Q> Default for ClientPending<Q> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Q> ClientPending<Q> {
    pub fn new() -> Self {
        Self { rows: Table::new() }
    }

    /// A globally free identifier is also free on the requested connection.
    pub fn fresh_tid(&self, _connection: u64) -> u16 {
        match self.rows.vacant() {
            Some(at) => at as u16,
            None => 16,
        }
    }

    /// Retain a request and return its transaction identifier.
    pub fn reserve(&mut self, pending: Pending<Q>) -> Option<u16> {
        match self.rows.insert((), pending) {
            Ok(at) => Some(at as u16),
            Err(_) => None,
        }
    }

    /// Release a transaction identifier after completion or cancellation.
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
        assert_eq!(connections.next_connection, 10);
        assert_eq!(connections.rows.get(0).unwrap().id, 9);
        assert_eq!(connections.rows.get(1).unwrap().id, 8);
    }

    #[test]
    fn admission_refuses_unrepresentable_successor() {
        let mut connections: Connections<1> = Connections::new();
        let connection = Connection {
            id: u64::MAX,
            remote: 0,
            local_port: 502,
            remote_port: 1030,
            role: Role::Server,
        };
        assert!(!connections.opened(connection));
        assert_eq!(connections.next_connection, 0);
        assert_eq!(connections.rows.vacant(), Some(0));
    }

    #[test]
    fn client_identifiers_stay_free_across_connections_and_reuse() {
        let mut pending = ClientPending::new();
        for i in 0..16 {
            let tid = pending.fresh_tid(i);
            assert_eq!(
                pending.reserve(Pending {
                    connection: i,
                    request: i
                }),
                Some(tid)
            );
            assert_eq!(tid, i as u16);
        }
        assert_eq!(pending.fresh_tid(3), 16);
        assert_eq!(
            pending.reserve(Pending {
                connection: 3,
                request: 20
            }),
            None
        );
        assert!(pending.release(4));
        assert!(!pending.release(4));
        assert_eq!(pending.fresh_tid(3), 4);
        assert_eq!(
            pending.reserve(Pending {
                connection: 3,
                request: 21
            }),
            Some(4)
        );
    }
}
