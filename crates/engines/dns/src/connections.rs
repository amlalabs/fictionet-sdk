//! The TCP connections a resolver asked for.

use fictionet_core::{Address, Endpoint};

use crate::NO_ENDPOINT;

/// What a place of the connection table holds.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Link {
    Free,
    /// The program is opening it, and has until then.
    Opening {
        deadline: u64,
    },
    Open {
        key: u64,
    },
    /// Its [`Output::Close`](crate::Output::Close) waits for
    /// [`Resolver::give`](crate::Resolver::give).
    Closing {
        key: u64,
    },
}

/// One connection.
#[derive(Clone, Copy, Debug)]
pub struct ConnectionRow {
    pub(crate) link: Link,
    pub(crate) local: Address,
    pub(crate) remote: Endpoint,
}

impl ConnectionRow {
    pub const EMPTY: Self = Self {
        link: Link::Free,
        local: NO_ENDPOINT.address,
        remote: NO_ENDPOINT,
    };

    /// The key, when the program has given it one.
    pub(crate) fn key(&self) -> Option<u64> {
        match self.link {
            Link::Open { key } | Link::Closing { key } => Some(key),
            Link::Free | Link::Opening { .. } => None,
        }
    }

    /// The key, when queries can go on it.
    pub(crate) fn open(&self) -> Option<u64> {
        match self.link {
            Link::Open { key } => Some(key),
            _ => None,
        }
    }
}

/// The place of the connection with this key.
pub(crate) fn with_key(rows: &[ConnectionRow], key: u64) -> Option<usize> {
    let mut at = 0;
    while at < rows.len() {
        if let Some(own) = rows[at].key() {
            if own == key {
                return Some(at);
            }
        }
        at += 1;
    }
    None
}

/// What there is on the way to `remote`.
#[derive(Clone, Copy)]
pub(crate) enum Way {
    Open(u64),
    Opening,
    None,
}

/// The first open connection to `remote`, or else whether one is being opened.
pub(crate) fn way_to(rows: &[ConnectionRow], remote: &Endpoint) -> Way {
    let mut way = Way::None;
    let mut at = 0;
    while at < rows.len() {
        if rows[at].remote == *remote {
            let link = rows[at].link;
            match link {
                Link::Open { key } => return Way::Open(key),
                Link::Opening { .. } => way = Way::Opening,
                Link::Free | Link::Closing { .. } => {}
            }
        }
        at += 1;
    }
    way
}

/// The first free place.
pub(crate) fn free(rows: &[ConnectionRow]) -> Option<usize> {
    let mut at = 0;
    while at < rows.len() {
        if matches!(rows[at].link, Link::Free) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The place where a connection from `local` to `remote` is being opened.
pub(crate) fn being_opened(
    rows: &[ConnectionRow],
    local: &Address,
    remote: &Endpoint,
) -> Option<usize> {
    let mut at = 0;
    while at < rows.len() {
        if let Link::Opening { .. } = rows[at].link {
            if (rows[at].local == *local) & (rows[at].remote == *remote) {
                return Some(at);
            }
        }
        at += 1;
    }
    None
}
