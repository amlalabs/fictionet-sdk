//! `wake`: when the driver must next step the engine with no new input.

use fictionet_core::Endpoint;

use crate::table::{self, OnTcp, Test};
use crate::{Connection, Dns, Open, Pending, lookup};

/// The earlier of a wake so far and a time.
fn earlier(best: Option<u64>, time: u64) -> Option<u64> {
    match best {
        Some(old) => {
            if time < old {
                Some(time)
            } else {
                Some(old)
            }
        }
        None => Some(time),
    }
}

/// The earliest deadline of the opens (the first `count` rows of
/// `opening`) to a next server of `pending`; none when there is no such
/// open.
fn opens_wake<const S: usize, const A: usize, const C: usize>(
    pending: &Pending<S, A>,
    retry: u32,
    opening: &[Open; C],
    count: usize,
) -> Option<u64> {
    let all_in = lookup::all_in_round(pending, retry);
    let mut best = None;
    let mut at = 0;
    while at < count {
        if at < C {
            let open = opening[at];
            if next_to(pending, retry, all_in, &open.remote) {
                best = earlier(best, open.deadline);
            }
        }
        at += 1;
    }
    best
}

/// Whether `remote` is a next server of `pending`.
fn next_to<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    retry: u32,
    all_in: bool,
    remote: &Endpoint,
) -> bool {
    let count = lookup::server_count(&pending.request);
    let mut server = 0;
    while server < count {
        if server < S {
            if lookup::is_next(pending, server, retry, all_in) {
                if pending.request.servers[server] == *remote {
                    return true;
                }
            }
        }
        server += 1;
    }
    false
}

/// A TCP lookup with `remote` as a next server.
struct Awaits {
    remote: Endpoint,
    retry: u32,
}

impl<const S: usize, const A: usize> Test<Pending<S, A>> for Awaits {
    fn test(&self, row: &Pending<S, A>) -> bool {
        if !row.tcp {
            return false;
        }
        let all_in = lookup::all_in_round(row, self.retry);
        next_to(row, self.retry, all_in, &self.remote)
    }
}

impl<
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Dns<L, S, A, C, Q, P, X>
{
    /// `wake`: now when an output is queued; otherwise the earliest of
    /// each lookup's deadline and due time, and each idle connection's close time; none when there is nothing. A
    /// close time past `u64::MAX` reads as `u64::MAX`, which the clock
    /// never reaches (`CLOCK_LIMIT`).
    pub fn wake(&mut self) -> Option<u64> {
        if !self.output.is_empty() {
            return Some(self.now);
        }
        let best = self.lookups_wake();
        self.connections_wake(best)
    }

    /// The earliest wake of the live lookups, in list order.
    fn lookups_wake(&self) -> Option<u64> {
        let mut best = None;
        let mut at = 0;
        while at < self.lookups.count {
            let slot = self.lookups.slot(at);
            if slot < L {
                best = earlier(best, self.lookup_wake(slot));
            }
            at += 1;
        }
        best
    }

    /// One lookup's wake: its deadline, or its due time when earlier. A
    /// TCP lookup with no connection to a next server waits for the opens to
    /// them, and is due when the earliest of those times out.
    fn lookup_wake(&self, slot: usize) -> u64 {
        let pending = &self.lookups.rows[slot];
        let retry = self.config.retry_limit;
        let waiting = if pending.tcp {
            if self.tcp_server(slot, lookup::all_in_round(pending, retry)) {
                None
            } else {
                opens_wake(pending, retry, &self.opening, self.opening_count)
            }
        } else {
            None
        };
        let due = match waiting {
            Some(time) => time,
            None => pending.next,
        };
        let deadline = pending.request.deadline;
        if due < deadline { due } else { deadline }
    }

    /// `best` lowered by each idle connection's close time, in order. One
    /// that a lookup awaits does not close.
    fn connections_wake(&mut self, best: Option<u64>) -> Option<u64> {
        let mut best = best;
        let mut at = 0;
        while at < self.connection_count {
            if at < C {
                let connection = self.connections[at];
                if !self.awaited(&connection) && !self.outstanding(connection.key) {
                    let idle = self.idle_ms(connection.client);
                    let close = if idle > u64::MAX - connection.activity {
                        u64::MAX
                    } else {
                        connection.activity + idle
                    };
                    best = earlier(best, close);
                }
            }
            at += 1;
        }
        best
    }

    /// The idle time of a connection: none for one this endpoint opened,
    /// the override or the configured one for a server connection.
    pub(crate) fn idle_ms(&self, client: bool) -> u64 {
        if client {
            0
        } else {
            match self.server_idle {
                Some(milliseconds) => milliseconds,
                None => self.config.server_idle,
            }
        }
    }

    /// Whether a TCP lookup may send its next query on `connection`: this
    /// endpoint opened it to a next server of the lookup (RFC 7766 section
    /// 6.2.1), so it is not idle.
    pub(crate) fn awaited(&self, connection: &Connection) -> bool {
        if !connection.client {
            return false;
        }
        self.lookups.any(&Awaits {
            remote: connection.remote,
            retry: self.config.retry_limit,
        })
    }

    /// `outstanding`: a transmission or a queued output on the connection
    /// `key`. The queue goes round once and keeps its order.
    pub(crate) fn outstanding(&mut self, key: u64) -> bool {
        if self.lookups.any(&OnTcp(key)) {
            return true;
        }
        table::queue_any(&mut self.output, &table::Uses(key))
    }
}
