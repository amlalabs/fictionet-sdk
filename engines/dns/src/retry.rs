//! The rewrites of a lookup a reply's header decides: a retry without OPT
//! (`retryClassic`, RFC 6891 section 6.2.2), a retry over TCP at the
//! server that truncated (`retryTcp`, RFC 2181 section 9 and RFC 7766
//! section 5), and the removal of a failed server (`removeServer`, RFC 1035
//! section 7.2). Each takes one unit of the lookup's work (`spend`). After
//! a server fault the answered transmission also leaves the lookup
//! (`consumeAttempt`), which takes no work.
//!
//! Lookups are named by list position `at` and by their slot `slot`
//! (`self.lookups.slot(at)`). The reply step (`Dns::take_reply`) is the
//! caller.

use crate::table;
use crate::{Dns, Failure, Route, lookup};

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
    /// One unit of the work of the lookup in slot `slot`, with its two
    /// credits (`pendingCredits`). Nothing when no work is left.
    pub(crate) fn spend(&mut self, slot: usize) {
        let row = &mut self.lookups.rows[slot];
        if row.remaining > 0 {
            row.remaining -= 1;
            self.client_credits -= 2;
        }
    }

    /// The start of a retry of the lookup in slot `slot`: its queued
    /// queries leave the queue (`clearQueries`), it has no transmission in
    /// flight, and it is due now.
    fn restart(&mut self, slot: usize) {
        self.clear_queries(slot);
        let row = &mut self.lookups.rows[slot];
        row.attempt_count = 0;
        row.next = self.now;
    }

    /// `retryClassic`: the lookup in slot `slot` asks again without OPT,
    /// in a new round, now: at once at the server that replied, at another
    /// when that one's own retry time has come (`udp_wait`).
    pub(crate) fn retry_classic(&mut self, slot: usize) {
        self.restart(slot);
        let row = &mut self.lookups.rows[slot];
        row.edns = false;
        row.round_count = 0;
        row.preferred = None;
        self.spend(slot);
    }

    /// `retryTcp`: the lookup in slot `slot` asks again over TCP, now, at
    /// its server `server` (the one that truncated) while that server is
    /// eligible over TCP; one already removed (board ruling (ii)) is not
    /// waited for, and the retry goes to a server that is.
    pub(crate) fn retry_tcp(&mut self, slot: usize, server: usize) {
        self.restart(slot);
        let retry = self.config.retry_limit;
        let row = &mut self.lookups.rows[slot];
        row.tcp = true;
        let keep = lookup::eligible(row, server, retry);
        row.preferred = if keep { Some(server as u8) } else { None };
        self.spend(slot);
    }

    /// `removeServer` for server `server` (below 64) of the lookup at
    /// position `at` in slot `slot`: with no other live server the lookup
    /// fails (`noServers`); otherwise the server is removed, leaves the
    /// round (which starts again when every other live server was tried),
    /// and the lookup is due now (the spec's `immediate` choice); a UDP
    /// query still waits for the next server's own retry time
    /// (`udp_wait`, RFC 1035 section 7.2).
    pub(crate) fn remove_server(&mut self, at: usize, slot: usize, server: usize) {
        if !lookup::others_live(&self.lookups.rows[slot], server) {
            self.finish(at, Failure::NoServers);
            return;
        }
        let tried = lookup::others_tried(&self.lookups.rows[slot], server);
        let row = &mut self.lookups.rows[slot];
        row.removed |= 1 << server;
        lookup::leave_round(row, server);
        if tried {
            row.round_count = 0;
        }
        row.preferred = None;
        row.next = self.now;
        self.spend(slot);
    }

    /// A server fault (the spec's `serverFault` with the immediate
    /// choice): `removeServer` for server `server` of the lookup at
    /// position `at` in slot `slot`, then `consumeAttempt` for the reply on
    /// `route` with ID `id`. When the removal finished the lookup (no other
    /// live server), the lookup is gone with its queued queries and there
    /// is nothing left to consume; the slot is then free, so it is not
    /// touched.
    pub(crate) fn server_fault(
        &mut self,
        at: usize,
        slot: usize,
        server: usize,
        route: Route,
        id: u16,
    ) {
        let before = self.lookups.count;
        self.remove_server(at, slot, server);
        if self.lookups.count == before {
            self.consume_attempt(slot, route, id);
        }
    }

    /// `consumeAttempt`: the transmission a reply answered, on `route` with
    /// ID `id`, leaves the lookup in slot `slot`, the others keep their
    /// order. Its query stays queued if the reply came before the drain: it
    /// holds its own question, and the spec keeps it too.
    pub(crate) fn consume_attempt(&mut self, slot: usize, route: Route, id: u16) {
        let row = &mut self.lookups.rows[slot];
        let key = table::Transmission { route, id };
        row.attempt_count = table::remove(&mut row.attempts, row.attempt_count, &key);
    }
}
