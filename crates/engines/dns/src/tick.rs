//! `Transition.tick`: time moves on, expired work finishes, every due
//! lookup is serviced once (`Service`), and idle connections close
//! (`closeIdle`).
//!
//! Lookups are visited by list position `at`; their rows live in slot
//! `self.lookups.slot(at)`.

use fictionet_core::{Address, Endpoint};

use crate::table::{self, ClientTo, Expired, KeyIs, OpeningTo, PortTaken, QueryOf};
use crate::{
    Attempt, Config, Dns, Draw, Failure, Lookup, Open, Pending, Question, Queued, Route, lookup,
};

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
    /// `Transition.tick`, for an elapsed time that keeps the clock below
    /// `CLOCK_LIMIT` (`Input::Tick` checks it).
    pub(crate) fn tick(&mut self, elapsed: u64) {
        self.advance(elapsed);
        self.service();
        self.close_idle();
    }

    /// `advance`: move the clock, finish every lookup past its deadline or
    /// out of work, in order, drop the opens past their deadline.
    fn advance(&mut self, elapsed: u64) {
        self.now += elapsed;
        let mut at = 0;
        while at < self.lookups.count {
            if self.expire(at) {
            } else {
                at += 1;
            }
        }
        self.opening_count =
            table::remove(&mut self.opening, self.opening_count, &Expired(self.now));
    }

    /// Finish the lookup at position `at` when its deadline has passed
    /// (`timeout`) or its work is used up and its current wait has elapsed
    /// (`exhausted`). While `self.now < row.next`, a sent query's reply is
    /// still in flight and must be waited for before giving up. True when
    /// it left the list.
    fn expire(&mut self, at: usize) -> bool {
        let slot = self.lookups.slot(at);
        if slot >= L {
            return false;
        }
        if self.lookups.rows[slot].request.deadline <= self.now {
            self.finish(at, Failure::Timeout);
            return true;
        }
        if (self.lookups.rows[slot].remaining == 0) & (self.lookups.rows[slot].next <= self.now) {
            self.finish(at, Failure::Exhausted);
            return true;
        }
        false
    }

    /// `clearQueries`: the queued queries of the transmissions of the
    /// lookup in slot `slot` (by route and ID) leave the output queue. A
    /// lookup with no transmission names none, so the queue is not walked.
    pub(crate) fn clear_queries(&mut self, slot: usize) {
        if self.lookups.rows[slot].attempt_count != 0 {
            table::drop_where(&mut self.output, &self.lookups.rows[slot]);
        }
    }

    /// `finish` with a failure: release the lookup and its credits, drop
    /// every query of it still queued (`QueryOf`: those of transmissions a
    /// reply already answered too, so none goes out under a later lookup
    /// with the same handle), and queue its result in the place the lookup
    /// held for it (`room`).
    pub(crate) fn finish(&mut self, at: usize, why: Failure) {
        let slot = self.lookups.slot(at);
        if slot < L {
            let handle = self.lookups.rows[slot].request.handle;
            let credits = 2 * self.lookups.rows[slot].remaining as u64 + 1;
            self.lookups.remove_at(at);
            self.client_credits -= credits;
            table::drop_where(&mut self.output, &QueryOf(handle));
            self.enqueue(Queued::Failed { handle, why });
        }
    }

    /// `Service`: each lookup once, in order.
    fn service(&mut self) {
        let mut at = 0;
        while at < self.lookups.count {
            if self.service_one(at) {
            } else {
                at += 1;
            }
        }
    }

    /// `ServiceOne` for the lookup at position `at`. True when it finished
    /// and left the list. A lookup waits while the queue has no place for
    /// what it would queue (`room`).
    fn service_one(&mut self, at: usize) -> bool {
        let slot = self.lookups.slot(at);
        if slot >= L {
            return false;
        }
        if self.now < self.lookups.rows[slot].next {
            return false;
        }
        if !self.room() {
            return false;
        }
        let retry = self.config.retry_limit;
        let all_in = lookup::all_in_round(&self.lookups.rows[slot], retry);
        let first = lookup::first_next(&self.lookups.rows[slot], retry, all_in);
        if first >= lookup::server_count(&self.lookups.rows[slot].request) {
            self.finish(at, Failure::NoServers);
            return true;
        }
        if self.lookups.rows[slot].tcp {
            self.service_tcp(at, slot, all_in)
        } else {
            self.service_udp(at, slot, all_in)
        }
    }

    /// A UDP lookup with a next server. Without a source address of a next
    /// server's family nothing can be sent. Otherwise, RFC 1035 section
    /// 7.2, the lookup waits until such a server's own retry wait has
    /// passed (`udp_wait`), and then a send is possible (a usable port is
    /// free: `new` sizes the in-flight transmissions below the port
    /// range): it takes the draw when the draw gives a fresh transmission,
    /// uses the draw up when it cannot, and waits for one when there is
    /// none.
    fn service_udp(&mut self, at: usize, slot: usize, all_in: bool) -> bool {
        match udp_wait(&self.lookups.rows[slot], &self.config, all_in) {
            None => {
                self.finish(at, Failure::Exhausted);
                return true;
            }
            Some(time) => {
                if time > self.now {
                    self.lookups.rows[slot].next = time;
                    return false;
                }
            }
        }
        match self.draw {
            None => {}
            Some(draw) => match self.udp_route(slot, all_in, draw.id, draw.port) {
                Some((server, route)) => {
                    let delay = self.route_delay(&route);
                    self.send(slot, server, route, draw, delay, all_in);
                }
                None => self.draw = None,
            },
        }
        false
    }

    /// `RetryDelay` for a UDP route: the remembered RTT of its local
    /// address and server, or `no_history`.
    fn route_delay(&self, route: &Route) -> u64 {
        match route {
            Route::Udp { local, remote } => {
                let predicted = self.predicted(local, remote);
                self.config.udp_delay(predicted)
            }
            Route::Tcp { .. } => self.config.tcp_wait,
        }
    }

    /// A next server whose retry wait has passed (`ready`) and a source
    /// address for which the draw `(id, port)` is a fresh transmission
    /// (`SendAllowed` over UDP).
    fn udp_route(&self, slot: usize, all_in: bool, id: u16, port: u16) -> Option<(usize, Route)> {
        if !self.config.usable_port(port) {
            return None;
        }
        let taken = PortTaken { port };
        if self.lookups.any(&taken) {
            return None;
        }
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups.rows[slot].request);
        let mut server = 0;
        while server < count {
            if lookup::is_next(&self.lookups.rows[slot], server, retry, all_in)
                & lookup::ready(&self.lookups.rows[slot], server, self.now)
            {
                match self.udp_source(slot, server, id, port) {
                    Some(route) => return Some((server, route)),
                    None => {}
                }
            }
            server += 1;
        }
        None
    }

    /// A source address of server `server`'s family from which
    /// `(id, port)` to it is a fresh transmission.
    fn udp_source(&self, slot: usize, server: usize, id: u16, port: u16) -> Option<Route> {
        if server >= S {
            return None;
        }
        let remote = self.lookups.rows[slot].request.servers[server];
        let wanted = self.lookups.rows[slot].request.sources[server];
        let mut source = 0;
        while source < self.config.source_count {
            if source < P {
                let from = self.config.sources[source];
                if fits(&from, &remote, &wanted) {
                    let route = Route::Udp {
                        local: Endpoint {
                            address: from.address,
                            port,
                        },
                        remote,
                    };
                    if self.fresh(&route, id) {
                        return Some(route);
                    }
                }
            }
            source += 1;
        }
        None
    }

    /// RFC 5452 section 9.2 and RFC 7766 section 6.2.1 (`FreshAttempt`):
    /// no transmission in flight on `route` has ID `id`.
    fn fresh(&self, route: &Route, id: u16) -> bool {
        let test = table::Transmission { route: *route, id };
        !self.lookups.any(&test)
    }

    /// A TCP lookup with a next server. A next server with a connection
    /// makes a send possible: it takes the draw when the draw's ID is
    /// fresh on such a connection, uses the draw up when it is not, and
    /// waits for one when there is none. Otherwise the first next server
    /// with an open waits for it, or with a source address of its family
    /// gets one shared open from the first such address. With neither,
    /// nothing can be sent.
    fn service_tcp(&mut self, at: usize, slot: usize, all_in: bool) -> bool {
        if self.tcp_server(slot, all_in) {
            match self.draw {
                None => {}
                Some(draw) => match self.tcp_route(slot, all_in, draw.id) {
                    Some((server, key)) => {
                        let delay = self.config.tcp_wait;
                        self.send(slot, server, Route::Tcp { key }, draw, delay, all_in);
                    }
                    None => self.draw = None,
                },
            }
            return false;
        }
        let choice = open_choice(
            &self.lookups.rows[slot],
            &self.config,
            &self.opening,
            self.opening_count,
            all_in,
        );
        match choice {
            OpenChoice::Wait => false,
            OpenChoice::Open { local, remote } => {
                self.start_open(slot, local, remote);
                false
            }
            OpenChoice::Nothing => {
                self.finish(at, Failure::Exhausted);
                true
            }
        }
    }

    /// Whether a next server has a connection this endpoint opened.
    pub(crate) fn tcp_server(&self, slot: usize, all_in: bool) -> bool {
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups.rows[slot].request);
        let mut server = 0;
        while server < count {
            if server < S {
                if lookup::is_next(&self.lookups.rows[slot], server, retry, all_in) {
                    let remote = self.lookups.rows[slot].request.servers[server];
                    if table::any(&self.connections, self.connection_count, &ClientTo(remote)) {
                        return true;
                    }
                }
            }
            server += 1;
        }
        false
    }

    /// A next server and connection to it on which ID `id` is fresh.
    fn tcp_route(&self, slot: usize, all_in: bool, id: u16) -> Option<(usize, u64)> {
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups.rows[slot].request);
        let mut server = 0;
        while server < count {
            if server < S {
                if lookup::is_next(&self.lookups.rows[slot], server, retry, all_in) {
                    match self.tcp_connection(self.lookups.rows[slot].request.servers[server], id) {
                        Some(key) => return Some((server, key)),
                        None => {}
                    }
                }
            }
            server += 1;
        }
        None
    }

    /// A connection this endpoint opened to `remote` on which ID `id` is
    /// fresh.
    fn tcp_connection(&self, remote: Endpoint, id: u16) -> Option<u64> {
        let to = ClientTo(remote);
        let mut at = 0;
        while at < self.connection_count {
            if at < C {
                let connection = self.connections[at];
                if table::Test::test(&to, &connection) {
                    if self.fresh(
                        &Route::Tcp {
                            key: connection.key,
                        },
                        id,
                    ) {
                        return Some(connection.key);
                    }
                }
            }
            at += 1;
        }
        None
    }

    /// `startOpen`: one open from `local` to `remote`, waited for
    /// `tcp_wait`, charged one unit of the lookup's work.
    fn start_open(&mut self, slot: usize, local: Endpoint, remote: Endpoint) {
        let count = self.opening_count;
        if count < C {
            self.opening[count] = Open {
                local,
                remote,
                deadline: self.now + self.config.tcp_wait,
            };
            self.opening_count = count + 1;
        }
        self.lookups.rows[slot].remaining -= 1;
        self.client_credits -= 2;
        self.enqueue(Queued::Connect { local, remote });
    }

    /// `sentState`: keep the transmission in the lookup in slot `slot`,
    /// mark the connection active, use the draw up and queue the query:
    /// the draw's ID, and the question's name in the draw's case.
    fn send(
        &mut self,
        slot: usize,
        server: usize,
        route: Route,
        draw: Draw,
        delay: u64,
        all_in: bool,
    ) {
        if slot < L {
            let now = self.now;
            let retry = self.config.retry_limit;
            let opt = if self.lookups.rows[slot].edns {
                Some(self.lookups.rows[slot].udp_size)
            } else {
                None
            };
            let id = draw.id;
            let attempt = Attempt {
                route,
                id,
                opt,
                sent: now,
                case: draw.case,
            };
            lookup::record(
                &mut self.lookups.rows[slot],
                server,
                attempt,
                delay,
                retry,
                all_in,
            );
            self.client_credits -= 2;
            self.touch(route);
            self.draw = None;
            let asked = self.question(slot as u16);
            let question = Question {
                name: asked.name.with_case(&draw.case),
                ..asked
            };
            let handle = self.lookups.rows[slot].request.handle;
            self.enqueue(Queued::Query {
                handle,
                route,
                id,
                question,
                opt,
            });
        }
    }

    /// `touch`: a complete message on a connection is activity now.
    pub(crate) fn touch(&mut self, route: Route) {
        match route {
            Route::Tcp { key } => {
                let mut at = 0;
                while at < self.connection_count {
                    if at < C {
                        if self.connections[at].key == key {
                            self.connections[at].activity = self.now;
                        }
                    }
                    at += 1;
                }
            }
            Route::Udp { .. } => {}
        }
    }

    /// `closeIdle`: close each idle connection, in order.
    fn close_idle(&mut self) {
        let mut at = 0;
        while at < self.connection_count {
            if self.close_if_idle(at) {
            } else {
                at += 1;
            }
        }
    }

    /// `idleDue` for connection `at`, and its close. Client connections
    /// have no idle time; server connections have the override or the
    /// configured one. A lookup that waits to send on it keeps it
    /// (`awaited`), and so do work in flight or queued on it and a queue
    /// with no place for the close (`room`).
    fn close_if_idle(&mut self, at: usize) -> bool {
        if at >= C {
            return false;
        }
        let connection = self.connections[at];
        let idle = self.idle_ms(connection.client);
        if idle > self.now {
            return false;
        }
        if connection.activity > self.now - idle {
            return false;
        }
        if self.awaited(&connection) {
            return false;
        }
        if self.outstanding(connection.key) {
            return false;
        }
        if !self.room() {
            return false;
        }
        self.connection_count = table::remove(
            &mut self.connections,
            self.connection_count,
            &KeyIs(connection.key),
        );
        self.enqueue(Queued::Close {
            key: connection.key,
        });
        true
    }
}

/// Whether source `from` may send to `remote`: of its family, and the
/// address `wanted` when one is named.
fn fits(from: &Endpoint, remote: &Endpoint, wanted: &Address) -> bool {
    if from.address.is_v4() != remote.address.is_v4() {
        return false;
    }
    unspecified(wanted) | (*wanted == from.address)
}

/// Whether `address` is the unspecified address of its family.
fn unspecified(address: &Address) -> bool {
    match address {
        Address::V4(octets) => *octets == [0; 4],
        Address::V6(octets) => *octets == [0; 16],
    }
}

impl<const P: usize, const X: usize> Config<P, X> {
    /// The first source that may send to `remote` (`fits`), or the
    /// source count when there is none.
    fn source_to(&self, remote: &Endpoint, wanted: &Address) -> usize {
        let mut found = self.source_count;
        let mut source = 0;
        while source < self.source_count {
            if (source < P) & (found == self.source_count) {
                if fits(&self.sources[source], remote, wanted) {
                    found = source;
                }
            }
            source += 1;
        }
        found
    }

    /// The servers of `request` this host cannot reach, a bit per server:
    /// those with no source address that may send to them (`source_to`:
    /// of their family, and the address the request names for them when
    /// it names one). A lookup skips them like removed
    /// servers.
    pub(crate) fn unreachable<const S: usize>(&self, request: &Lookup<S>) -> u64 {
        let count = lookup::server_count(request);
        let mut mask = 0;
        let mut server = 0;
        while server < count {
            if (server < S) & (server < 64) {
                let wanted = request.sources[server];
                if self.source_to(&request.servers[server], &wanted) >= self.source_count {
                    mask |= 1 << server;
                }
            }
            server += 1;
        }
        mask
    }

    /// The first source address of `remote`'s family (`SameFamily`), or
    /// the source count when there is none.
    fn source_for(&self, remote: &Endpoint) -> usize {
        let mut source = 0;
        while source < self.source_count {
            if source < P {
                if self.sources[source].address.is_v4() == remote.address.is_v4() {
                    return source;
                }
            }
            source += 1;
        }
        self.source_count
    }
}

/// RFC 1035 section 7.2: the earliest time a UDP query may go to a next
/// server of `pending` that has a source address of its family (its
/// `server_next`), or none when no next server has such an address.
fn udp_wait<const S: usize, const A: usize, const P: usize, const X: usize>(
    pending: &Pending<S, A>,
    config: &Config<P, X>,
    all_in: bool,
) -> Option<u64> {
    let retry = config.retry_limit;
    let count = lookup::server_count(&pending.request);
    let mut best: Option<u64> = None;
    let mut server = 0;
    while server < count {
        if server < S {
            if lookup::is_next(pending, server, retry, all_in) {
                let remote = pending.request.servers[server];
                if config.source_for(&remote) < config.source_count {
                    let time = pending.server_next[server];
                    best = match best {
                        Some(old) => {
                            if time < old {
                                Some(time)
                            } else {
                                Some(old)
                            }
                        }
                        None => Some(time),
                    };
                }
            }
        }
        server += 1;
    }
    best
}

/// The first next server of `pending` that has an open (`waitingOpen`) or
/// a source address of its family (`open`).
fn open_choice<const S: usize, const A: usize, const C: usize, const P: usize, const X: usize>(
    pending: &Pending<S, A>,
    config: &Config<P, X>,
    opening: &[Open; C],
    opening_count: usize,
    all_in: bool,
) -> OpenChoice {
    let retry = config.retry_limit;
    let count = lookup::server_count(&pending.request);
    let mut server = 0;
    while server < count {
        if server < S {
            if lookup::is_next(pending, server, retry, all_in) {
                let remote = pending.request.servers[server];
                if table::any(opening, opening_count, &OpeningTo(remote)) {
                    return OpenChoice::Wait;
                }
                let wanted = pending.request.sources[server];
                let source = config.source_to(&remote, &wanted);
                if source < P {
                    if source < config.source_count {
                        let local = config.sources[source];
                        return OpenChoice::Open { local, remote };
                    }
                }
            }
        }
        server += 1;
    }
    OpenChoice::Nothing
}

/// What a TCP lookup with no connection to a next server does: wait for
/// an open, start one, or nothing (no next server has a source address of
/// its family).
enum OpenChoice {
    Wait,
    Open { local: Endpoint, remote: Endpoint },
    Nothing,
}
