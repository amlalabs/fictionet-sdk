//! `Transition.tick`: time moves on, expired work finishes, every due
//! lookup is serviced once (`Service`), and idle connections close
//! (`closeIdle`). The engine holds no question for its server yet, so
//! `AnswerAll` has nothing to answer.

use crate::table::{self, ClientTo, Expired, HandleIs, KeyIs, OnTcp, OpeningTo, PortTaken};
use crate::{Attempt, Dns, Endpoint, Failure, Open, Output, Question, Route, lookup};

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
    /// `Transition.tick`. It becomes `Input::Tick` once its refinement
    /// proof is done; until then only the tests call it.
    #[allow(dead_code, reason = "Input::Tick waits for its refinement proof")]
    pub(crate) fn tick(&mut self, elapsed: u64) {
        self.advance(elapsed);
        self.service();
        self.close_idle();
    }

    /// `advance`: move the clock, finish every lookup past its deadline or
    /// out of work, in order, and drop the opens past their deadline.
    fn advance(&mut self, elapsed: u64) {
        self.now += elapsed;
        let mut at = 0;
        while at < self.lookup_count {
            if self.expire(at) {
            } else {
                at += 1;
            }
        }
        self.opening_count =
            table::remove(&mut self.opening, self.opening_count, &Expired(self.now));
    }

    /// Finish lookup `at` when its deadline has passed (`timeout`) or its
    /// work is used up (`exhausted`). True when it left the table.
    fn expire(&mut self, at: usize) -> bool {
        if at >= L {
            return false;
        }
        if self.lookups[at].request.deadline <= self.now {
            self.finish(at, Failure::Timeout);
            return true;
        }
        if self.lookups[at].remaining == 0 {
            self.finish(at, Failure::Exhausted);
            return true;
        }
        false
    }

    /// `finish` with a failure: drop the lookup's queued queries
    /// (`clearQueries`), release it and its credits, and queue its result.
    fn finish(&mut self, at: usize, why: Failure) {
        if at < L {
            let handle = self.lookups[at].request.handle;
            let credits = 2 * self.lookups[at].remaining as u64 + 1;
            let queries = table::QueriesOf {
                attempts: self.lookups[at].attempts,
                count: self.lookups[at].attempt_count,
            };
            self.drop_outputs(&queries);
            self.lookup_count =
                table::remove(&mut self.lookups, self.lookup_count, &HandleIs(handle));
            self.client_credits -= credits;
            self.enqueue(Output::Failed { handle, why });
        }
    }

    /// `Service`: each lookup once, in order.
    fn service(&mut self) {
        let mut at = 0;
        while at < self.lookup_count {
            if self.service_one(at) {
            } else {
                at += 1;
            }
        }
    }

    /// `ServiceOne` for lookup `at`. True when it finished and left the
    /// table.
    fn service_one(&mut self, at: usize) -> bool {
        if at >= L {
            return false;
        }
        if self.now < self.lookups[at].next {
            return false;
        }
        let retry = self.config.retry_limit;
        let all_in = lookup::all_in_round(&self.lookups[at], retry);
        let first = lookup::first_next(&self.lookups[at], retry, all_in);
        if first >= lookup::server_count(&self.lookups[at].request) {
            self.finish(at, Failure::NoServers);
            return true;
        }
        if self.lookups[at].tcp {
            self.service_tcp(at, first, all_in)
        } else {
            self.service_udp(at, all_in)
        }
    }

    /// A UDP lookup with a next server. With a source address a send is
    /// possible: it takes the draw when the draw gives a fresh
    /// transmission, uses the draw up when it cannot, and waits for one
    /// when there is none. Without a source address nothing can be sent.
    fn service_udp(&mut self, at: usize, all_in: bool) -> bool {
        if self.config.source_count == 0 {
            self.finish(at, Failure::Exhausted);
            return true;
        }
        match self.draw {
            None => {}
            Some((id, port)) => match self.udp_route(at, all_in, id, port) {
                Some((server, route)) => {
                    let delay = self.config.udp_delay();
                    self.send(at, server, route, id, delay, all_in);
                }
                None => self.draw = None,
            },
        }
        false
    }

    /// A next server and source address for which the draw `(id, port)`
    /// is a fresh transmission (`SendAllowed` over UDP).
    fn udp_route(&self, at: usize, all_in: bool, id: u16, port: u16) -> Option<(usize, Route)> {
        if !self.config.usable_port(port) {
            return None;
        }
        let taken = PortTaken {
            handle: self.lookups[at].request.handle,
            port,
        };
        if table::any(&self.lookups, self.lookup_count, &taken) {
            return None;
        }
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups[at].request);
        let mut server = 0;
        while server < count {
            if lookup::is_next(&self.lookups[at], server, retry, all_in) {
                match self.udp_source(at, server, id, port) {
                    Some(route) => return Some((server, route)),
                    None => {}
                }
            }
            server += 1;
        }
        None
    }

    /// A source address from which `(id, port)` to server `server` is a
    /// fresh transmission.
    fn udp_source(&self, at: usize, server: usize, id: u16, port: u16) -> Option<Route> {
        let remote = self.lookups[at].request.servers[server];
        let mut source = 0;
        while source < self.config.source_count {
            if source < P {
                let from = self.config.sources[source];
                let route = Route::Udp {
                    local: Endpoint {
                        addr: from.addr,
                        wide: from.wide,
                        port,
                    },
                    remote,
                };
                if self.fresh(&route, id) {
                    return Some(route);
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
        !table::any(&self.lookups, self.lookup_count, &test)
    }

    /// A TCP lookup with a next server. A next server with a connection
    /// makes a send possible: it takes the draw when the draw's ID is
    /// fresh on such a connection, uses the draw up when it is not, and
    /// waits for one when there is none. Otherwise the first next server
    /// gets one shared open, from the first source address.
    fn service_tcp(&mut self, at: usize, first: usize, all_in: bool) -> bool {
        if self.tcp_server(at, all_in) {
            match self.draw {
                None => {}
                Some((id, _)) => match self.tcp_route(at, all_in, id) {
                    Some((server, key)) => {
                        let delay = self.config.tcp_wait;
                        self.send(at, server, Route::Tcp { key }, id, delay, all_in);
                    }
                    None => self.draw = None,
                },
            }
            return false;
        }
        if self.config.source_count == 0 {
            self.finish(at, Failure::Exhausted);
            return true;
        }
        let remote = self.lookups[at].request.servers[first];
        if !table::any(&self.opening, self.opening_count, &OpeningTo(remote)) {
            self.start_open(at, remote);
        }
        false
    }

    /// Whether a next server has a connection this endpoint opened.
    fn tcp_server(&self, at: usize, all_in: bool) -> bool {
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups[at].request);
        let mut server = 0;
        while server < count {
            if lookup::is_next(&self.lookups[at], server, retry, all_in) {
                let remote = self.lookups[at].request.servers[server];
                if table::any(&self.connections, self.connection_count, &ClientTo(remote)) {
                    return true;
                }
            }
            server += 1;
        }
        false
    }

    /// A next server and connection to it on which ID `id` is fresh.
    fn tcp_route(&self, at: usize, all_in: bool, id: u16) -> Option<(usize, u64)> {
        let retry = self.config.retry_limit;
        let count = lookup::server_count(&self.lookups[at].request);
        let mut server = 0;
        while server < count {
            if lookup::is_next(&self.lookups[at], server, retry, all_in) {
                match self.tcp_connection(self.lookups[at].request.servers[server], id) {
                    Some(key) => return Some((server, key)),
                    None => {}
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

    /// `startOpen`: one open to `remote` from the first source, waited
    /// for `tcp_wait`, charged one unit of the lookup's work.
    fn start_open(&mut self, at: usize, remote: Endpoint) {
        let local = self.config.sources[0];
        let count = self.opening_count;
        if count < C {
            self.opening[count] = Open {
                local,
                remote,
                deadline: self.now + self.config.tcp_wait,
            };
            self.opening_count = count + 1;
        }
        self.lookups[at].remaining -= 1;
        self.client_credits -= 2;
        self.enqueue(Output::Connect { local, remote });
    }

    /// `sentState`: keep the transmission in lookup `at`, mark the
    /// connection active, use the draw up and queue the query.
    fn send(&mut self, at: usize, server: usize, route: Route, id: u16, delay: u64, all_in: bool) {
        if at < L {
            let now = self.now;
            let retry = self.config.retry_limit;
            let opt = if self.lookups[at].edns {
                Some(self.lookups[at].udp_size)
            } else {
                None
            };
            let question = Question {
                name: self.lookups[at].current,
                qtype: self.lookups[at].request.question.qtype,
                qclass: self.lookups[at].request.question.qclass,
            };
            let attempt = Attempt {
                route,
                id,
                opt,
                sent: now,
            };
            lookup::record(&mut self.lookups[at], server, attempt, delay, retry, all_in);
            self.client_credits -= 2;
            self.touch(route);
            self.draw = None;
            self.enqueue(Output::Query {
                route,
                id,
                question,
                opt,
            });
        }
    }

    /// `touch`: a complete message on a connection is activity now.
    fn touch(&mut self, route: Route) {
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
    /// configured one. Work in flight or queued on it keeps it.
    fn close_if_idle(&mut self, at: usize) -> bool {
        if at >= C {
            return false;
        }
        let connection = self.connections[at];
        let idle = if connection.client {
            0
        } else {
            match self.server_idle {
                Some(milliseconds) => milliseconds,
                None => self.config.server_idle,
            }
        };
        if idle > self.now {
            return false;
        }
        if connection.activity > self.now - idle {
            return false;
        }
        if table::any(&self.lookups, self.lookup_count, &OnTcp(connection.key)) {
            return false;
        }
        if self.queued_any(&table::Uses(connection.key)) {
            return false;
        }
        self.connection_count = table::remove(
            &mut self.connections,
            self.connection_count,
            &KeyIs(connection.key),
        );
        self.enqueue(Output::Close {
            key: connection.key,
        });
        true
    }
}
