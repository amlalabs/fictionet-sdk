//! The server side (brief step 4): what the engine does with a message
//! that arrives for one of its listeners, and the questions it holds for
//! the application. So far: a message the codec could not decode
//! (`Transition.malformed`), the decision for a decoded query
//! (`server_action`), and the held questions' expiry (`expireAsked`),
//! answers (`AnswerAll`) and the application's answer to one
//! (`Transition.answer`).

use crate::message::{self, Message, Octets};
use crate::table::{self, Test};
use crate::{Asked, Connection, Dns, Endpoint, Origin, Queued, REFUSED, Route, SERVFAIL};

/// What a server does with a decoded query (`Dns::server_action`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ServerAction {
    /// Nothing: not for a listener, too large, or dropped when full.
    Drop,
    /// Reply at once with this RCODE and no data.
    Respond { rcode: u16 },
    /// Hold the question until it is answered (`keepQuestion`).
    Keep,
}

/// A connection with key `key` that a peer opened to one of these
/// listeners (`listening` for TCP).
struct ServedOn<const P: usize> {
    key: u64,
    listeners: [Endpoint; P],
    count: usize,
}

impl<const P: usize> Test<Connection> for ServedOn<P> {
    fn test(&self, row: &Connection) -> bool {
        if row.key != self.key {
            return false;
        }
        if row.client {
            return false;
        }
        table::any(&self.listeners, self.count, &table::SameEndpoint(row.local))
    }
}

impl<
    B,
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Dns<B, L, S, A, C, Q, P, X>
{
    /// `listening` (RFC 1035 section 4.2, RFC 7766 section 5): a datagram
    /// to a listener, or a connection a peer opened to one.
    fn listening(&self, route: &Route) -> bool {
        match *route {
            Route::Udp { local, .. } => self.config.listens(&local),
            Route::Tcp { key } => table::any(
                &self.connections,
                self.connection_count,
                &ServedOn {
                    key,
                    listeners: self.config.listeners,
                    count: self.config.listener_count,
                },
            ),
        }
    }

    /// `connected`: UDP always, TCP on a live connection.
    fn connected(&self, route: &Route) -> bool {
        match *route {
            Route::Udp { .. } => true,
            Route::Tcp { key } => self.has_connection(key),
        }
    }

    /// The route a reply to a message on `route` goes back on
    /// (`ServerRoute`, RFC 2181 section 4.1): the same connection, or the
    /// reverse of the datagram's endpoints, from the listener's own address
    /// when it is a unicast one and else from a unicast address of the
    /// host with the listener's port. None only when the host has no
    /// unicast address, which `Dns::new` rules out for a listener.
    fn reply_route(&self, route: &Route) -> Option<Route> {
        match *route {
            Route::Tcp { key } => Some(Route::Tcp { key }),
            Route::Udp { local, remote } => {
                if self.config.is_unicast(&local) {
                    return Some(Route::Udp { local, remote });
                }
                match self.config.reply_address(&remote) {
                    None => None,
                    Some(address) => Some(Route::Udp {
                        local: Endpoint {
                            addr: address.addr,
                            wide: address.wide,
                            port: local.port,
                        },
                        remote,
                    }),
                }
            }
        }
    }

    /// `serverSizeOk`: a query of `size` octets on `route` is within what a
    /// server takes. TCP frames up to 65,535 octets (RFC 7766 section 8);
    /// a UDP query fits 512 octets (RFC 1035 section 4.2.1), or this
    /// host's receive size when it carries OPT (RFC 6891 section 6.2.4).
    pub(crate) fn server_size_ok<const R: usize>(
        &self,
        route: &Route,
        msg: &Message<B, R>,
        size: usize,
    ) -> bool
    where
        B: Octets,
    {
        match *route {
            Route::Tcp { .. } => size <= 65535,
            Route::Udp { .. } => {
                if msg.has_opt() {
                    size <= self.config.udp_receive as usize
                } else {
                    size <= 512
                }
            }
        }
    }

    /// What a server does with a decoded query (QR clear) on `route`,
    /// given whether the held questions already fill `maxPending` (`full`):
    /// the `qr = false` constructors of `Receive`. A message not for a
    /// listener (`notForServer`) or too large (`serverOversize`) is
    /// dropped. One with an immediate error gets that RCODE (`error`). A
    /// query to answer is kept (`question`), or, when the held questions
    /// are full, dropped over UDP (`busyUdpDrop`) and refused with
    /// SERVFAIL over TCP (`busy`), which may not silently omit a pipelined
    /// query (RFC 7766 section 6.2.1.1).
    pub(crate) fn server_action<const R: usize>(
        &self,
        route: &Route,
        msg: &Message<B, R>,
        size: usize,
        full: bool,
    ) -> ServerAction
    where
        B: Octets,
    {
        if !self.listening(route) {
            return ServerAction::Drop;
        }
        if !self.server_size_ok(route, msg, size) {
            return ServerAction::Drop;
        }
        match msg.immediate_error() {
            Some(rcode) => ServerAction::Respond { rcode },
            None => {
                if !full {
                    return ServerAction::Keep;
                }
                match *route {
                    Route::Udp { .. } => ServerAction::Drop,
                    Route::Tcp { .. } => ServerAction::Respond { rcode: 2 },
                }
            }
        }
    }

    /// The `qr = false` side of `Receive` for a decoded query on a
    /// connected route the step has touched: the decision
    /// (`server_action`, with the held questions full at `held_max`), then
    /// its write. `Respond` queues the reply with that RCODE and no data on
    /// the reply route (`error`, `busy`); `Keep` holds the question
    /// (`question`). A listening route always has a reply route (`Dns::new`
    /// requires a unicast address when anything listens).
    // The query step (`Input::Message`, brief step 4) is its caller; until
    // it lands only the tests call it.
    #[allow(dead_code)]
    pub(crate) fn serve_query<const R: usize>(
        &mut self,
        route: Route,
        msg: Message<B, R>,
        size: usize,
    ) where
        B: Octets,
    {
        let full = self.asked.len() as u64 >= self.config.held_max as u64;
        let action = self.server_action(&route, &msg, size, full);
        self.write_action(&route, action, msg.octets);
    }

    /// The write for a decision: a reply or a held question on the reply
    /// route (`ServerRoute`).
    fn write_action(&mut self, route: &Route, action: ServerAction, octets: B) {
        match action {
            ServerAction::Drop => {}
            ServerAction::Respond { rcode } => match self.reply_route(route) {
                None => {}
                Some(reply) => self.enqueue(Queued::Respond {
                    route: reply,
                    origin: Origin::Query { octets, rcode },
                }),
            },
            ServerAction::Keep => match self.reply_route(route) {
                None => {}
                Some(reply) => self.keep_question(reply, octets),
            },
        }
    }

    /// `keepQuestion`: hold the query under the next handle until
    /// `server_hold_ms` from now. A handle counter at `u64::MAX` is the
    /// machine limit (owner decision 1): past it the question is not kept
    /// and nothing changes.
    fn keep_question(&mut self, reply: Route, query: B) {
        let handle = self.next_handle;
        if handle == u64::MAX {
            return;
        }
        let row = Asked {
            handle,
            route: reply,
            query,
            deadline: self.now + self.config.server_hold_ms,
        };
        let _ = self.asked.push(row);
        self.next_handle = handle + 1;
    }

    /// `answerQuestion` then `touch`: the reply to a held question goes
    /// back on its route, and the question leaves the table. With no zone
    /// the plan is REFUSED with no data (`primaryAuthorityPlan` of no
    /// zone, for the one question a held query has).
    fn answer_row(&mut self, row: Asked<B>) {
        let Asked { route, query, .. } = row;
        self.enqueue(Queued::Respond {
            route,
            origin: Origin::Query {
                octets: query,
                rcode: REFUSED,
            },
        });
        self.touch(route);
    }

    /// `Transition.answer` and `staleAnswer`: answer the held question
    /// `handle` when it is live; otherwise change nothing. Its route is
    /// connected: losing a connection drops the questions held on it
    /// (`AskedConnected`). Handles are never reused (`nextHandle`), so at
    /// most one row has `handle`, and taking it out is the spec's filter.
    pub(crate) fn answer(&mut self, handle: u64) {
        let live = table::LiveHandle {
            handle,
            now: self.now,
        };
        match table::take_where(&mut self.asked, &live) {
            Some(row) => self.answer_row(row),
            None => {}
        }
    }

    /// `AnswerAll`: every held question is answered, oldest first. A tick
    /// calls it after `expireAsked`, so each one is live, and each is on a
    /// connected route (`AskedConnected`).
    pub(crate) fn answer_all(&mut self) {
        let mut left = self.asked.len();
        while left > 0 {
            match self.asked.pop() {
                Some(row) => self.answer_row(row),
                None => {}
            }
            left -= 1;
        }
    }

    /// `expireAsked`: the held questions past their deadline leave the
    /// table, in order; each still on a connected route gets SERVFAIL. The
    /// others keep their order.
    pub(crate) fn expire_asked(&mut self) {
        let mut left = self.asked.len();
        while left > 0 {
            match self.asked.pop() {
                Some(row) => self.expire_row(row),
                None => {}
            }
            left -= 1;
        }
    }

    /// One row of `expire_asked`.
    fn expire_row(&mut self, row: Asked<B>) {
        if self.now < row.deadline {
            let _ = self.asked.push(row);
        } else if self.connected(&row.route) {
            let Asked { route, query, .. } = row;
            self.enqueue(Queued::Respond {
                route,
                origin: Origin::Query {
                    octets: query,
                    rcode: SERVFAIL,
                },
            });
        }
    }

    /// `Transition.malformed` and `malformedIgnored`: a message the codec
    /// could not decode gets FORMERR when it came to a listener, on a live
    /// route, with a whole header whose QR is clear (RFC 1035 section
    /// 4.1.1, RFC 6891 section 7); anything else is dropped. The reply
    /// carries the octets back for the codec to build it from. The driver
    /// reserved room for it before reading the message (`ServerRoom`).
    pub(crate) fn malformed(&mut self, route: Route, octets: B, opt_present: bool)
    where
        B: Octets,
    {
        if !self.listening(&route) {
            return;
        }
        if !self.connected(&route) {
            return;
        }
        if !message::query_header(octets.octets()) {
            return;
        }
        match self.reply_route(&route) {
            None => {}
            Some(reply) => {
                self.touch(route);
                self.enqueue(Queued::Respond {
                    route: reply,
                    origin: Origin::Malformed {
                        octets,
                        opt_present,
                    },
                });
            }
        }
    }
}
