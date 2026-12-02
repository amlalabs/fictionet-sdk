//! Which lookup a reply answers (`ReplyMatches`): the transaction it
//! belongs to, matched on the route, the ID and the question, within the
//! lookup's deadline and the size the transmission offered (RFC 5452
//! section 9.1, RFC 7766 section 7, RFC 6891 sections 6.2.3 to 6.2.5).
//!
//! Lookups are visited by list position `at`; their rows live in slot
//! `self.lookups.slot(at)`.

use crate::message::{Message, Octets};
use crate::slots::Slots;
use crate::table::Test;
use crate::{Attempt, Dns, EdnsMode, Failure, Pending, Route};

/// The UDP payload size a transmission offered: its OPT's size, a size
/// below 512 counting as 512, or 512 without OPT (`Opt.payloadSize`).
fn offered(opt: Option<u16>) -> usize {
    match opt {
        Some(size) => {
            if size < 512 {
                512
            } else {
                size as usize
            }
        }
        None => 512,
    }
}

/// A transmission that a reply with this ID, on this route and of this
/// many octets, answers: the same route and ID, and a size within the
/// transmission's offer on UDP or within 65,535 octets on TCP.
pub struct Answers {
    pub route: Route,
    pub id: u16,
    pub size: usize,
}

impl Test<Attempt> for Answers {
    fn test(&self, row: &Attempt) -> bool {
        if row.id != self.id {
            return false;
        }
        if !row.route.same(&self.route) {
            return false;
        }
        let opt = row.opt;
        let route = self.route;
        match route {
            Route::Udp { .. } => self.size <= offered(opt),
            Route::Tcp { .. } => self.size <= 65535,
        }
    }
}

/// The reply's question section fits lookup `p`'s current question: one
/// question that matches it, or none on TCP (RFC 7766 section 7).
fn question_fits<B: Octets, const R: usize, const S: usize, const A: usize>(
    msg: &Message<B, R>,
    route: &Route,
    p: &Pending<S, A>,
) -> bool {
    let count = msg.question_count();
    if count == 0 {
        let here = *route;
        return match here {
            Route::Tcp { .. } => true,
            Route::Udp { .. } => false,
        };
    }
    if count != 1 {
        return false;
    }
    msg.question_is(
        &p.current,
        p.request.question.qtype,
        p.request.question.qclass,
    )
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
    /// `ReplyMatches`: the list position of the first lookup the reply on
    /// `route` answers, or the number of lookups when it answers none. A
    /// reply is a response (QR) to a standard query (OPCODE 0), and a TCP
    /// reply comes on a live connection.
    pub fn reply_lookup<B: Octets, const R: usize>(
        &self,
        route: &Route,
        msg: &Message<B, R>,
    ) -> usize {
        let count = self.lookups.count;
        if !msg.response() {
            return count;
        }
        if msg.opcode() != 0 {
            return count;
        }
        let here = *route;
        let connected = match here {
            Route::Udp { .. } => true,
            Route::Tcp { key } => self.has_connection(key),
        };
        if !connected {
            return count;
        }
        let test = Answers {
            route: here,
            id: msg.id(),
            size: msg.size(),
        };
        first_answered(&self.lookups, self.now, route, msg, &test)
    }
}

/// What an accepted reply's header decides before its answer section is
/// read (`classify`): truncation (RFC 2181 section 9), a failed extension
/// (RFC 6891 sections 6.1.3 and 6.2.2), or another error RCODE.
#[derive(Clone, Copy)]
pub enum HeaderAction {
    /// Truncated with no larger transport left: the lookup fails.
    Truncated,
    /// Truncated over UDP: the lookup moves to TCP.
    Tcp,
    /// BADVERS to a query with OPT, or the extension refused or missing
    /// where it is needed.
    EdnsFailure,
    /// An RCODE other than NOERROR and NXDOMAIN (BADVERS to a query without
    /// OPT among them, RFC 1035 section 7.2).
    ServerFault,
    /// NOERROR or NXDOMAIN: the answer section decides.
    Answer,
}

/// A truncated reply (RFC 2181 section 9), by the channel it came on
/// (`route`): one that came over UDP moves the lookup to TCP, whatever
/// size it offered, since the responder may use a smaller UDP limit of its
/// own (RFC 6891 sections 6.2.3 to 6.2.5); over TCP nothing larger is
/// left.
fn truncation(route: &Route) -> HeaderAction {
    let here = *route;
    match here {
        Route::Tcp { .. } => HeaderAction::Truncated,
        Route::Udp { .. } => HeaderAction::Tcp,
    }
}

/// An EDNS query answered without OPT, with FORMERR or NOTIMP or for a
/// lookup that requires EDNS (RFC 6891 section 6.2.2).
fn edns_refused<B: Octets, const R: usize, const S: usize, const A: usize>(
    p: &Pending<S, A>,
    msg: &Message<B, R>,
    rcode: u16,
) -> bool {
    if !p.edns {
        return false;
    }
    if msg.has_opt() {
        return false;
    }
    let mode = p.request.edns;
    (rcode == 1) | (rcode == 4) | matches!(mode, EdnsMode::Required)
}

/// `classify` up to the answer section: what the header of the reply
/// `msg`, which came on `route`, decides for lookup `p`.
pub(crate) fn classify_header<B: Octets, const R: usize, const S: usize, const A: usize>(
    p: &Pending<S, A>,
    route: &Route,
    msg: &Message<B, R>,
) -> HeaderAction {
    if msg.truncated() {
        return truncation(route);
    }
    let rcode = msg.full_rcode();
    if (rcode == 16) & p.edns {
        return HeaderAction::EdnsFailure;
    }
    if edns_refused(p, msg, rcode) {
        return HeaderAction::EdnsFailure;
    }
    if (rcode != 0) & (rcode != 3) {
        return HeaderAction::ServerFault;
    }
    HeaderAction::Answer
}

/// Lookup `p` is within its deadline at clock `now`, has a transmission
/// `test` picks whose name the reply echoes in its case, and asks the
/// reply's question.
fn answered<B: Octets, const R: usize, const S: usize, const A: usize>(
    p: &Pending<S, A>,
    now: u64,
    route: &Route,
    msg: &Message<B, R>,
    test: &Answers,
) -> bool {
    if p.request.deadline <= now {
        return false;
    }
    if !cased_attempt(p, msg, test) {
        return false;
    }
    question_fits(msg, route, p)
}

/// Lookup `p` has a transmission `test` picks whose name went out in the
/// case the reply's question has (draft-vixie-dnsext-dns0x20; Unbound's
/// `use-caps-for-id` takes only a reply whose question matches the sent
/// name's case exactly, `serviced_check_qname`). A reply with no question
/// (TCP, RFC 7766 section 7) has no case to match.
fn cased_attempt<B: Octets, const R: usize, const S: usize, const A: usize>(
    p: &Pending<S, A>,
    msg: &Message<B, R>,
    test: &Answers,
) -> bool {
    let echoed = msg.question_count() != 0;
    let mut at = 0;
    while at < p.attempt_count {
        if at < A {
            let row = p.attempts[at];
            if test.test(&row) {
                if !echoed {
                    return true;
                }
                if msg.question_name_exact(&p.current.with_case(&row.case)) {
                    return true;
                }
            }
        }
        at += 1;
    }
    false
}

/// The list position of the first lookup `answered` picks, or the count.
fn first_answered<B: Octets, const R: usize, const S: usize, const A: usize, const L: usize>(
    lookups: &Slots<Pending<S, A>, L>,
    now: u64,
    route: &Route,
    msg: &Message<B, R>,
    test: &Answers,
) -> usize {
    let count = lookups.count;
    let mut at = 0;
    while at < count {
        let slot = lookups.slot(at);
        if slot < L {
            if answered(&lookups.rows[slot], now, route, msg, test) {
                return at;
            }
        }
        at += 1;
    }
    count
}

/// What a matched reply did to its lookup (`Dns::take_reply`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    /// NOERROR or NXDOMAIN: the reply's answer section decides the lookup,
    /// which the caller then ends.
    Answer,
    /// The lookup asks again: over TCP after a truncated UDP reply, without
    /// OPT after the extension failed, or at another server after a server
    /// fault.
    Again,
    /// The lookup ended without data; its result is queued.
    Ended,
}

/// The index among `p`'s servers of the server at `remote`, or the server
/// count when it is none of them.
pub(crate) fn server_at<const S: usize, const A: usize>(
    p: &Pending<S, A>,
    remote: &crate::Endpoint,
) -> usize {
    let count = crate::lookup::server_count(&p.request);
    let mut found = count;
    let mut server = 0;
    while server < count {
        if (server < S) & (found == count) {
            if p.request.servers[server].same(remote) {
                found = server;
            }
        }
        server += 1;
    }
    found
}

/// The remote end of connection `key` among the first `count` of
/// `connections`, if one is live.
pub(crate) fn connection_remote<const C: usize>(
    connections: &[crate::Connection; C],
    count: usize,
    key: u64,
) -> Option<crate::Endpoint> {
    let mut found = None;
    let mut at = 0;
    while at < count {
        if at < C {
            if connections[at].key == key {
                found = Some(connections[at].remote);
            }
        }
        at += 1;
    }
    found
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
    /// The server a reply on `route` came from: the remote end of the UDP
    /// route, or of the connection a TCP route names.
    fn route_server(&self, slot: usize, route: &Route) -> usize {
        let here = *route;
        let p = &self.lookups.rows[slot];
        match here {
            Route::Udp { remote, .. } => server_at(p, &remote),
            Route::Tcp { key } => {
                match connection_remote(&self.connections, self.connection_count, key) {
                    Some(remote) => server_at(p, &remote),
                    None => crate::lookup::server_count(&p.request),
                }
            }
        }
    }

    /// The reply step: the reply `msg` on `route`, which `reply_lookup`
    /// matched to the lookup at list position `at`. Its header decides
    /// (`classify_header`): a truncated reply moves the lookup to TCP at
    /// the server that truncated (`retryTcp`, RFC 2181 section 9, RFC 7766
    /// section 5), or ends it when it came over TCP; a failed extension
    /// makes the lookup ask again without OPT where it may (`retryClassic`,
    /// RFC 6891 section 6.2.2) and ends it where it may not; a server fault
    /// removes that server and takes the answered transmission
    /// (`serverFault`, RFC 1035 section 7.2); NOERROR and NXDOMAIN give the
    /// answer section to the caller, after the RTT cache takes the sample
    /// (`recordRtt`, RFC 1035 section 7.2).
    pub fn take_reply<B: Octets, const R: usize>(
        &mut self,
        at: usize,
        route: &Route,
        msg: &Message<B, R>,
    ) -> Taken {
        if at >= self.lookups.count {
            return Taken::Ended;
        }
        let slot = self.lookups.slot(at);
        if slot >= L {
            return Taken::Ended;
        }
        let server = self.route_server(slot, route);
        match classify_header(&self.lookups.rows[slot], route, msg) {
            HeaderAction::Truncated => {
                self.finish(at, Failure::Truncated);
                Taken::Ended
            }
            HeaderAction::Tcp => self.again_over_tcp(at, slot, server),
            HeaderAction::EdnsFailure => self.again_classic(at, slot, server),
            HeaderAction::ServerFault => {
                let before = self.lookups.count;
                self.server_fault(at, slot, server, *route, msg.id());
                if self.lookups.count == before {
                    Taken::Again
                } else {
                    Taken::Ended
                }
            }
            HeaderAction::Answer => {
                self.record_rtt(slot, route);
                Taken::Answer
            }
        }
    }

    /// RFC 1035 section 7.2 with RFC 6891 section 6.2.2: a reply from
    /// server `server` ends its retry wait, so the query without OPT may go
    /// to it at once; a query is retransmitted only to a server that has
    /// not replied.
    fn replied(&mut self, slot: usize, server: usize) {
        if server < S {
            self.lookups.rows[slot].server_next[server] = self.now;
        }
    }

    /// After a truncated UDP reply from server `server`: `retryTcp` there.
    fn again_over_tcp(&mut self, at: usize, slot: usize, server: usize) -> Taken {
        if server >= crate::lookup::server_count(&self.lookups.rows[slot].request) {
            self.finish(at, Failure::Truncated);
            return Taken::Ended;
        }
        self.retry_tcp(slot, server);
        Taken::Again
    }

    /// After a failed extension from server `server`: `retryClassic` when
    /// the lookup may go on without EDNS, at once at that server
    /// (`replied`), otherwise the lookup ends (`EdnsUnavailable`).
    fn again_classic(&mut self, at: usize, slot: usize, server: usize) -> Taken {
        let mode = self.lookups.rows[slot].request.edns;
        let on = self.lookups.rows[slot].edns;
        if on & matches!(mode, EdnsMode::Optional) {
            self.retry_classic(slot);
            self.replied(slot, server);
            return Taken::Again;
        }
        self.finish(at, Failure::EdnsUnavailable);
        Taken::Ended
    }
}
