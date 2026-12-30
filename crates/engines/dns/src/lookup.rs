//! One lookup: its row, the servers it may ask, and its queries in flight.

use fictionet_core::{Address, Endpoint};

use crate::message::Message;
use crate::{Draw, EdnsMode, Failure, NO_ENDPOINT, Name, Question, Route};

/// Whether a row of the lookup table is in use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum State {
    Free,
    Live,
    /// The lookup ended without data, and [`Resolver::give`](crate::Resolver::give)
    /// has yet to say so.
    Ended(Failure),
}

/// One lookup.
#[derive(Clone, Copy, Debug)]
pub struct LookupRow {
    pub(crate) state: State,
    pub(crate) handle: u64,
    /// What it asks now: the program's question, at the name that the aliases
    /// so far led to.
    pub(crate) question: Question,
    pub(crate) deadline: u64,
    pub(crate) mode: EdnsMode,
    pub(crate) tcp_first: bool,
    /// How many of its places in the tables of servers and of attempts are in
    /// use.
    pub(crate) servers: usize,
    pub(crate) attempts: usize,
    /// When it acts next: when the wait for its last query is over.
    pub(crate) next: u64,
    /// The work it may still spend.
    pub(crate) remaining: usize,
    pub(crate) tcp: bool,
    pub(crate) edns: bool,
    /// The size of a reply it offers to take over UDP.
    pub(crate) udp_bytes: u16,
    /// It has offered a size from 1280 to 1410 octets (RFC 6891 section
    /// 6.2.5).
    pub(crate) middle_size_tried: bool,
    /// The server that cut a reply short, which is asked again over TCP.
    pub(crate) preferred: Option<usize>,
}

impl LookupRow {
    pub const EMPTY: Self = Self {
        state: State::Free,
        handle: 0,
        question: Question {
            name: Name::ROOT,
            qtype: 0,
            qclass: 0,
        },
        deadline: 0,
        mode: EdnsMode::Off,
        tcp_first: false,
        servers: 0,
        attempts: 0,
        next: 0,
        remaining: 0,
        tcp: false,
        edns: false,
        udp_bytes: 0,
        middle_size_tried: false,
        preferred: None,
    };
}

/// One server of one lookup.
#[derive(Clone, Copy, Debug)]
pub struct ServerRow {
    pub(crate) remote: Endpoint,
    /// The address its queries go from.
    pub(crate) local: Address,
    /// It failed, or this host has no address for it.
    pub(crate) removed: bool,
    /// It was asked in this round.
    pub(crate) tried: bool,
    pub(crate) udp_sends: u32,
    pub(crate) tcp_sends: u32,
    /// From when on a UDP query may go to it (RFC 1035 section 7.2).
    pub(crate) next: u64,
}

impl ServerRow {
    pub const EMPTY: Self = Self {
        remote: NO_ENDPOINT,
        local: NO_ENDPOINT.address,
        removed: false,
        tried: false,
        udp_sends: 0,
        tcp_sends: 0,
        next: 0,
    };
}

/// One query in flight: the lookup's question, with the letters of the name in
/// the draw's case.
#[derive(Clone, Copy, Debug)]
pub struct Attempt {
    pub(crate) route: Route,
    pub(crate) draw: Draw,
    /// The size its OPT record offers, if it has one.
    pub(crate) opt: Option<u16>,
    pub(crate) sent: u64,
    /// The server it goes to, among the lookup's.
    pub(crate) server: usize,
}

impl Attempt {
    pub const EMPTY: Self = Self {
        route: Route::Tcp { key: 0 },
        draw: Draw {
            id: 0,
            port: 0,
            case: [0; 32],
        },
        opt: None,
        sent: 0,
        server: 0,
    };

    /// The reply's size is within what the query offered (RFC 6891 section
    /// 6.2.3, RFC 1035 sections 4.2.1 and 4.2.2).
    fn takes(&self, octets: usize) -> bool {
        let route = self.route;
        let offered = match route {
            Route::Tcp { .. } => 65535,
            Route::Udp { .. } => match self.opt {
                Some(bytes) => {
                    if bytes < 512 {
                        512
                    } else {
                        bytes as usize
                    }
                }
                None => 512,
            },
        };
        octets <= offered
    }

    /// `reply`, on `route`, answers this query for `question` (RFC 5452
    /// section 9.1): the ID, the question, and its name with the letters in
    /// the same case (draft-vixie-dnsext-dns0x20). Over TCP a reply may leave
    /// the question out (RFC 7766 section 7).
    fn answered(&self, route: &Route, reply: Message<'_>, question: &Question) -> bool {
        if !self.route.same(route) | (self.draw.id != reply.id()) | !self.takes(reply.size()) {
            return false;
        }
        match reply.question_count() {
            0 => !route.is_udp(),
            1 => reply.asks(&Question {
                name: question.name.with_case(&self.draw.case),
                ..*question
            }),
            _ => false,
        }
    }
}

/// The place of the attempt that `reply` answers.
pub(crate) fn answered(
    attempts: &[Attempt],
    route: &Route,
    reply: Message<'_>,
    question: &Question,
) -> Option<usize> {
    let mut at = 0;
    while at < attempts.len() {
        if attempts[at].answered(route, reply, question) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Why the live lookup is over at `now`: its deadline came, or its work is
/// spent and the wait for its last query is over.
pub(crate) fn over(row: &LookupRow, now: u64) -> Option<Failure> {
    if !matches!(row.state, State::Live) {
        None
    } else if row.deadline <= now {
        Some(Failure::Timeout)
    } else if (row.remaining == 0) & (row.next <= now) {
        Some(Failure::Exhausted)
    } else {
        None
    }
}

/// Whether one of these queries went from this port.
pub(crate) fn from_port(attempts: &[Attempt], port: u16) -> bool {
    let mut at = 0;
    while at < attempts.len() {
        let route = attempts[at].route;
        if let Route::Udp { local, .. } = route {
            if local.port == port {
                return true;
            }
        }
        at += 1;
    }
    false
}

/// Whether one of these queries is on the connection `key` with this ID.
pub(crate) fn with_id(attempts: &[Attempt], key: u64, id: u16) -> bool {
    let mut at = 0;
    while at < attempts.len() {
        if attempts[at].route.is_tcp(key) & (attempts[at].draw.id == id) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether one of these queries is on the connection `key`.
pub(crate) fn on_connection(attempts: &[Attempt], key: u64) -> bool {
    let mut at = 0;
    while at < attempts.len() {
        if attempts[at].route.is_tcp(key) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether `remote` is one of these servers and was not removed.
pub(crate) fn has_server(servers: &[ServerRow], remote: &Endpoint) -> bool {
    let mut at = 0;
    while at < servers.len() {
        if !servers[at].removed & (servers[at].remote == *remote) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether one of these queries went out on the connection `key` less than
/// `wait` before `now`.
pub(crate) fn waits(attempts: &[Attempt], key: u64, now: u64, wait: u64) -> bool {
    let mut at = 0;
    while at < attempts.len() {
        if attempts[at].route.is_tcp(key) & (now - attempts[at].sent < wait) {
            return true;
        }
        at += 1;
    }
    false
}

/// Forgets the attempts on the connection `key`. When the last query is among
/// them, the lookup acts now.
pub(crate) fn forget(row: &mut LookupRow, attempts: &mut [Attempt], key: u64, now: u64) {
    let count = row.attempts;
    let mut kept = 0;
    let mut lost = false;
    let mut at = 0;
    while at < count {
        let attempt = attempts[at];
        lost = attempt.route.is_tcp(key);
        if !lost {
            attempts[kept] = attempt;
            kept += 1;
        }
        at += 1;
    }
    row.attempts = kept;
    if lost {
        row.next = now;
    }
}

/// The attempt at place `gone` leaves; the others keep their order.
pub(crate) fn leave(row: &mut LookupRow, attempts: &mut [Attempt], gone: usize) {
    let count = row.attempts;
    let mut at = gone + 1;
    while at < count {
        attempts[at - 1] = attempts[at];
        at += 1;
    }
    row.attempts = count - 1;
}

/// The server may be asked over the lookup's transport (RFC 1035 section 7.1):
/// it was not removed, and was asked fewer than `sends` times.
pub(crate) fn eligible(server: &ServerRow, tcp: bool, sends: u32) -> bool {
    let sent = if tcp {
        server.tcp_sends
    } else {
        server.udp_sends
    };
    !server.removed & (sent < sends)
}

/// Every server that may be asked was asked in this round.
pub(crate) fn round_over(servers: &[ServerRow], tcp: bool, sends: u32) -> bool {
    let mut at = 0;
    while at < servers.len() {
        if eligible(&servers[at], tcp, sends) & !servers[at].tried {
            return false;
        }
        at += 1;
    }
    true
}

/// The server at place `at` can be the next to ask (RFC 1035 sections 4.2.1
/// and 7.2): the one that cut a reply short, or else one not yet asked in this
/// round, unless the round is over (`over`).
pub(crate) fn is_next(
    row: &LookupRow,
    servers: &[ServerRow],
    at: usize,
    sends: u32,
    over: bool,
) -> bool {
    if !eligible(&servers[at], row.tcp, sends) {
        return false;
    }
    match row.preferred {
        Some(preferred) => preferred == at,
        None => over | !servers[at].tried,
    }
}

/// The first server that can be the next to ask.
pub(crate) fn first_next(
    row: &LookupRow,
    servers: &[ServerRow],
    sends: u32,
    over: bool,
) -> Option<usize> {
    let mut at = 0;
    while at < servers.len() {
        if is_next(row, servers, at, sends, over) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Whether the server `remote` can be the next to ask.
pub(crate) fn can_ask(
    row: &LookupRow,
    servers: &[ServerRow],
    remote: &Endpoint,
    sends: u32,
    over: bool,
) -> bool {
    let mut at = 0;
    while at < servers.len() {
        if is_next(row, servers, at, sends, over) & (servers[at].remote == *remote) {
            return true;
        }
        at += 1;
    }
    false
}

/// The first server that can be the next to ask and whose own wait is over at
/// `now`, or when the first of these waits is (RFC 1035 section 7.2).
pub(crate) fn first_ready(
    row: &LookupRow,
    servers: &[ServerRow],
    sends: u32,
    over: bool,
    now: u64,
) -> Result<usize, u64> {
    let mut earliest = u64::MAX;
    let mut at = 0;
    while at < servers.len() {
        if is_next(row, servers, at, sends, over) {
            if servers[at].next <= now {
                return Ok(at);
            }
            if servers[at].next < earliest {
                earliest = servers[at].next;
            }
        }
        at += 1;
    }
    Err(earliest)
}

/// Starts a new round.
pub(crate) fn new_round(servers: &mut [ServerRow]) {
    let mut at = 0;
    while at < servers.len() {
        servers[at].tried = false;
        at += 1;
    }
}

/// The query `attempt` was made: it takes one unit of work, counts for its
/// server and the round, and starts the wait of `wait` milliseconds.
pub(crate) fn record(
    row: &mut LookupRow,
    servers: &mut [ServerRow],
    attempts: &mut [Attempt],
    attempt: Attempt,
    wait: u64,
    sends: u32,
) {
    attempts[row.attempts] = attempt;
    row.attempts += 1;
    row.remaining -= 1;
    row.preferred = None;
    row.next = attempt.sent + wait;
    if round_over(servers, row.tcp, sends) {
        new_round(servers);
    }
    let server = &mut servers[attempt.server];
    server.tried = true;
    if row.tcp {
        server.tcp_sends += 1;
    } else {
        server.udp_sends += 1;
        server.next = row.next;
        if row.edns & (row.udp_bytes >= 1280) & (row.udp_bytes <= 1410) {
            row.middle_size_tried = true;
        }
    }
}

/// Whether a server is left that was not removed.
pub(crate) fn one_left(servers: &[ServerRow]) -> bool {
    let mut at = 0;
    while at < servers.len() {
        if !servers[at].removed {
            return true;
        }
        at += 1;
    }
    false
}

/// The lookup goes on at `name`, as a new question to its servers (RFC 1034
/// section 5.2.2). What it learned about them stays: which failed, and whether
/// they take EDNS.
pub(crate) fn follow(row: &mut LookupRow, servers: &mut [ServerRow], name: Name, now: u64) {
    row.question.name = name;
    row.attempts = 0;
    row.tcp = row.tcp_first;
    row.preferred = None;
    row.next = now;
    let mut at = 0;
    while at < servers.len() {
        let server = &mut servers[at];
        server.tried = false;
        server.udp_sends = 0;
        server.tcp_sends = 0;
        server.next = now;
        at += 1;
    }
}

/// A smaller offer of `bytes` is allowed (RFC 6891 section 6.2.5): a wait for
/// a reply has passed at `now`, and the size is at least 512 octets and below
/// the one offered. A size under 1280 comes only after one from 1280 to 1410,
/// or when the resolver takes no more than that (`most`).
pub(crate) fn may_reduce(row: &LookupRow, now: u64, bytes: u16, most: u16) -> bool {
    let waited = (row.attempts > 1) | ((row.attempts > 0) & (row.next <= now));
    let smaller = (bytes >= 512) & (bytes < row.udp_bytes);
    let middle = (bytes >= 1280) | (most < 1280) | row.middle_size_tried;
    row.edns & waited & smaller & middle
}
