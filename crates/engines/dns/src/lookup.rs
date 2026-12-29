//! One outstanding lookup (`Pending`): admission, server choice, the record
//! of a send, and its share of a lost connection.

use fictionet_core::Endpoint;

use crate::slots::Slots;
use crate::table::{self, HandleIs, OnTcp, SameEndpoint};
use crate::{Attempt, EdnsMode, Lookup, NO_ENDPOINT, Name, Pending, Question, Sent};

/// A row no lookup holds.
pub fn empty<const S: usize, const A: usize>() -> Pending<S, A> {
    Pending {
        request: Lookup {
            handle: 0,
            question: Question {
                name: Name::ROOT,
                qtype: 0,
                qclass: 0,
            },
            servers: [NO_ENDPOINT; S],
            server_count: 0,
            sources: [NO_ENDPOINT.address; S],
            deadline: 0,
            tcp_first: false,
            edns: EdnsMode::Off,
        },
        current: Name::ROOT,
        attempts: [Attempt::ZERO; A],
        attempt_count: 0,
        removed: 0,
        round: [0; S],
        round_count: 0,
        sent: [Sent::ZERO; A],
        sent_count: 0,
        udp_sends: [0; S],
        tcp_sends: [0; S],
        next: 0,
        server_next: [0; S],
        remaining: 0,
        tcp: false,
        edns: false,
        udp_size: 0,
        middle_size_tried: false,
        preferred: None,
    }
}

/// The servers a request gives: at most `S`.
pub fn server_count<const S: usize>(request: &Lookup<S>) -> usize {
    if request.server_count < S {
        request.server_count
    } else {
        S
    }
}

/// `Lookup.Valid`, but for the handle, which the caller has checked: a
/// valid name, a nonempty list of distinct valid servers, and not a
/// transfer QTYPE.
pub fn valid<const S: usize>(request: &Lookup<S>) -> bool {
    if !request.question.name.valid() {
        return false;
    }
    if (request.question.qtype == 251) | (request.question.qtype == 252) {
        return false;
    }
    let count = server_count(request);
    if count == 0 {
        return false;
    }
    servers_valid(&request.servers, count)
}

/// `Endpoint.Valid`: a port other than zero. An address has four octets or
/// sixteen by its type.
const fn server_valid(server: &Endpoint) -> bool {
    server.port > 0
}

/// The first `count` servers are valid and distinct.
fn servers_valid<const S: usize>(servers: &[Endpoint; S], count: usize) -> bool {
    let mut at = 0;
    while at < count {
        if at < S {
            let server = servers[at];
            if !server_valid(&server) {
                return false;
            }
            if table::any(servers, at, &SameEndpoint(server)) {
                return false;
            }
        }
        at += 1;
    }
    true
}

/// `beginLookup`, in the row's own place: a fresh clock and work context.
/// The transmission, round and send tables are empty by their counts;
/// only the per-server send counts and send times are cleared. The
/// servers in `unreachable` (a bit per server: this host has no source
/// address of its family) start removed, so no round waits for them.
pub fn begin<const S: usize, const A: usize>(
    row: &mut Pending<S, A>,
    request: &Lookup<S>,
    now: u64,
    work_limit: u32,
    udp_receive: u16,
    unreachable: u64,
) {
    let edns = match request.edns {
        EdnsMode::Off => false,
        EdnsMode::Optional => true,
        EdnsMode::Required => true,
    };
    row.request = *request;
    row.current = request.question.name;
    row.attempt_count = 0;
    row.removed = unreachable;
    row.round_count = 0;
    row.sent_count = 0;
    row.udp_sends = [0; S];
    row.tcp_sends = [0; S];
    row.next = now;
    row.server_next = [0; S];
    row.remaining = work_limit;
    row.tcp = request.tcp_first;
    row.edns = edns;
    row.udp_size = udp_receive;
    row.middle_size_tried = false;
    row.preferred = None;
}

/// The sends to server `server` over TCP (`tcp`) or UDP: the length of
/// `sentTo.filter (· == (e, tcp))`, kept as a count.
pub fn sends<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    server: usize,
    tcp: bool,
) -> u32 {
    if server >= S {
        return 0;
    }
    if tcp {
        pending.tcp_sends[server]
    } else {
        pending.udp_sends[server]
    }
}

/// RFC 1035 section 7.2: whether a UDP query may go to server `server`
/// at `now`: its own retry wait since its last UDP query has passed, or it
/// replied since.
pub fn ready<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    server: usize,
    now: u64,
) -> bool {
    if server >= S {
        return false;
    }
    pending.server_next[server] <= now
}

/// Whether server `server` was removed after a failure (`removed`).
pub fn removed<const S: usize, const A: usize>(pending: &Pending<S, A>, server: usize) -> bool {
    if server >= 64 {
        return false;
    }
    (pending.removed >> server) & 1 == 1
}

/// RFC 1035 section 7.1 (`eligibleServers`): a server not removed and
/// sent to fewer than `retry_limit` times on the current transport.
pub fn eligible<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    server: usize,
    retry_limit: u32,
) -> bool {
    if removed(pending, server) {
        return false;
    }
    sends(pending, server, pending.tcp) < retry_limit
}

/// The position of server `server` in this round, or the round's length
/// when it was not tried in this round.
fn round_place<const S: usize, const A: usize>(pending: &Pending<S, A>, server: usize) -> usize {
    let mut at = 0;
    while at < pending.round_count {
        if at < S {
            if pending.round[at] as usize == server {
                return at;
            }
        }
        at += 1;
    }
    pending.round_count
}

/// Whether server `server` was tried in this round.
pub fn in_round<const S: usize, const A: usize>(pending: &Pending<S, A>, server: usize) -> bool {
    round_place(pending, server) < pending.round_count
}

/// Whether every eligible server was tried in this round.
pub fn all_in_round<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    retry_limit: u32,
) -> bool {
    let count = server_count(&pending.request);
    let mut server = 0;
    while server < count {
        if eligible(pending, server, retry_limit) {
            if !in_round(pending, server) {
                return false;
            }
        }
        server += 1;
    }
    true
}

/// Whether a server other than `server` is not removed: the live servers
/// `removeServer` keeps are not all gone.
pub fn others_live<const S: usize, const A: usize>(pending: &Pending<S, A>, server: usize) -> bool {
    let count = server_count(&pending.request);
    let mut other = 0;
    while other < count {
        if other != server {
            if !removed(pending, other) {
                return true;
            }
        }
        other += 1;
    }
    false
}

/// Whether every server other than `server` that is not removed was
/// tried in this round (`removeServer`'s test for a new round).
pub fn others_tried<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    server: usize,
) -> bool {
    let count = server_count(&pending.request);
    let mut other = 0;
    while other < count {
        if other != server {
            if !removed(pending, other) {
                if !in_round(pending, other) {
                    return false;
                }
            }
        }
        other += 1;
    }
    true
}

/// The round without server `server` (`removeServer`'s `tried`): its
/// entry, when it has one, is taken out and the later ones move down.
pub fn leave_round<const S: usize, const A: usize>(pending: &mut Pending<S, A>, server: usize) {
    let place = round_place(pending, server);
    let count = pending.round_count;
    if place < count {
        let mut at = place;
        while at + 1 < count {
            pending.round[at] = pending.round[at + 1];
            at += 1;
        }
        pending.round_count = count - 1;
    }
}

/// RFC 1035 sections 4.2.1 and 7.2 (`NextServer`): an eligible server,
/// the one that sent TC when there is one, otherwise one not tried in this
/// round unless every eligible server was (`all_in`).
pub fn is_next<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    server: usize,
    retry_limit: u32,
    all_in: bool,
) -> bool {
    if !eligible(pending, server, retry_limit) {
        return false;
    }
    match pending.preferred {
        Some(preferred) => preferred as usize == server,
        None => {
            if all_in {
                return true;
            }
            !in_round(pending, server)
        }
    }
}

/// `ReduceAllowed` for this lookup at time `now` (RFC 6891 section 6.2.5):
/// EDNS is on, a transmission is in flight, the lookup is due, and `size`
/// is at least 512 and below the current offer. An offer below 1280 comes
/// only after the middle size was tried, or when this endpoint receives
/// less than 1280 (`receive`).
pub fn reduce_allowed<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    now: u64,
    size: u16,
    receive: u16,
) -> bool {
    let due = pending.edns & (pending.attempt_count > 0) & (pending.next <= now);
    let smaller = (size >= 512) & (size < pending.udp_size);
    let middle = (size >= 1280) | (receive < 1280) | pending.middle_size_tried;
    due & smaller & middle
}

/// The first next server, or the server count when there is none.
pub fn first_next<const S: usize, const A: usize>(
    pending: &Pending<S, A>,
    retry_limit: u32,
    all_in: bool,
) -> usize {
    let count = server_count(&pending.request);
    let mut server = 0;
    while server < count {
        if is_next(pending, server, retry_limit, all_in) {
            return server;
        }
        server += 1;
    }
    count
}

/// `nextRound`: start a new round when every eligible server was tried,
/// move `server` to the front (a preferred server may already be in the
/// round), and start again when that completes the round.
fn rotate<const S: usize, const A: usize>(
    pending: &mut Pending<S, A>,
    server: usize,
    retry_limit: u32,
    all_in: bool,
) {
    if all_in {
        pending.round_count = 0;
    }
    let count = pending.round_count;
    let place = round_place(pending, server);
    if place < S {
        let mut at = place;
        while at > 0 {
            pending.round[at] = pending.round[at - 1];
            at -= 1;
        }
        pending.round[0] = server as u8;
        if place == count {
            pending.round_count = count + 1;
        }
    }
    if all_in_round(pending, retry_limit) {
        pending.round_count = 0;
    }
}

/// Count one more send to `server` on the lookup's transport.
fn count_send<const S: usize, const A: usize>(pending: &mut Pending<S, A>, server: usize) {
    if server < S {
        if pending.tcp {
            pending.tcp_sends[server] += 1;
        } else {
            pending.udp_sends[server] += 1;
        }
    }
}

/// `sentState` for the lookup: keep the transmission, rotate the round,
/// log the send, note a send at the middle EDNS size, arm the retry wait
/// (for the lookup and, over UDP, for the server) and use one unit of
/// work.
pub fn record<const S: usize, const A: usize>(
    pending: &mut Pending<S, A>,
    server: usize,
    attempt: Attempt,
    delay: u64,
    retry_limit: u32,
    all_in: bool,
) {
    rotate(pending, server, retry_limit, all_in);
    let attempts = pending.attempt_count;
    if attempts < A {
        pending.attempts[attempts] = attempt;
        pending.attempt_count = attempts + 1;
    }
    let sent = pending.sent_count;
    if sent < A {
        pending.sent[sent] = Sent {
            server: server as u8,
            tcp: pending.tcp,
        };
        pending.sent_count = sent + 1;
    }
    count_send(pending, server);
    if !pending.tcp {
        if pending.edns {
            if (1280 <= pending.udp_size) & (pending.udp_size <= 1410) {
                pending.middle_size_tried = true;
            }
        }
    }
    pending.preferred = None;
    pending.next = attempt.sent + delay;
    pending.remaining -= 1;
    arm_server(pending, server);
}

/// RFC 1035 section 7.2: after a UDP send to server `server`, the server
/// waits as long as the lookup does (`next`).
fn arm_server<const S: usize, const A: usize>(pending: &mut Pending<S, A>, server: usize) {
    if !pending.tcp {
        if server < S {
            pending.server_next[server] = pending.next;
        }
    }
}

/// `loseConnection` for one lookup: drop its transmissions on connection
/// `key` and make it due now, when it had any.
pub fn lose<const S: usize, const A: usize>(pending: &mut Pending<S, A>, key: u64, now: u64) {
    let test = OnTcp(key);
    if !table::any(&pending.attempts, pending.attempt_count, &test) {
        return;
    }
    pending.attempt_count = table::remove(&mut pending.attempts, pending.attempt_count, &test);
    pending.next = now;
}

/// Every lookup with handle `handle` leaves the list; the others keep
/// their order. The credits they held (`pendingCredits`), to give back.
pub fn remove_handle<const L: usize, const S: usize, const A: usize>(
    lookups: &mut Slots<Pending<S, A>, L>,
    handle: u64,
) -> u64 {
    let test = HandleIs(handle);
    let mut credits = 0;
    let mut at = lookups.find(&test);
    while at < lookups.count {
        let slot = lookups.slot(at);
        if slot < L {
            credits += 2 * lookups.rows[slot].remaining as u64 + 1;
        }
        lookups.remove_at(at);
        at = lookups.find_from(&test, at);
    }
    credits
}

/// `loseConnection` for every outstanding lookup, in list order.
pub fn lose_all<const L: usize, const S: usize, const A: usize>(
    lookups: &mut Slots<Pending<S, A>, L>,
    key: u64,
    now: u64,
) {
    let mut at = 0;
    while at < lookups.count {
        if at < L {
            let slot = lookups.order[at] as usize;
            if slot < L {
                lose(&mut lookups.rows[slot], key, now);
            }
        }
        at += 1;
    }
}

/// Board decision (lost-unsent TCP queries, option (a)): one TCP send to
/// server `server` that never went out leaves the lookup's TCP count and its
/// log of sends (`sent`): the latest such row. The work it took stays spent.
pub fn unsend<const S: usize, const A: usize>(pending: &mut Pending<S, A>, server: usize) {
    if server >= S {
        return;
    }
    let count = pending.sent_count;
    let mut found = count;
    let mut at = count;
    while at > 0 {
        at -= 1;
        if (at < A) & (found == count) {
            let sent = pending.sent[at];
            if sent.tcp & (sent.server as usize == server) {
                found = at;
            }
        }
    }
    if (found < count) & (pending.tcp_sends[server] > 0) {
        pending.tcp_sends[server] -= 1;
        let mut i = found;
        while i + 1 < count {
            if i + 1 < A {
                pending.sent[i] = pending.sent[i + 1];
            }
            i += 1;
        }
        pending.sent_count = count - 1;
    }
}
