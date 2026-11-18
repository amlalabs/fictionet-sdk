//! One outstanding lookup (`Pending`): admission and its share of a lost
//! connection.

use crate::table::{self, OnTcp, SameEndpoint};
use crate::{Attempt, EdnsMode, Endpoint, Lookup, Name, Pending, Question};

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
            servers: [Endpoint::ZERO; S],
            server_count: 0,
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
        next: 0,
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

/// The first `count` servers are valid and distinct.
fn servers_valid<const S: usize>(servers: &[Endpoint; S], count: usize) -> bool {
    let mut at = 0;
    while at < count {
        if at < S {
            let server = servers[at];
            if !server.valid() {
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

/// `beginLookup`: a fresh clock and work context.
pub fn begin<const S: usize, const A: usize>(
    request: Lookup<S>,
    now: u64,
    work_limit: u32,
    udp_receive: u16,
) -> Pending<S, A> {
    let edns = match request.edns {
        EdnsMode::Off => false,
        EdnsMode::Optional => true,
        EdnsMode::Required => true,
    };
    Pending {
        request,
        current: request.question.name,
        attempts: [Attempt::ZERO; A],
        attempt_count: 0,
        removed: 0,
        round: [0; S],
        round_count: 0,
        next: now,
        remaining: work_limit,
        tcp: request.tcp_first,
        edns,
        udp_size: udp_receive,
        middle_size_tried: false,
        preferred: None,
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
