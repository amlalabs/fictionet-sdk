//! Which lookup a reply answers (`ReplyMatches`): the transaction it
//! belongs to, matched on the route, the ID and the question, within the
//! lookup's deadline and the size the transmission offered (RFC 5452
//! section 9.1, RFC 7766 section 7, RFC 6891 sections 6.2.3 to 6.2.5).
//!
//! Lookups are visited by list position `at`; their rows live in slot
//! `self.lookups.slot(at)`.

use crate::message::{Message, Octets};
use crate::slots::Slots;
use crate::table::{self, Test};
use crate::{Attempt, Dns, Pending, Route};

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

/// Lookup `p` is within its deadline at clock `now`, has a transmission
/// `test` picks, and asks the reply's question.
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
    if !table::any(&p.attempts, p.attempt_count, test) {
        return false;
    }
    question_fits(msg, route, p)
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
