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
use crate::{Attempt, Dns, EdnsMode, Pending, Route};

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
    /// `ReplyMatches`: the list position of the first lookup the reply on
    /// `route` answers, or the number of lookups when it answers none. A
    /// reply is a response (QR) to a standard query (OPCODE 0), and a TCP
    /// reply comes on a live connection.
    pub fn reply_lookup<const R: usize>(&self, route: &Route, msg: &Message<B, R>) -> usize
    where
        B: Octets,
    {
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
    /// BADVERS, or the extension refused or missing where it is needed.
    EdnsFailure,
    /// An RCODE other than NOERROR and NXDOMAIN.
    ServerFault,
    /// NOERROR or NXDOMAIN: the answer section decides.
    Answer,
}

/// A truncated reply (RFC 2181 section 9): over UDP the lookup moves to
/// TCP, whatever size it offered, since the responder may use a smaller
/// UDP limit of its own (RFC 6891 sections 6.2.3 to 6.2.5); over TCP
/// nothing larger is left.
fn truncation<const S: usize, const A: usize>(p: &Pending<S, A>) -> HeaderAction {
    if p.tcp {
        return HeaderAction::Truncated;
    }
    HeaderAction::Tcp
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

/// `classify` up to the answer section: what the reply's header decides
/// for lookup `p`.
// The reply step (`Input::Message`, brief step 4) is its caller; until it
// lands only the tests call it.
#[allow(dead_code)]
pub(crate) fn classify_header<B: Octets, const R: usize, const S: usize, const A: usize>(
    p: &Pending<S, A>,
    msg: &Message<B, R>,
) -> HeaderAction {
    if msg.truncated() {
        return truncation(p);
    }
    let rcode = msg.full_rcode();
    if rcode == 16 {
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
