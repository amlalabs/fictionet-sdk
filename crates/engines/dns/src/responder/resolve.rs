//! Answering a query from the zones (RFC 1034 section 4.3.2), with
//! wildcards (RFC 4592 section 3.3), DNAME (RFC 6672 section 3.2), negative
//! answers with the zone's SOA (RFC 2308 sections 2 and 3), referrals with
//! glue (RFC 1034 section 4.3.2 step 3b, RFC 9471 section 3.1) and
//! additional addresses (RFC 1035 section 3.3, RFC 3596 section 3).
//!
//! The answer follows names: the question's name, then the target of each
//! CNAME it meets or makes, until it reaches data, a referral, a name that
//! does not exist, a name that is in no zone held here, or a name it has
//! already followed (a CNAME loop, answered SERVFAIL: RFC 1034 section
//! 3.6.2).

use super::names::{self, octet};
use super::read::{self, Query};
use super::store::{A, AAAA, CNAME, DS, MX, NS, SRV, beside_cname, data_class};
use super::write::{
    AnyAnswer, BADVERS, FORMERR, NOERROR, NOTIMP, NXDOMAIN, REFUSED, Reply, SERVFAIL, YXDOMAIN,
};
use super::{Ask, Memory, Outcome, RecordRow, Server, Transport, Truncate};
use crate::{Name, Question, zones};
use fictionet_codec::parse::Span;
use fictionet_proto_dns::dns_message::{Name as ProtoName, Record};

/// QTYPE ANY (RFC 1035 section 3.2.3).
const ANY: u16 = 255;
/// CLASS IN (RFC 1035 section 3.2.4).
const IN: u16 = 1;

/// `QuestionSelectsType` (RFC 1035 section 3.2.3): the TYPEs a QTYPE asks
/// for: itself, every TYPE for `*`, MB, MG and MR for MAILB, MD and MF for
/// MAILA.
pub(crate) fn selects(qtype: u16, kind: u16) -> bool {
    if (qtype == kind) | (qtype == ANY) {
        return true;
    }
    if qtype == 253 {
        return (kind == 7) | (kind == 8) | (kind == 9);
    }
    if qtype == 254 {
        return (kind == 3) | (kind == 4);
    }
    false
}

/// The sections a record goes to.
#[derive(Clone, Copy)]
enum Part {
    Answer,
    Authority,
    Glue,
    Extra,
}

/// A record's owner in the reply: the zone row's own, or a name already in
/// the stage (a wildcard's or DNAME's owner, RFC 4592 section 2.1, RFC 6672
/// section 3.2).
#[derive(Clone, Copy)]
enum Owner {
    Own,
    Staged { at: usize, len: usize },
}

/// Which targets a pass of additional processing takes.
#[derive(Clone, Copy)]
enum Pick {
    /// The in-domain targets of a referral's NS records: glue.
    Glue,
    /// A referral's other targets.
    NotGlue,
    /// Every target of the answer's records.
    All,
}

/// The reply has more records than its arena holds.
pub(crate) struct Full;

/// Octets of the stage `finish` needs for the OPT record of a query that
/// carried one: its root owner and the Blocked error's option.
const OPT_ROOM: usize = 7;

/// Where following one name ends.
enum Step {
    /// Follow the name at `at` in the stage.
    Next { at: usize, len: usize },
    /// The answer is complete.
    Done,
    /// The name does not exist; the caller is asked about it.
    Missing { at: usize, len: usize },
}

/// The 32-bit number at `at`.
fn be32(x: &[u8], at: usize) -> u32 {
    ((octet(x, at) as u32) << 24)
        | ((octet(x, at + 1) as u32) << 16)
        | ((octet(x, at + 2) as u32) << 8)
        | (octet(x, at + 3) as u32)
}

/// Where the name an RDATA names for additional processing starts, and
/// whether AAAA is added as well as A (`additionalTarget`, RFC 3596
/// section 3): NS, MD, MF and MB at the start, MX after its preference,
/// SRV after its three numbers unless it is the root (RFC 2782). "SRV
/// records occur in the IN Class", so in another class the type 33 has no
/// meaning and its data is only octets (RFC 3597 section 3).
fn target(kind: u16, class: u16, x: &[u8], data: usize) -> Option<(usize, bool)> {
    if kind == NS {
        return Some((data, true));
    }
    if (kind == 3) | (kind == 4) | (kind == 7) {
        return Some((data, false));
    }
    if kind == MX {
        return Some((data + 2, true));
    }
    if (kind == SRV) & (class == IN) & (octet(x, data + 6) != 0) {
        return Some((data + 6, true));
    }
    None
}

/// The reply when the lookup runs out of room: SERVFAIL with the question
/// alone (RFC 1035 section 4.1.1: "The name server was unable to process
/// this query due to a problem with the name server").
const fn failed(reply: Reply) -> Reply {
    Reply {
        rcode: SERVFAIL,
        aa: false,
        answers: 0,
        authorities: 0,
        glue: 0,
        extra: 0,
        blocked: false,
        staged: reply.qname_len,
        ..reply
    }
}

impl<M: Memory> Server<M> {
    /// Answers the query `query` that came on `on`, into `out`. To log the
    /// question with the answer, use [`Server::answer_and_question`].
    pub fn answer(&mut self, on: Transport, query: &[u8], out: &mut [u8], ask: Ask) -> Outcome {
        self.reply_to(on, Truncate::AsNeeded, query, out, ask)
    }

    /// Like [`Server::answer`], also returning the original question of a
    /// whole QUERY with one question. The name keeps its case even when
    /// the answer follows an alias. It is copied from the expanded name
    /// in the server's scratch space, without allocation or a second parse.
    ///
    /// A truncated reply, [`Outcome::NoRoom`] or [`Outcome::Missing`] still
    /// gives the question. A malformed message, a different opcode, zero
    /// or several questions, or a name that could not be staged gives
    /// `None`.
    pub fn answer_and_question(
        &mut self,
        on: Transport,
        query: &[u8],
        out: &mut [u8],
        ask: Ask,
    ) -> (Outcome, Option<Question>) {
        let (answer, asked) = self.respond(on, Truncate::AsNeeded, query, out, ask);
        let Some((len, qtype, qclass)) = asked else {
            return (answer, None);
        };
        let stage = self.arenas.stage.as_ref();
        if (len > stage.len()) | (len > names::NAME_MAX) {
            return (answer, None);
        }
        let name = Name::copied(stage, 0, len);
        (
            answer,
            Some(Question {
                name,
                qtype,
                qclass,
            }),
        )
    }

    /// Answers the query `query` that came on `on`, into `out`, with a reply
    /// that is truncated as `truncate` says.
    fn reply_to(
        &mut self,
        on: Transport,
        truncate: Truncate,
        query: &[u8],
        out: &mut [u8],
        ask: Ask,
    ) -> Outcome {
        self.respond(on, truncate, query, out, ask).0
    }

    /// A question starts at the front of the stage. Lookups append to it.
    /// Return its length, type and class so only a caller that wants to
    /// keep the name has to copy it.
    fn respond(
        &mut self,
        on: Transport,
        truncate: Truncate,
        query: &[u8],
        out: &mut [u8],
        ask: Ask,
    ) -> (Outcome, Option<(usize, u16, u16)>) {
        if (query.len() < 12) | (octet(query, 2) >= 0x80) {
            return (Outcome::Dropped, None);
        }
        let q = read::read(query);
        if q.opcode() != 0 {
            return (self.unsupported(&q, on, truncate, out), None);
        }
        if !q.whole {
            // FORMERR (RFC 1035 section 4.1.1).
            return (self.error(&q, query, FORMERR, on, truncate, out), None);
        }
        let opt = q.opt.is_some();
        let version_ok = match q.opt {
            None => true,
            Some(o) => o.version() == 0,
        };
        if q.qdcount != 1 {
            // Multiple questions are a format error. A query with no
            // question can still carry an unsupported EDNS version.
            let rcode = if q.qdcount == 0 && !version_ok {
                BADVERS
            } else {
                FORMERR
            };
            let reply = Reply {
                rcode,
                ..Reply::empty(opt)
            };
            return (self.finish(&q, reply, on, truncate, out), None);
        }
        let Some(asked) = q.first else {
            return (Outcome::Dropped, None);
        };
        let mut reply = Reply::empty(opt);
        reply.any = AnyAnswer::on(on);
        let Some(len) = read::expand(query, asked.name.start, self.arenas.stage.as_mut(), 0) else {
            return (Outcome::Dropped, None);
        };
        reply.echo = true;
        reply.qname_len = len;
        reply.qtype = asked.kind;
        reply.qclass = asked.class;
        reply.staged = len;
        let question = Some((len, asked.kind, asked.class));
        if !version_ok {
            reply.rcode = BADVERS;
            return (self.finish(&q, reply, on, truncate, out), question);
        }
        if (asked.kind == 251) | (asked.kind == 252) {
            // No zone is transferred: IXFR and AXFR are refused on either
            // transport (RFC 1034 section 4.3.5: "The AXFR may cause an
            // error, such as refused").
            reply.rcode = REFUSED;
            return (self.finish(&q, reply, on, truncate, out), question);
        }
        (self.standard(&q, reply, on, truncate, out, ask), question)
    }

    /// Answers the UDP query `query` with no more than the header, the
    /// question and an OPT record with no options (RFC 6891 section 7),
    /// with TC set when [`Server::answer`] has more to say. It is the small
    /// reply that response rate limiting sends in place of a full one
    /// (BIND's `slip`), so that a client whose address was spoofed can still
    /// ask again over TCP.
    ///
    /// The reply is never longer than `query`, so no client can make the server
    /// send another host more than came in. A message that ends inside its
    /// OPT record has less of it than the reply must have, and gets no reply
    /// ([`Outcome::Dropped`]).
    pub fn answer_truncated(&mut self, query: &[u8], out: &mut [u8], ask: Ask) -> Outcome {
        let outcome = self.reply_to(Transport::Udp, Truncate::Always, query, out, ask);
        let length = match outcome {
            Outcome::Reply { length } | Outcome::NoRoom { length } => length,
            _ => 0,
        };
        if length > query.len() {
            return Outcome::Dropped;
        }
        outcome
    }

    /// A query with an OPCODE other than QUERY: NOTIMP, or BADVERS for a
    /// whole query whose OPT asks for a VERSION other than 0, whatever the
    /// rest of the message holds (RFC 8906 section 3.1.4: "NOTIMP is the
    /// expected rcode to an unknown or unimplemented opcode", "there is no
    /// requirement that anything other than the DNS header match").
    fn unsupported(
        &mut self,
        q: &Query,
        on: Transport,
        truncate: Truncate,
        out: &mut [u8],
    ) -> Outcome {
        let version_ok = match q.opt {
            None => true,
            Some(o) => o.version() == 0,
        };
        let rcode = if q.whole & !version_ok {
            BADVERS
        } else {
            NOTIMP
        };
        let reply = Reply {
            rcode,
            ..Reply::empty(q.opt_present)
        };
        self.finish(q, reply, on, truncate, out)
    }

    /// Answers a query that came over TCP, with a server failure when the
    /// reply has no room in `out` (RFC 1035 section 4.1.1: "The name server
    /// was unable to process this query due to a problem with the name
    /// server"). The failure is at most a header, a question of 259 octets
    /// and an OPT record of 11.
    pub(super) fn answer_or_fail(&mut self, query: &[u8], out: &mut [u8], ask: Ask) -> Outcome {
        let outcome = self.answer(Transport::Tcp, query, out, ask);
        if let Outcome::NoRoom { .. } = outcome {
            let q = read::read(query);
            return self.error(&q, query, SERVFAIL, Transport::Tcp, Truncate::AsNeeded, out);
        }
        outcome
    }

    /// The error `rcode` for a query with a whole header and QR clear, with
    /// the ID, OPCODE and RD copied, the one question of a standard query
    /// echoed when the question section was read whole, and OPT when the
    /// query carried one (RFC 6891 section 7).
    fn error(
        &mut self,
        q: &Query,
        query: &[u8],
        rcode: u16,
        on: Transport,
        truncate: Truncate,
        out: &mut [u8],
    ) -> Outcome {
        let mut reply = Reply {
            rcode,
            ..Reply::empty(q.opt_present)
        };
        let all_read = q.questions == q.qdcount as usize;
        if (q.opcode() == 0) & (q.qdcount == 1) & all_read {
            if let Some(asked) = q.first {
                if let Some(len) =
                    read::expand(query, asked.name.start, self.arenas.stage.as_mut(), 0)
                {
                    reply.echo = true;
                    reply.qname_len = len;
                    reply.qtype = asked.kind;
                    reply.qclass = asked.class;
                    reply.staged = len;
                }
            }
        }
        self.finish(q, reply, on, truncate, out)
    }

    /// A standard query with one question and EDNS version 0 or none.
    fn standard(
        &mut self,
        q: &Query,
        mut reply: Reply,
        on: Transport,
        truncate: Truncate,
        out: &mut [u8],
        ask: Ask,
    ) -> Outcome {
        if !data_class(reply.qclass) {
            reply.rcode = REFUSED;
            return self.finish(q, reply, on, truncate, out);
        }
        match self.lookup(&mut reply, ask) {
            Ok(Step::Missing { at, len }) => {
                Outcome::Missing(Name::copied(self.arenas.stage.as_ref(), at, len))
            }
            Ok(_) => {
                // The lookup leaves the OPT record its room in the stage,
                // or the reply is the server failure the lookup gives
                // when it runs out of room.
                let left = self
                    .arenas
                    .stage
                    .as_ref()
                    .len()
                    .saturating_sub(reply.staged);
                if reply.opt & (left < OPT_ROOM) {
                    return self.finish(q, failed(reply), on, truncate, out);
                }
                self.finish(q, reply, on, truncate, out)
            }
            Err(Full) => self.finish(q, failed(reply), on, truncate, out),
        }
    }

    /// Looks up the answer. When one RRset answers QTYPE ANY and the first
    /// has no room, with the records that the reply needs beside it, the
    /// name's RRsets are tried by TYPE until one has (RFC 8482 section 4.1:
    /// any single RRset of the name may answer).
    fn lookup(&mut self, reply: &mut Reply, ask: Ask) -> Result<Step, Full> {
        let empty = *reply;
        let one = (empty.qtype == ANY) & matches!(empty.any, AnyAnswer::One(_));
        let mut tried = 0;
        loop {
            if let Ok(step) = self.follow(reply, ask) {
                return Ok(step);
            }
            if !one {
                return Err(Full);
            }
            let Some(kind) = self.next_type(tried) else {
                return Err(Full);
            };
            tried = kind;
            *reply = empty;
            reply.any = AnyAnswer::One(Some(kind));
        }
    }

    /// Follows names from the question's until the answer is complete.
    fn follow(&mut self, reply: &mut Reply, ask: Ask) -> Result<Step, Full> {
        let mut at = 0;
        let mut len = reply.qname_len;
        let mut first = true;
        let turns = self.arenas.sections.as_ref().len() + 1;
        let mut turn = 0;
        while turn < turns {
            let step = self.one_name(reply, at, len, first, ask)?;
            match step {
                Step::Next {
                    at: next,
                    len: next_len,
                } => {
                    at = next;
                    len = next_len;
                }
                Step::Done => return Ok(Step::Done),
                Step::Missing { .. } => return Ok(step),
            }
            first = false;
            turn += 1;
        }
        Err(Full)
    }

    /// Whether a CNAME in the answer is owned by the name at `at`: the name
    /// was followed before (a loop).
    fn followed(&self, reply: &Reply, at: usize) -> bool {
        let stage = self.arenas.stage.as_ref();
        let mut n = 0;
        while n < reply.answers {
            let r = self.row(n);
            if r.kind == CNAME {
                if zones::same_name(stage, r.name.wire.start, stage, at) {
                    return true;
                }
            }
            n += 1;
        }
        false
    }

    /// One name of the answer (RFC 1034 section 4.3.2 steps 2 and 3).
    fn one_name(
        &mut self,
        reply: &mut Reply,
        at: usize,
        len: usize,
        first: bool,
        ask: Ask,
    ) -> Result<Step, Full> {
        if !first & self.followed(reply, at) {
            // RFC 1034 section 3.6.2: "CNAME chains should be followed and
            // CNAME loops signalled as an error"; the error is SERVFAIL
            // (RFC 1035 section 4.1.1), with the loop's records answered.
            reply.rcode = SERVFAIL;
            return Ok(Step::Done);
        }
        let zone = self.best_zone(self.arenas.stage.as_ref(), at, reply.qclass);
        let Some(best) = zone else {
            if first {
                self.outside(reply, at);
            }
            return Ok(Step::Done);
        };
        let z = self.ds_zone(best, reply.qtype, at);
        if let Some(cut) = self.cut_of(z, self.arenas.stage.as_ref(), at) {
            if (reply.qtype == DS) & self.at_cut(cut, at) {
                if first {
                    reply.aa = true;
                }
                return self.node(reply, z, at, len);
            }
            // `lookup` tries a TYPE only when the first try had no room, and a
            // referral is the same for every TYPE.
            let any = reply.any;
            if matches!(any, AnyAnswer::One(Some(_))) {
                return Err(Full);
            }
            self.referral(reply, z, cut)?;
            return Ok(Step::Done);
        }
        if first {
            reply.aa = true;
        }
        if self.exists_at(z, self.arenas.stage.as_ref(), at) {
            return self.node(reply, z, at, len);
        }
        if self.name_exists(z, self.arenas.stage.as_ref(), at) {
            self.negative(reply, z, NOERROR)?;
            return Ok(Step::Done);
        }
        if let Some(d) = self.dname_above(z, self.arenas.stage.as_ref(), at) {
            return self.dname(reply, d, at, len);
        }
        self.absent(reply, z, at, len, ask)
    }

    /// The zone a query of `qtype` for the name at `at` is answered from,
    /// when zone `best` is the closest held: for a DS query at `best`'s
    /// origin, the zone held here that delegates it, which holds the DS
    /// RRset (RFC 4035 section 3.1.4.1: "the DS RRset for the delegation of
    /// "foo.example" is stored in the "example" zone"); otherwise `best`.
    fn ds_zone(&self, best: usize, qtype: u16, at: usize) -> usize {
        if qtype != DS {
            return best;
        }
        let stage = self.arenas.stage.as_ref();
        let child = self.zone(best);
        if !zones::same_name(self.octets(), child.origin, stage, at) {
            return best;
        }
        // An NS below another cut does not delegate from this zone.
        let mut outer = 0;
        while outer < self.zones_len {
            if outer != best && self.zone(outer).class == child.class {
                if let Some(cut) = self.cut_of(outer, stage, at) {
                    if self.at_cut(cut, at) {
                        return outer;
                    }
                }
            }
            outer += 1;
        }
        best
    }

    /// Whether the name at `at` is the owner of the cut's NS record `cut`:
    /// a DS query there is answered from the zone above the cut, which is
    /// authoritative for it (RFC 4035 section 2.6), not referred.
    fn at_cut(&self, cut: usize, at: usize) -> bool {
        let owner = self.record(cut).owner;
        zones::same_name(self.octets(), owner, self.arenas.stage.as_ref(), at)
    }

    /// A name in no zone held here: REFUSED, or NXDOMAIN with the Blocked
    /// error for a blocked name.
    fn outside(&mut self, reply: &mut Reply, at: usize) {
        if self.is_blocked(self.arenas.stage.as_ref(), at) {
            reply.rcode = NXDOMAIN;
            reply.blocked = true;
        } else {
            reply.rcode = REFUSED;
        }
    }

    /// A name that does not exist in zone `z` and is below no DNAME: the
    /// wildcard that covers it (RFC 4592 section 3.3.1), or NXDOMAIN.
    fn absent(
        &mut self,
        reply: &mut Reply,
        z: usize,
        at: usize,
        len: usize,
        ask: Ask,
    ) -> Result<Step, Full> {
        let stage = self.arenas.stage.as_ref();
        let labels = zones::labels(stage, at);
        let mut k = 1;
        while k <= labels {
            let ancestor = zones::skip(stage, at, k);
            if self.name_exists(z, stage, ancestor) {
                return self.closest(reply, z, (at, len), ancestor, ask);
            }
            k += 1;
        }
        self.nxdomain(reply, z, at, len, ask)
    }

    /// The closest encloser of the name at `at` is at `ancestor`: the
    /// wildcard below it, if it exists, gives the answer (RFC 4592 section
    /// 2.2.1, `WildcardSource`); otherwise the name does not exist.
    fn closest(
        &mut self,
        reply: &mut Reply,
        z: usize,
        name: (usize, usize),
        ancestor: usize,
        ask: Ask,
    ) -> Result<Step, Full> {
        let (at, len) = name;
        let stage = self.arenas.stage.as_ref();
        let rest = zones::name_end(stage, ancestor) - ancestor;
        let star = reply.staged;
        if self.stage(reply, &[1, b'*'], 0, 2).is_none() {
            return Err(Full);
        }
        if self.stage_again(reply, ancestor, rest).is_none() {
            return Err(Full);
        }
        if !self.name_exists(z, self.arenas.stage.as_ref(), star) {
            reply.staged = star;
            return self.nxdomain(reply, z, at, len, ask);
        }
        self.wildcard(reply, z, at, len, star)
    }

    /// Whether the name at `at` owns in zone `z` an RRset of TYPE `qtype`,
    /// a TYPE that may be beside a CNAME (RFC 2181 section 10.1, RFC 4035
    /// section 2.5). Such data at a CNAME's owner is not only a CNAME, so
    /// the query is answered from it and the CNAME is not followed (RFC
    /// 1034 section 4.3.2 step 3a: "If the data at the node is a CNAME, and
    /// QTYPE doesn't match CNAME, copy the CNAME RR ... Otherwise, copy all
    /// RRs which match QTYPE into the answer section").
    fn beside_answers(&self, z: usize, at: usize, qtype: u16) -> bool {
        if !beside_cname(qtype) {
            return false;
        }
        self.first_at(z, self.arenas.stage.as_ref(), at, Some(qtype))
            .is_some()
    }

    /// The answer from the wildcard at `star` for the name at `at`: every
    /// record there the QTYPE selects (one RRset for ANY on UDP,
    /// `answered_type`), and its CNAME unless the QTYPE's
    /// own RRset beside it answers (`beside_answers`), with the name as
    /// owner (RFC 4592 section 3.3.1, 3.3.3); then the CNAME's target,
    /// unless the QTYPE is CNAME or `*`.
    fn wildcard(
        &mut self,
        reply: &mut Reply,
        z: usize,
        at: usize,
        len: usize,
        star: usize,
    ) -> Result<Step, Full> {
        let wanted = self.answered_type(reply, z, star)?;
        self.wildcard_rows(reply, z, (at, len), star, wanted)
    }

    /// The records of TYPE `wanted` at the wildcard `star`, and its CNAME,
    /// for the name `name`.
    fn wildcard_rows(
        &mut self,
        reply: &mut Reply,
        z: usize,
        name: (usize, usize),
        star: usize,
        wanted: u16,
    ) -> Result<Step, Full> {
        let (at, len) = name;
        let qtype = reply.qtype;
        let cname = !self.beside_answers(z, star, wanted);
        let mut next = None;
        let mut added = 0;
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == z) & (selects(wanted, row.kind) | ((row.kind == CNAME) & cname)) {
                if zones::same_name(self.octets(), row.owner, self.arenas.stage.as_ref(), star) {
                    let data = self.add(reply, Part::Answer, i, Owner::Staged { at, len })?;
                    added += 1;
                    if (row.kind == CNAME) & (qtype != CNAME) & (qtype != ANY) {
                        next = Some((data, row.data_len));
                    }
                }
            }
            i += 1;
        }
        if let Some((next_at, next_len)) = next {
            return Ok(Step::Next {
                at: next_at,
                len: next_len,
            });
        }
        if added == 0 {
            self.negative(reply, z, NOERROR)?;
            return Ok(Step::Done);
        }
        self.additional(reply)?;
        Ok(Step::Done)
    }

    /// The TYPE the answer from the name at `at` in zone `z` selects: the
    /// QTYPE, or for QTYPE ANY on UDP the TYPE of the first record the name
    /// owns, so that one RRset answers (RFC 8482 section 4.1: a responder
    /// may answer ANY with one RRset of the name; BIND's `minimal-any`
    /// returns the first one it finds). In place of the first, `lookup` may
    /// ask for the RRset of another TYPE, and that try ends here when the
    /// name has none. A name without records selects by the QTYPE.
    fn answered_type(&self, reply: &Reply, z: usize, at: usize) -> Result<u16, Full> {
        let qtype = reply.qtype;
        let AnyAnswer::One(kind) = reply.any else {
            return Ok(qtype);
        };
        if qtype != ANY {
            return Ok(qtype);
        }
        match self.first_at(z, self.arenas.stage.as_ref(), at, kind) {
            Some(i) => Ok(self.record(i).kind),
            None if kind.is_none() => Ok(qtype),
            None => Err(Full),
        }
    }

    /// A name with no data and no wildcard: NXDOMAIN with the zone's SOA
    /// (RFC 2308 section 2.1), the Blocked error for a blocked name, or the
    /// caller asked first.
    fn nxdomain(
        &mut self,
        reply: &mut Reply,
        z: usize,
        at: usize,
        len: usize,
        ask: Ask,
    ) -> Result<Step, Full> {
        if self.is_blocked(self.arenas.stage.as_ref(), at) {
            reply.blocked = true;
        } else if matches!(ask, Ask::Missing) {
            return Ok(Step::Missing { at, len });
        }
        self.negative(reply, z, NXDOMAIN)?;
        Ok(Step::Done)
    }

    /// A name that owns data in zone `z` (RFC 1034 section 4.3.2 step 3a):
    /// its CNAME when the QTYPE is neither CNAME nor `*` and the QTYPE's own
    /// RRset beside it does not answer (`beside_answers`), then the target;
    /// otherwise every record the QTYPE selects (one RRset for ANY on UDP,
    /// `answered_type`), or NODATA with the SOA (RFC 2308 section 2.2).
    fn node(&mut self, reply: &mut Reply, z: usize, at: usize, len: usize) -> Result<Step, Full> {
        let _ = len;
        let qtype = reply.qtype;
        if (qtype != CNAME) & (qtype != ANY) & !self.beside_answers(z, at, qtype) {
            if let Some(c) = self.first_at(z, self.arenas.stage.as_ref(), at, Some(CNAME)) {
                let data = self.add(reply, Part::Answer, c, Owner::Own)?;
                let row = self.record(c);
                return Ok(Step::Next {
                    at: data,
                    len: row.data_len,
                });
            }
        }
        let wanted = self.answered_type(reply, z, at)?;
        self.node_rows(reply, z, at, wanted)
    }

    /// The records of TYPE `wanted` that the name at `at` owns in zone `z`.
    fn node_rows(
        &mut self,
        reply: &mut Reply,
        z: usize,
        at: usize,
        wanted: u16,
    ) -> Result<Step, Full> {
        let before = reply.answers;
        let mut added = 0;
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == z) & selects(wanted, row.kind) {
                if zones::same_name(self.octets(), row.owner, self.arenas.stage.as_ref(), at) {
                    self.add_once(reply, before, i)?;
                    added += 1;
                }
            }
            i += 1;
        }
        if added == 0 {
            self.negative(reply, z, NOERROR)?;
            return Ok(Step::Done);
        }
        self.additional(reply)?;
        Ok(Step::Done)
    }

    /// A name below the DNAME record `d` (RFC 6672 section 3.2 step 3c): the
    /// DNAME, then a CNAME from the name to the name with the DNAME's owner
    /// replaced by its target, then that name unless the QTYPE is CNAME or
    /// `*`; YXDOMAIN when the new name is longer than 255 octets (RFC 6672
    /// section 2.2).
    fn dname(&mut self, reply: &mut Reply, d: usize, at: usize, len: usize) -> Result<Step, Full> {
        self.add_once(reply, reply.answers, d)?;
        let row = self.record(d);
        let stage = self.arenas.stage.as_ref();
        let above = zones::labels(self.octets(), row.owner);
        let prefix = zones::skip(stage, at, zones::labels(stage, at) - above) - at;
        let target_len = row.data_len;
        if prefix + target_len > names::NAME_MAX {
            reply.rcode = YXDOMAIN;
            return Ok(Step::Done);
        }
        let Some(name) = self.stage_again(reply, at, prefix) else {
            return Err(Full);
        };
        if self.stage_octets(reply, row.data, target_len).is_none() {
            return Err(Full);
        }
        let synthesized = Record {
            name: ProtoName {
                wire: Span {
                    start: at,
                    end: at + len,
                },
            },
            kind: CNAME,
            class: row.class,
            ttl: row.ttl,
            data: Span {
                start: name,
                end: name + prefix + target_len,
            },
        };
        self.push(reply, Part::Answer, synthesized)?;
        // The synthesized CNAME is a CNAME like any other: a QTYPE of
        // CNAME or `*` does not follow it (RFC 1034 section 4.3.2 step 3a).
        let qtype = reply.qtype;
        if (qtype == CNAME) | (qtype == ANY) {
            return Ok(Step::Done);
        }
        Ok(Step::Next {
            at: name,
            len: prefix + target_len,
        })
    }

    /// Adds zone row `d` to the answer, unless it is among the first `before`
    /// records there: an earlier name of the answer added it (a DNAME whose
    /// target is its own owner's ancestor), and it is not added again (RFC 2181
    /// section 5: "servers should suppress such duplicates").
    fn add_once(&mut self, reply: &mut Reply, before: usize, d: usize) -> Result<(), Full> {
        let row = self.record(d);
        let mut n = 0;
        while n < before {
            if self.same_as_row(&self.row(n), &row) {
                return Ok(());
            }
            n += 1;
        }
        self.add(reply, Part::Answer, d, Owner::Own)?;
        Ok(())
    }

    /// Whether the staged record `r` is zone row `row`'s record (`SameRR`).
    fn same_as_row(&self, r: &Record, row: &RecordRow) -> bool {
        if (r.kind != row.kind) | (r.class != row.class) {
            return false;
        }
        let stage = self.arenas.stage.as_ref();
        let o = self.octets();
        if !zones::same_name(stage, r.name.wire.start, o, row.owner) {
            return false;
        }
        super::store::same_data(
            row.kind,
            stage,
            r.data.start,
            r.data.len(),
            o,
            row.data,
            row.data_len,
        )
    }

    /// NXDOMAIN or NODATA from zone `z`: `rcode` and the zone's SOA in the
    /// authority section, its TTL the lesser of the SOA's TTL and MINIMUM
    /// (RFC 2308 section 3).
    fn negative(&mut self, reply: &mut Reply, z: usize, rcode: u16) -> Result<(), Full> {
        reply.rcode = rcode;
        let soa = self.zone(z).soa;
        let row = self.record(soa);
        let minimum = be32(self.octets(), row.data + row.data_len - 4);
        let clamped = if minimum < 0x8000_0000 { minimum } else { 0 };
        let ttl = if row.ttl < clamped { row.ttl } else { clamped };
        self.add(reply, Part::Authority, soa, Owner::Own)?;
        let n = reply.answers + reply.authorities - 1;
        let mut r = self.row(n);
        r.ttl = ttl;
        self.put(n, r);
        Ok(())
    }

    /// A referral to the zone cut owned by NS record `cut` of zone `z`
    /// (RFC 1034 section 4.3.2 step 3b): the cut's NS records in the
    /// authority section, and the addresses of their targets.
    fn referral(&mut self, reply: &mut Reply, z: usize, cut: usize) -> Result<(), Full> {
        reply.rcode = NOERROR;
        let owner = self.record(cut).owner;
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            if (row.zone == z) & (row.kind == NS) {
                let o = self.octets();
                if zones::same_name(o, row.owner, o, owner) {
                    self.add(reply, Part::Authority, i, Owner::Own)?;
                }
            }
            i += 1;
        }
        let from = reply.answers;
        let to = reply.answers + reply.authorities;
        self.addresses(reply, from, to, Pick::Glue)?;
        self.addresses(reply, from, to, Pick::NotGlue)
    }

    /// The addresses of the targets of the answer's records (RFC 3596
    /// section 3).
    fn additional(&mut self, reply: &mut Reply) -> Result<(), Full> {
        let to = reply.answers;
        self.addresses(reply, 0, to, Pick::All)
    }

    /// For each record in rows `from` to `to` with a target, every A record
    /// (and AAAA, where the TYPE asks for it) held for the target in the
    /// record's class, unless its RRSet is in the reply already: for an
    /// NS record of a referral whose target is at or below its owner, as
    /// glue (RFC 9471 section 3.1); for the others, as other addresses.
    /// `pick` says which of the two kinds of target this pass takes.
    fn addresses(
        &mut self,
        reply: &mut Reply,
        from: usize,
        to: usize,
        pick: Pick,
    ) -> Result<(), Full> {
        let mut n = from;
        while n < to {
            let r = self.row(n);
            if let Some((t, six)) = self.wanted(&r, pick) {
                if !self.looked_up(from, n, pick, &r, t) {
                    let glue = matches!(pick, Pick::Glue);
                    self.addresses_of(reply, t, six, r.class, glue)?;
                }
            }
            n += 1;
        }
        Ok(())
    }

    /// Where the target of the staged record `r` starts, and whether its AAAA
    /// records are wanted too, when `pick` takes it.
    fn wanted(&self, r: &Record, pick: Pick) -> Option<(usize, bool)> {
        let stage = self.arenas.stage.as_ref();
        let Some((t, six)) = target(r.kind, r.class, stage, r.data.start) else {
            return None;
        };
        let inside = r.kind == NS && zones::below(stage, t, stage, r.name.wire.start);
        let taken = match pick {
            Pick::Glue => inside,
            Pick::NotGlue => !inside,
            Pick::All => true,
        };
        if taken { Some((t, six)) } else { None }
    }

    /// Whether a record in rows `from` to `to`, of the TYPE and class of `r`,
    /// has the target of `r` too, the name at `t` in the stage, and `pick`
    /// takes it. The pass has then added the addresses already, and need not
    /// search for them again.
    fn looked_up(&self, from: usize, to: usize, pick: Pick, r: &Record, t: usize) -> bool {
        let mut n = from;
        while n < to {
            let earlier = self.row(n);
            if earlier.kind == r.kind && earlier.class == r.class {
                if let Some((u, _)) = self.wanted(&earlier, pick) {
                    let stage = self.arenas.stage.as_ref();
                    if zones::same_name(stage, u, stage, t) {
                        return true;
                    }
                }
            }
            n += 1;
        }
        false
    }

    /// The A (and with `six`, AAAA) records held for the name at `t` in the
    /// stage, in class `class`, when their zone may use them (`usable`).
    fn addresses_of(
        &mut self,
        reply: &mut Reply,
        t: usize,
        six: bool,
        class: u16,
        glue: bool,
    ) -> Result<(), Full> {
        if !self.usable(t, class) {
            return Ok(());
        }
        let part = if glue { Part::Glue } else { Part::Extra };
        // The addresses that were in the additional section before this host's.
        let opt = if reply.opt { 1 } else { 0 };
        let from = reply.answers + reply.authorities + opt;
        let to = from + reply.glue + reply.extra;
        let mut i = 0;
        while i < self.records_len {
            let row = self.record(i);
            let wanted = (row.kind == A) | (six & (row.kind == AAAA));
            if wanted & (row.class == class) {
                if zones::same_name(self.octets(), row.owner, self.arenas.stage.as_ref(), t) {
                    if !self.rrset_among(0, reply.answers, &row) & !self.rrset_among(from, to, &row)
                    {
                        self.add(reply, part, i, Owner::Own)?;
                    }
                }
            }
            i += 1;
        }
        Ok(())
    }

    /// Whether the addresses held for the name at `t` in the stage, in class
    /// `class`, may be sent. All of them are in one zone, the closest to the
    /// name. The name is above that zone's cuts, or a name server of a cut has
    /// it. Any other address at or below a cut is the child zone's (RFC 2181
    /// section 6.1).
    fn usable(&self, t: usize, class: u16) -> bool {
        let x = self.arenas.stage.as_ref();
        match self.best_zone(x, t, class) {
            Some(z) => self.cut_of(z, x, t).is_none() || self.serves_cut(z, x, t),
            None => false,
        }
    }

    /// Whether an NS record at one of zone `z`'s cuts names the host at `a` in
    /// `x`.
    fn serves_cut(&self, z: usize, x: &[u8], a: usize) -> bool {
        let mut i = 0;
        while i < self.records_len {
            let ns = self.record(i);
            if (ns.zone == z) & (ns.kind == NS) & ns.cut {
                if zones::same_name(self.octets(), ns.data, x, a) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether a record in rows `from` to `to` of the reply is of zone row
    /// `row`'s RRset. A step of the lookup that adds an RRset adds all of it, so
    /// after the step the whole RRset is there (RFC 2181 section 5.5: not
    /// repeated).
    fn rrset_among(&self, from: usize, to: usize, row: &RecordRow) -> bool {
        let stage = self.arenas.stage.as_ref();
        let mut n = from;
        while n < to {
            let r = self.row(n);
            if (r.kind == row.kind) & (r.class == row.class) {
                if zones::same_name(stage, r.name.wire.start, self.octets(), row.owner) {
                    return true;
                }
            }
            n += 1;
        }
        false
    }

    /// Stages zone row `i` with its owner or the given one and adds it to
    /// `part`; where its RDATA is in the stage.
    fn add(
        &mut self,
        reply: &mut Reply,
        part: Part,
        i: usize,
        owner: Owner,
    ) -> Result<usize, Full> {
        let row = self.record(i);
        let name = match owner {
            Owner::Own => match self.stage_octets(reply, row.owner, row.owner_len) {
                Some(at) => Span {
                    start: at,
                    end: at + row.owner_len,
                },
                None => return Err(Full),
            },
            Owner::Staged { at, len } => Span {
                start: at,
                end: at + len,
            },
        };
        let Some(data) = self.stage_octets(reply, row.data, row.data_len) else {
            return Err(Full);
        };
        let record = Record {
            name: ProtoName { wire: name },
            kind: row.kind,
            class: row.class,
            ttl: row.ttl,
            data: Span {
                start: data,
                end: data + row.data_len,
            },
        };
        self.push(reply, part, record)?;
        Ok(data)
    }

    /// Puts a staged record at the end of `part`.
    fn push(&mut self, reply: &mut Reply, part: Part, record: Record) -> Result<(), Full> {
        let opt = if reply.opt { 1 } else { 0 };
        let room = self.arenas.sections.as_ref().len();
        if reply.records() + 1 + (1 - opt) > room {
            return Err(Full);
        }
        let n = match part {
            Part::Answer => reply.answers,
            Part::Authority => reply.answers + reply.authorities,
            Part::Glue => reply.answers + reply.authorities + opt + reply.glue,
            Part::Extra => reply.answers + reply.authorities + opt + reply.glue + reply.extra,
        };
        if !self.put(n, record) {
            return Err(Full);
        }
        match part {
            Part::Answer => reply.answers += 1,
            Part::Authority => reply.authorities += 1,
            Part::Glue => reply.glue += 1,
            Part::Extra => reply.extra += 1,
        }
        Ok(())
    }
}
