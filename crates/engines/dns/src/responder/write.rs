//! The reply: its records staged with every name in line, then sized,
//! truncated to the channel (RFC 1035 section 4.2.1, RFC 2181 section 9,
//! RFC 6891 section 7), and written by the codec's encoder.
//!
//! The stage holds the question's name first, then each record's owner
//! and RDATA. The sections arena holds the records in section order: the
//! answers, the authority records, then the additional records: the OPT
//! record first (RFC 6891 section 6.1.1: "MAY be placed anywhere within the
//! additional data section"), the in-domain glue (RFC 9471 section 3.1),
//! then the other addresses. A message with every name in line is the
//! encoding RFC 1035 section 4.1.4 permits without compression, so its size
//! is the sum of its parts.

use super::names;
use super::read::Query;
use super::{Memory, Outcome, Server, Transport, Truncate};
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_proto_dns::dns_message::{
    Message as ProtoMessage, Name as ProtoName, Question, Record,
};

/// RCODE values (RFC 1035 section 4.1.1, RFC 6672 section 2.2, RFC 6891
/// section 9).
pub(crate) const NOERROR: u16 = 0;
pub(crate) const FORMERR: u16 = 1;
pub(crate) const SERVFAIL: u16 = 2;
pub(crate) const NXDOMAIN: u16 = 3;
pub(crate) const NOTIMP: u16 = 4;
pub(crate) const REFUSED: u16 = 5;
pub(crate) const YXDOMAIN: u16 = 6;
pub(crate) const BADVERS: u16 = 16;

/// The largest message a TCP frame carries (RFC 1035 section 4.2.2).
const TCP_LIMIT: usize = 65535;

/// The largest UDP payload (RFC 6891 section 6.2.5 caps the offered size at
/// what a datagram carries: 65,535 less the 8 octets of the UDP header).
const UDP_MAX: usize = 65527;

/// The reply being built.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reply {
    /// RCODE, up to 12 bits: the low four go in the header, the rest in OPT.
    pub(crate) rcode: u16,
    pub(crate) aa: bool,
    /// The question echoed: its name is the first `qname_len` octets of the
    /// stage.
    pub(crate) echo: bool,
    pub(crate) qname_len: usize,
    pub(crate) qtype: u16,
    pub(crate) qclass: u16,
    pub(crate) answers: usize,
    pub(crate) authorities: usize,
    /// Whether an OPT record is the first additional record.
    pub(crate) opt: bool,
    pub(crate) glue: usize,
    pub(crate) extra: usize,
    /// The Blocked extended error (RFC 8914 section 4.16) goes in the OPT
    /// record.
    pub(crate) blocked: bool,
    /// Octets of the stage in use.
    pub(crate) staged: usize,
    /// How much a QTYPE ANY query gets.
    pub(crate) any: AnyAnswer,
}

/// How much a positive answer to QTYPE ANY holds (RFC 8482 section 4.1).
#[derive(Clone, Copy, Debug)]
pub(crate) enum AnyAnswer {
    /// Every RRset of the name: over TCP (RFC 8482 section 4.4).
    All,
    /// One RRset of the name: over UDP, as BIND's `minimal-any` answers. It
    /// is the first held, or the one of this TYPE.
    One(Option<u16>),
}

impl AnyAnswer {
    /// The answer to ANY a query on `on` gets.
    pub(crate) const fn on(on: Transport) -> Self {
        match on {
            Transport::Udp => Self::One(None),
            Transport::Tcp => Self::All,
        }
    }
}

impl Reply {
    /// A reply with no question and no records yet, with OPT when the
    /// query had one.
    pub(crate) const fn empty(opt: bool) -> Self {
        Self {
            rcode: NOERROR,
            aa: false,
            echo: false,
            qname_len: 0,
            qtype: 0,
            qclass: 0,
            answers: 0,
            authorities: 0,
            opt,
            glue: 0,
            extra: 0,
            blocked: false,
            staged: 0,
            any: AnyAnswer::All,
        }
    }

    /// The records in the sections arena.
    pub(crate) const fn records(&self) -> usize {
        self.answers + self.authorities + self.additional()
    }

    /// The additional records, OPT included.
    pub(crate) const fn additional(&self) -> usize {
        let opt = if self.opt { 1 } else { 0 };
        opt + self.glue + self.extra
    }
}

/// Octets of a record with every name in line: owner, TYPE, CLASS, TTL,
/// RDLENGTH and RDATA (RFC 1035 section 4.1.3). The sums saturate: a size
/// at `usize::MAX` is larger than any channel, so it compares as too large.
const fn record_size(r: &Record) -> usize {
    r.name
        .wire
        .len()
        .saturating_add(10)
        .saturating_add(r.data.len())
}

/// The size the requestor can take over UDP (`udpResponseLimit`): 512, or
/// the payload size the query's OPT offers, at least 512 and at most a
/// datagram's (RFC 1035 section 4.2.1, RFC 6891 section 6.2.3).
pub(crate) fn asked(query: &Query) -> usize {
    match query.opt {
        None => 512,
        Some(opt) => {
            let offered = opt.payload as usize;
            if offered < 512 {
                512
            } else if offered > UDP_MAX {
                UDP_MAX
            } else {
                offered
            }
        }
    }
}

/// The channel limit (`responderLimit`): over TCP, a frame's; over UDP,
/// the size the requestor can take, and no more than the server's own
/// largest payload `own` nor its cap on replies to clients without a
/// cookie `nocookie` (each at least 512): the requestor's size may be more
/// than the path carries (RFC 6891 section 6.2.3: "Note that path MTU,
/// with or without fragmentation, could be smaller than this"), the
/// server keeps no cookies (RFC 7873), and a longer reply is truncated
/// (RFC 1035 section 4.1.1: TC "specifies that this message was truncated
/// due to length greater than that permitted on the transmission
/// channel").
pub(crate) fn limit(on: Transport, query: &Query, own: u16, nocookie: u16) -> usize {
    match on {
        Transport::Tcp => TCP_LIMIT,
        Transport::Udp => {
            let requestor = asked(query);
            let server = if own < 512 { 512 } else { own as usize };
            let cap = if nocookie < 512 {
                512
            } else {
                nocookie as usize
            };
            let offered = if server < requestor {
                server
            } else {
                requestor
            };
            if cap < offered { cap } else { offered }
        }
    }
}

/// Octets of an OPT record with no options (RFC 6891 section 6.1.2).
const EMPTY_OPT: usize = 11;

/// The OPT record's option: Extended DNS Error, INFO-CODE 15, Blocked,
/// with no EXTRA-TEXT (RFC 8914 sections 2 and 4.16).
const EDE_BLOCKED: [u8; 6] = [0, 15, 0, 2, 0, 15];

impl<M: Memory> Server<M> {
    /// Appends `x[from..from + len]` to the stage; where it starts.
    pub(crate) fn stage(
        &mut self,
        reply: &mut Reply,
        x: &[u8],
        from: usize,
        len: usize,
    ) -> Option<usize> {
        let at = reply.staged;
        let out = self.arenas.stage.as_mut();
        if !names::copy(x, from, len, out, at) {
            return None;
        }
        reply.staged = at + len;
        Some(at)
    }

    /// Appends the octets `x[from..from + len]` of the octets arena to the
    /// stage.
    pub(crate) fn stage_octets(
        &mut self,
        reply: &mut Reply,
        from: usize,
        len: usize,
    ) -> Option<usize> {
        let at = reply.staged;
        let x = self.arenas.octets.as_ref();
        let out = self.arenas.stage.as_mut();
        if !names::copy(x, from, len, out, at) {
            return None;
        }
        reply.staged = at + len;
        Some(at)
    }

    /// Appends `x[from..from + len]`, a slice of the stage itself, to the
    /// stage.
    pub(crate) fn stage_again(
        &mut self,
        reply: &mut Reply,
        from: usize,
        len: usize,
    ) -> Option<usize> {
        let at = reply.staged;
        let out = self.arenas.stage.as_mut();
        if (from > at) | (len > at - from) | (at > out.len()) | (len > out.len() - at) {
            return None;
        }
        let mut i = 0;
        while i < len {
            out[at + i] = out[from + i];
            i += 1;
        }
        reply.staged = at + len;
        Some(at)
    }

    /// Puts `record` at row `n` of the sections arena.
    pub(crate) fn put(&mut self, n: usize, record: Record) -> bool {
        let rows = self.arenas.sections.as_mut();
        if n >= rows.len() {
            return false;
        }
        rows[n] = record;
        true
    }

    /// Row `n` of the sections arena.
    pub(crate) fn row(&self, n: usize) -> Record {
        let rows = self.arenas.sections.as_ref();
        if n < rows.len() {
            rows[n]
        } else {
            Record::EMPTY
        }
    }

    /// The header flags of the reply (RFC 1035 section 4.1.1): QR, the
    /// query's OPCODE and RD, AA, TC, CD copied (RFC 4035 section 3.2.2),
    /// RA, Z and AD clear, and the RCODE's low four bits.
    fn flags(query: &Query, reply: &Reply, tc: bool) -> u16 {
        let mut flags =
            0x8000 | (query.flags & 0x7800) | (query.flags & 0x0100) | (query.flags & 0x0010);
        if reply.aa {
            flags |= 0x0400;
        }
        if tc {
            flags |= 0x0200;
        }
        flags | (reply.rcode & 0xf)
    }

    /// Stages the OPT record (RFC 6891 section 6.1.2): owner the root, the
    /// offered payload size, the RCODE's upper eight bits, VERSION 0, the
    /// query's DO bit (RFC 3225 section 3), and the Blocked error when set.
    fn stage_opt(&mut self, query: &Query, reply: &mut Reply) -> Option<Record> {
        let Some(root) = self.stage(reply, &[0], 0, 1) else {
            return None;
        };
        let data = if reply.blocked {
            match self.stage(reply, &EDE_BLOCKED, 0, EDE_BLOCKED.len()) {
                Some(at) => at,
                None => return None,
            }
        } else {
            reply.staged
        };
        let len = if reply.blocked { EDE_BLOCKED.len() } else { 0 };
        let dnssec_ok = match query.opt {
            None => false,
            Some(opt) => opt.dnssec_ok(),
        };
        let mut ttl = ((reply.rcode as u32) >> 4) << 24;
        if dnssec_ok {
            ttl |= 0x8000;
        }
        Some(Record {
            name: ProtoName {
                wire: Span {
                    start: root,
                    end: root + 1,
                },
            },
            kind: 41,
            class: self.config.udp_payload,
            ttl,
            data: Span {
                start: data,
                end: data + len,
            },
        })
    }

    /// The most octets the reply may have: the channel's limit, or for a
    /// truncated reply its header, question and an OPT record with no
    /// options. A truncated reply loses its Blocked error here and then has
    /// no room, so TC is set whatever its size (RFC 8914 section 3:
    /// "Implementations SHOULD set the truncation bit when dropping EDE
    /// options").
    fn room(&self, query: &Query, reply: &mut Reply, on: Transport, truncate: Truncate) -> usize {
        match truncate {
            Truncate::AsNeeded => limit(
                on,
                query,
                self.config.udp_payload,
                self.config.udp_reply_bytes,
            ),
            Truncate::Always => {
                if !reply.opt {
                    self.head_size(reply)
                } else if reply.blocked {
                    reply.blocked = false;
                    0
                } else {
                    self.head_size(reply) + EMPTY_OPT
                }
            }
        }
    }

    /// Finishes the reply: the OPT record, the size against the channel, and
    /// the encoding into `out`.
    pub(crate) fn finish(
        &mut self,
        query: &Query,
        mut reply: Reply,
        on: Transport,
        truncate: Truncate,
        out: &mut [u8],
    ) -> Outcome {
        let room = self.room(query, &mut reply, on, truncate);
        if reply.opt {
            let base = reply.answers + reply.authorities;
            let Some(opt) = self.stage_opt(query, &mut reply) else {
                return Outcome::Dropped;
            };
            if !self.put(base, opt) {
                return Outcome::Dropped;
            }
        }
        let head = self.head_size(&reply);
        let full = head.saturating_add(self.section_size(&reply, 0, reply.records()));
        if full <= room {
            return self.emit(query, &reply, false, reply.records(), full, out);
        }
        let required = reply.records() - reply.extra;
        let part = head.saturating_add(self.section_size(&reply, 0, required));
        if part <= room {
            return self.emit(query, &reply, false, required, part, out);
        }
        self.emit_truncated(query, &reply, out)
    }

    /// Octets of the header and the question.
    fn head_size(&self, reply: &Reply) -> usize {
        if reply.echo {
            12 + reply.qname_len + 4
        } else {
            12
        }
    }

    /// Octets of the records in rows `from` to `to`, saturating at
    /// `usize::MAX` (rows that share one staged owner, like a wildcard's,
    /// can sum to more than the stage holds).
    fn section_size(&self, reply: &Reply, from: usize, to: usize) -> usize {
        let _ = reply;
        let mut size: usize = 0;
        let mut n = from;
        while n < to {
            size = size.saturating_add(record_size(&self.row(n)));
            n += 1;
        }
        size
    }

    /// The reply with TC set and only the header, the question and the OPT
    /// record (RFC 6891 section 7: "The minimal response MUST be the DNS
    /// header, question section, and an OPT record").
    fn emit_truncated(&mut self, query: &Query, reply: &Reply, out: &mut [u8]) -> Outcome {
        let opt_row = reply.answers + reply.authorities;
        let opt = self.row(opt_row);
        if !self.put(0, opt) {
            return Outcome::Dropped;
        }
        let minimal = Reply {
            answers: 0,
            authorities: 0,
            glue: 0,
            extra: 0,
            ..*reply
        };
        let count = minimal.records();
        let size = self
            .head_size(&minimal)
            .saturating_add(self.section_size(&minimal, 0, count));
        self.emit(query, &minimal, true, count, size, out)
    }

    /// Encodes the header, the question and the first `count` records of
    /// `reply` (rows past the answers and authority records are
    /// additional) into `out`: `size` octets.
    fn emit(
        &mut self,
        query: &Query,
        reply: &Reply,
        tc: bool,
        count: usize,
        size: usize,
        out: &mut [u8],
    ) -> Outcome {
        let question = [Question {
            name: ProtoName {
                wire: Span {
                    start: 0,
                    end: reply.qname_len,
                },
            },
            kind: reply.qtype,
            class: reply.qclass,
        }];
        let questions: &[Question] = if reply.echo {
            &question
        } else {
            &question[..0]
        };
        let an = reply.answers;
        let ns = reply.authorities;
        let stage = self.arenas.stage.as_ref();
        let rows = self.arenas.sections.as_ref();
        if (count > rows.len()) | (reply.staged > stage.len()) | (an + ns > count) {
            return Outcome::Dropped;
        }
        let msg = ProtoMessage {
            id: query.id,
            flags: Self::flags(query, reply, tc),
            questions,
            answers: &rows[..an],
            authorities: &rows[an..an + ns],
            additionals: &rows[an + ns..count],
        };
        let Ok(mut writer) = msg.emitter(&stage[..reply.staged], &mut self.scratch) else {
            return Outcome::Dropped;
        };
        let (length, done) = writer.emit(out);
        if done {
            Outcome::Reply { length }
        } else {
            Outcome::NoRoom { length: size }
        }
    }
}

#[cfg(test)]
mod size_tests {
    use super::*;

    fn record(owner: Span, data: Span) -> Record {
        Record {
            name: ProtoName { wire: owner },
            kind: 1,
            class: 1,
            ttl: 0,
            data,
        }
    }

    /// A record's size is its owner, ten octets and its RDATA; sizes too
    /// large for a usize saturate, so they compare as larger than any
    /// channel and never wrap.
    #[test]
    fn record_sizes_add_up_and_saturate() {
        let small = record(Span { start: 0, end: 5 }, Span { start: 5, end: 9 });
        assert_eq!(record_size(&small), 5 + 10 + 4);
        let huge = record(
            Span {
                start: 0,
                end: usize::MAX - 4,
            },
            Span {
                start: 0,
                end: usize::MAX,
            },
        );
        assert_eq!(record_size(&huge), usize::MAX);
    }
}
