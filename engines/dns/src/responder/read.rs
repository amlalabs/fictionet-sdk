//! Reading a query with the codec's reader (`ReadMessage`), the way the
//! codec's whole-message theorem runs it: `run` over what is left, then
//! `next`, until it gives the last event, an error, or nothing more (then
//! `end`), for at most two turns more than the message has octets.
//!
//! What the server keeps of a query: its header, its first question and
//! how many there were, and its first OPT record and how many there were.
//! For a query the reader refused, the same, as far as the reader got,
//! and whether it carried OPT (`opt_present`, the spec's `optScan`).

use super::names;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Fed, Parse, Source};
use fictionet_proto_dns::dns_message::{Event, Message as ProtoMessage, Section};

/// The first question of a query: where its name is in the query (it may
/// hold compression pointers), its QTYPE and QCLASS.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Asked {
    pub(crate) name: Span,
    pub(crate) kind: u16,
    pub(crate) class: u16,
}

/// The first OPT record of a query (RFC 6891 section 6.1.2): the payload
/// size in its CLASS, its TTL (extended RCODE, VERSION, DO and Z), and
/// where its options are.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Opt {
    pub(crate) payload: u16,
    pub(crate) ttl: u32,
}

impl Opt {
    /// RFC 6891 section 6.1.3: VERSION.
    pub(crate) fn version(&self) -> u32 {
        (self.ttl >> 16) & 0xff
    }

    /// RFC 3225 section 3: the DO bit.
    pub(crate) fn dnssec_ok(&self) -> bool {
        (self.ttl >> 15) & 1 == 1
    }
}

/// What the reader found in a query.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Query {
    /// The reader took the whole message with no error (the codec's
    /// `accepts_iff`: the message decodes).
    pub(crate) whole: bool,
    pub(crate) id: u16,
    pub(crate) flags: u16,
    /// QDCOUNT from the header.
    pub(crate) qdcount: u16,
    /// The questions the reader gave, and the first.
    pub(crate) questions: usize,
    pub(crate) first: Option<Asked>,
    /// The OPT records the reader gave, and the first.
    pub(crate) opts: usize,
    pub(crate) opt: Option<Opt>,
    /// The reader saw OPT, read or refused (`opt_present`).
    pub(crate) opt_present: bool,
}

impl Query {
    /// OPCODE (RFC 1035 section 4.1.1).
    pub(crate) fn opcode(&self) -> u16 {
        (self.flags >> 11) & 0xf
    }
}

/// The two octets at `at` as a big-endian number.
fn be16(x: &[u8], at: usize) -> u16 {
    ((names::octet(x, at) as u16) << 8) | (names::octet(x, at + 1) as u16)
}

/// The query before any event: the header read from the octets.
fn start(q: &[u8]) -> Query {
    Query {
        whole: false,
        id: be16(q, 0),
        flags: be16(q, 2),
        qdcount: be16(q, 4),
        questions: 0,
        first: None,
        opts: 0,
        opt: None,
        opt_present: false,
    }
}

/// Keeps what the server needs of one event.
fn take(query: &mut Query, event: Event) {
    match event {
        Event::Header(_) => {}
        Event::Question(asked) => {
            if query.questions == 0 {
                query.first = Some(Asked {
                    name: asked.name.wire,
                    kind: asked.kind,
                    class: asked.class,
                });
            }
            query.questions += 1;
        }
        Event::Record(section, record) => {
            if matches!(section, Section::Additional) & (record.kind == 41) {
                if query.opts == 0 {
                    query.opt = Some(Opt {
                        payload: record.class,
                        ttl: record.ttl,
                    });
                }
                query.opts += 1;
            }
        }
    }
}

/// How one turn of the reader ended.
enum Turn {
    More,
    Last,
    Failed,
}

/// Reads the query `q` (at least 12 octets).
pub(crate) fn read(q: &[u8]) -> Query {
    let mut reader = ProtoMessage::parser();
    let mut query = start(q);
    let mut pos = 0usize;
    let mut events = 0usize;
    let mut ended = Turn::More;
    let turns = q.len() + 2;
    let mut turn = 0usize;
    while turn < turns {
        if !matches!(ended, Turn::More) {
            break;
        }
        let rest = if pos <= q.len() {
            &q[pos..]
        } else {
            &q[q.len()..]
        };
        let n = reader.run(rest);
        pos = pos.saturating_add(n);
        ended = match reader.next() {
            Some(Ok(Fed::More(event))) => {
                take(&mut query, event);
                events += 1;
                Turn::More
            }
            Some(Ok(Fed::Last(event))) => {
                take(&mut query, event);
                events += 1;
                Turn::Last
            }
            Some(Err(_)) => Turn::Failed,
            None => match reader.end() {
                Ok(()) => Turn::Last,
                Err(_) => Turn::Failed,
            },
        };
        turn += 1;
    }
    let complete = matches!(ended, Turn::Last) & (pos == q.len()) & (events > 0);
    query.whole = complete;
    query.opt_present = reader.opt_present();
    query
}

/// Writes the name at `at` in the message `m`, which may end in a
/// compression pointer to an earlier position (RFC 1035 section 4.1.4),
/// with every label in line to `out[to..]`; its length, or `None` when it
/// is not a valid name or does not fit.
pub(crate) fn expand(m: &[u8], at: usize, out: &mut [u8], to: usize) -> Option<usize> {
    let mut here = at;
    let mut len = 0usize;
    let mut hops = 0usize;
    while hops < m.len() + 1 {
        let tag = names::octet(m, here);
        if tag >= 0xc0 {
            let target = (((tag & 0x3f) as usize) << 8) | names::octet(m, here + 1) as usize;
            if target >= here {
                return None;
            }
            here = target;
        } else if tag > 63 {
            return None;
        } else {
            let size = tag as usize + 1;
            if len + size > names::NAME_MAX {
                return None;
            }
            if !names::copy(m, here, size, out, to + len) {
                return None;
            }
            len += size;
            if tag == 0 {
                return Some(len);
            }
            here += size;
        }
        hops += 1;
    }
    None
}
