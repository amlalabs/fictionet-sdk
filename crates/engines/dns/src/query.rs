//! The octets of a query (RFC 1035 section 4.1): the header with the ID and
//! RD set (RFC 1035 section 4.1.1), the one question, and an OPT record
//! when EDNS is on (RFC 6891 section 6.1.2), written by the codec's encoder
//! (`Message::emitter`).
//!
//! A query carries one question of at most 255 octets and at most one OPT
//! record of 11 octets, so it is at most 282 octets: within the 512 octets
//! a UDP message without EDNS may have (RFC 1035 section 4.2.1).

use crate::Question;
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_proto_dns::dns_message::{
    Message as ProtoMessage, Name as ProtoName, Question as ProtoQuestion, Record, Scratch,
};

/// Header flags of a standard query: RD (RFC 1035 section 4.1.1).
const FLAGS_RD: u16 = 0x0100;

/// The OPT record's TYPE (RFC 6891 section 6.1.1).
const OPT: u16 = 41;

/// The payload size the OPT record offers: `opt`, or 512 when there is no
/// OPT record (then the record is not written).
fn offered(opt: Option<u16>) -> u16 {
    match opt {
        Some(size) => size,
        None => 512,
    }
}

/// How many OPT records the query carries.
fn opt_count(opt: Option<u16>) -> usize {
    match opt {
        Some(_) => 1,
        None => 0,
    }
}

/// Writes the query `id` for `question`, with an OPT record offering
/// `opt` octets when it is `Some`, into `out`; its length, or `None` when
/// the name is not a valid uncompressed name (`Name::valid`) or `out` is
/// too small. The OPT record's owner is the name's last octet, the root.
pub fn query_wire(
    id: u16,
    question: &Question,
    opt: Option<u16>,
    scratch: &mut Scratch,
    out: &mut [u8],
) -> Option<usize> {
    if !question.name.valid() {
        return None;
    }
    let qbytes = question.name.bytes();
    let qlen = qbytes.len();
    let questions = [ProtoQuestion {
        name: ProtoName {
            wire: Span {
                start: 0,
                end: qlen,
            },
        },
        kind: question.qtype,
        class: question.qclass,
    }];
    let records = [Record {
        name: ProtoName {
            wire: Span {
                start: qlen - 1,
                end: qlen,
            },
        },
        kind: OPT,
        class: offered(opt),
        ttl: 0,
        data: Span::EMPTY,
    }];
    let count = opt_count(opt);
    let msg = ProtoMessage {
        id,
        flags: FLAGS_RD,
        questions: &questions,
        answers: &records[..0],
        authorities: &records[..0],
        additionals: &records[..count],
    };
    let Ok(mut writer) = msg.emitter(qbytes, scratch) else {
        return None;
    };
    let (length, done) = writer.emit(out);
    if done { Some(length) } else { None }
}
