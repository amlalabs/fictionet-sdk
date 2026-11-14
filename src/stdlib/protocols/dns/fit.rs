//! Writing a reply within the size a requestor can take, as real servers
//! truncate: whole RRsets, the data a reply needs first, and TC only when
//! that data does not fit.
//!
//! hickory's own [`Message::truncate`] keeps only the question and the OPT
//! record. That is legal, but it is not what real servers send, and an
//! agent that compares the two can tell.

use super::op::{Edns, Header, HeaderCounts, Message};
use super::request::Request;
use super::rr::{DNSClass, Name, RData, Record, RecordType};
use super::serialize::binary::{BinEncodable, BinEncoder};
use super::{ProtoError, dnssec::rdata::DNSSECRData};
use fictionet::stdlib::network::Transport;

/// A reply to write with [`fit`].
#[derive(Clone, Debug, PartialEq)]
pub struct Response {
    /// The reply.
    pub message: Message,
    /// How many RRsets at the start of the additional section the reply
    /// needs, such as the glue a referral cannot be followed without
    /// (RFC 9471 §3.1). The rest of the additional section is optional.
    pub required_additional: usize,
}

/// The most octets a reply may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Limit {
    /// UDP to a requestor without EDNS: 512 octets (RFC 1035 §4.2.1).
    Udp512,
    /// UDP to a requestor with EDNS: this many octets, and never fewer
    /// than 512 (RFC 6891 §6.2.5).
    UdpEdns(u16),
    /// A stream: 65535 octets, the most its length prefix can say
    /// (RFC 1035 §4.2.2).
    Stream,
}

impl Limit {
    /// The limit for a reply to `request` from a server whose own UDP
    /// payload size is `server_payload`: the smaller of the two sizes, and
    /// at least 512 (RFC 6891 §6.2.5).
    pub fn for_request(request: &Request, server_payload: u16) -> Limit {
        match (request.transport, request.edns) {
            (Transport::Tcp, _) => Limit::Stream,
            (Transport::Udp, None) => Limit::Udp512,
            (Transport::Udp, Some(edns)) => {
                Limit::UdpEdns(edns.payload.max(512).min(server_payload))
            }
        }
    }

    /// The limit in octets.
    pub fn octets(self) -> usize {
        match self {
            Limit::Udp512 => 512,
            Limit::UdpEdns(payload) => usize::from(payload.max(512)),
            Limit::Stream => usize::from(u16::MAX),
        }
    }
}

/// A reply written by [`fit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fitted {
    /// The message, at most [`Limit::octets`] long.
    pub bytes: Vec<u8>,
    /// Whether data the reply needs was left out, so TC is set.
    pub truncated: bool,
}

/// Writes `response` within `limit`, in this order:
///
/// 1. The header, the questions, and room for the OPT record, which is
///    always kept (RFC 6891 §7). If the OPT's options leave no room for
///    the questions, they are dropped and the reply is truncated.
/// 2. The answer and authority sections, one whole RRset at a time, each
///    with the RRSIGs that cover it, then the first
///    [`required_additional`](Response::required_additional) RRsets of the
///    additional section. At the first of these that does not fit, the
///    reply stops and TC is set (RFC 2181 §9).
/// 3. The rest of the additional section, in order, while each RRset
///    fits. The first that does not ends the section without TC
///    (RFC 2181 §9), so every section is written up to some RRset and
///    nothing after it.
/// 4. The OPT record, then the message's TSIG record, which is last
///    (RFC 8945 §5.1) and has its room kept from the start.
///
/// The records of an RRset are written together where the RRset first
/// appears in its section, so an RRset whose records are spread through a
/// section comes out in one piece. TC is also set when the message already
/// has it. Fails only when hickory cannot write a record at all, whatever
/// the room.
pub fn fit(response: &Response, limit: Limit) -> Result<Fitted, ProtoError> {
    let message = &response.message;
    let full_opt = message
        .edns
        .as_ref()
        .map(|edns| opt_record(message, edns, true));
    let bare_opt = message
        .edns
        .as_ref()
        .map(|edns| opt_record(message, edns, false));
    let full_room = full_opt.as_ref().map_or(Ok(0), encoded_len)?;
    let bare_room = bare_opt.as_ref().map_or(Ok(0), encoded_len)?;
    let mut truncated = false;
    // A TSIG record goes last, after the OPT (RFC 8945 §5.1), so the rest
    // is fitted to the room it leaves. One that leaves no room for the
    // header and an empty OPT is left out, and the reply is truncated.
    let mut signature = message.signature();
    let mut signature_room = signature.map_or(Ok(0), encoded_len)?;
    if HEADER_LEN + bare_room + signature_room > limit.octets() {
        (signature, signature_room, truncated) = (None, 0, true);
    }
    let octets = limit.octets() - signature_room;

    let mut bytes = Vec::new();
    let mut encoder = BinEncoder::new(&mut bytes);
    let mut counts = HeaderCounts::default();

    // Every limit is at least 512 octets, which holds a header and an
    // empty OPT, and a signature leaves room for both, so these
    // subtractions never wrap.
    encoder.set_max_size(max_size(octets - bare_room));
    let place = encoder.place::<Header>()?;
    for query in &message.queries {
        if !write(&mut encoder, &[query])? {
            truncated = true;
            break;
        }
        counts.queries += 1;
    }
    let opt = if truncated || encoder.offset() + full_room > octets {
        truncated = true;
        bare_opt
    } else {
        encoder.set_max_size(max_size(octets - full_room));
        full_opt
    };

    let additional = rrsets(&message.additionals);
    let required = additional.len().min(response.required_additional);
    let sections = [
        (rrsets(&message.answers), &mut counts.answers),
        (rrsets(&message.authorities), &mut counts.authorities),
        (additional[..required].to_vec(), &mut counts.additionals),
    ];
    'required: for (sets, count) in sections {
        for set in sets {
            if truncated || !write(&mut encoder, &set)? {
                truncated = true;
                break 'required;
            }
            *count += records(set.len());
        }
    }
    if !truncated {
        for set in &additional[required..] {
            if !write(&mut encoder, set)? {
                break;
            }
            counts.additionals += records(set.len());
        }
    }

    if let Some(opt) = &opt {
        encoder.set_max_size(max_size(octets));
        opt.emit(&mut encoder)?;
        counts.additionals += 1;
    }
    if let Some(signature) = signature {
        encoder.set_max_size(max_size(limit.octets()));
        signature.emit(&mut encoder)?;
        counts.additionals += 1;
    }
    let mut metadata = message.metadata;
    metadata.truncation |= truncated;
    place.replace(&mut encoder, Header { metadata, counts })?;
    Ok(Fitted { bytes, truncated })
}

/// The length of a DNS header (RFC 1035 §4.1.1).
const HEADER_LEN: usize = 12;

/// The OPT record for `edns`, carrying the high bits of the message's
/// RCODE (RFC 6891 §6.1.3), with its options or without them.
fn opt_record(message: &Message, edns: &Edns, options: bool) -> Record {
    let mut edns = edns.clone();
    edns.set_rcode_high(message.metadata.response_code.high());
    if !options {
        edns.options_mut().as_mut().clear();
    }
    Record::from(&edns)
}

/// The length of `record` written on its own. An OPT record's owner is the
/// root, which is never compressed, so its length is the same anywhere. A
/// TSIG record's names may be compressed in the message, so it takes at
/// most this much there.
fn encoded_len(record: &impl BinEncodable) -> Result<usize, ProtoError> {
    let mut bytes = Vec::new();
    record.emit(&mut BinEncoder::new(&mut bytes))?;
    Ok(bytes.len())
}

/// `octets` as hickory's encoder limit. Every limit is at most 65535.
fn max_size(octets: usize) -> u16 {
    u16::try_from(octets).expect("a DNS message limit fits in 16 bits")
}

/// A record count for the header. A message holds at most 65535 octets
/// and every record takes at least 11, so the count fits.
fn records(count: usize) -> u16 {
    u16::try_from(count).expect("a written section fits in a header count")
}

/// Writes `items` whole, or nothing if they do not all fit within the
/// encoder's limit. Returns whether they were written.
fn write<T: BinEncodable>(encoder: &mut BinEncoder<'_>, items: &[&T]) -> Result<bool, ProtoError> {
    let mark = encoder.offset();
    for item in items {
        match item.emit(encoder) {
            Ok(()) => {}
            Err(ProtoError::MaxBufferSizeExceeded(_)) => {
                encoder.set_offset(mark);
                encoder.trim();
                return Ok(false);
            }
            Err(error) => return Err(error),
        }
    }
    Ok(true)
}

/// The records of one section grouped into RRsets in order of first
/// appearance: records with the same owner, class, and type, and the
/// RRSIGs with that owner and class that cover the type (RFC 4034 §3).
fn rrsets(records: &[Record]) -> Vec<Vec<&Record>> {
    /// What makes records one RRset: owner, class, and type (RFC 2181 §5).
    type Key<'a> = (&'a Name, DNSClass, RecordType);
    let mut sets: Vec<(Key<'_>, Vec<&Record>)> = Vec::new();
    for record in records {
        let kind = match &record.data {
            RData::DNSSEC(DNSSECRData::RRSIG(rrsig)) => rrsig.input().type_covered,
            _ => record.record_type(),
        };
        let key = (&record.name, record.dns_class, kind);
        match sets.iter_mut().find(|(other, _)| *other == key) {
            Some((_, set)) => set.push(record),
            None => sets.push((key, vec![record])),
        }
    }
    sets.into_iter().map(|(_, set)| set).collect()
}

