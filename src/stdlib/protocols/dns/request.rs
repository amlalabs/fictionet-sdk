//! A DNS query as a server receives it, checked in one fixed order.
//!
//! [`Request::parse`] turns the bytes of one query into exactly one of
//! three outcomes: a [`Request`] to answer, a [`Reject`](Parsed::Reject)
//! reply to send as it is, or [`Silent`](Parsed::Silent) for bytes that
//! get no reply at all. A server that wants to bend one rule, such as
//! answering EDNS versions above 0 instead of sending BADVERS
//! (RFC 6891 §6.1.3), wraps `parse` and changes the outcome.

use super::op::{
    DEFAULT_MAX_PAYLOAD_LEN, Edns, Header, Message, MessageType, Metadata, OpCode, Query,
    ResponseCode,
};
use super::rr::rdata::opt::EdnsCode;
use super::rr::rdata::tsig::TsigError;
use super::rr::rdata::{NULL, TSIG};
use super::rr::{DNSClass, Name, RData, Record, RecordType};
use super::serialize::binary::{BinDecodable, BinDecoder, DecodeError};
use fictionet::stdlib::network::Transport;

/// A query that passed every check of [`Request::parse`]: a QUERY with
/// one question a server can answer.
#[derive(Clone, Debug, PartialEq)]
pub struct Request {
    /// The message as parsed: its header, question, EDNS and signature,
    /// without the answer, authority and additional records, which a query
    /// does not use.
    pub message: Message,
    /// The one question.
    pub question: Query,
    /// The question's octets as received, which a reply echoes byte for
    /// byte so the name keeps the sender's case (RFC 4343 §4.1).
    pub question_bytes: Vec<u8>,
    /// How the query arrived.
    pub transport: Transport,
    /// The query's EDNS, if it had an OPT record.
    pub edns: Option<EdnsIn>,
    /// Recursion desired (RFC 1035 §4.1.1).
    pub rd: bool,
    /// Checking disabled (RFC 4035 §3.2.2).
    pub cd: bool,
    /// Authentic data, which in a query asks for the AD bit in the reply
    /// (RFC 6840 §5.7).
    pub ad: bool,
}

/// What a query's OPT record asked for (RFC 6891 §6.1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdnsIn {
    /// The largest UDP reply the requestor can take, at least 512.
    pub payload: u16,
    /// The EDNS version, always 0 in a request, since `parse` rejects any
    /// other.
    pub version: u8,
    /// DNSSEC OK: the requestor wants DNSSEC records (RFC 3225).
    pub dnssec_ok: bool,
    /// The query carried an NSID option, which asks for the server's
    /// identifier (RFC 5001 §2.1).
    pub nsid: bool,
}

/// The outcome of [`Request::parse`].
#[derive(Clone, Debug, PartialEq)]
pub enum Parsed {
    /// A query to answer.
    Request(Request),
    /// A query refused with this reply.
    Reject(Message),
    /// Bytes that get no reply: too short for a header, or a response.
    Silent,
}

/// The length of a DNS header (RFC 1035 §4.1.1).
const HEADER: usize = 12;

impl Request {
    /// Checks one query in this order, and stops at the first that fails:
    ///
    /// 1. Fewer than 12 octets, or QR set: [`Silent`](Parsed::Silent).
    /// 2. A message that does not parse: FORMERR, with an OPT record when
    ///    the fault is in the query's OPT record (RFC 6891 §7). A record
    ///    of a type whose RDATA hickory reads by stricter rules, or with
    ///    empty RDATA, is carried as octets (RFC 3597 §4), so only a
    ///    message whose records do not read even as octets fails here, and
    ///    so does a TSIG record that is not the last record of the
    ///    additional section, or is one of several (RFC 8945 §5.1), or does
    ///    not read; that FORMERR carries an OPT record when the query has
    ///    one (RFC 6891 §7).
    /// 3. More than one OPT record: FORMERR with an OPT (RFC 6891 §6.1.1).
    /// 4. An EDNS version above 0: BADVERS with an OPT of version 0
    ///    (RFC 6891 §6.1.3).
    /// 5. A TSIG record: NOTAUTH with a TSIG record of error BADKEY, since
    ///    a server here holds no keys (RFC 8945 §5.2.1).
    /// 6. An opcode other than QUERY: NOTIMP.
    /// 7. A question count other than 1: FORMERR (RFC 9619).
    /// 8. QTYPE OPT, TSIG, or TKEY, meta-types that only appear as records
    ///    of the one message they travel in, never as data to ask for:
    ///    FORMERR (RFC 6891 §6.1.1, RFC 6895 §3.1).
    /// 9. AXFR over UDP, which it is not defined for: FORMERR
    ///    (RFC 5936 §4.2). IXFR is defined over UDP as well as TCP
    ///    (RFC 1995 §2), so the server's transfer policy answers it.
    /// 10. QTYPE MAILA or MAILB: NOTIMP (RFC 1035 §3.2.3).
    ///
    /// A rejection copies the query's ID, opcode, RD, and CD. It echoes
    /// the question when the query is a QUERY with one question, and it
    /// carries an OPT record of version 0 when the query had a readable
    /// one, with the query's DO bit (RFC 3225 §3). A server may change its
    /// OPT before sending, such as to set its own payload size.
    pub fn parse(bytes: &[u8], transport: Transport) -> Parsed {
        if bytes.len() < HEADER || bytes[2] & 0x80 != 0 {
            return Parsed::Silent;
        }
        let read = Message::from_vec(bytes)
            .ok()
            .filter(|_| layouts_hold(bytes));
        let message = match read.ok_or_else(|| opaque(bytes)) {
            Ok(message) | Err(Ok(message)) => message,
            Err(Err(Fault { in_opt })) => return Parsed::Reject(unparsed(bytes, in_opt)),
        };
        let metadata = message.metadata;
        let one_question = metadata.op_code == OpCode::Query && message.queries.len() == 1;
        let reply = |code| {
            let edns = message.edns.as_ref().map(|edns| edns.flags().dnssec_ok);
            let question = one_question.then(|| message.queries[0].clone());
            rejection(&metadata, code, question, edns)
        };
        let reject = |code| Parsed::Reject(reply(code));

        if message.edns.as_ref().is_some_and(|edns| edns.version() > 0) {
            return reject(ResponseCode::BADVERS);
        }
        if let Some(tsig) = message.signature() {
            return Parsed::Reject(bad_key(reply(ResponseCode::NotAuth), tsig));
        }
        if metadata.op_code != OpCode::Query {
            return reject(ResponseCode::NotImp);
        }
        if message.queries.len() != 1 {
            return reject(ResponseCode::FormErr);
        }
        let question = message.queries[0].clone();
        match question.query_type() {
            kind if matches!(kind, RecordType::OPT | RecordType::TSIG)
                || u16::from(kind) == TKEY =>
            {
                return reject(ResponseCode::FormErr);
            }
            RecordType::AXFR if transport == Transport::Udp => {
                return reject(ResponseCode::FormErr);
            }
            kind if matches!(u16::from(kind), MAILB | MAILA) => {
                return reject(ResponseCode::NotImp);
            }
            _ => {}
        }

        let edns = message.edns.as_ref().map(|edns| EdnsIn {
            payload: edns.max_payload(),
            version: edns.version(),
            dnssec_ok: edns.flags().dnssec_ok,
            nsid: edns.option(EdnsCode::NSID).is_some(),
        });
        // A query's answer, authority and additional records are not kept:
        // nothing answers from them, and each two-octet compression pointer
        // among them stands for a name of up to 255 octets, so a query of
        // 64 KiB of them would keep 2 MB while it is answered.
        let mut message = message;
        message.answers = Vec::new();
        message.authorities = Vec::new();
        message.additionals = Vec::new();
        Parsed::Request(Request {
            question_bytes: question_bytes(bytes).expect("a parsed message's question reads again"),
            question,
            transport,
            edns,
            rd: metadata.recursion_desired,
            cd: metadata.checking_disabled,
            ad: metadata.authentic_data,
            message,
        })
    }
}

/// Reads a whole message as [`Message::from_vec`] does, and also when it
/// holds records whose RDATA is empty. RFC 3597 §4 lets a record of any
/// type have empty RDATA (`\# 0` in a master file), but hickory takes such
/// a record only in an UPDATE message (RFC 2136 §2.5), where it reads as
/// [`RData::Update0`](super::rr::RData::Update0), and refuses any other
/// message that holds one. A resolver reads its replies with this, so a
/// zone that holds such a record can still be resolved.
///
/// Records whose RDATA a validator ignores while the rest of the message
/// stands are read with their RDATA as octets (RFC 3597 §5), where
/// hickory refuses the whole message or reads them as records to use:
/// NSEC3 records with a Hash Algorithm other than SHA-1 or a Flags bit
/// other than Opt-Out (RFC 5155 §8.1, §8.2), NSEC3PARAM records with a
/// Hash Algorithm other than SHA-1 or any Flags bit set (RFC 5155 §4.1.2,
/// §4.2), and DNSKEY records whose Protocol is not 3 (RFC 4034 §2.1.2).
/// Each keeps its place in its RRset, whose RRSIG covers it.
pub fn read_message(bytes: &[u8]) -> Result<Message, DecodeError> {
    let mut decoder = BinDecoder::new(bytes);
    let Header {
        mut metadata,
        counts,
    } = Header::read(&mut decoder)?;
    let queries = (0..counts.queries)
        .map(|_| Query::read(&mut decoder))
        .collect::<Result<Vec<_>, _>>()?;
    let answers = read_section(bytes, &mut decoder, counts.answers, false)?.records;
    let authorities = read_section(bytes, &mut decoder, counts.authorities, false)?.records;
    let Section {
        records: additionals,
        edns,
    } = read_section(bytes, &mut decoder, counts.additionals, true)?;
    if let Some(edns) = &edns {
        metadata.merge_response_code(edns.rcode_high());
    }
    let mut message = Message::new(metadata.id, metadata.message_type, metadata.op_code);
    message.metadata = metadata;
    message.queries = queries;
    message.answers = answers;
    message.authorities = authorities;
    message.additionals = additionals;
    message.edns = edns;
    Ok(message)
}

/// The records of one section of a message, and the EDNS of its OPT
/// record.
struct Section {
    records: Vec<Record>,
    edns: Option<Edns>,
}

/// Reads the `count` records of one section from `decoder`, a decoder of
/// `bytes`, as [`Message::read_records`] does under UPDATE, the one
/// opcode under which hickory reads empty RDATA. A record a validator
/// ignores is read with its RDATA as octets ([`ignored_by_validators`]).
fn read_section<'a>(
    bytes: &'a [u8],
    decoder: &mut BinDecoder<'a>,
    count: u16,
    additional: bool,
) -> Result<Section, DecodeError> {
    let mut section = Section {
        records: Vec::new(),
        edns: None,
    };
    let mut signed = false;
    for _ in 0..count {
        if signed {
            // A TSIG record is the last in the message (RFC 8945 §5.1).
            return Err(DecodeError::RecordAfterSig);
        }
        if let Some((record, past)) = ignored_by_validators(bytes, decoder) {
            *decoder = past;
            section.records.push(record);
            continue;
        }
        let (records, edns, sig) = Message::read_records(decoder, 1, additional, OpCode::Update)?;
        if edns.is_some() && section.edns.is_some() {
            return Err(DecodeError::DuplicateEdns);
        }
        section.records.extend(records);
        section.edns = section.edns.or(edns);
        signed = sig.is_some();
    }
    Ok(section)
}

/// The record `decoder`, a decoder of `bytes`, is at, with its RDATA as
/// octets (RFC 3597 §5), and a decoder past it, when the RFCs have the
/// record ignored as the rest of the message stands, which hickory would
/// refuse, with the whole message, or read as a record to use:
///
/// - an NSEC3 record with a Hash Algorithm other than SHA-1, the one
///   hickory reads, or a Flags bit set other than Opt-Out (RFC 5155 §8.1,
///   §8.2);
/// - an NSEC3PARAM record with a Hash Algorithm other than SHA-1, or any
///   Flags bit set (RFC 5155 §4.1.2, §4.2);
/// - a DNSKEY record whose Protocol field is not 3, which is no key
///   (RFC 4034 §2.1.2).
///
/// The record keeps its place in its RRset, whose RRSIG covers it
/// (RFC 4034 §3.1.8.1), and no code that reads the type's RDATA takes it.
/// The record is read as RFC 1035 §4.1.3 lays it out: its owner, TYPE,
/// CLASS, TTL, and RDLENGTH, then RDATA, which starts with the Hash
/// Algorithm and Flags (RFC 5155 §3.2, §4.2) or the Flags and Protocol
/// (RFC 4034 §2.1). `None` for any other record, or one that does not
/// fit, which hickory then reads or refuses.
fn ignored_by_validators<'a>(
    bytes: &'a [u8],
    decoder: &BinDecoder<'a>,
) -> Option<(Record, BinDecoder<'a>)> {
    let mut ahead = BinDecoder::new(bytes);
    ahead.read_slice(decoder.index()).ok()?;
    let owner = Name::read(&mut ahead).ok()?;
    let rtype = RecordType::from(ahead.read_u16().ok()?.unverified());
    let class = DNSClass::from(ahead.read_u16().ok()?.unverified());
    let ttl = ahead.read_u32().ok()?.unverified();
    let length = ahead.read_u16().ok()?.unverified();
    let rdata = ahead.read_slice(usize::from(length)).ok()?.unverified();
    let ignored = match rtype {
        RecordType::NSEC3 => match rdata {
            [algorithm, flags, ..] => *algorithm != SHA1 || flags & !OPT_OUT != 0,
            _ => false,
        },
        RecordType::NSEC3PARAM => match rdata {
            [algorithm, flags, ..] => *algorithm != SHA1 || *flags != 0,
            _ => false,
        },
        RecordType::DNSKEY => rdata.get(2).is_some_and(|protocol| *protocol != 3),
        _ => false,
    };
    if !ignored {
        return None;
    }
    let data = RData::Unknown {
        code: rtype,
        rdata: NULL::with(rdata.to_vec()),
    };
    let mut record = Record::from_rdata(owner, ttl, data);
    record.dns_class = class;
    Some((record, ahead))
}

/// NSEC3 Hash Algorithm SHA-1 (RFC 5155 §11).
const SHA1: u8 = 1;
/// The NSEC3 Opt-Out flag, the one Flags bit RFC 5155 §3.1.2 defines.
const OPT_OUT: u8 = 0b0000_0001;

/// QTYPE TKEY, a meta-type for key agreement (RFC 2930 §2).
const TKEY: u16 = 249;
/// QTYPE MAILB, mailbox records (RFC 1035 §3.2.3).
const MAILB: u16 = 253;
/// QTYPE MAILA, mail agent records, obsolete (RFC 1035 §3.2.3).
const MAILA: u16 = 254;

/// The octets of the first question of a message that parsed.
fn question_bytes(bytes: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let mut decoder = BinDecoder::new(bytes);
    Header::read(&mut decoder)?;
    Query::read(&mut decoder)?;
    Ok(bytes[HEADER..decoder.index()].to_vec())
}

/// Why a query does not read even with its RDATA as octets.
struct Fault {
    /// Whether the FORMERR carries an OPT record (RFC 6891 §7): the fault
    /// is in an OPT record (one that does not read, one outside the
    /// additional section, one whose options do not decode, or one of
    /// several), or in a TSIG record of a query that has an OPT record.
    in_opt: bool,
}

/// A query hickory does not read, read as RFC 3597 §4 asks: each record's
/// RDATA as octets, except the names inside the RDATA of the RFC 1035
/// types that may hold compressed names, which must read inside it. The
/// message has the query's header, its questions, the OPT record of its
/// additional section, and its TSIG record, and none of its other records,
/// which a server does not use. A TSIG record that is not the last record
/// of the message, or does not read, is a fault (RFC 8945 §5.2), whose
/// FORMERR carries an OPT record when the query has one (RFC 6891 §7).
fn opaque(bytes: &[u8]) -> Result<Message, Fault> {
    let mut decoder = BinDecoder::new(bytes);
    let header = Header::read(&mut decoder).map_err(|_| Fault { in_opt: false })?;
    for _ in 0..header.counts.queries {
        Query::read(&mut decoder).map_err(|_| Fault { in_opt: false })?;
    }
    let questions = decoder.index();
    let outside = u32::from(header.counts.answers) + u32::from(header.counts.authorities);
    let records = outside + u32::from(header.counts.additionals);
    let (mut at, mut opts, mut tsig) = (questions, Vec::new(), None);
    let mut misplaced_tsig = false;
    for index in 0..records {
        let (rtype, end) = record(bytes, at).map_err(|rtype| Fault {
            in_opt: rtype == Some(OPT),
        })?;
        if rtype == OPT {
            if index < outside {
                return Err(Fault { in_opt: true });
            }
            opts.push(at..end);
        }
        if rtype == u16::from(RecordType::TSIG) {
            // The last record of the additional section (RFC 8945 §5.1).
            // Read on, to learn whether the query has an OPT record.
            misplaced_tsig |= index < outside || index + 1 != records;
            tsig = Some(at);
        }
        at = end;
    }
    if misplaced_tsig {
        return Err(Fault {
            in_opt: !opts.is_empty(),
        });
    }
    let mut reduced = bytes[..questions].to_vec();
    reduced[6..10].fill(0);
    let count = u16::try_from(opts.len()).map_err(|_| Fault { in_opt: true })?;
    reduced[10..12].copy_from_slice(&count.to_be_bytes());
    let with_opt = !opts.is_empty();
    for opt in opts {
        reduced.extend_from_slice(&bytes[opt]);
    }
    let mut message = Message::from_vec(&reduced).map_err(|_| Fault { in_opt: true })?;
    if let Some(start) = tsig {
        // Read where it lies, so a name compressed against an earlier
        // record still reads.
        let fault = |_| Fault { in_opt: with_opt };
        let mut decoder = BinDecoder::new(bytes);
        decoder.read_slice(start).map_err(fault)?;
        let signature = Record::read(&mut decoder)
            .map_err(fault)?
            .map(|data| match data {
                RData::TSIG(tsig) => Some(tsig),
                _ => None,
            })
            .ok_or(Fault { in_opt: with_opt })?;
        message.signature = Some(Box::new(signature));
    }
    Ok(message)
}

/// Whether every record of the message has the RDATA layout its type
/// asks for, read as [`record`] reads it. hickory reads the RDATA of the
/// RFC 1035 name types it has no type for (MD, MF, MB, MG, MR, MINFO) as
/// octets, so it takes such a record whose RDATA holds no name; RFC 3597
/// §4 has the names of these types read inside their RDATA, as of every
/// type that may hold compressed names.
fn layouts_hold(bytes: &[u8]) -> bool {
    let mut decoder = BinDecoder::new(bytes);
    let Ok(header) = Header::read(&mut decoder) else {
        return false;
    };
    for _ in 0..header.counts.queries {
        if Query::read(&mut decoder).is_err() {
            return false;
        }
    }
    let counts = header.counts;
    let records =
        u32::from(counts.answers) + u32::from(counts.authorities) + u32::from(counts.additionals);
    let mut at = decoder.index();
    (0..records).all(|_| match record(bytes, at) {
        Ok((_, end)) => {
            at = end;
            true
        }
        Err(_) => false,
    })
}

/// The NOTAUTH reply to a query signed with `tsig`, from a server that
/// holds no TSIG keys: the key is unknown to it, so the reply carries a
/// TSIG record with error BADKEY and no MAC, and is itself unsigned
/// (RFC 8945 §5.2.1, §5.3.2). The record names the query's key and
/// algorithm and keeps its time signed, fudge, and original ID.
fn bad_key(mut reply: Message, tsig: &Record<TSIG>) -> Message {
    let query = &tsig.data;
    let data = TSIG::new(
        query.algorithm.clone(),
        query.time,
        query.fudge,
        Vec::new(),
        query.oid,
        Some(TsigError::BadKey),
        Vec::new(),
    );
    let mut record = Record::from_rdata(tsig.name.clone(), 0, data);
    record.dns_class = DNSClass::ANY;
    reply.signature = Some(Box::new(record));
    reply
}

/// The record type OPT (RFC 6891 §6.1.1).
const OPT: u16 = 41;

/// The type of the record at `start` and where it ends, read with its
/// RDATA as octets, as [`opaque`] reads it. A record that does not read
/// gives its type, when that much reads.
fn record(bytes: &[u8], start: usize) -> Result<(u16, usize), Option<u16>> {
    let fixed = name_end(bytes, start, bytes.len()).ok_or(None)?;
    let field = |offset: usize| {
        let octets = bytes.get(fixed + offset..fixed + offset + 2)?;
        Some(u16::from_be_bytes([octets[0], octets[1]]))
    };
    let rtype = field(0).ok_or(None)?;
    let length = field(8).ok_or(Some(rtype))?;
    let rdata = fixed + 10;
    let end = rdata + usize::from(length);
    if end > bytes.len() {
        return Err(Some(rtype));
    }
    if let Some((before, names, after)) = compressible(rtype) {
        let mut name = rdata + before;
        if name > end {
            return Err(Some(rtype));
        }
        for _ in 0..names {
            name = name_end(bytes, name, end).ok_or(Some(rtype))?;
        }
        if name + after != end {
            return Err(Some(rtype));
        }
    }
    Ok((rtype, end))
}

/// The layout of the RDATA of an RFC 1035 type whose names may be
/// compressed (RFC 3597 §4): the octets before its names, how many names,
/// and the octets after them. NS, MD, MF, CNAME, MB, MG, MR, and PTR hold
/// one name; SOA two names and 20 octets; MINFO two names; MX a
/// preference and one name.
fn compressible(rtype: u16) -> Option<(usize, usize, usize)> {
    match rtype {
        2 | 3 | 4 | 5 | 7 | 8 | 9 | 12 => Some((0, 1, 0)),
        6 => Some((0, 2, 20)),
        14 => Some((0, 2, 0)),
        15 => Some((2, 1, 0)),
        _ => None,
    }
}

/// Where the name at `start` ends, reading no label octet at or past
/// `limit`. A compression pointer names a prior occurrence of the rest of
/// the name (RFC 1035 §4.1.4), so it must point before the part of the
/// name that holds it: the name's first octet, or the target of the last
/// pointer followed. The name it points to is read with that part's start
/// as the new limit. This is how hickory's name reader judges pointers, so
/// both refuse the same names. `None` for a name that does not read, or
/// one longer than 255 octets (RFC 1035 §2.3.4).
fn name_end(bytes: &[u8], start: usize, limit: usize) -> Option<usize> {
    let (mut at, mut limit, mut part) = (start, limit, start);
    let mut end = None;
    let mut length = 1;
    loop {
        if at >= limit {
            return None;
        }
        let octet = *bytes.get(at)?;
        match octet {
            0 => return (length <= 255).then_some(end.unwrap_or(at + 1)),
            1..=63 => {
                let label = usize::from(octet);
                if at + 1 + label > limit {
                    return None;
                }
                length += 1 + label;
                at += 1 + label;
            }
            0xc0..=0xff => {
                let low = *bytes.get(at + 1)?;
                let target = usize::from(octet & 0x3f) << 8 | usize::from(low);
                if target >= part {
                    return None;
                }
                end.get_or_insert(at + 2);
                limit = part;
                part = target;
                at = target;
            }
            _ => return None,
        }
    }
}

/// The FORMERR reply to a query that does not parse, built from its header
/// octets alone.
fn unparsed(bytes: &[u8], opt: bool) -> Message {
    let mut metadata = Metadata::new(
        u16::from_be_bytes([bytes[0], bytes[1]]),
        MessageType::Query,
        OpCode::from_u8((bytes[2] >> 3) & 0x0f),
    );
    metadata.recursion_desired = bytes[2] & 0x01 != 0;
    metadata.checking_disabled = bytes[3] & 0x10 != 0;
    rejection(&metadata, ResponseCode::FormErr, None, opt.then_some(false))
}

/// A reply refusing a query with `code`. `dnssec_ok` is `Some` when the
/// reply carries an OPT record, with the DO bit to set in it.
fn rejection(
    query: &Metadata,
    code: ResponseCode,
    question: Option<Query>,
    dnssec_ok: Option<bool>,
) -> Message {
    let mut reply = Message::error_msg(query.id, query.op_code, code);
    reply.metadata.recursion_desired = query.recursion_desired;
    reply.metadata.checking_disabled = query.checking_disabled;
    reply.queries.extend(question);
    if let Some(dnssec_ok) = dnssec_ok {
        let mut edns = Edns::new();
        edns.set_max_payload(DEFAULT_MAX_PAYLOAD_LEN)
            .set_dnssec_ok(dnssec_ok);
        reply.set_edns(edns);
    }
    reply
}

