//! A reply as the resolver reads it, and what it says about a question.
//!
//! The octets stay where the program has them. The codec reads the message
//! once ([`Message::read`]), and a [`Message`] keeps where each record is, so
//! every position here is one the codec visited and every name field is well
//! formed (RFC 1035 sections 3.1 and 4.1.4).

use core::error::Error;
use core::fmt;

use fictionet_codec::parse::{Bytewise, Fed, Parse};
use fictionet_proto_dns::dns_message::{Event, Message as ProtoMessage, Record, Section};

use crate::Question;
use crate::names::Name;
use crate::records::{Class, RecordType};
use crate::responder::read::expand;

/// Where a record is in a [`Message`], and its fields that need no reading.
#[derive(Clone, Copy, Debug)]
pub struct RecordAt {
    pub kind: RecordType,
    pub class: Class,
    /// How many seconds the record may be kept.
    pub ttl_s: u32,
    name_at: u16,
    data_start: u16,
    data_end: u16,
}

impl RecordAt {
    /// Fills a table before [`Message::read`].
    pub const EMPTY: Self = Self {
        kind: RecordType(0),
        class: Class(0),
        ttl_s: 0,
        name_at: 0,
        data_start: 0,
        data_end: 0,
    };
}

/// The most records a message can have: it is at most 65,535 octets with a
/// header of 12, and a record takes at least 11 (RFC 1035 sections 4.1.3 and
/// 4.2.2).
pub const RECORDS_MOST: usize = 5956;

/// Why octets are no [`Message`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadError {
    /// The octets are not exactly one DNS message.
    Malformed,
    /// The message has more records than the table has places.
    /// [`RECORDS_MOST`] are always enough.
    Records { places: usize },
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed => f.write_str("octets that are not exactly one DNS message"),
            Self::Records { places } => {
                write!(f, "a DNS message with more than {places} records")
            }
        }
    }
}

impl Error for ReadError {}

/// A DNS message that was received, in the octets it came in.
#[derive(Clone, Copy, Debug)]
pub struct Message<'a> {
    octets: &'a [u8],
    /// The answers, then the authority records, then the additional ones.
    records: &'a [RecordAt],
    /// Where the first question's name starts.
    question_at: usize,
    /// Where the last question ends. With one question, its QTYPE and QCLASS
    /// are the four octets before this (RFC 1035 section 4.1.2).
    question_end: usize,
    answers: usize,
    authorities: usize,
    additionals: usize,
}

/// What the codec has given so far.
struct Reading {
    questions: usize,
    question_at: usize,
    question_end: usize,
    answers: usize,
    authorities: usize,
    additionals: usize,
    /// A record came that the table had no place for.
    full: bool,
}

/// How one turn of the codec ended.
enum Turn {
    More,
    Last,
    Failed,
}

/// Keeps `record` in the next free place.
fn keep(reading: &mut Reading, records: &mut [RecordAt], section: Section, record: Record) {
    let at = reading.answers + reading.authorities + reading.additionals;
    if at >= records.len() {
        reading.full = true;
        return;
    }
    records[at] = RecordAt {
        kind: RecordType(record.kind),
        class: Class(record.class),
        ttl_s: record.ttl,
        name_at: record.name.wire.start as u16,
        data_start: record.data.start as u16,
        data_end: record.data.end as u16,
    };
    match section {
        Section::Answer => reading.answers += 1,
        Section::Authority => reading.authorities += 1,
        Section::Additional => reading.additionals += 1,
    }
}

/// Keeps what the resolver needs of one event.
fn take(reading: &mut Reading, records: &mut [RecordAt], event: Event) {
    match event {
        Event::Header(_) => {}
        Event::Question(question) => {
            if reading.questions == 0 {
                reading.question_at = question.name.wire.start;
            }
            reading.question_end = question.name.wire.end + 4;
            reading.questions += 1;
        }
        Event::Record(section, record) => keep(reading, records, section, record),
    }
}

/// What a reply says about a question.
pub(crate) enum Found {
    /// Its records at this name answer the question.
    Data(Name),
    /// The name does not exist.
    NameError,
    /// The name exists and has no such data.
    NoData,
    /// Its aliases come back to a name they left.
    Loop,
    /// Its aliases end at this name, and it says nothing about that one.
    LeadsTo(Name),
    /// It fits no rule: two aliases of one name, data beside an alias, or
    /// other servers named where an answer was asked for.
    Bizarre,
}

/// What the answers hold at one name.
enum AtName {
    Data,
    Alias(Name),
    Bizarre,
    Nothing,
}

/// Whether a question for `qtype` asks for records of type `kind` (RFC 1035
/// section 3.2.3).
fn selects(qtype: u16, kind: u16) -> bool {
    let mailbox = (kind == 7) | (kind == 8) | (kind == 9);
    let agent = (kind == 3) | (kind == 4);
    (qtype == kind) | (qtype == 255) | ((qtype == 253) & mailbox) | ((qtype == 254) & agent)
}

/// The octet at `at`, or 0 past the end.
pub(crate) fn octet(bytes: &[u8], at: usize) -> u8 {
    if at < bytes.len() { bytes[at] } else { 0 }
}

/// The two octets at `at` as a big-endian number, 0 past the end.
pub(crate) fn be16(bytes: &[u8], at: usize) -> u16 {
    ((octet(bytes, at) as u16) << 8) | (octet(bytes, at + 1) as u16)
}

/// The four octets at `at` as a big-endian number, 0 past the end.
#[cfg(test)]
pub(crate) fn be32(bytes: &[u8], at: usize) -> u32 {
    ((be16(bytes, at) as u32) << 16) | (be16(bytes, at + 2) as u32)
}

impl<'a> Message<'a> {
    /// Reads one message, which must take all of `octets`. Where its records
    /// are goes into `records`, one place for each.
    ///
    /// ```
    /// use fictionet_engine_dns::message::{Message, RecordAt};
    ///
    /// let mut records = [RecordAt::EMPTY; 64];
    /// assert!(Message::read(b"no message", &mut records).is_err());
    /// ```
    ///
    /// # Errors
    ///
    /// The [`ReadError`] of what is wrong.
    pub fn read(octets: &'a [u8], records: &'a mut [RecordAt]) -> Result<Self, ReadError> {
        // RFC 1035 sections 4.1.1 and 4.2.2.
        if (octets.len() < 12) | (octets.len() > 65535) {
            return Err(ReadError::Malformed);
        }
        let mut reader = ProtoMessage::parser();
        let mut reading = Reading {
            questions: 0,
            question_at: 0,
            question_end: 0,
            answers: 0,
            authorities: 0,
            additionals: 0,
            full: false,
        };
        let mut at = 0;
        let mut ended = Turn::More;
        let mut turns = octets.len() + 2;
        while matches!(ended, Turn::More) & (turns > 0) {
            let rest = if at <= octets.len() {
                &octets[at..]
            } else {
                &octets[octets.len()..]
            };
            at = at.saturating_add(reader.run(rest));
            ended = match reader.next() {
                Some(Ok(Fed::More(event))) => {
                    take(&mut reading, records, event);
                    Turn::More
                }
                Some(Ok(Fed::Last(event))) => {
                    take(&mut reading, records, event);
                    Turn::Last
                }
                Some(Err(_)) => Turn::Failed,
                None => match reader.end() {
                    Ok(()) => Turn::Last,
                    Err(_) => Turn::Failed,
                },
            };
            turns -= 1;
        }
        if !matches!(ended, Turn::Last) | (at != octets.len()) {
            return Err(ReadError::Malformed);
        }
        if reading.full {
            return Err(ReadError::Records {
                places: records.len(),
            });
        }
        Ok(Self {
            octets,
            records,
            question_at: reading.question_at,
            question_end: reading.question_end,
            answers: reading.answers,
            authorities: reading.authorities,
            additionals: reading.additionals,
        })
    }

    /// The records of the answer section.
    #[must_use]
    pub fn answers(self) -> &'a [RecordAt] {
        &self.records[..self.answers]
    }

    /// The data of `record`, a record of this message: the four octets of an
    /// address for [`RecordType::A`]. A name in it may be compressed.
    #[must_use]
    pub fn data(self, record: &RecordAt) -> &'a [u8] {
        let (start, end) = (record.data_start as usize, record.data_end as usize);
        if (start > end) | (end > self.octets.len()) {
            return &[];
        }
        &self.octets[start..end]
    }

    /// Whether `record`, a record of this message, belongs to `name`, without
    /// regard to the case of ASCII letters.
    #[must_use]
    pub fn is_at(self, record: &RecordAt, name: &Name) -> bool {
        match self.name_at(record.name_at as usize) {
            Some(own) => own == *name,
            None => false,
        }
    }

    /// What the reply says about `question` (RFC 1034 sections 3.6.2 and
    /// 5.2.2, RFC 2308 section 2). Its RCODE is NOERROR or NXDOMAIN.
    pub(crate) fn found(self, question: &Question) -> Found {
        if self.full_rcode() == 3 {
            Found::NameError
        } else {
            self.follow(question)
        }
    }

    /// What the answers say about `question`, by the aliases from its name.
    fn follow(self, question: &Question) -> Found {
        let mut name = question.name;
        // Each alias of a chain without a loop is another record.
        let mut left = self.answers;
        let mut followed = false;
        loop {
            match self.at_name(&name, question) {
                AtName::Data => return Found::Data(name),
                AtName::Bizarre => return Found::Bizarre,
                AtName::Nothing => return self.without_data(name, question.qclass, followed),
                AtName::Alias(target) => {
                    if left == 0 {
                        return Found::Loop;
                    }
                    left -= 1;
                    name = target;
                    followed = true;
                }
            }
        }
    }

    /// What the answers hold for `question` at `name`. An alias counts only
    /// for a type it does not itself match (RFC 1034 section 5.2.2).
    fn at_name(self, name: &Name, question: &Question) -> AtName {
        let follows = (question.qtype != 5) & (question.qtype != 255);
        let mut found = AtName::Nothing;
        let mut at = 0;
        while at < self.answers {
            let row = self.records[at];
            if self.is_at(&row, name) {
                let class = row.class.0 == question.qclass;
                if selects(question.qtype, row.kind.0) & (class | (question.qclass == 255)) {
                    found = match found {
                        AtName::Nothing | AtName::Data => AtName::Data,
                        AtName::Alias(_) | AtName::Bizarre => AtName::Bizarre,
                    };
                } else if follows & class & (row.kind.0 == 5) {
                    found = match (found, self.name_at(row.data_start as usize)) {
                        (AtName::Nothing, Some(target)) => AtName::Alias(target),
                        (AtName::Alias(first), Some(target)) if first == target => {
                            AtName::Alias(first)
                        }
                        _ => AtName::Bizarre,
                    };
                }
            }
            at += 1;
        }
        found
    }

    /// What the reply says about `name`, which its answers hold nothing for:
    /// it has no such data when the authority section has an SOA record of the
    /// class, or no NS record (RFC 2308 section 2.2). After an alias only the
    /// SOA record says so.
    fn without_data(self, name: Name, class: u16, followed: bool) -> Found {
        let mut soa = false;
        let mut servers = false;
        let mut at = self.answers;
        while at < self.answers + self.authorities {
            let row = self.records[at];
            if row.class.0 == class {
                soa |= row.kind.0 == 6;
                servers |= row.kind.0 == 2;
            }
            at += 1;
        }
        if soa {
            Found::NoData
        } else if followed {
            Found::LeadsTo(name)
        } else if servers {
            Found::Bizarre
        } else {
            Found::NoData
        }
    }

    /// The name at `at`, with every label in line.
    fn name_at(self, at: usize) -> Option<Name> {
        let mut wire = [0; 255];
        match expand(self.octets, at, &mut wire, 0) {
            Some(len) => Some(Name {
                len: len as u8,
                wire,
            }),
            None => None,
        }
    }

    /// The ID (RFC 1035 section 4.1.1).
    pub(crate) fn id(self) -> u16 {
        be16(self.octets, 0)
    }

    /// QR: a response.
    pub(crate) fn response(self) -> bool {
        octet(self.octets, 2) >= 128
    }

    /// TC: truncated.
    pub(crate) fn truncated(self) -> bool {
        (octet(self.octets, 2) >> 1) & 1 == 1
    }

    /// OPCODE, the header's four bits after QR.
    pub(crate) fn opcode(self) -> u8 {
        (octet(self.octets, 2) >> 3) & 15
    }

    /// QDCOUNT: the number of questions.
    pub(crate) fn question_count(self) -> u16 {
        be16(self.octets, 4)
    }

    /// The message's length in octets.
    pub(crate) fn size(self) -> usize {
        self.octets.len()
    }

    /// Whether the last question is this one, with each letter of the name in
    /// the same case.
    pub(crate) fn asks(self, question: &Question) -> bool {
        let end = self.question_end;
        if end < 4 {
            return false;
        }
        let kind = be16(self.octets, end - 4);
        let class = be16(self.octets, end - 2);
        if (kind != question.qtype) | (class != question.qclass) {
            return false;
        }
        match self.name_at(self.question_at) {
            Some(name) => name.same_octets(&question.name),
            None => false,
        }
    }

    /// The TTL field of the first OPT record of the additional section, if
    /// there is one (RFC 6891 section 6.1.1).
    fn opt_ttl(self) -> Option<u32> {
        let mut at = self.answers + self.authorities;
        let end = at + self.additionals;
        while at < end {
            let row = self.records[at];
            if row.kind.0 == 41 {
                return Some(row.ttl_s);
            }
            at += 1;
        }
        None
    }

    /// Whether the message has an OPT record (RFC 6891 section 6.1.1).
    pub(crate) fn has_opt(self) -> bool {
        self.opt_ttl().is_some()
    }

    /// The RCODE of 12 bits: the high octet of OPT's TTL above the header's
    /// four bits, and only those without OPT (RFC 6891 section 6.1.3).
    pub(crate) fn full_rcode(self) -> u16 {
        let low = (octet(self.octets, 3) & 15) as u16;
        match self.opt_ttl() {
            Some(ttl) => ((ttl >> 24) as u16) * 16 + low,
            None => low,
        }
    }
}
