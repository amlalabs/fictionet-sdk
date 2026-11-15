//! Messages: DNS headers, questions, resource records and compressed names,
//! under RFC 1035 sections 3 and 4, and AAAA under RFC 3596 section 2.
//! The AD and CD flag assignments follow RFC 4035; the remaining Z bit
//! must be zero. Unknown record types and classes retain opaque RDATA.
//!
//! A message parser gives its header, then each question and record. Names
//! and RDATA are spans counted from the message's first octet. The caller
//! holds the original bytes; the parser keeps the pointer addressable
//! prefix and 255 further octets for a name crossing its boundary. It checks the
//! expanded names and the RDATA shapes defined by the specifications.
//!
//! An emitter borrows the sections and their wire names and RDATA. Counts
//! and lengths are derived from those sections. Compression pointers in
//! borrowed fields address the assembled message, including its header.
//! Construction validates that assembly before any output is written.

use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name as ViewName, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Layout, Parse, Scratch, layout};

/// Why a DNS value cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A reserved header flag is set.
    Flags,
    /// A label tag or expanded name length is invalid.
    Name,
    /// A pointer does not name a complete, earlier suffix.
    Pointer,
    /// A count or byte position cannot be represented.
    Length,
    /// A record's data does not have its type's shape.
    Rdata,
    /// The input ended inside a value, or a span is outside its backing.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

layout! {
    /// The twelve octet header. Counts describe the four following sections.
    pub struct Header else Error {
        id: u16 be,
        flags: u16 be where { flags & 0x0040 == 0, else Error::Flags },
        questions: u16 be,
        answers: u16 be,
        authorities: u16 be,
        additionals: u16 be,
    }
}

layout! {
    /// Internet A RDATA, in network byte order (RFC 1035 section 3.4.1).
    pub struct A {
        address: [u8; 4],
    }
}

layout! {
    /// Internet AAAA RDATA, in network byte order (RFC 3596 section 2.2).
    pub struct Aaaa {
        address: [u8; 16],
    }
}

/// A possibly compressed name in caller held message bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The encoded name, including its root octet or terminal pointer.
    pub wire: Span,
}

impl Name {
    /// Reads a name after `prefix`, the earlier octets of its message.
    /// Only bytes before the name are borrowed; new input may be cut anywhere.
    pub fn parser(prefix: &[u8]) -> ReadName<'_> {
        ReadName {
            prefix,
            scan: NameScan::new(prefix.len()),
            offset: prefix.len(),
            done: false,
        }
    }

    /// Writes a name in its existing compressed or uncompressed form.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
        self.labels(bytes)?;
        Ok(PutBytes::new(self.wire.of(bytes).ok_or(Flaw::Span)?))
    }

    /// Iterates expanded labels, preserving their octets and case. The root
    /// has no labels. The encoded span must contain exactly one whole name.
    pub fn labels<'a>(&self, bytes: &'a [u8]) -> Result<Labels<'a>, Error> {
        let prefix = bytes.get(..self.wire.start).ok_or(Flaw::Span)?;
        let wire = self.wire.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser(prefix);
        let (used, fed) = parser.feed(wire)?;
        if used != wire.len() || !fed.is_last() {
            return Err(Flaw::Cut.into());
        }
        Ok(Labels {
            bytes,
            at: self.wire.start,
            limit: self.wire.end,
            done: false,
        })
    }
}

/// Expanded labels of a validated name. Labels borrow the message.
pub struct Labels<'a> {
    bytes: &'a [u8],
    at: usize,
    limit: usize,
    done: bool,
}

impl<'a> Iterator for Labels<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        while !self.done {
            let tag = *self.bytes.get(self.at)?;
            if tag == 0 {
                self.done = true;
                return None;
            }
            if tag & 0xc0 == 0xc0 {
                let low = *self.bytes.get(self.at.checked_add(1)?)?;
                let target = usize::from(u16::from(tag & 0x3f) << 8 | u16::from(low));
                if target >= self.at || target >= self.limit {
                    self.done = true;
                    return None;
                }
                self.limit = self.at;
                self.at = target;
            } else {
                let start = self.at.checked_add(1)?;
                let end = start.checked_add(usize::from(tag))?;
                self.at = end;
                return self.bytes.get(start..end);
            }
        }
        None
    }
}

#[derive(Clone, Copy, Debug)]
struct NameScan {
    start: usize,
    literal: usize,
    left: u8,
    pointer: Option<u8>,
}

impl NameScan {
    const fn new(start: usize) -> Self {
        Self {
            start,
            literal: 0,
            left: 0,
            pointer: None,
        }
    }

    fn push(&mut self, byte: u8, prefix: &[u8]) -> Result<bool, Error> {
        if self.left != 0 {
            self.left = self.left.saturating_sub(1);
            return Ok(false);
        }
        if let Some(high) = self.pointer.take() {
            let target = usize::from(u16::from(high & 0x3f) << 8 | u16::from(byte));
            if target < 12 || target >= self.start {
                return Err(Error::Pointer);
            }
            let suffix = suffix_length(prefix, target, self.start)?;
            if self.literal.checked_add(suffix).ok_or(Error::Length)? > 255 {
                return Err(Error::Name);
            }
            return Ok(true);
        }
        match byte & 0xc0 {
            0 => {
                self.literal = self
                    .literal
                    .checked_add(usize::from(byte).saturating_add(1))
                    .ok_or(Error::Length)?;
                if self.literal > 255 || (byte != 0 && self.literal == 255) {
                    return Err(Error::Name);
                }
                self.left = byte;
                Ok(byte == 0)
            }
            0xc0 => {
                self.pointer = Some(byte);
                Ok(false)
            }
            _ => Err(Error::Name),
        }
    }
}

fn suffix_length(bytes: &[u8], mut at: usize, mut limit: usize) -> Result<usize, Error> {
    let mut start = at;
    let mut length = 0usize;
    loop {
        if at >= limit {
            return Err(Error::Pointer);
        }
        let tag = *bytes.get(at).ok_or(Error::Pointer)?;
        let next = at.checked_add(1).ok_or(Error::Length)?;
        match tag & 0xc0 {
            0 => {
                length = length
                    .checked_add(usize::from(tag).saturating_add(1))
                    .ok_or(Error::Length)?;
                if length > 255 {
                    return Err(Error::Name);
                }
                at = next.checked_add(usize::from(tag)).ok_or(Error::Length)?;
                if at > limit || bytes.get(next..at).is_none() {
                    return Err(Error::Pointer);
                }
                if tag == 0 {
                    return Ok(length);
                }
            }
            0xc0 => {
                if next >= limit {
                    return Err(Error::Pointer);
                }
                let low = *bytes.get(next).ok_or(Error::Pointer)?;
                let target = usize::from(u16::from(tag & 0x3f) << 8 | u16::from(low));
                if target < 12 || target >= start {
                    return Err(Error::Pointer);
                }
                limit = start;
                start = target;
                at = target;
            }
            _ => return Err(Error::Name),
        }
    }
}

/// Incremental name reader with borrowed compression history.
pub struct ReadName<'a> {
    prefix: &'a [u8],
    scan: NameScan,
    offset: usize,
    done: bool,
}

impl Parse for ReadName<'_> {
    type Out<'a> = Name;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Name>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            self.offset = self.offset.checked_add(1).ok_or(Error::Length)?;
            used = used.saturating_add(1);
            if self.scan.push(byte, self.prefix)? {
                self.done = true;
                return Ok((
                    used,
                    Fed::Last(Name {
                        wire: Span {
                            start: self.scan.start,
                            end: self.offset,
                        },
                    }),
                ));
            }
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Name>, Error> {
        if self.done || self.offset == self.scan.start {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        *self = Name::parser(self.prefix);
    }
}

/// A question. Unknown QTYPE and QCLASS values are preserved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Question {
    /// The queried name.
    pub name: Name,
    /// QTYPE, including the query only types.
    pub kind: u16,
    /// QCLASS.
    pub class: u16,
}

/// One resource record, with opaque data retained in caller held bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// The owner name.
    pub name: Name,
    /// TYPE.
    pub kind: u16,
    /// CLASS; for OPT this field carries the UDP payload size.
    pub class: u16,
    /// TTL; for OPT this carries the extended code, version and flags.
    pub ttl: u32,
    /// RDATA, including any embedded compression pointers.
    pub data: Span,
}

/// The section containing a resource record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Section {
    /// Answer records.
    Answer,
    /// Authority records.
    Authority,
    /// Additional records.
    Additional,
}

/// One completed part of a message. The last part has `Fed::Last`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The header, before any of its questions or records.
    Header(Header),
    /// One question.
    Question(Question),
    /// One complete record in its section.
    Record(Section, Record),
}

/// The fields to emit. All payload spans address `bytes` passed to the
/// emitter. Header section counts and RDLENGTH are derived, never supplied.
pub struct Message<'a> {
    /// The transaction identifier.
    pub id: u16,
    /// The header flag word, including opcode and the low response code.
    pub flags: u16,
    /// Questions, in order.
    pub questions: &'a [Question],
    /// Answer records, in order.
    pub answers: &'a [Record],
    /// Authority records, in order.
    pub authorities: &'a [Record],
    /// Additional records, in order.
    pub additionals: &'a [Record],
}

impl Message<'_> {
    /// Reads one message; reset before the next message's header.
    pub fn parser() -> ReadMessage {
        ReadMessage {
            header: Header::parser(),
            prefix: Scratch::new(),
            offset: 0,
            stage: Stage::Header,
            counts: [0; 4],
            section: 0,
            name: Name { wire: Span::EMPTY },
            scan: NameScan::new(12),
            fixed: Scratch::new(),
            record: Record {
                name: Name { wire: Span::EMPTY },
                kind: 0,
                class: 0,
                ttl: 0,
                data: Span::EMPTY,
            },
            data: DataRule::Opaque,
        }
    }

    /// Validates the assembled message and returns its incremental emitter.
    /// No output or allocation occurs during validation.
    pub fn emitter<'a>(&'a self, bytes: &'a [u8]) -> Result<WriteMessage<'a>, Error> {
        let header = Header {
            id: self.id,
            flags: self.flags,
            questions: u16::try_from(self.questions.len()).map_err(|_| Error::Length)?,
            answers: u16::try_from(self.answers.len()).map_err(|_| Error::Length)?,
            authorities: u16::try_from(self.authorities.len()).map_err(|_| Error::Length)?,
            additionals: u16::try_from(self.additionals.len()).map_err(|_| Error::Length)?,
        };
        for question in self.questions {
            question.name.labels(bytes)?;
        }
        for records in [self.answers, self.authorities, self.additionals] {
            for record in records {
                record.name.labels(bytes)?;
                record.data.of(bytes).ok_or(Flaw::Span)?;
                u16::try_from(record.data.len()).map_err(|_| Error::Length)?;
            }
        }
        let mut pieces = Pieces::new(self, bytes, header);
        let mut parser = Self::parser();
        while let Some(piece) = pieces.next() {
            let mut rest = piece.bytes();
            while !rest.is_empty() {
                let (used, _) = parser.feed(rest)?;
                if used == 0 {
                    return Err(Error::Length);
                }
                rest = rest.get(used..).ok_or(Flaw::Span)?;
            }
        }
        parser.end()?;
        Ok(WriteMessage {
            pieces: Pieces::new(self, bytes, header),
            current: None,
            at: 0,
        })
    }
}

#[derive(Clone, Copy)]
enum Stage {
    Header,
    Name,
    Question,
    Record,
    Data,
    Done,
}

enum DataRule {
    Opaque,
    Names {
        skip: u8,
        left: u8,
        tail: u8,
        scan: NameScan,
    },
    Characters {
        left: u8,
        count: usize,
        pair: bool,
    },
}

impl DataRule {
    fn new(kind: u16, class: u16, length: usize, start: usize) -> Result<Self, Error> {
        let (skip, left, tail) = match kind {
            2 | 3 | 4 | 5 | 7 | 8 | 9 | 12 => (0, 1, 0),
            6 => (0, 2, 20),
            14 => (0, 2, 0),
            15 => (2, 1, 0),
            13 | 16 => {
                return Ok(Self::Characters {
                    left: 0,
                    count: 0,
                    pair: kind == 13,
                });
            }
            1 if class == 1 && length != 4 => return Err(Error::Rdata),
            28 if class == 1 && length != 16 => return Err(Error::Rdata),
            11 if class == 1 && length < 5 => return Err(Error::Rdata),
            _ => return Ok(Self::Opaque),
        };
        Ok(Self::Names {
            skip,
            left,
            tail,
            scan: NameScan::new(start.checked_add(usize::from(skip)).ok_or(Error::Length)?),
        })
    }

    fn push(&mut self, byte: u8, offset: usize, prefix: &[u8]) -> Result<(), Error> {
        match self {
            Self::Opaque => {}
            Self::Names {
                skip,
                left,
                tail,
                scan,
            } => {
                if *skip != 0 {
                    *skip = skip.saturating_sub(1);
                } else if *left != 0 {
                    if scan.push(byte, prefix)? {
                        *left = left.saturating_sub(1);
                        *scan = NameScan::new(offset.checked_add(1).ok_or(Error::Length)?);
                    }
                } else if *tail != 0 {
                    *tail = tail.saturating_sub(1);
                } else {
                    return Err(Error::Rdata);
                }
            }
            Self::Characters { left, count, pair } => {
                if *left != 0 {
                    *left = left.saturating_sub(1);
                } else {
                    *count = count.checked_add(1).ok_or(Error::Length)?;
                    if *pair && *count > 2 {
                        return Err(Error::Rdata);
                    }
                    *left = byte;
                }
            }
        }
        Ok(())
    }

    fn finish(&self) -> Result<(), Error> {
        match self {
            Self::Opaque => Ok(()),
            Self::Names {
                skip: 0,
                left: 0,
                tail: 0,
                ..
            } => Ok(()),
            Self::Characters {
                left: 0,
                count,
                pair,
            } if (*pair && *count == 2) || (!pair && *count > 0) => Ok(()),
            _ => Err(Error::Rdata),
        }
    }
}

/// A streaming reader. Its fixed scratch retains only pointer addressable
/// history, and never grows with a large record's payload.
pub struct ReadMessage {
    header: <Header as Layout>::Parser,
    prefix: Scratch<16639>,
    offset: usize,
    stage: Stage,
    counts: [u16; 4],
    section: usize,
    name: Name,
    scan: NameScan,
    fixed: Scratch<10>,
    record: Record,
    data: DataRule,
}

fn word(bytes: &[u8], start: usize) -> Result<u16, Error> {
    let [high, low] = *bytes
        .get(start..)
        .and_then(|s| s.first_chunk::<2>())
        .ok_or(Flaw::Cut)?;
    Ok(u16::from_be_bytes([high, low]))
}

impl ReadMessage {
    fn keep(&mut self, input: &[u8]) -> Result<(), Error> {
        let take = 16639usize
            .saturating_sub(self.prefix.len())
            .min(input.len());
        self.prefix
            .extend(input.get(..take).ok_or(Flaw::Span)?)
            .map_err(|_| Error::Length)?;
        self.offset = self.offset.checked_add(input.len()).ok_or(Error::Length)?;
        Ok(())
    }

    fn next(&mut self) {
        while self.counts.get(self.section) == Some(&0) {
            self.section = self.section.saturating_add(1);
        }
        self.stage = if self.section >= 4 {
            Stage::Done
        } else {
            Stage::Name
        };
        self.scan = NameScan::new(self.offset);
    }

    fn complete(&mut self, event: Event) -> Result<Fed<Event>, Error> {
        let left = self.counts.get_mut(self.section).ok_or(Error::Length)?;
        *left = left.checked_sub(1).ok_or(Error::Length)?;
        self.next();
        Ok(if matches!(self.stage, Stage::Done) {
            Fed::Last(event)
        } else {
            Fed::More(event)
        })
    }

    fn record_done(&mut self) -> Result<Fed<Event>, Error> {
        self.data.finish()?;
        let section = match self.section {
            1 => Section::Answer,
            2 => Section::Authority,
            3 => Section::Additional,
            _ => return Err(Error::Length),
        };
        self.complete(Event::Record(section, self.record))
    }
}

impl Parse for ReadMessage {
    type Out<'a> = Event;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        if matches!(self.stage, Stage::Done) {
            return Ok((0, Fed::Nothing));
        }
        if matches!(self.stage, Stage::Header) {
            let (used, fed) = self.header.feed(input)?;
            self.keep(input.get(..used).ok_or(Flaw::Span)?)?;
            return match fed {
                Fed::Last(header) => {
                    self.counts = [
                        header.questions,
                        header.answers,
                        header.authorities,
                        header.additionals,
                    ];
                    self.next();
                    Ok((
                        used,
                        if matches!(self.stage, Stage::Done) {
                            Fed::Last(Event::Header(header))
                        } else {
                            Fed::More(Event::Header(header))
                        },
                    ))
                }
                _ => Ok((used, Fed::Nothing)),
            };
        }
        let mut used = 0usize;
        while let Some(&byte) = input.get(used) {
            if matches!(self.stage, Stage::Data) && matches!(self.data, DataRule::Opaque) {
                let rest = input.get(used..).ok_or(Flaw::Span)?;
                let take = self
                    .record
                    .data
                    .end
                    .saturating_sub(self.offset)
                    .min(rest.len());
                self.keep(rest.get(..take).ok_or(Flaw::Span)?)?;
                used = used.saturating_add(take);
                return if self.offset == self.record.data.end {
                    Ok((used, self.record_done()?))
                } else {
                    Ok((used, Fed::Nothing))
                };
            }
            let offset = self.offset;
            self.keep(core::slice::from_ref(&byte))?;
            used = used.saturating_add(1);
            match self.stage {
                Stage::Name => {
                    if self.scan.push(byte, self.prefix.bytes())? {
                        self.name = Name {
                            wire: Span {
                                start: self.scan.start,
                                end: self.offset,
                            },
                        };
                        self.fixed.clear();
                        self.stage = if self.section == 0 {
                            Stage::Question
                        } else {
                            Stage::Record
                        };
                    }
                }
                Stage::Question => {
                    self.fixed.push(byte).map_err(|_| Error::Length)?;
                    if self.fixed.len() == 4 {
                        let question = Question {
                            name: self.name,
                            kind: word(self.fixed.bytes(), 0)?,
                            class: word(self.fixed.bytes(), 2)?,
                        };
                        return Ok((used, self.complete(Event::Question(question))?));
                    }
                }
                Stage::Record => {
                    self.fixed.push(byte).map_err(|_| Error::Length)?;
                    if self.fixed.len() == 10 {
                        let fields = self.fixed.bytes();
                        let kind = word(fields, 0)?;
                        let class = word(fields, 2)?;
                        let ttl = u32::from(word(fields, 4)?) << 16 | u32::from(word(fields, 6)?);
                        let length = usize::from(word(fields, 8)?);
                        self.record = Record {
                            name: self.name,
                            kind,
                            class,
                            ttl,
                            data: Span {
                                start: self.offset,
                                end: self.offset.checked_add(length).ok_or(Error::Length)?,
                            },
                        };
                        self.data = DataRule::new(kind, class, length, self.offset)?;
                        self.stage = Stage::Data;
                        if length == 0 {
                            return Ok((used, self.record_done()?));
                        }
                    }
                }
                Stage::Data => {
                    self.data.push(byte, offset, self.prefix.bytes())?;
                    if self.offset == self.record.data.end {
                        return Ok((used, self.record_done()?));
                    }
                }
                Stage::Header | Stage::Done => return Err(Error::Length),
            }
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Event>, Error> {
        if self.offset == 0 || matches!(self.stage, Stage::Done) {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        *self = Message::parser();
    }
}

impl Show for ReadName<'_> {
    fn show<V: View>(&self, _found: &Name, place: Place<'_>, view: &mut V) {
        view.field(ViewName::Is("name"), place.at, place.bytes(place.at));
    }
}

impl Show for ReadMessage {
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        let (name, kind, class) = match found {
            Event::Header(header) => {
                Header::show(
                    header,
                    ViewName::Is("header"),
                    place.at.start,
                    place.input,
                    view,
                );
                return;
            }
            Event::Question(question) => {
                view.open(ViewName::Is("question"), place.at);
                (question.name, question.kind, question.class)
            }
            Event::Record(section, record) => {
                let section = match section {
                    Section::Answer => "answer",
                    Section::Authority => "authority",
                    Section::Additional => "additional",
                };
                view.open(ViewName::Is(section), place.at);
                (record.name, record.kind, record.class)
            }
        };
        let name_span = Span {
            start: place.at.start,
            end: place.at.start.saturating_add(name.wire.len()),
        };
        view.field(ViewName::Is("name"), name_span, place.bytes(name_span));
        let at = name_span.end;
        for (name, from, to, value) in [
            ("kind", 0, 2, u128::from(kind)),
            ("class", 2, 4, u128::from(class)),
        ] {
            view.field(
                ViewName::Is(name),
                Span {
                    start: at.saturating_add(from),
                    end: at.saturating_add(to),
                },
                Value::Number(value),
            );
        }
        if let Event::Record(_, record) = found {
            view.field(
                ViewName::Is("ttl"),
                Span {
                    start: at.saturating_add(4),
                    end: at.saturating_add(8),
                },
                Value::Number(u128::from(record.ttl)),
            );
            view.field(
                ViewName::Is("length"),
                Span {
                    start: at.saturating_add(8),
                    end: at.saturating_add(10),
                },
                Value::Number(record.data.len() as u128),
            );
            let data = Span {
                start: at.saturating_add(10),
                end: place.at.end,
            };
            view.field(ViewName::Is("data"), data, place.bytes(data));
        }
        view.close();
    }
}

enum Piece<'a> {
    Header([u8; 12]),
    Question([u8; 4]),
    Record([u8; 10]),
    Bytes(&'a [u8]),
}

impl Piece<'_> {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Header(bytes) => bytes,
            Self::Question(bytes) => bytes,
            Self::Record(bytes) => bytes,
            Self::Bytes(bytes) => bytes,
        }
    }
}

struct Pieces<'a> {
    value: &'a Message<'a>,
    bytes: &'a [u8],
    header: Option<Header>,
    section: usize,
    index: usize,
    part: u8,
}

impl<'a> Pieces<'a> {
    fn new(value: &'a Message<'a>, bytes: &'a [u8], header: Header) -> Self {
        Self {
            value,
            bytes,
            header: Some(header),
            section: 0,
            index: 0,
            part: 0,
        }
    }

    fn next(&mut self) -> Option<Piece<'a>> {
        if let Some(header) = self.header.take() {
            let [a, b] = header.id.to_be_bytes();
            let [c, d] = header.flags.to_be_bytes();
            let [e, f] = header.questions.to_be_bytes();
            let [g, h] = header.answers.to_be_bytes();
            let [i, j] = header.authorities.to_be_bytes();
            let [k, l] = header.additionals.to_be_bytes();
            return Some(Piece::Header([a, b, c, d, e, f, g, h, i, j, k, l]));
        }
        if self.section == 0 {
            if let Some(question) = self.value.questions.get(self.index) {
                if self.part == 0 {
                    self.part = 1;
                    return Some(Piece::Bytes(question.name.wire.of(self.bytes)?));
                }
                self.part = 0;
                self.index = self.index.saturating_add(1);
                let [a, b] = question.kind.to_be_bytes();
                let [c, d] = question.class.to_be_bytes();
                return Some(Piece::Question([a, b, c, d]));
            }
            self.section = 1;
            self.index = 0;
        }
        let sections = [
            self.value.answers,
            self.value.authorities,
            self.value.additionals,
        ];
        while let Some(records) = sections.get(self.section.saturating_sub(1)) {
            let Some(record) = records.get(self.index) else {
                self.section = self.section.saturating_add(1);
                self.index = 0;
                continue;
            };
            match self.part {
                0 => {
                    self.part = 1;
                    return Some(Piece::Bytes(record.name.wire.of(self.bytes)?));
                }
                1 => {
                    self.part = 2;
                    let [a, b] = record.kind.to_be_bytes();
                    let [c, d] = record.class.to_be_bytes();
                    let [e, f, g, h] = record.ttl.to_be_bytes();
                    let [i, j] = u16::try_from(record.data.len()).ok()?.to_be_bytes();
                    return Some(Piece::Record([a, b, c, d, e, f, g, h, i, j]));
                }
                _ => {
                    self.part = 0;
                    self.index = self.index.saturating_add(1);
                    return Some(Piece::Bytes(record.data.of(self.bytes)?));
                }
            }
        }
        None
    }
}

/// Writes the validated message, filling any amount of output room.
pub struct WriteMessage<'a> {
    pieces: Pieces<'a>,
    current: Option<Piece<'a>>,
    at: usize,
}

impl Emit for WriteMessage<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        loop {
            if self.current.is_none() {
                self.current = self.pieces.next();
                self.at = 0;
            }
            let Some(piece) = &self.current else {
                return (written, true);
            };
            let bytes = piece.bytes();
            let take = bytes
                .len()
                .saturating_sub(self.at)
                .min(out.len().saturating_sub(written));
            let end = self.at.saturating_add(take);
            let output_end = written.saturating_add(take);
            if let (Some(from), Some(to)) =
                (bytes.get(self.at..end), out.get_mut(written..output_end))
            {
                to.copy_from_slice(from);
            }
            self.at = end;
            written = output_end;
            if self.at < bytes.len() {
                return (written, false);
            }
            self.current = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use hickory_proto::op::{Header as OtherHeader, Message as OtherMessage, Query};
    use hickory_proto::rr::{RData, Record as OtherRecord};
    use hickory_proto::serialize::binary::{BinDecodable, BinDecoder};
    use std::string::String;
    use std::vec::Vec;

    #[test]
    fn packet_views_name_every_message_field_at_the_independent_decoders_boundaries()
    -> Result<(), Error> {
        use crate::drive::{Kept, Tree};
        use fictionet_codec::view::{Print, read};
        use hickory_proto::op::OpCode;
        use hickory_proto::rr::{Name as OtherName, RecordType, rdata};

        let name = OtherName::from_ascii("www.example.test.").map_err(|_| Error::Name)?;
        let mut message = OtherMessage::response(0x1234, OpCode::Query);
        message
            .queries
            .push(Query::query(name.clone(), RecordType::A));
        let record =
            OtherRecord::from_rdata(name.clone(), 300, RData::A(rdata::A::new(192, 0, 2, 7)));
        message.answers.push(record.clone());
        message.authorities.push(record.clone());
        message.additionals.push(record);
        let encoded = message.to_vec().map_err(|_| Error::Rdata)?;

        for base in [0usize, 7] {
            let mut wire = vec![0; base];
            wire.extend_from_slice(&encoded);
            let mut tree = Tree::default();
            assert_eq!(
                read(&mut Message::parser(), &wire, base, &mut tree)?,
                wire.len()
            );
            tree.closed();
            tree.covers(Span {
                start: base,
                end: wire.len(),
            });
            let mut decoder = BinDecoder::new(&encoded);
            OtherHeader::read(&mut decoder).map_err(|_| Error::Rdata)?;
            let mut expected = Vec::new();
            for (index, field) in [
                "id",
                "flags",
                "questions",
                "answers",
                "authorities",
                "additionals",
            ]
            .into_iter()
            .enumerate()
            {
                expected.push((
                    [ViewName::Is("header"), ViewName::Is(field)],
                    Span {
                        start: base + index * 2,
                        end: base + (index + 1) * 2,
                    },
                ));
            }
            let mut compressed = false;
            for section in ["question", "answer", "authority", "additional"] {
                let start = decoder.index();
                let mut name_decoder =
                    decoder.clone(u16::try_from(start).map_err(|_| Error::Length)?);
                let decoded_name = OtherName::read(&mut name_decoder).map_err(|_| Error::Name)?;
                let name_end = name_decoder.index();
                if section == "question" {
                    Query::read(&mut decoder).map_err(|_| Error::Rdata)?;
                } else {
                    OtherRecord::read(&mut decoder).map_err(|_| Error::Rdata)?;
                }
                let end = decoder.index();
                compressed |= name_end - start < decoded_name.len();
                let fields = if section == "question" {
                    vec![
                        ("name", start, name_end),
                        ("kind", name_end, name_end + 2),
                        ("class", name_end + 2, end),
                    ]
                } else {
                    vec![
                        ("name", start, name_end),
                        ("kind", name_end, name_end + 2),
                        ("class", name_end + 2, name_end + 4),
                        ("ttl", name_end + 4, name_end + 8),
                        ("length", name_end + 8, name_end + 10),
                        ("data", name_end + 10, end),
                    ]
                };
                for (field, from, to) in fields {
                    expected.push((
                        [ViewName::Is(section), ViewName::Is(field)],
                        Span {
                            start: base + from,
                            end: base + to,
                        },
                    ));
                }

                let mut name_view = Tree::default();
                let prefix = encoded.get(..start).ok_or(Flaw::Span)?;
                assert_eq!(
                    read(
                        &mut Name::parser(prefix),
                        &wire,
                        base + start,
                        &mut name_view
                    )?,
                    base + name_end
                );
                name_view.closed();
                assert_eq!(name_view.leaves.len(), 1);
                let leaf = name_view.leaves.first().ok_or(Flaw::Span)?;
                assert_eq!(leaf.path, [ViewName::Is("name")]);
                assert_eq!(
                    leaf.span,
                    Span {
                        start: base + start,
                        end: base + name_end
                    }
                );
                assert_eq!(
                    leaf.value,
                    Kept::Bytes(encoded.get(start..name_end).ok_or(Flaw::Span)?.to_vec())
                );
                let (used, found) =
                    Name::parser(prefix).feed(encoded.get(start..).ok_or(Flaw::Span)?)?;
                let found = found.found().ok_or(Flaw::Cut)?;
                assert_eq!(used, name_end - start);
                assert_eq!(
                    found.labels(&encoded)?.collect::<Vec<_>>(),
                    decoded_name.iter().collect::<Vec<_>>()
                );
            }
            assert!(compressed);
            assert!(decoder.is_empty());
            assert_eq!(tree.leaves.len(), expected.len());
            for (leaf, (path, span)) in tree.leaves.iter().zip(expected) {
                assert_eq!(leaf.path, path);
                assert_eq!(leaf.span, span);
                let bytes = span.of(&wire).ok_or(Flaw::Span)?;
                match &leaf.value {
                    Kept::Number(value) => assert_eq!(
                        *value,
                        bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b))
                    ),
                    value => assert_eq!(*value, Kept::Bytes(bytes.to_vec())),
                }
            }
            let mut print = Print::new(String::new());
            read(&mut Message::parser(), &wire, base, &mut print)?;
            println!("{}", print.finish().map_err(|_| Error::Length)?);
        }
        Ok(())
    }

    struct Fields {
        bytes: Vec<u8>,
        questions: Vec<Question>,
        records: [Vec<Record>; 3],
    }

    impl Fields {
        fn new() -> Self {
            Self {
                bytes: vec![0; 12],
                questions: Vec::new(),
                records: Default::default(),
            }
        }

        fn name(&mut self, wire: &[u8]) -> Name {
            let start = self.bytes.len();
            self.bytes.extend_from_slice(wire);
            Name {
                wire: Span {
                    start,
                    end: self.bytes.len(),
                },
            }
        }

        fn question(&mut self, wire: &[u8], kind: u16, class: u16) {
            let name = self.name(wire);
            self.bytes.extend_from_slice(&kind.to_be_bytes());
            self.bytes.extend_from_slice(&class.to_be_bytes());
            self.questions.push(Question { name, kind, class });
        }

        fn record(
            &mut self,
            section: usize,
            wire: &[u8],
            kind: u16,
            class: u16,
            ttl: u32,
            data: &[u8],
        ) -> Result<(), Error> {
            let name = self.name(wire);
            self.bytes.extend_from_slice(&kind.to_be_bytes());
            self.bytes.extend_from_slice(&class.to_be_bytes());
            self.bytes.extend_from_slice(&ttl.to_be_bytes());
            self.bytes.extend_from_slice(
                &u16::try_from(data.len())
                    .map_err(|_| Error::Length)?
                    .to_be_bytes(),
            );
            let start = self.bytes.len();
            self.bytes.extend_from_slice(data);
            self.records
                .get_mut(section)
                .ok_or(Error::Length)?
                .push(Record {
                    name,
                    kind,
                    class,
                    ttl,
                    data: Span {
                        start,
                        end: self.bytes.len(),
                    },
                });
            Ok(())
        }

        fn message(&self, id: u16, flags: u16) -> Message<'_> {
            let [answers, authorities, additionals] = &self.records;
            Message {
                id,
                flags,
                questions: &self.questions,
                answers,
                authorities,
                additionals,
            }
        }
    }

    fn written<E: Emit>(make: impl Fn() -> Result<E, Error>) -> Result<Vec<u8>, Error> {
        let whole = emit_in(make()?, 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(make()?, room), whole);
        }
        Ok(whole)
    }

    fn events(input: &[u8]) -> Result<Vec<Event>, Error> {
        let mut parser = Message::parser();
        let mut rest = input;
        let mut out = Vec::new();
        while !rest.is_empty() {
            let (used, fed) = parser.feed(rest)?;
            let last = fed.is_last();
            if let Some(value) = fed.found() {
                out.push(value);
            }
            if used == 0 {
                return Err(Error::Length);
            }
            rest = rest.get(used..).ok_or(Flaw::Span)?;
            if last {
                assert!(matches!(parser.feed(rest)?, (0, Fed::Nothing)));
                break;
            }
        }
        parser.end()?;
        if !rest.is_empty() {
            return Err(Error::Length);
        }
        Ok(out)
    }

    fn check_message(
        fields: &Fields,
        id: u16,
        flags: u16,
        independent: bool,
    ) -> Result<Vec<u8>, Error> {
        let value = fields.message(id, flags);
        let wire = written(|| value.emitter(&fields.bytes))?;
        let header = Header {
            id,
            flags,
            questions: u16::try_from(fields.questions.len()).map_err(|_| Error::Length)?,
            answers: u16::try_from(value.answers.len()).map_err(|_| Error::Length)?,
            authorities: u16::try_from(value.authorities.len()).map_err(|_| Error::Length)?,
            additionals: u16::try_from(value.additionals.len()).map_err(|_| Error::Length)?,
        };
        let mut wanted = vec![Event::Header(header)];
        wanted.extend(fields.questions.iter().copied().map(Event::Question));
        for (section, records) in [
            (Section::Answer, value.answers),
            (Section::Authority, value.authorities),
            (Section::Additional, value.additionals),
        ] {
            for &record in records {
                let length_at = record.data.start.checked_sub(2).ok_or(Error::Length)?;
                assert_eq!(usize::from(word(&wire, length_at)?), record.data.len());
                wanted.push(Event::Record(section, record));
            }
        }
        assert_eq!(events(&wire)?, wanted);
        let cut = same_however_cut(Message::parser, &wire, |_, _, event, last, tokens| {
            tokens.push(Token::Mark(format!("{event:?} {last}")));
        })?;
        assert_eq!(cut.len(), wanted.len());
        if independent {
            agree_with_hickory(&wanted, &wire)?;
        }
        Ok(wire)
    }

    fn agree_with_hickory(wanted: &[Event], wire: &[u8]) -> Result<(), Error> {
        let mut decoder = BinDecoder::new(wire);
        for event in wanted {
            match event {
                Event::Header(header) => {
                    let other = OtherHeader::read(&mut decoder).map_err(|_| Error::Rdata)?;
                    assert_eq!(other.metadata.id, header.id);
                    assert_eq!(
                        u8::from(other.metadata.op_code),
                        ((header.flags >> 11) & 15) as u8
                    );
                    assert_eq!(other.metadata.authoritative, header.flags & 0x0400 != 0);
                    assert_eq!(other.metadata.truncation, header.flags & 0x0200 != 0);
                    assert_eq!(other.metadata.recursion_desired, header.flags & 0x0100 != 0);
                    assert_eq!(
                        other.metadata.recursion_available,
                        header.flags & 0x0080 != 0
                    );
                    assert_eq!(other.metadata.authentic_data, header.flags & 0x0020 != 0);
                    assert_eq!(other.metadata.checking_disabled, header.flags & 0x0010 != 0);
                    assert_eq!(other.counts.queries, header.questions);
                    assert_eq!(other.counts.answers, header.answers);
                    assert_eq!(other.counts.authorities, header.authorities);
                    assert_eq!(other.counts.additionals, header.additionals);
                }
                Event::Question(question) => {
                    let other = Query::read(&mut decoder).map_err(|_| Error::Rdata)?;
                    assert!(question.name.labels(wire)?.eq(other.name().iter()));
                    assert_eq!(u16::from(other.query_type()), question.kind);
                    assert_eq!(u16::from(other.query_class()), question.class);
                }
                Event::Record(_, record) => {
                    let other = OtherRecord::read(&mut decoder).map_err(|_| Error::Rdata)?;
                    assert!(record.name.labels(wire)?.eq(other.name.iter()));
                    assert_eq!(u16::from(other.record_type()), record.kind);
                    assert_eq!(u16::from(other.dns_class), record.class);
                    assert_eq!(other.ttl, record.ttl);
                    assert_eq!(decoder.index(), record.data.end);
                    match &other.data {
                        RData::A(address) => {
                            assert_eq!(record.data.of(wire), Some(address.0.octets().as_slice()))
                        }
                        RData::AAAA(address) => {
                            assert_eq!(record.data.of(wire), Some(address.0.octets().as_slice()))
                        }
                        _ => {}
                    }
                }
            }
        }
        assert!(decoder.is_empty());
        let other = OtherMessage::from_vec(wire).map_err(|_| Error::Rdata)?;
        let compressed = other.to_vec().map_err(|_| Error::Rdata)?;
        let parsed = events(&compressed)?;
        let mut questions = Vec::new();
        let mut records: [Vec<Record>; 3] = Default::default();
        let mut head = None;
        for event in parsed {
            match event {
                Event::Header(value) => head = Some(value),
                Event::Question(value) => questions.push(value),
                Event::Record(section, value) => {
                    let index = match section {
                        Section::Answer => 0,
                        Section::Authority => 1,
                        Section::Additional => 2,
                    };
                    records.get_mut(index).ok_or(Error::Length)?.push(value);
                }
            }
        }
        let header = head.ok_or(Flaw::Cut)?;
        let [answers, authorities, additionals] = &records;
        let value = Message {
            id: header.id,
            flags: header.flags,
            questions: &questions,
            answers,
            authorities,
            additionals,
        };
        let emitted = written(|| value.emitter(&compressed))?;
        assert_eq!(
            OtherMessage::from_vec(&emitted).map_err(|_| Error::Rdata)?,
            other
        );
        Ok(())
    }

    #[test]
    fn headers_roundtrip_and_counts_agree_with_hickory() -> Result<(), Error> {
        for id in [0, 37, u16::MAX] {
            for flags in [0, 0x0100, 0x8583, 0x0030, 0x780f] {
                let header = Header {
                    id,
                    flags,
                    questions: 2,
                    answers: 7,
                    authorities: 0,
                    additionals: u16::MAX,
                };
                let wire = written(|| Header::emitter(&header, &[]))?;
                assert_eq!(
                    Header::parser().feed(&wire)?,
                    (wire.len(), Fed::Last(header))
                );
                same_however_cut(Header::parser, &wire, |_, _, value, last, out| {
                    out.push(Token::Mark(format!("{value:?} {last}")));
                })?;
                agree_with_hickory_header(header, &wire)?;
            }
        }
        Ok(())
    }

    fn agree_with_hickory_header(header: Header, wire: &[u8]) -> Result<(), Error> {
        let other = OtherHeader::read(&mut BinDecoder::new(wire)).map_err(|_| Error::Rdata)?;
        assert_eq!(other.metadata.id, header.id);
        assert_eq!(other.counts.queries, header.questions);
        assert_eq!(other.counts.answers, header.answers);
        assert_eq!(other.counts.authorities, header.authorities);
        assert_eq!(other.counts.additionals, header.additionals);
        Ok(())
    }

    #[test]
    fn address_rdata_roundtrips_without_reversing_network_order() -> Result<(), Error> {
        for address in [[0; 4], [192, 0, 2, 19], [255; 4]] {
            let value = A { address };
            let wire = written(|| A::emitter(&value, &[]).map_err(Into::into))?;
            assert_eq!(A::parser().feed(&wire)?, (wire.len(), Fed::Last(value)));
            same_however_cut(A::parser, &wire, |_, _, value, _, out| {
                out.push(Token::Data(value.address.to_vec()))
            })
            .map_err(Error::from)?;
        }
        for address in [
            [0; 16],
            [0x20, 1, 0x0d, 0xb8, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6],
            [255; 16],
        ] {
            let value = Aaaa { address };
            let wire = written(|| Aaaa::emitter(&value, &[]).map_err(Into::into))?;
            assert_eq!(Aaaa::parser().feed(&wire)?, (wire.len(), Fed::Last(value)));
            same_however_cut(Aaaa::parser, &wire, |_, _, value, _, out| {
                out.push(Token::Data(value.address.to_vec()))
            })
            .map_err(Error::from)?;
        }
        Ok(())
    }

    #[test]
    fn names_expand_root_literal_suffix_and_chained_pointers() -> Result<(), Error> {
        let mut prefix = vec![0; 12];
        prefix.extend_from_slice(b"\x03www\x07example\0");
        let chain = prefix.len();
        prefix.extend_from_slice(&[0xc0, 12]);
        for (wire, labels) in [
            (vec![0], vec![]),
            (b"\x03A\0\xff\0".to_vec(), vec![&b"A\0\xff"[..]]),
            (vec![0xc0, 12], vec![&b"www"[..], &b"example"[..]]),
            (
                b"\x03ftp\xc0\x10".to_vec(),
                vec![&b"ftp"[..], &b"example"[..]],
            ),
            (
                vec![0xc0, u8::try_from(chain).map_err(|_| Error::Length)?],
                vec![&b"www"[..], &b"example"[..]],
            ),
        ] {
            let name = Name {
                wire: Span {
                    start: prefix.len(),
                    end: prefix.len() + wire.len(),
                },
            };
            let mut bytes = prefix.clone();
            bytes.extend_from_slice(&wire);
            assert!(name.labels(&bytes)?.eq(labels.into_iter()));
            let encoded = written(|| name.emitter(&bytes))?;
            assert_eq!(
                Name::parser(&prefix).feed(&encoded)?,
                (encoded.len(), Fed::Last(name))
            );
            same_however_cut(
                || Name::parser(&prefix),
                &encoded,
                |_, _, value, last, out| {
                    out.push(Token::Mark(format!("{value:?} {last}")));
                },
            )?;
        }
        Ok(())
    }

    #[test]
    fn queries_empty_messages_and_all_record_shapes_roundtrip() -> Result<(), Error> {
        for flags in [0, 0x0100, 0x8180, 0x0030] {
            check_message(&Fields::new(), 17, flags, true)?;
            let mut fields = Fields::new();
            fields.question(b"\x03www\x07example\0", 1, 1);
            fields.question(&[0xc0, 12], 28, 1);
            fields.question(&[0], 255, 255);
            check_message(&fields, u16::MAX, flags, true)?;
        }
        let mut fields = Fields::new();
        fields.question(b"\x03www\x07example\0", 1, 1);
        for (kind, data) in [
            (1, vec![192, 0, 2, 19]),
            (
                28,
                vec![0x20, 1, 0x0d, 0xb8, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6],
            ),
            (2, vec![0xc0, 12]),
            (5, b"\x03ftp\xc0\x10".to_vec()),
            (12, vec![0xc0, 12]),
            (15, vec![0, 10, 0xc0, 12]),
            (6, [vec![0xc0, 12, 0xc0, 12], vec![0; 20]].concat()),
            (13, b"\x03cpu\x02os".to_vec()),
            (16, b"\0\x03a\0b\x02hi".to_vec()),
            (10, b"opaque\0\xff".to_vec()),
            (65000, b"\xc0\xffopaque".to_vec()),
        ] {
            fields.record(0, &[0xc0, 12], kind, 1, 3600, &data)?;
        }
        fields.record(1, &[0xc0, 16], 2, 1, 7200, &[0xc0, 12])?;
        fields.record(2, &[0xc0, 12], 1, 1, 60, &[192, 0, 2, 20])?;
        check_message(&fields, 29, 0x8180, true)?;
        for kind in [3, 4, 7, 8, 9, 14] {
            let mut fields = Fields::new();
            fields.question(b"\x07example\0", kind, 1);
            let data = if kind == 14 {
                &[0xc0, 12, 0xc0, 12][..]
            } else {
                &[0xc0, 12][..]
            };
            fields.record(0, &[0xc0, 12], kind, 1, 300, data)?;
            check_message(&fields, 0, 0x8000, true)?;
        }
        Ok(())
    }

    #[test]
    fn a_reserved_header_bit_is_rejected_by_both_directions() -> Result<(), Error> {
        let fields = Fields::new();
        assert!(fields.message(0, 0x40).emitter(&fields.bytes).is_err());
        let mut wire = vec![0; 12];
        *wire.get_mut(3).ok_or(Error::Length)? = 0x40;
        assert!(events(&wire).is_err());
        let header = Header {
            id: 0,
            flags: 0x40,
            questions: 0,
            answers: 0,
            authorities: 0,
            additionals: 0,
        };
        assert!(Header::emitter(&header, &[]).is_err());
        Ok(())
    }

    fn reject_name(prefix: &[u8], wire: &[u8]) -> Result<(), Error> {
        for cut in 0..=wire.len() {
            let (a, b) = wire.split_at(cut);
            let mut parser = Name::parser(prefix);
            let result = parser
                .feed(a)
                .and_then(|_| parser.feed(b))
                .and_then(|_| parser.end());
            assert!(result.is_err());
        }
        let mut bytes = prefix.to_vec();
        bytes.extend_from_slice(wire);
        let name = Name {
            wire: Span {
                start: prefix.len(),
                end: bytes.len(),
            },
        };
        assert!(name.emitter(&bytes).is_err());
        Ok(())
    }

    #[test]
    fn label_tags_lengths_and_truncated_names_are_checked() -> Result<(), Error> {
        let prefix = vec![0; 12];
        for wire in [&[0x40][..], &[0x80], &[0xff], &[3, b'a'], &[0xc0]] {
            reject_name(&prefix, wire)?;
        }
        let mut longest = Vec::new();
        for len in [63, 63, 63, 61] {
            longest.push(len);
            longest.extend(std::iter::repeat_n(b'x', usize::from(len)));
        }
        longest.push(0);
        let mut valid = Fields::new();
        valid.question(&longest, 1, 1);
        check_message(&valid, 0, 0, true)?;
        let tag = longest.get_mut(192).ok_or(Error::Length)?;
        *tag = tag.checked_add(1).ok_or(Error::Length)?;
        longest.insert(longest.len().saturating_sub(1), b'x');
        reject_name(&prefix, &longest)?;
        Ok(())
    }

    #[test]
    fn pointers_must_target_whole_earlier_names_and_expansion_is_bounded() -> Result<(), Error> {
        for target in [0, 11, 12, 13, 0x3fff] {
            let prefix = vec![0; 12];
            let target: u16 = target;
            let [high, low] = target.to_be_bytes();
            reject_name(&prefix, &[high | 0xc0, low])?;
        }
        let mut prefix = vec![0; 12];
        prefix.extend_from_slice(&[0xc0, 12]);
        reject_name(&prefix, &[0xc0, 12])?;
        let mut prefix = vec![0; 12];
        prefix.extend_from_slice(&[3, b'a', b'b']);
        reject_name(&prefix, &[0xc0, 12])?;
        let mut prefix = vec![0; 12];
        for _ in 0..3 {
            prefix.push(63);
            prefix.extend_from_slice(&[b'x'; 63]);
        }
        prefix.push(61);
        prefix.extend_from_slice(&[b'x'; 61]);
        prefix.push(0);
        reject_name(&prefix, &[1, b'y', 0xc0, 12])?;
        Ok(())
    }

    #[test]
    fn record_data_has_the_size_and_shape_its_type_requires() -> Result<(), Error> {
        for (kind, data) in [
            (1, vec![]),
            (1, vec![0; 3]),
            (1, vec![0; 5]),
            (28, vec![0; 15]),
            (28, vec![0; 17]),
            (2, vec![]),
            (2, vec![0xc0]),
            (5, vec![0, 0]),
            (12, vec![3, b'a']),
            (15, vec![0, 1]),
            (15, vec![0, 1, 0, 0]),
            (6, vec![0; 21]),
            (6, vec![0; 23]),
            (14, vec![0]),
            (14, vec![0, 0, 0]),
            (13, vec![0]),
            (13, vec![0, 0, 0]),
            (13, vec![0, 2, b'a']),
            (16, vec![]),
            (16, vec![2, b'a']),
            (11, vec![0; 4]),
        ] {
            let mut fields = Fields::new();
            fields.record(0, &[0], kind, 1, 0, &data)?;
            assert!(fields.message(0, 0x8000).emitter(&fields.bytes).is_err());
            let header = Header {
                id: 0,
                flags: 0x8000,
                questions: 0,
                answers: 1,
                authorities: 0,
                additionals: 0,
            };
            let mut wire = emit_in(Header::emitter(&header, &[])?, 7);
            wire.extend_from_slice(fields.bytes.get(12..).ok_or(Flaw::Span)?);
            for cut in 0..=wire.len() {
                let mut parser = Message::parser();
                let (a, b) = wire.split_at(cut);
                let mut error = false;
                for chunk in [a, b] {
                    let mut rest = chunk;
                    while !rest.is_empty() && !error {
                        match parser.feed(rest) {
                            Ok((used, _)) if used > 0 => {
                                rest = rest.get(used..).ok_or(Flaw::Span)?
                            }
                            _ => error = true,
                        }
                    }
                }
                assert!(error || parser.end().is_err());
            }
        }
        for (kind, class, data) in [
            (10, 1, vec![]),
            (65000, 1, vec![]),
            (1, 65000, vec![0]),
            (28, 65000, vec![0]),
            (11, 1, vec![0; 5]),
        ] {
            let mut fields = Fields::new();
            fields.record(0, &[0], kind, class, u32::MAX, &data)?;
            check_message(&fields, 0, 0x8000, false)?;
        }
        Ok(())
    }

    #[test]
    fn incomplete_messages_and_overstated_counts_do_not_finish() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\x07example\0", 28, 1);
        fields.record(0, &[0xc0, 12], 28, 1, 300, &[0; 16])?;
        let wire = check_message(&fields, 13, 0x8180, true)?;
        for cut in 1..wire.len() {
            assert!(events(wire.get(..cut).ok_or(Flaw::Span)?).is_err());
        }
        for at in [4, 6, 8, 10] {
            let mut excessive = wire.clone();
            let count = word(&excessive, at)?.checked_add(1).ok_or(Error::Length)?;
            excessive
                .get_mut(at..at + 2)
                .ok_or(Flaw::Span)?
                .copy_from_slice(&count.to_be_bytes());
            assert!(events(&excessive).is_err());
        }
        Ok(())
    }

    #[test]
    fn counts_lengths_and_payload_spans_must_be_representable() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(&[0], 1, 1);
        let question = *fields.questions.first().ok_or(Error::Length)?;
        fields.questions = vec![question; usize::from(u16::MAX) + 1];
        assert!(fields.message(0, 0).emitter(&fields.bytes).is_err());
        let mut fields = Fields::new();
        fields.record(0, &[0], 65000, 1, 0, &[])?;
        for span in [
            Span { start: 2, end: 1 },
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
            Span {
                start: 0,
                end: 65536,
            },
        ] {
            let record = fields
                .records
                .get_mut(0)
                .and_then(|r| r.first_mut())
                .ok_or(Error::Length)?;
            record.data = span;
            assert!(fields.message(0, 0x8000).emitter(&fields.bytes).is_err());
            assert!(Name { wire: span }.emitter(&fields.bytes).is_err());
        }
        let mut bytes = vec![0; 65536];
        *bytes.first_mut().ok_or(Error::Length)? = 0;
        let record = Record {
            name: Name {
                wire: Span { start: 0, end: 1 },
            },
            kind: 65000,
            class: 1,
            ttl: 0,
            data: Span {
                start: 0,
                end: bytes.len(),
            },
        };
        let value = Message {
            id: 0,
            flags: 0,
            questions: &[],
            answers: &[record],
            authorities: &[],
            additionals: &[],
        };
        assert!(value.emitter(&bytes).is_err());
        Ok(())
    }

    #[test]
    fn pointers_near_the_address_boundary_can_expand_beyond_it() -> Result<(), Error> {
        for compressed_root in [false, true] {
            let mut fields = Fields::new();
            fields.record(0, &[0], 65000, 1, 0, &vec![0; 16360])?;
            let target = fields.bytes.len();
            let mut name = Vec::new();
            for len in [63, 63, 63, 61] {
                name.push(len);
                name.extend(std::iter::repeat_n(b'x', usize::from(len)));
            }
            if compressed_root {
                name.extend_from_slice(&[0xc0, 12]);
            } else {
                name.push(0);
            }
            fields.record(0, &name, 1, 1, 0, &[192, 0, 2, 1])?;
            let [high, low] = u16::try_from(target)
                .map_err(|_| Error::Length)?
                .to_be_bytes();
            fields.record(0, &[high | 0xc0, low], 1, 1, 0, &[192, 0, 2, 2])?;
            check_message(&fields, 0, 0x8000, true)?;
        }
        Ok(())
    }

    #[test]
    fn large_opaque_data_does_not_grow_compression_history() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.record(0, &[0], 65000, 1, 0, &vec![0xff; 60000])?;
        fields.record(0, &[0xc0, 12], 1, 1, 0, &[192, 0, 2, 1])?;
        let wire = check_message(&fields, 0, 0x8000, true)?;
        let mut parser = Message::parser();
        let mut rest = wire.as_slice();
        while !rest.is_empty() {
            let (used, _) = parser.feed(rest)?;
            assert!(used > 0);
            rest = rest.get(used..).ok_or(Flaw::Span)?;
            assert!(parser.prefix.len() <= 16384 + 255);
        }
        Ok(())
    }

    #[test]
    fn reset_starts_a_new_message_without_using_the_next_header_early() -> Result<(), Error> {
        let mut fields = Fields::new();
        fields.question(b"\x07example\0", 1, 1);
        let one = fields.message(3, 0x0100);
        let two = fields.message(5, 0x8180);
        let stream = [
            written(|| one.emitter(&fields.bytes))?,
            written(|| two.emitter(&fields.bytes))?,
        ]
        .concat();
        let tokens = same_however_cut(Message::parser, &stream, |_, _, value, last, out| {
            out.push(Token::Mark(format!("{value:?} {last}")));
        })?;
        assert_eq!(tokens.len(), 2 * (1 + fields.questions.len()));
        Ok(())
    }
}
