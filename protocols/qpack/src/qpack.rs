//! QPACK instructions and field lines, RFC 9204.
//! Parsers retain positions and Huffman flags; the connection table owns decoded entries.
use fictionet_codec::Emit;
use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Fed, Parse, Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;
use fictionet_proto_hpack::hpack::Literal;
use fictionet_proto_huffman::huffman::{self, Decode, Encode};
use fictionet_proto_prefix_int::prefix_int::{self, Integer, PutInteger};
extern crate alloc;
use alloc::vec::Vec;
/// What each entry adds to the size of the dynamic table, over the bytes
/// of its name and value (RFC 9204 section 3.2.1).
pub const ENTRY_OVERHEAD: u64 = 32;

/// The HTTP/3 error codes for QPACK failures (RFC 9204 section 6).
pub mod error_code {
    /// A field section could not be decoded.
    pub const DECOMPRESSION_FAILED: u64 = 0x200;
    /// An encoder stream instruction could not be read or applied.
    pub const ENCODER_STREAM_ERROR: u64 = 0x201;
    /// A decoder stream instruction could not be read or applied.
    pub const DECODER_STREAM_ERROR: u64 = 0x202;
}

/// How many entries the static table has.
const STATIC_ENTRIES: u64 = 99;

pub(crate) const STATIC_BYTES: [u8; 2026] = *b":authority:path/age0content-dispositioncontent-length0cookiedateetagif-modified-sinceif-none-matchlast-modifiedlinklocationrefererset-cookie:methodCONNECT:methodDELETE:methodGET:methodHEAD:methodOPTIONS:methodPOST:methodPUT:schemehttp:schemehttps:status103:status200:status304:status404:status503accept*/*acceptapplication/dns-messageaccept-encodinggzip, deflate, braccept-rangesbytesaccess-control-allow-headerscache-controlaccess-control-allow-headerscontent-typeaccess-control-allow-origin*cache-controlmax-age=0cache-controlmax-age=2592000cache-controlmax-age=604800cache-controlno-cachecache-controlno-storecache-controlpublic, max-age=31536000content-encodingbrcontent-encodinggzipcontent-typeapplication/dns-messagecontent-typeapplication/javascriptcontent-typeapplication/jsoncontent-typeapplication/x-www-form-urlencodedcontent-typeimage/gifcontent-typeimage/jpegcontent-typeimage/pngcontent-typetext/csscontent-typetext/html; charset=utf-8content-typetext/plaincontent-typetext/plain;charset=utf-8rangebytes=0-strict-transport-securitymax-age=31536000strict-transport-securitymax-age=31536000; includesubdomainsstrict-transport-securitymax-age=31536000; includesubdomains; preloadvaryaccept-encodingvaryoriginx-content-type-optionsnosniffx-xss-protection1; mode=block:status100:status204:status206:status302:status400:status403:status421:status425:status500accept-languageaccess-control-allow-credentialsFALSEaccess-control-allow-credentialsTRUEaccess-control-allow-headers*access-control-allow-methodsgetaccess-control-allow-methodsget, post, optionsaccess-control-allow-methodsoptionsaccess-control-expose-headerscontent-lengthaccess-control-request-headerscontent-typeaccess-control-request-methodgetaccess-control-request-methodpostalt-svcclearauthorizationcontent-security-policyscript-src 'none'; object-src 'none'; base-uri 'none'early-data1expect-ctforwardedif-rangeoriginpurposeprefetchservertiming-allow-origin*upgrade-insecure-requests1user-agentx-forwarded-forx-frame-optionsdenyx-frame-optionssameorigin";

pub(crate) const STATIC_ROWS: [(u16, u16, u16, u16); 99] = [
    (0, 10, 10, 0),
    (10, 5, 15, 1),
    (16, 3, 19, 1),
    (20, 19, 39, 0),
    (39, 14, 53, 1),
    (54, 6, 60, 0),
    (60, 4, 64, 0),
    (64, 4, 68, 0),
    (68, 17, 85, 0),
    (85, 13, 98, 0),
    (98, 13, 111, 0),
    (111, 4, 115, 0),
    (115, 8, 123, 0),
    (123, 7, 130, 0),
    (130, 10, 140, 0),
    (140, 7, 147, 7),
    (154, 7, 161, 6),
    (167, 7, 174, 3),
    (177, 7, 184, 4),
    (188, 7, 195, 7),
    (202, 7, 209, 4),
    (213, 7, 220, 3),
    (223, 7, 230, 4),
    (234, 7, 241, 5),
    (246, 7, 253, 3),
    (256, 7, 263, 3),
    (266, 7, 273, 3),
    (276, 7, 283, 3),
    (286, 7, 293, 3),
    (296, 6, 302, 3),
    (305, 6, 311, 23),
    (334, 15, 349, 17),
    (366, 13, 379, 5),
    (384, 28, 412, 13),
    (425, 28, 453, 12),
    (465, 27, 492, 1),
    (493, 13, 506, 9),
    (515, 13, 528, 15),
    (543, 13, 556, 14),
    (570, 13, 583, 8),
    (591, 13, 604, 8),
    (612, 13, 625, 24),
    (649, 16, 665, 2),
    (667, 16, 683, 4),
    (687, 12, 699, 23),
    (722, 12, 734, 22),
    (756, 12, 768, 16),
    (784, 12, 796, 33),
    (829, 12, 841, 9),
    (850, 12, 862, 10),
    (872, 12, 884, 9),
    (893, 12, 905, 8),
    (913, 12, 925, 24),
    (949, 12, 961, 10),
    (971, 12, 983, 24),
    (1007, 5, 1012, 8),
    (1020, 25, 1045, 16),
    (1061, 25, 1086, 35),
    (1121, 25, 1146, 44),
    (1190, 4, 1194, 15),
    (1209, 4, 1213, 6),
    (1219, 22, 1241, 7),
    (1248, 16, 1264, 13),
    (1277, 7, 1284, 3),
    (1287, 7, 1294, 3),
    (1297, 7, 1304, 3),
    (1307, 7, 1314, 3),
    (1317, 7, 1324, 3),
    (1327, 7, 1334, 3),
    (1337, 7, 1344, 3),
    (1347, 7, 1354, 3),
    (1357, 7, 1364, 3),
    (1367, 15, 1382, 0),
    (1382, 32, 1414, 5),
    (1419, 32, 1451, 4),
    (1455, 28, 1483, 1),
    (1484, 28, 1512, 3),
    (1515, 28, 1543, 18),
    (1561, 28, 1589, 7),
    (1596, 29, 1625, 14),
    (1639, 30, 1669, 12),
    (1681, 29, 1710, 3),
    (1713, 29, 1742, 4),
    (1746, 7, 1753, 5),
    (1758, 13, 1771, 0),
    (1771, 23, 1794, 53),
    (1847, 10, 1857, 1),
    (1858, 9, 1867, 0),
    (1867, 9, 1876, 0),
    (1876, 8, 1884, 0),
    (1884, 6, 1890, 0),
    (1890, 7, 1897, 8),
    (1905, 6, 1911, 0),
    (1911, 19, 1930, 1),
    (1931, 25, 1956, 1),
    (1957, 10, 1967, 0),
    (1967, 15, 1982, 0),
    (1982, 15, 1997, 4),
    (2001, 15, 2016, 10),
];

/// The static table (RFC 9204 Appendix A): the name and value at `index`,
/// if there is one.
pub fn static_entry(index: u64) -> Option<(&'static [u8], &'static [u8])> {
    let index = usize::try_from(index).ok()?;
    let &(name_start, name_len, value_start, value_len) = STATIC_ROWS.get(index)?;
    let name_start = usize::from(name_start);
    let name_end = name_start.checked_add(usize::from(name_len))?;
    let value_start = usize::from(value_start);
    let value_end = value_start.checked_add(usize::from(value_len))?;
    let name = STATIC_BYTES.get(name_start..name_end)?;
    let value = STATIC_BYTES.get(value_start..value_end)?;
    Some((name, value))
}

/// The index of the static entry with this name and value.
pub fn static_find(name: &[u8], value: &[u8]) -> Option<u64> {
    let mut index = 0u64;
    while index < STATIC_ENTRIES && !static_matches(index, name, value) {
        index = index.saturating_add(1);
    }
    if index < STATIC_ENTRIES {
        Some(index)
    } else {
        None
    }
}

/// The index of the first static entry with this name.
pub fn static_find_name(name: &[u8]) -> Option<u64> {
    let mut index = 0u64;
    while index < STATIC_ENTRIES && !static_name_matches(index, name) {
        index = index.saturating_add(1);
    }
    if index < STATIC_ENTRIES {
        Some(index)
    } else {
        None
    }
}

fn fixed(index: u64) -> Result<(&'static [u8], &'static [u8]), Error> {
    static_entry(index).ok_or(Error::StaticIndex(index))
}

fn below(base: u64, index: u64) -> Option<u64> {
    base.checked_sub(1)?.checked_sub(index)
}

fn static_matches(index: u64, name: &[u8], value: &[u8]) -> bool {
    match static_entry(index) {
        Some((entry_name, entry_value)) => entry_name == name && entry_value == value,
        None => false,
    }
}

fn static_name_matches(index: u64, name: &[u8]) -> bool {
    match static_entry(index) {
        Some((entry_name, _)) => entry_name == name,
        None => false,
    }
}

/// Why bytes are not what a QPACK reader reads, why an instruction cannot
/// be applied, or why a value cannot be written. An error on the encoder
/// stream closes the connection with
/// [`error_code::ENCODER_STREAM_ERROR`], one on the decoder stream with
/// [`error_code::DECODER_STREAM_ERROR`], and one in a field section with
/// [`error_code::DECOMPRESSION_FAILED`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ended inside an instruction, a prefix or a field line.
    Cut,
    /// An integer does not fit 64 bits.
    Integer,
    /// The strings of one instruction or field line are longer than the
    /// position range, or the absolute insert count exceeds 64 bits.
    TooLong,
    /// A Huffman-coded string has a bad code or bad padding.
    Huffman,
    /// A reference to a static entry that does not exist.
    StaticIndex(u64),
    /// A reference to a dynamic entry that does not exist, was evicted, or
    /// is at or past the section's Required Insert Count. The number is
    /// the index as sent.
    DynamicIndex(u64),
    /// An encoded Required Insert Count that no count could have.
    InsertCount,
    /// A Base below zero.
    Base,
    /// A table capacity above the maximum.
    Capacity(u64),
    /// An entry larger than the table's capacity.
    EntryTooLarge,
    /// An Insert Count Increment of 0.
    ZeroIncrement,
    /// For a writer: a text that is not in the bytes it was given with.
    Text,
    /// Storage for the table could not be allocated.
    Memory,
}

impl From<prefix_int::Error> for Error {
    fn from(error: prefix_int::Error) -> Error {
        match error {
            prefix_int::Error::Cut => Error::Cut,
            prefix_int::Error::Overflow | prefix_int::Error::Flags => Error::Integer,
        }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Cut => f.write_str("the input ended inside a QPACK value"),
            Error::Integer => f.write_str("an integer too large"),
            Error::TooLong => f.write_str("a QPACK position or insert count exceeds its range"),
            Error::Huffman => f.write_str("a bad Huffman code"),
            Error::StaticIndex(index) => write!(f, "no static entry {index}"),
            Error::DynamicIndex(index) => write!(f, "no dynamic entry at index {index}"),
            Error::InsertCount => f.write_str("a bad Required Insert Count"),
            Error::Base => f.write_str("a Base below zero"),
            Error::Capacity(capacity) => write!(f, "table capacity {capacity} above the maximum"),
            Error::EntryTooLarge => f.write_str("an entry larger than the table capacity"),
            Error::ZeroIncrement => f.write_str("an Insert Count Increment of 0"),
            Error::Text => f.write_str("a text outside its bytes"),
            Error::Memory => f.write_str("no memory for the table to grow"),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug)]
struct Words {
    length: Integer,
    decode: Decode,
    coded: bool,
    body: bool,
    left: u64,
    start: usize,
    used: usize,
    prefix: u8,
    done: bool,
    out: Option<Result<Fed<Literal>, Error>>,
}
impl Words {
    const fn new(prefix: u8) -> Self {
        Self {
            length: Integer::new(prefix),
            decode: Decode::new(),
            coded: false,
            body: false,
            left: 0,
            start: 0,
            used: 0,
            prefix,
            done: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Literal>, Error> {
        self.used = self.used.checked_add(1).ok_or(Error::TooLong)?;
        if !self.body {
            if self.used == 1 {
                self.coded = 1u8
                    .checked_shl(u32::from(self.prefix))
                    .is_some_and(|flag| byte & flag != 0);
            }
            if let Some(length) = {
                let parser = &mut self.length;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.left = length;
                self.start = self.used;
                self.body = true;
                self.used
                    .checked_add(usize::try_from(length).map_err(|_| Error::TooLong)?)
                    .ok_or(Error::TooLong)?;
            }
        } else {
            if self.coded {
                self.decode.byte(byte);
                let mut valid = Ok(());
                let mut reading = true;
                while reading && valid.is_ok() {
                    match self.decode.next() {
                        Some(found) => valid = found.map(|_| ()),
                        None => reading = false,
                    }
                }
                valid.or(Err(Error::Huffman))?;
            }
            self.left = self.left.checked_sub(1).ok_or(Error::TooLong)?;
        }
        self.finish_byte()
    }

    fn finish_byte(&mut self) -> Result<Option<Literal>, Error> {
        if self.body && self.left == 0 {
            if self.coded {
                self.decode.end().or(Err(Error::Huffman))?;
            }
            return Ok(Some(Literal {
                value: Span {
                    start: self.start,
                    end: self.used,
                },
                huffman: self.coded,
            }));
        }
        Ok(None)
    }
}

impl Bytewise for Words {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || !self.body || self.coded {
            return 0;
        }
        let Ok(left) = usize::try_from(self.left) else {
            return 0;
        };
        let count = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped as u64);
        self.byte(*last);
        count
    }
}
impl SM<u8> for Words {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Literal>, Error>> for Words {
    fn next(&mut self) -> Option<Result<Fed<Literal>, Error>> {
        self.out.take()
    }
}
impl Parse for Words {
    type Out = Literal;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.prefix);
    }
    fn show<V: View>(&self, found: &Literal, place: Place<'_>, view: &mut V) {
        show_text("string", *found, place, view);
    }
}
/// An instruction on the encoder stream (RFC 9204 section 4.3). Its texts
/// are wire spans with their Huffman flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncoderInstruction {
    /// Set Dynamic Table Capacity.
    SetCapacity(u64),
    /// Insert with Name Reference: the name of a static entry, or of the
    /// dynamic entry that many inserts back, with a new value.
    InsertWithNameRef {
        /// Whether `index` is in the static table.
        is_static: bool,
        /// The index as sent: static, or relative to the newest entry.
        index: u64,
        /// The value.
        value: Literal,
    },
    /// Insert with Literal Name.
    InsertWithLiteralName {
        /// The name.
        name: Literal,
        /// The value.
        value: Literal,
    },
    /// Duplicate: the dynamic entry that many inserts back, inserted
    /// again.
    Duplicate(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Encoding {
    Start,
    Capacity,
    Duplicate,
    NameIndex,
    Name,
    ValueStart,
    Value,
}

#[derive(Clone, Copy, Debug)]
pub struct EncoderStream {
    words: Words,
    number: Integer,
    state: Encoding,
    is_static: bool,
    index: u64,
    name: Option<Literal>,
    used: usize,
    word_start: usize,
    done: bool,
    out: Option<Result<Fed<EncoderInstruction>, Error>>,
}
impl EncoderStream {
    pub const fn new() -> Self {
        Self {
            words: Words::new(7),
            number: Integer::new(5),
            state: Encoding::Start,
            is_static: false,
            index: 0,
            name: None,
            used: 0,
            word_start: 0,
            done: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<EncoderInstruction>, Error> {
        let at = self.used;
        self.used = self.used.checked_add(1).ok_or(Error::TooLong)?;
        if self.state == Encoding::Start {
            self.state = if byte & 128 != 0 {
                self.is_static = byte & 64 != 0;
                self.number = Integer::new(6);
                Encoding::NameIndex
            } else if byte & 64 != 0 {
                self.words = Words::new(5);
                self.word_start = at;
                Encoding::Name
            } else {
                self.number = Integer::new(5);
                if byte & 32 != 0 {
                    Encoding::Capacity
                } else {
                    Encoding::Duplicate
                }
            };
        }
        if self.state == Encoding::ValueStart {
            self.words = Words::new(7);
            self.word_start = at;
            self.state = Encoding::Value;
        }
        match self.state {
            Encoding::Capacity | Encoding::Duplicate | Encoding::NameIndex => {
                if let Some(number) = {
                    let parser = &mut self.number;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    return match self.state {
                        Encoding::Capacity => Ok(Some(EncoderInstruction::SetCapacity(number))),
                        Encoding::Duplicate => Ok(Some(EncoderInstruction::Duplicate(number))),
                        _ => {
                            self.index = number;
                            self.state = Encoding::ValueStart;
                            Ok(None)
                        }
                    };
                }
            }
            Encoding::Name | Encoding::Value => {
                if let Some(mut text) = {
                    let parser = &mut self.words;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    text.value = text.value.shifted(self.word_start).ok_or(Error::TooLong)?;
                    if self.state == Encoding::Name {
                        self.name = Some(text);
                        self.state = Encoding::ValueStart;
                    } else {
                        return Ok(Some(match self.name {
                            Some(name) => {
                                EncoderInstruction::InsertWithLiteralName { name, value: text }
                            }
                            None => EncoderInstruction::InsertWithNameRef {
                                is_static: self.is_static,
                                index: self.index,
                                value: text,
                            },
                        }));
                    }
                }
            }
            _ => {}
        }
        Ok(None)
    }
}
impl Default for EncoderStream {
    fn default() -> Self {
        Self::new()
    }
}

impl Bytewise for EncoderStream {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full()
            || !matches!(self.state, Encoding::Name | Encoding::Value)
            || self.words.coded
        {
            return 0;
        }
        let Ok(left) = usize::try_from(self.words.left.saturating_sub(1)) else {
            return 0;
        };
        let available = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(bytes) = bytes.get(..available) else {
            return 0;
        };
        let count = self.words.run(bytes);
        self.used = self.used.saturating_add(count);
        count
    }
}
impl SM<u8> for EncoderStream {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<EncoderInstruction>, Error>> for EncoderStream {
    fn next(&mut self) -> Option<Result<Fed<EncoderInstruction>, Error>> {
        self.out.take()
    }
}
impl Parse for EncoderStream {
    type Out = EncoderInstruction;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &EncoderInstruction, place: Place<'_>, view: &mut V) {
        let at = place.at;
        match *found {
            EncoderInstruction::SetCapacity(capacity) => {
                let name = Name::Is("set dynamic table capacity");
                view.field(name, at, Value::Number(capacity.into()));
            }
            EncoderInstruction::Duplicate(index) => {
                view.field(Name::Is("duplicate"), at, Value::Number(index.into()));
            }
            EncoderInstruction::InsertWithNameRef {
                is_static,
                index,
                value,
            } => {
                view.open(Name::Is("insert with name reference"), at);
                show_index(is_static, index, false, 6, place, view);
                show_text("value", value, place, view);
                view.close();
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => {
                view.open(Name::Is("insert with literal name"), at);
                show_text("name", name, place, view);
                show_text("value", value, place, view);
                view.close();
            }
        }
    }
}

/// An instruction on the decoder stream (RFC 9204 section 4.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecoderInstruction {
    /// Section Acknowledgment: the field section on this stream was
    /// decoded.
    SectionAck(u64),
    /// Stream Cancellation: the field sections on this stream will not be
    /// decoded.
    StreamCancel(u64),
    /// Insert Count Increment: this many more inserts were received. It is
    /// never 0.
    InsertCountIncrement(u64),
}

#[derive(Clone, Copy, Debug)]
pub struct DecoderStream {
    number: Integer,
    first: Option<u8>,
    done: bool,
    out: Option<Result<Fed<DecoderInstruction>, Error>>,
}
impl DecoderStream {
    pub const fn new() -> Self {
        Self {
            number: Integer::new(6),
            first: None,
            done: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<DecoderInstruction>, Error> {
        let first = match self.first {
            Some(first) => first,
            None => {
                self.first = Some(byte);
                self.number = Integer::new(if byte & 128 != 0 { 7 } else { 6 });
                byte
            }
        };
        let Some(number) = ({
            let parser = &mut self.number;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        }) else {
            return Ok(None);
        };
        Ok(Some(if first & 128 != 0 {
            DecoderInstruction::SectionAck(number)
        } else if first & 64 != 0 {
            DecoderInstruction::StreamCancel(number)
        } else if number == 0 {
            return Err(Error::ZeroIncrement);
        } else {
            DecoderInstruction::InsertCountIncrement(number)
        }))
    }
}
impl Default for DecoderStream {
    fn default() -> Self {
        Self::new()
    }
}

impl Bytewise for DecoderStream {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl SM<u8> for DecoderStream {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<DecoderInstruction>, Error>> for DecoderStream {
    fn next(&mut self) -> Option<Result<Fed<DecoderInstruction>, Error>> {
        self.out.take()
    }
}
impl Parse for DecoderStream {
    type Out = DecoderInstruction;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.first.is_none() {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &DecoderInstruction, place: Place<'_>, view: &mut V) {
        let (name, number) = match *found {
            DecoderInstruction::SectionAck(stream) => ("section acknowledgment", stream),
            DecoderInstruction::StreamCancel(stream) => ("stream cancellation", stream),
            DecoderInstruction::InsertCountIncrement(count) => ("insert count increment", count),
        };
        view.field(Name::Is(name), place.at, Value::Number(number.into()));
    }
}

/// The prefix of an encoded field section, as sent (RFC 9204 section
/// 4.5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    /// The Required Insert Count in its encoded form.
    pub insert_count: u64,
    /// The sign of the Delta Base: set when the Base is below the Required
    /// Insert Count.
    pub sign: bool,
    /// The Delta Base.
    pub delta_base: u64,
}

/// What a field section's prefix stands for: how many inserts the section
/// needs, and the Base its dynamic references count from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Base {
    /// The Required Insert Count: the section can be decoded once the
    /// table has had this many inserts.
    pub required: u64,
    /// The Base.
    pub base: u64,
}

/// The Required Insert Count an encoded one stands for, at a decoder whose
/// table may hold `max_entries` entries and has had `inserted` inserts
/// (RFC 9204 section 4.5.1.1). A count no conformant encoder could have
/// sent is `InsertCount`, and so is a sum past 64 bits.
pub fn required_insert_count(encoded: u64, max_entries: u64, inserted: u64) -> Result<u64, Error> {
    if encoded == 0 {
        return Ok(0);
    }
    let Some(full) = max_entries.checked_mul(2) else {
        return Err(Error::InsertCount);
    };
    if encoded > full {
        return Err(Error::InsertCount);
    }
    let Some(most) = inserted.checked_add(max_entries) else {
        return Err(Error::InsertCount);
    };
    // `full` is at least `encoded`, so at least one.
    let wrapped = most / full * full;
    let Some(required) = wrapped.checked_add(encoded - 1) else {
        return Err(Error::InsertCount);
    };
    let required = if required > most {
        if required <= full {
            return Err(Error::InsertCount);
        }
        required - full
    } else {
        required
    };
    if required == 0 {
        return Err(Error::InsertCount);
    }
    Ok(required)
}

/// The Base a prefix's sign and Delta Base give from the Required Insert
/// Count (RFC 9204 section 4.5.1.2). A Base below zero is `Base`, and so is
/// one past 64 bits.
pub fn base_of(required: u64, sign: bool, delta_base: u64) -> Result<u64, Error> {
    if sign {
        if required <= delta_base {
            return Err(Error::Base);
        }
        return Ok(required - delta_base - 1);
    }
    match required.checked_add(delta_base) {
        Some(base) => Ok(base),
        None => Err(Error::Base),
    }
}

impl Prefix {
    /// What the prefix stands for, at a decoder whose table may hold
    /// `max_entries` entries and has had `inserted` inserts (RFC 9204
    /// sections 4.5.1.1 and 4.5.1.2).
    pub fn base(&self, max_entries: u64, inserted: u64) -> Result<Base, Error> {
        let required = required_insert_count(self.insert_count, max_entries, inserted)?;
        let base = base_of(required, self.sign, self.delta_base)?;
        Ok(Base { required, base })
    }

    /// The prefix an encoder sends for `at`, to a decoder whose table may
    /// hold `max_entries` entries.
    pub fn of(at: Base, max_entries: u64) -> Result<Prefix, Error> {
        let insert_count = if at.required == 0 {
            0
        } else {
            let full = max_entries.checked_mul(2).ok_or(Error::InsertCount)?;
            let wrapped = at.required.checked_rem(full).ok_or(Error::InsertCount)?;
            wrapped.saturating_add(1)
        };
        Ok(match at.base.checked_sub(at.required) {
            Some(delta_base) => Prefix {
                insert_count,
                sign: false,
                delta_base,
            },
            None => Prefix {
                insert_count,
                sign: true,
                delta_base: at.required.saturating_sub(at.base).saturating_sub(1),
            },
        })
    }
}

/// One part of an encoded field section (RFC 9204 section 4.5): its
/// prefix, a field line, or its end. Literal spans refer to the encoded
/// section and carry their Huffman flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Section {
    /// The prefix, which comes first.
    Prefix(Prefix),
    /// Indexed Field Line: an entry of the static table, or the dynamic
    /// entry that many below the Base.
    Indexed {
        /// Whether `index` is in the static table.
        is_static: bool,
        /// The index as sent.
        index: u64,
    },
    /// Indexed Field Line with Post-Base Index: the dynamic entry that
    /// many at or above the Base.
    IndexedPostBase(u64),
    /// Literal Field Line with Name Reference.
    LiteralWithNameRef {
        /// Whether the field must never be put in a table.
        never_indexed: bool,
        /// Whether `index` is in the static table.
        is_static: bool,
        /// The index of the name, as sent.
        index: u64,
        /// The value.
        value: Literal,
    },
    /// Literal Field Line with Post-Base Name Reference.
    LiteralWithPostBaseName {
        /// Whether the field must never be put in a table.
        never_indexed: bool,
        /// The index of the name, as sent.
        index: u64,
        /// The value.
        value: Literal,
    },
    /// Literal Field Line with Literal Name.
    LiteralWithLiteralName {
        /// Whether the field must never be put in a table.
        never_indexed: bool,
        /// The name.
        name: Literal,
        /// The value.
        value: Literal,
    },
    /// The section has ended. This is its last output, given when the
    /// reader is told the input is over.
    End,
}

/// The kind of field line being read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Indexed {
        is_static: bool,
    },
    PostBase,
    NameRef {
        never_indexed: bool,
        is_static: bool,
    },
    PostBaseName {
        never_indexed: bool,
    },
    LiteralName {
        never_indexed: bool,
    },
}

/// Where the reader of a field section is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reading {
    /// Before the section.
    Start,
    /// In the Required Insert Count.
    Count,
    /// Before the byte that holds the sign of the Delta Base.
    Sign,
    /// In the Delta Base.
    Delta,
    /// Between two field lines.
    Line,
    /// In the index of a line.
    Index,
    /// In the literal name of a line.
    Name,
    /// Before the value of a line.
    ValueStart,
    /// In the value of a line.
    Value,
    /// The end has been given.
    Given,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldSection {
    words: Words,
    number: Integer,
    state: Reading,
    kind: Kind,
    insert_count: u64,
    sign: bool,
    index: u64,
    name: Option<Literal>,
    used: usize,
    word_start: usize,
    out: Option<Result<Fed<Section>, Error>>,
}
impl FieldSection {
    pub const fn new() -> Self {
        Self {
            words: Words::new(7),
            number: Integer::new(8),
            state: Reading::Start,
            kind: Kind::PostBase,
            insert_count: 0,
            sign: false,
            index: 0,
            name: None,
            used: 0,
            word_start: 0,
            out: None,
        }
    }
    /// The kind of line that starts with `first`, with the prefix of its
    /// index or, for a literal name, of the name's length.
    const fn kind(first: u8) -> (Kind, u8) {
        let is_static = first & 0x40 != 0;
        if first & 0x80 != 0 {
            (Kind::Indexed { is_static }, 6)
        } else if first & 0x40 != 0 {
            let never_indexed = first & 0x20 != 0;
            let is_static = first & 0x10 != 0;
            (
                Kind::NameRef {
                    never_indexed,
                    is_static,
                },
                4,
            )
        } else if first & 0x20 != 0 {
            let never_indexed = first & 0x10 != 0;
            (Kind::LiteralName { never_indexed }, 3)
        } else if first & 0x10 != 0 {
            (Kind::PostBase, 4)
        } else {
            let never_indexed = first & 0x08 != 0;
            (Kind::PostBaseName { never_indexed }, 3)
        }
    }

    /// The line read, with its value if it has one.
    fn line(&self, value: Literal) -> Section {
        match (self.kind, self.name) {
            (Kind::Indexed { is_static }, _) => Section::Indexed {
                is_static,
                index: self.index,
            },
            (Kind::PostBase, _) => Section::IndexedPostBase(self.index),
            (
                Kind::NameRef {
                    never_indexed,
                    is_static,
                },
                _,
            ) => Section::LiteralWithNameRef {
                never_indexed,
                is_static,
                index: self.index,
                value,
            },
            (Kind::PostBaseName { never_indexed }, _) => Section::LiteralWithPostBaseName {
                never_indexed,
                index: self.index,
                value,
            },
            (Kind::LiteralName { never_indexed }, name) => Section::LiteralWithLiteralName {
                never_indexed,
                name: match name {
                    Some(name) => name,
                    None => Literal {
                        value: Span::EMPTY,
                        huffman: false,
                    },
                },
                value,
            },
        }
    }
}

impl FieldSection {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let at = self.used;
        self.used = self.used.checked_add(1).ok_or(Error::TooLong)?;
        match self.state {
            Reading::Start => self.state = Reading::Count,
            Reading::Sign => {
                self.sign = byte & 128 != 0;
                self.number = Integer::new(7);
                self.state = Reading::Delta;
            }
            Reading::Line => {
                let (kind, prefix) = Self::kind(byte);
                self.kind = kind;
                self.name = None;
                self.state = if matches!(kind, Kind::LiteralName { .. }) {
                    self.words = Words::new(prefix);
                    self.word_start = at;
                    Reading::Name
                } else {
                    self.number = Integer::new(prefix);
                    Reading::Index
                };
            }
            Reading::ValueStart => {
                self.words = Words::new(7);
                self.word_start = at;
                self.state = Reading::Value;
            }
            _ => {}
        }
        match self.state {
            Reading::Count | Reading::Delta | Reading::Index => {
                if let Some(number) = {
                    let parser = &mut self.number;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    match self.state {
                        Reading::Count => {
                            self.insert_count = number;
                            self.state = Reading::Sign;
                        }
                        Reading::Delta => {
                            self.state = Reading::Line;
                            self.out = Some(Ok(Fed::More(Section::Prefix(Prefix {
                                insert_count: self.insert_count,
                                sign: self.sign,
                                delta_base: number,
                            }))));
                        }
                        _ => {
                            self.index = number;
                            if matches!(self.kind, Kind::Indexed { .. } | Kind::PostBase) {
                                self.state = Reading::Line;
                                self.out = Some(Ok(Fed::More(self.line(Literal {
                                    value: Span::EMPTY,
                                    huffman: false,
                                }))));
                            } else {
                                self.state = Reading::ValueStart;
                            }
                        }
                    }
                }
            }
            Reading::Name | Reading::Value => {
                if let Some(mut literal) = {
                    let parser = &mut self.words;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    literal.value = literal
                        .value
                        .shifted(self.word_start)
                        .ok_or(Error::TooLong)?;
                    if self.state == Reading::Name {
                        self.name = Some(literal);
                        self.state = Reading::ValueStart;
                    } else {
                        self.out = Some(Ok(Fed::More(self.line(literal))));
                        self.state = Reading::Line;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}
impl Default for FieldSection {
    fn default() -> Self {
        Self::new()
    }
}
impl Bytewise for FieldSection {
    fn full(&self) -> bool {
        self.out.is_some() || self.state == Reading::Given
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Err(error) = self.advance_byte(byte) {
            self.state = Reading::Given;
            self.out = Some(Err(error));
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || !matches!(self.state, Reading::Name | Reading::Value) || self.words.coded
        {
            return 0;
        }
        let Ok(left) = usize::try_from(self.words.left.saturating_sub(1)) else {
            return 0;
        };
        let available = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(bytes) = bytes.get(..available) else {
            return 0;
        };
        let count = self.words.run(bytes);
        self.used = self.used.saturating_add(count);
        count
    }
}
impl SM<u8> for FieldSection {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Section>, Error>> for FieldSection {
    fn next(&mut self) -> Option<Result<Fed<Section>, Error>> {
        self.out.take()
    }
}
impl Parse for FieldSection {
    type Out = Section;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if matches!(self.state, Reading::Start | Reading::Given) {
            return Ok(());
        }
        if self.state != Reading::Line || self.out.is_some() {
            return Err(Error::Cut);
        }
        self.state = Reading::Given;
        self.out = Some(Ok(Fed::Last(Section::End)));
        Ok(())
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Section, place: Place<'_>, view: &mut V) {
        let at = place.at;
        let never = |never_indexed: bool, view: &mut V| {
            view.field(
                Name::Is("never indexed"),
                Span {
                    start: at.start,
                    end: at.start,
                },
                Value::Flag(never_indexed),
            );
        };
        match *found {
            Section::End => {}
            Section::Prefix(prefix) => {
                view.open(Name::Is("prefix"), at);
                let count = Value::Number(prefix.insert_count.into());
                view.field(Name::Is("encoded required insert count"), at, count);
                view.field(Name::Is("sign"), at, Value::Flag(prefix.sign));
                let delta = Value::Number(prefix.delta_base.into());
                view.field(Name::Is("delta base"), at, delta);
                view.close();
            }
            Section::Indexed { is_static, index } => {
                view.open(Name::Is("indexed field line"), at);
                show_index(is_static, index, true, 6, place, view);
                view.close();
            }
            Section::IndexedPostBase(index) => {
                let name = Name::Is("indexed field line with post-base index");
                view.field(name, at, Value::Number(index.into()));
            }
            Section::LiteralWithNameRef {
                never_indexed,
                is_static,
                index,
                value,
            } => {
                view.open(Name::Is("literal field line with name reference"), at);
                never(never_indexed, view);
                show_index(is_static, index, false, 4, place, view);
                show_text("value", value, place, view);
                view.close();
            }
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => {
                let name = Name::Is("literal field line with post-base name reference");
                view.open(name, at);
                never(never_indexed, view);
                view.field(
                    Name::Is("index"),
                    Span {
                        start: at.start,
                        end: at.start,
                    },
                    Value::Number(index.into()),
                );
                show_text("value", value, place, view);
                view.close();
            }
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => {
                view.open(Name::Is("literal field line with literal name"), at);
                never(never_indexed, view);
                show_text("name", name, place, view);
                show_text("value", value, place, view);
                view.close();
            }
        }
    }
}

/// A string literal being written: its length, under a flag that says
/// whether it is Huffman-coded, then its bytes.
type PutText<'a> = Seq<PutInteger, huffman::Body<'a>>;

/// The Huffman flag H of a string literal whose length has a `prefix`-bit
/// prefix: the bit just above the prefix (RFC 9204 section 4.1.2). A
/// prefix of eight bits leaves no bit for it in the octet.
fn huffman_bit(prefix: u8) -> Result<u8, Error> {
    if prefix > 7 {
        return Err(Error::Integer);
    }
    Ok(1 << prefix)
}

/// A string literal with a length prefix of `prefix` bits, under the
/// higher bits `flags`.
fn put_text(prefix: u8, flags: u8, bytes: &[u8], coded: bool) -> Result<PutText<'_>, Error> {
    let bit = huffman_bit(prefix)?;
    let (flag, length, body) = if coded {
        (
            bit,
            huffman::encoded_len(bytes),
            huffman::Body::Huffman(Encode::new(bytes)),
        )
    } else {
        (0, bytes.len(), huffman::Body::Plain(PutBytes::new(bytes)))
    };
    let length = PutInteger::new(prefix, flags | flag, length as u64)?;
    Ok(Seq::new(length, body))
}

/// The bytes a text points at, in `bytes`.
fn text_in(text: Literal, bytes: &[u8]) -> Result<&[u8], Error> {
    text.value.of(bytes).ok_or(Error::Text)
}

/// Writes one instruction or one part of a field section.
#[derive(Clone, Copy)]
pub enum Put<'a> {
    /// Nothing to write.
    Nothing,
    /// One integer.
    Number(PutInteger),
    /// Two integers.
    Numbers(Seq<PutInteger, PutInteger>),
    /// An integer, then a string.
    Named(Seq<PutInteger, PutText<'a>>),
    /// Two strings.
    Literal(Seq<PutText<'a>, PutText<'a>>),
}

impl core::fmt::Debug for Put<'_> {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fn debug_put(value: Put<'_>, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match value {
                Put::Nothing => out.write_str("Nothing"),
                Put::Number(value) => {
                    out.write_str("Number(")?;
                    core::fmt::Debug::fmt(&value, out)?;
                    out.write_str(")")
                }
                Put::Numbers(value) => {
                    out.write_str("Numbers(")?;
                    core::fmt::Debug::fmt(&value, out)?;
                    out.write_str(")")
                }
                Put::Named(value) => {
                    out.write_str("Named(")?;
                    core::fmt::Debug::fmt(&value, out)?;
                    out.write_str(")")
                }
                Put::Literal(value) => {
                    out.write_str("Literal(")?;
                    core::fmt::Debug::fmt(&value, out)?;
                    out.write_str(")")
                }
            }
        }

        debug_put(*self, out)
    }
}

impl Emit for Put<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Put::Nothing => (0, true),
            Put::Number(number) => number.emit(out),
            Put::Numbers(numbers) => numbers.emit(out),
            Put::Named(named) => named.emit(out),
            Put::Literal(literal) => literal.emit(out),
        }
    }
}

impl EncoderInstruction {
    /// An emitter with all of the instruction left to write. Its texts
    /// point into `bytes`. With `coded`, its strings are written in the
    /// Huffman code.
    pub fn emitter<'a>(&self, bytes: &'a [u8], coded: bool) -> Result<Put<'a>, Error> {
        Ok(match *self {
            EncoderInstruction::SetCapacity(capacity) => {
                Put::Number(PutInteger::new(5, 0x20, capacity)?)
            }
            EncoderInstruction::Duplicate(index) => Put::Number(PutInteger::new(5, 0x00, index)?),
            EncoderInstruction::InsertWithNameRef {
                is_static,
                index,
                value,
            } => {
                let flags = if is_static { 0xc0 } else { 0x80 };
                Put::Named(Seq::new(
                    PutInteger::new(6, flags, index)?,
                    put_literal(7, 0, value, bytes, coded)?,
                ))
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => Put::Literal(Seq::new(
                put_literal(5, 0x40, name, bytes, coded)?,
                put_literal(7, 0, value, bytes, coded)?,
            )),
        })
    }
}

impl DecoderInstruction {
    /// An emitter with all of the instruction left to write. An Insert
    /// Count Increment of 0 is refused.
    pub fn emitter(&self) -> Result<Put<'static>, Error> {
        Ok(Put::Number(match *self {
            DecoderInstruction::SectionAck(stream) => PutInteger::new(7, 0x80, stream)?,
            DecoderInstruction::StreamCancel(stream) => PutInteger::new(6, 0x40, stream)?,
            DecoderInstruction::InsertCountIncrement(0) => return Err(Error::ZeroIncrement),
            DecoderInstruction::InsertCountIncrement(count) => PutInteger::new(6, 0x00, count)?,
        }))
    }
}

impl Section {
    /// An emitter with all of this part left to write. Its texts point
    /// into `bytes`. With `coded`, its strings are written in the Huffman
    /// code. The end of a section has nothing to write.
    pub fn emitter<'a>(&self, bytes: &'a [u8], coded: bool) -> Result<Put<'a>, Error> {
        Ok(match *self {
            Section::End => Put::Nothing,
            Section::Prefix(prefix) => Put::Numbers(Seq::new(
                PutInteger::new(8, 0, prefix.insert_count)?,
                PutInteger::new(7, if prefix.sign { 0x80 } else { 0 }, prefix.delta_base)?,
            )),
            Section::Indexed { is_static, index } => {
                let flags = if is_static { 0xc0 } else { 0x80 };
                Put::Number(PutInteger::new(6, flags, index)?)
            }
            Section::IndexedPostBase(index) => Put::Number(PutInteger::new(4, 0x10, index)?),
            Section::LiteralWithNameRef {
                never_indexed,
                is_static,
                index,
                value,
            } => {
                let flags =
                    0x40 | if never_indexed { 0x20 } else { 0 } | if is_static { 0x10 } else { 0 };
                Put::Named(Seq::new(
                    PutInteger::new(4, flags, index)?,
                    put_literal(7, 0, value, bytes, coded)?,
                ))
            }
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => Put::Named(Seq::new(
                PutInteger::new(3, if never_indexed { 0x08 } else { 0 }, index)?,
                put_literal(7, 0, value, bytes, coded)?,
            )),
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => Put::Literal(Seq::new(
                put_literal(
                    3,
                    0x20 | if never_indexed { 0x10 } else { 0 },
                    name,
                    bytes,
                    coded,
                )?,
                put_literal(7, 0, value, bytes, coded)?,
            )),
        })
    }
}

fn put_literal(
    prefix: u8,
    flags: u8,
    literal: Literal,
    bytes: &[u8],
    coded: bool,
) -> Result<PutText<'_>, Error> {
    let text = text_in(literal, bytes)?;
    if literal.huffman {
        let flag = huffman_bit(prefix)?;
        Ok(Seq::new(
            PutInteger::new(prefix, flags | flag, text.len() as u64)?,
            huffman::Body::Plain(PutBytes::new(text)),
        ))
    } else {
        put_text(prefix, flags, text, coded)
    }
}
/// One field a field line stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field<'a> {
    /// The name.
    pub name: &'a [u8],
    /// The value.
    pub value: &'a [u8],
    /// Whether the field must never be put in a table, here or by anyone
    /// it is passed on to.
    pub never_indexed: bool,
}

/// One owned entry of the dynamic table.
#[derive(Clone, Debug)]
struct Slot {
    name: Vec<u8>,
    value: Vec<u8>,
}

impl Slot {
    fn new(name: &[u8], value: &[u8], capacity: u64) -> Result<Self, Error> {
        let bytes = name
            .len()
            .checked_add(value.len())
            .ok_or(Error::EntryTooLarge)?;
        let bytes = u64::try_from(bytes).map_err(|_| Error::EntryTooLarge)?;
        let size = bytes
            .checked_add(ENTRY_OVERHEAD)
            .ok_or(Error::EntryTooLarge)?;
        if size > capacity {
            return Err(Error::EntryTooLarge);
        }
        let mut owned_name = Vec::new();
        let mut owned_value = Vec::new();
        owned_name
            .try_reserve_exact(name.len())
            .map_err(|_| Error::Memory)?;
        owned_value
            .try_reserve_exact(value.len())
            .map_err(|_| Error::Memory)?;
        owned_name.extend_from_slice(name);
        owned_value.extend_from_slice(value);
        Ok(Self {
            name: owned_name,
            value: owned_value,
        })
    }

    fn size(&self) -> u64 {
        (self.name.len() as u64)
            .saturating_add(self.value.len() as u64)
            .saturating_add(ENTRY_OVERHEAD)
    }

    /// What an evicted place holds: no bytes.
    fn empty() -> Self {
        Self {
            name: Vec::new(),
            value: Vec::new(),
        }
    }
}

/// The dynamic table kept by each end. Its capacity bounds the names,
/// values, and entry overhead retained. Dropping it releases its storage.
#[derive(Clone, Debug)]
pub struct Table {
    out: Option<Result<(), Error>>,
    /// The retained entries are `slots[first..end]`, oldest first. Every
    /// other place holds an empty slot.
    slots: Vec<Slot>,
    first: usize,
    end: usize,
    size: u64,
    capacity: u64,
    maximum: u64,
    inserted: u64,
}

impl Table {
    fn apply(&mut self, instruction: &EncoderInstruction, wire: &[u8]) -> Result<(), Error> {
        match *instruction {
            EncoderInstruction::SetCapacity(capacity) => {
                if capacity > self.maximum {
                    return Err(Error::Capacity(capacity));
                }
                self.capacity = capacity;
                self.evict_to(capacity);
                Ok(())
            }
            EncoderInstruction::Duplicate(index) => {
                let absolute = self.back(index).ok_or(Error::DynamicIndex(index))?;
                let slot = self.slot(absolute).ok_or(Error::DynamicIndex(index))?;
                let slot = Slot::new(&slot.name, &slot.value, self.capacity)?;
                self.place(slot).map(|_| ())
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => {
                let name = owned_text(name, wire, self.capacity)?;
                let value = owned_text(value, wire, self.capacity)?;
                self.place_text(name, value)
            }
            EncoderInstruction::InsertWithNameRef {
                is_static,
                index,
                value,
            } => {
                let source = if is_static {
                    static_entry(index).ok_or(Error::StaticIndex(index))?.0
                } else {
                    let absolute = self.back(index).ok_or(Error::DynamicIndex(index))?;
                    self.get(absolute).ok_or(Error::DynamicIndex(index))?.0
                };
                let name = copy_text(source, self.capacity)?;
                let value = owned_text(value, wire, self.capacity)?;
                self.place_text(name, value)
            }
        }
    }

    /// An empty table with capacity zero and the negotiated maximum.
    pub fn new(maximum: u64) -> Self {
        Self {
            out: None,
            slots: Vec::new(),
            first: 0,
            end: 0,
            size: 0,
            capacity: 0,
            maximum,
            inserted: 0,
        }
    }

    /// The most the capacity may be set to.
    pub fn maximum(&self) -> u64 {
        self.maximum
    }

    /// The current capacity.
    pub fn capacity(&self) -> u64 {
        self.capacity
    }

    /// The retained name and value bytes plus the overhead of each entry.
    pub fn size(&self) -> u64 {
        self.size
    }

    /// The number of retained entries.
    pub fn len(&self) -> usize {
        self.end.saturating_sub(self.first)
    }

    /// Whether the table holds no entries.
    pub fn is_empty(&self) -> bool {
        self.end <= self.first
    }

    /// The absolute index assigned to the next insert.
    pub fn insert_count(&self) -> u64 {
        self.inserted
    }

    /// The entry count used to encode the Required Insert Count.
    pub fn max_entries(&self) -> u64 {
        self.maximum / ENTRY_OVERHEAD
    }

    /// The name and value of a retained entry.
    pub fn get(&self, absolute: u64) -> Option<(&[u8], &[u8])> {
        let slot = self.slot(absolute)?;
        Some((&slot.name, &slot.value))
    }

    /// The absolute index that many inserts before the newest entry.
    pub fn back(&self, relative: u64) -> Option<u64> {
        self.inserted.checked_sub(1)?.checked_sub(relative)
    }

    fn slot(&self, absolute: u64) -> Option<&Slot> {
        let live = self.len();
        let count = live as u64;
        if absolute >= self.inserted || self.inserted < count {
            return None;
        }
        let oldest = self.inserted.saturating_sub(count);
        if absolute < oldest {
            return None;
        }
        // Below `live`, so the cast keeps the value.
        let offset = absolute.saturating_sub(oldest) as usize;
        if offset >= live {
            return None;
        }
        self.slots.get(self.first.saturating_add(offset))
    }

    /// Drops the oldest entry and releases its bytes. Returns its size.
    fn evict(&mut self) -> Option<u64> {
        if self.first >= self.end {
            return None;
        }
        match self.slots.get_mut(self.first) {
            Some(place) => {
                let slot = core::mem::replace(place, Slot::empty());
                self.first = self.first.saturating_add(1);
                Some(slot.size())
            }
            None => None,
        }
    }

    fn evict_to(&mut self, room: u64) {
        while self.size > room {
            match self.evict() {
                Some(size) => self.size = self.size.saturating_sub(size),
                None => {
                    self.size = 0;
                    break;
                }
            }
        }
        self.compact();
    }

    /// Moves the retained entries to the front once the evicted places are
    /// at least as many. The storage then never holds more than twice the
    /// most entries retained together, and each move pays for one eviction.
    fn compact(&mut self) {
        let live = self.len();
        if self.first == 0 || self.first < live {
            return;
        }
        let mut at = 0;
        while at < live {
            self.slots.swap(at, self.first.saturating_add(at));
            at = at.saturating_add(1);
        }
        self.first = 0;
        self.end = live;
    }

    /// Puts an entry after the newest one, in a free place if there is one.
    fn store(&mut self, slot: Slot) {
        if self.end < self.slots.len() {
            self.slots[self.end] = slot;
        } else {
            self.slots.push(slot);
        }
        self.end = self.end.saturating_add(1);
    }

    fn place(&mut self, slot: Slot) -> Result<u64, Error> {
        let absolute = self.inserted;
        let inserted = absolute.checked_add(1).ok_or(Error::TooLong)?;
        let size = slot.size();
        self.evict_to(self.capacity.saturating_sub(size));
        self.store(slot);
        self.size = self.size.saturating_add(size);
        self.inserted = inserted;
        Ok(absolute)
    }

    fn place_text(&mut self, name: Vec<u8>, value: Vec<u8>) -> Result<(), Error> {
        let slot = Slot { name, value };
        let name_len = u64::try_from(slot.name.len()).map_err(|_| Error::EntryTooLarge)?;
        let value_len = u64::try_from(slot.value.len()).map_err(|_| Error::EntryTooLarge)?;
        let size = name_len
            .checked_add(value_len)
            .ok_or(Error::EntryTooLarge)?
            .checked_add(ENTRY_OVERHEAD)
            .ok_or(Error::EntryTooLarge)?;
        if size > self.capacity {
            return Err(Error::EntryTooLarge);
        }
        self.place(slot).map(|_| ())
    }
    fn dynamic(
        &self,
        required: u64,
        absolute: Option<u64>,
        index: u64,
    ) -> Result<(&[u8], &[u8]), Error> {
        let absolute = absolute.ok_or(Error::DynamicIndex(index))?;
        if absolute >= required {
            return Err(Error::DynamicIndex(index));
        }
        self.get(absolute).ok_or(Error::DynamicIndex(index))
    }

    /// Indexed fields borrow decoded table storage. Literal fields borrow their
    /// wire spans; their Huffman flags remain on the supplied field line.
    pub fn field<'a>(
        &'a self,
        at: Base,
        line: &Section,
        held: &'a [u8],
    ) -> Result<Option<Field<'a>>, Error> {
        let (name, value, never_indexed) = match *line {
            Section::Prefix(_) | Section::End => return Ok(None),
            Section::Indexed {
                is_static: true,
                index,
            } => {
                let (name, value) = fixed(index)?;
                (name, value, false)
            }
            Section::Indexed {
                is_static: false,
                index,
            } => {
                let (name, value) = self.dynamic(at.required, below(at.base, index), index)?;
                (name, value, false)
            }
            Section::IndexedPostBase(index) => {
                let (name, value) = self.dynamic(at.required, at.base.checked_add(index), index)?;
                (name, value, false)
            }
            Section::LiteralWithNameRef {
                never_indexed,
                is_static,
                index,
                value,
            } => {
                let (name, _) = if is_static {
                    fixed(index)?
                } else {
                    self.dynamic(at.required, below(at.base, index), index)?
                };
                (name, text_in(value, held)?, never_indexed)
            }
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => {
                let (name, _) = self.dynamic(at.required, at.base.checked_add(index), index)?;
                (name, text_in(value, held)?, never_indexed)
            }
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => (text_in(name, held)?, text_in(value, held)?, never_indexed),
        };
        Ok(Some(Field {
            name,
            value,
            never_indexed,
        }))
    }
}

/// Shows an index into the static or the dynamic table: whether it is
/// static, the index as sent, and for a static entry its name, and its
/// value too if the line stands for both.
fn show_index<V: View>(
    is_static: bool,
    index: u64,
    both: bool,
    prefix: u8,
    at: Place<'_>,
    view: &mut V,
) {
    let mut bytes = fictionet_core::Piece::new(at.at.of(at.input).unwrap_or_default());
    Integer::new(prefix).step(Time(0), &mut bytes);
    let span = Span {
        start: at.at.start,
        end: at.at.start.saturating_add(bytes.start()),
    };
    view.field(Name::Is("static"), span, Value::Flag(is_static));
    view.field(Name::Is("index"), span, Value::Number(index.into()));
    if is_static && let Some((name, value)) = static_entry(index) {
        view.field(Name::Is("name"), span, Value::Text(name));
        if both {
            view.field(Name::Is("value"), span, Value::Text(value));
        }
    }
}

fn show_text<V: View>(name: &'static str, literal: Literal, place: Place<'_>, view: &mut V) {
    let span = literal.value.shifted(place.fed);
    let decoded = match span {
        Some(span) if literal.huffman => owned_text(
            Literal {
                value: span,
                ..literal
            },
            place.input,
            u64::MAX,
        )
        .ok(),
        _ => None,
    };
    let displayed = match span {
        Some(span) => span,
        None => place.at,
    };
    if literal.huffman {
        match decoded.as_ref() {
            Some(bytes) => view.field(Name::Is(name), displayed, Value::Text(bytes.as_slice())),
            None => view.field(Name::Is(name), displayed, Value::Missing),
        }
    } else {
        let bytes = match span {
            Some(span) => span.of(place.input),
            None => None,
        };
        match bytes {
            Some(bytes) => view.field(Name::Is(name), displayed, Value::Text(bytes)),
            None => view.field(Name::Is(name), displayed, Value::Missing),
        }
    }
    view.field(Name::Is("Huffman"), displayed, Value::Flag(literal.huffman));
}
fn copy_text(bytes: &[u8], capacity: u64) -> Result<Vec<u8>, Error> {
    if u64::try_from(bytes.len()).map_err(|_| Error::EntryTooLarge)? > capacity {
        return Err(Error::EntryTooLarge);
    }
    let mut out = Vec::new();
    out.try_reserve_exact(bytes.len())
        .map_err(|_| Error::Memory)?;
    out.extend_from_slice(bytes);
    Ok(out)
}
fn owned_text(literal: Literal, wire: &[u8], capacity: u64) -> Result<Vec<u8>, Error> {
    let bytes = text_in(literal, wire)?;
    if !literal.huffman {
        return copy_text(bytes, capacity);
    }
    let mut decoder = Decode::new();
    let mut input = fictionet_core::Piece::new(bytes);
    let mut out = Vec::new();
    let mut failure = None;
    let mut running = true;
    while running && failure.is_none() {
        let progress = decoder.step(Time(0), &mut input).is_some();
        match decoder.next() {
            Some(Ok(byte)) => {
                let length = out
                    .len()
                    .checked_add(1)
                    .and_then(|length| u64::try_from(length).ok());
                match length {
                    Some(length) if length <= capacity => match out.try_reserve(1) {
                        Ok(()) => out.push(byte),
                        Err(_) => failure = Some(Error::Memory),
                    },
                    _ => failure = Some(Error::EntryTooLarge),
                }
            }
            Some(Err(_)) => failure = Some(Error::Huffman),
            None => running = progress,
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    decoder.end().or(Err(Error::Huffman))?;
    Ok(out)
}

impl<'a> SM<(&'a EncoderInstruction, &'a [u8])> for Table {
    fn step<I: Source<(&'a EncoderInstruction, &'a [u8])>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        if self.out.is_some() {
            return None;
        }
        let (instruction, wire) = inputs.next()?;
        self.out = Some(self.apply(instruction, wire));
        Some(now)
    }
}
impl<'a> SM<(&'a [u8], &'a [u8])> for Table {
    fn step<I: Source<(&'a [u8], &'a [u8])>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            return None;
        }
        let (name, value) = inputs.next()?;
        let result = match Slot::new(name, value, self.capacity) {
            Ok(slot) => self.place(slot).map(|_| ()),
            Err(error) => Err(error),
        };
        self.out = Some(result);
        Some(now)
    }
}
impl Source<Result<(), Error>> for Table {
    fn next(&mut self) -> Option<Result<(), Error>> {
        self.out.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Tree};
    use alloc::collections::VecDeque;
    use fictionet_core::Piece;
    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }
    fn literal(bytes: &[u8]) -> Literal {
        Literal {
            value: span(bytes),
            huffman: false,
        }
    }
    fn instruction(wire: &[u8], cut: usize) -> Result<EncoderInstruction, Error> {
        let mut parser = EncoderStream::new();
        let mut found = None;
        for bytes in [
            wire.get(..cut).ok_or(Error::Cut)?,
            wire.get(cut..).ok_or(Error::Cut)?,
        ] {
            let mut piece = Piece::new(bytes);
            parser.step(Time(1), &mut piece);
            if let Some(output) = parser.next() {
                found = Some(output?.found());
            }
            if found.is_some() {
                let left = piece.len();
                assert!(parser.step(Time(1), &mut piece).is_none() && piece.len() == left);
                assert!(parser.next().is_none());
            }
        }
        parser.end()?;
        found.ok_or(Error::Cut)
    }
    fn section(wire: &[u8], cut: usize) -> Result<Vec<Section>, Error> {
        let mut parser = FieldSection::new();
        let mut found = Vec::new();
        for bytes in [
            wire.get(..cut).ok_or(Error::Cut)?,
            wire.get(cut..).ok_or(Error::Cut)?,
        ] {
            let mut piece = Piece::new(bytes);
            loop {
                let progress = parser.step(Time(1), &mut piece).is_some();
                let left = piece.len();
                assert!(parser.step(Time(1), &mut piece).is_none() && piece.len() == left);
                let mut emitted = false;
                while let Some(output) = parser.next() {
                    emitted = true;
                    let value = output?.found();
                    let mut view = Tree::default();
                    parser.show(
                        &value,
                        Place {
                            input: wire,
                            fed: 0,
                            at: span(wire),
                        },
                        &mut view,
                    );
                    view.closed();
                    found.push(value);
                }
                if !progress && !emitted {
                    break;
                }
            }
        }
        parser.end()?;
        if let Some(output) = parser.next() {
            found.push(output?.found());
        }
        Ok(found)
    }
    #[test]
    fn encoder_instructions_preserve_literals_indices_and_huffman_flags() -> Result<(), Error> {
        let bytes = b"custom field";
        for coded in [false, true] {
            for input in [
                EncoderInstruction::SetCapacity(220),
                EncoderInstruction::Duplicate(16384),
                EncoderInstruction::InsertWithNameRef {
                    is_static: true,
                    index: 99,
                    value: literal(bytes),
                },
                EncoderInstruction::InsertWithNameRef {
                    is_static: false,
                    index: 128,
                    value: literal(bytes),
                },
                EncoderInstruction::InsertWithLiteralName {
                    name: literal(bytes),
                    value: literal(bytes),
                },
            ] {
                let wire = drive::emit_in(input.emitter(bytes, coded)?, 1);
                for cut in 0..=wire.len() {
                    let output = instruction(&wire, cut)?;
                    match (input, output) {
                        (
                            EncoderInstruction::SetCapacity(n),
                            EncoderInstruction::SetCapacity(m),
                        )
                        | (EncoderInstruction::Duplicate(n), EncoderInstruction::Duplicate(m)) => {
                            assert!(n == m)
                        }
                        (
                            EncoderInstruction::InsertWithNameRef {
                                is_static, index, ..
                            },
                            EncoderInstruction::InsertWithNameRef {
                                is_static: found_static,
                                index: found_index,
                                value,
                            },
                        ) => {
                            assert!(
                                is_static == found_static
                                    && index == found_index
                                    && value.huffman == coded
                            );
                            assert!(owned_text(value, &wire, 1024)?.as_slice() == bytes);
                        }
                        (
                            EncoderInstruction::InsertWithLiteralName { .. },
                            EncoderInstruction::InsertWithLiteralName { name, value },
                        ) => {
                            assert!(name.huffman == coded && value.huffman == coded);
                            assert!(owned_text(name, &wire, 1024)?.as_slice() == bytes);
                            assert!(owned_text(value, &wire, 1024)?.as_slice() == bytes);
                        }
                        _ => return Err(Error::Cut),
                    }
                    let mut view = Tree::default();
                    EncoderStream::new().show(
                        &output,
                        Place {
                            input: &wire,
                            fed: 0,
                            at: span(&wire),
                        },
                        &mut view,
                    );
                    view.closed();
                }
            }
        }
        Ok(())
    }
    #[test]
    fn decoder_instructions_round_trip_and_zero_increments_fail() -> Result<(), Error> {
        let mut wire = Vec::new();
        let mut inputs = Vec::new();
        for number in [0, 1, 63, 64, 128, u64::MAX] {
            inputs.extend([
                DecoderInstruction::SectionAck(number),
                DecoderInstruction::StreamCancel(number),
            ]);
            if number > 0 {
                inputs.push(DecoderInstruction::InsertCountIncrement(number));
            }
        }
        for input in &inputs {
            wire.extend(drive::emit_in(input.emitter()?, 2));
        }
        let outputs = drive::same_however_cut(DecoderStream::new, &wire)?;
        assert!(outputs.iter().map(|fed| (*fed).found()).eq(inputs));
        assert!(drive::run(DecoderStream::new(), &[&[0]]).is_err());
        assert!(
            DecoderInstruction::InsertCountIncrement(0)
                .emitter()
                .is_err()
        );
        Ok(())
    }
    #[test]
    fn field_lines_preserve_all_forms_and_wire_positions() -> Result<(), Error> {
        let bytes = b"literal string";
        for coded in [false, true] {
            let prefix = Section::Prefix(Prefix {
                insert_count: 0,
                sign: false,
                delta_base: 0,
            });
            let mut wire = drive::emit_in(prefix.emitter(&[], false)?, 2);
            let inputs = [
                Section::Indexed {
                    is_static: true,
                    index: 98,
                },
                Section::Indexed {
                    is_static: false,
                    index: 16384,
                },
                Section::IndexedPostBase(128),
                Section::LiteralWithNameRef {
                    never_indexed: true,
                    is_static: true,
                    index: 1,
                    value: literal(bytes),
                },
                Section::LiteralWithNameRef {
                    never_indexed: false,
                    is_static: false,
                    index: 128,
                    value: literal(bytes),
                },
                Section::LiteralWithPostBaseName {
                    never_indexed: true,
                    index: 99,
                    value: literal(bytes),
                },
                Section::LiteralWithLiteralName {
                    never_indexed: true,
                    name: literal(bytes),
                    value: literal(bytes),
                },
            ];
            for input in inputs {
                wire.extend(drive::emit_in(input.emitter(bytes, coded)?, 2));
            }
            for cut in 0..=wire.len() {
                let outputs = section(&wire, cut)?;
                assert!(outputs.len() == inputs.len().saturating_add(2));
                for (input, output) in inputs.iter().zip(outputs.iter().skip(1)) {
                    match (*input, *output) {
                        (
                            Section::Indexed { is_static, index },
                            Section::Indexed {
                                is_static: other,
                                index: found,
                            },
                        ) => assert!(is_static == other && index == found),
                        (Section::IndexedPostBase(n), Section::IndexedPostBase(m)) => {
                            assert!(n == m)
                        }
                        (
                            Section::LiteralWithNameRef {
                                never_indexed,
                                is_static,
                                index,
                                ..
                            },
                            Section::LiteralWithNameRef {
                                never_indexed: never,
                                is_static: other,
                                index: found,
                                value,
                            },
                        ) => {
                            assert!(
                                never_indexed == never
                                    && is_static == other
                                    && index == found
                                    && value.huffman == coded
                            );
                            assert!(owned_text(value, &wire, 1024)?.as_slice() == bytes);
                        }
                        (
                            Section::LiteralWithPostBaseName {
                                never_indexed,
                                index,
                                ..
                            },
                            Section::LiteralWithPostBaseName {
                                never_indexed: never,
                                index: found,
                                value,
                            },
                        ) => {
                            assert!(never_indexed == never && index == found);
                            assert!(owned_text(value, &wire, 1024)?.as_slice() == bytes);
                        }
                        (
                            Section::LiteralWithLiteralName { never_indexed, .. },
                            Section::LiteralWithLiteralName {
                                never_indexed: never,
                                name,
                                value,
                            },
                        ) => {
                            assert!(
                                never_indexed == never
                                    && name.huffman == coded
                                    && value.huffman == coded
                            );
                            assert!(
                                owned_text(name, &wire, 1024)?.as_slice() == bytes
                                    && owned_text(value, &wire, 1024)?.as_slice() == bytes
                            );
                        }
                        _ => return Err(Error::Cut),
                    }
                }
                assert!(matches!(outputs.last(), Some(Section::End)));
            }
        }
        Ok(())
    }
    #[test]
    fn strings_have_positions_without_a_scratch_limit() -> Result<(), Error> {
        let bytes = vec![b'a'; 10000];
        let input = EncoderInstruction::InsertWithLiteralName {
            name: literal(&bytes),
            value: literal(&bytes),
        };
        for coded in [false, true] {
            let wire = drive::emit_in(input.emitter(&bytes, coded)?, 257);
            let found = instruction(&wire, wire.len() / 2)?;
            if let EncoderInstruction::InsertWithLiteralName { name, value } = found {
                assert!(owned_text(name, &wire, 20000)?.len() == bytes.len());
                assert!(owned_text(value, &wire, 20000)?.len() == bytes.len());
            } else {
                return Err(Error::Cut);
            }
        }
        Ok(())
    }
    #[test]
    fn invalid_huffman_integers_and_truncated_values_are_rejected() -> Result<(), Error> {
        for wire in [
            &[0x61, 0x1e, 0][..],
            &[0x4a, b'c'][..],
            &[0x61, 0xff, 0][..],
        ] {
            for cut in 0..=wire.len() {
                assert!(instruction(wire, cut).is_err());
            }
        }
        let mut wire = vec![0x3f];
        wire.extend_from_slice(&[0xff; 10]);
        assert!(instruction(&wire, 1).is_err());
        for wire in [
            &[0][..],
            &[0, 0, 0x21, b'n', 0x84, 0xff, 0xff, 0xff, 0xff][..],
        ] {
            assert!(section(wire, 1).is_err());
        }
        Ok(())
    }
    #[test]
    fn insert_counts_recover_in_the_permitted_window_and_bases_preserve_deltas() -> Result<(), Error>
    {
        for max_entries in [1u64, 2, 6, 128] {
            for inserted in 0..max_entries.saturating_mul(4).saturating_add(3) {
                let least = inserted.saturating_sub(max_entries).saturating_add(1);
                for required in least..=inserted.saturating_add(max_entries) {
                    for base in [0, required, required.saturating_add(3)] {
                        let at = Base { required, base };
                        let prefix = Prefix::of(at, max_entries)?;
                        assert!(prefix.insert_count <= max_entries.saturating_mul(2));
                        assert!(prefix.base(max_entries, inserted)? == at);
                        assert!(prefix.sign == (base < required));
                    }
                }
            }
        }
        let invalid = Prefix {
            insert_count: 5,
            sign: false,
            delta_base: 0,
        };
        assert!(invalid.base(2, 0).is_err() && invalid.base(0, 0).is_err());
        let invalid = Prefix {
            insert_count: 3,
            sign: true,
            delta_base: 2,
        };
        assert!(invalid.base(64, 2).is_err());
        Ok(())
    }
    #[test]
    fn unread_table_results_preserve_the_following_instruction() -> Result<(), Error> {
        let mut table = Table::new(128);
        let first = EncoderInstruction::SetCapacity(128);
        let second = EncoderInstruction::SetCapacity(64);
        let mut inputs =
            fictionet_codec::FromIter([(&first, &[][..]), (&second, &[][..])].into_iter());
        assert!(table.step(Time(0), &mut inputs).is_some());
        let remaining = inputs.0.len();
        let before = (table.capacity(), table.size(), table.insert_count());
        assert!(table.step(Time(0), &mut inputs).is_none());
        assert!(inputs.0.len() == remaining);
        assert!((table.capacity(), table.size(), table.insert_count()) == before);
        table.next().ok_or(Error::Cut)??;
        assert!(table.step(Time(0), &mut inputs).is_some());
        table.next().ok_or(Error::Cut)??;
        assert!(inputs.next().is_none());
        assert!(table.capacity() < before.0);
        Ok(())
    }

    #[test]
    fn dynamic_table_owns_decoded_inserts_and_evicts_by_protocol_size() -> Result<(), Error> {
        for coded in [false, true] {
            let mut table = Table::new(100);
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &EncoderInstruction::SetCapacity(100),
                        &[][..],
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
            let mut source = b"namevalue".to_vec();
            let input = EncoderInstruction::InsertWithLiteralName {
                name: Literal {
                    value: Span { start: 0, end: 4 },
                    huffman: false,
                },
                value: Literal {
                    value: Span { start: 4, end: 9 },
                    huffman: false,
                },
            };
            let mut wire = drive::emit_in(input.emitter(&source, coded)?, 2);
            let instruction = instruction(&wire, 3)?;
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &instruction,
                        wire.as_slice(),
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
            source.fill(0);
            wire.fill(0);
            let (name, value) = table.get(0).ok_or(Error::Cut)?;
            assert!(name == b"name" && value == b"value");
            let at = Base {
                required: table.insert_count(),
                base: table.insert_count(),
            };
            let field = table
                .field(
                    at,
                    &Section::Indexed {
                        is_static: false,
                        index: 0,
                    },
                    &[],
                )?
                .ok_or(Error::Cut)?;
            assert!(field.name.as_ptr() == name.as_ptr() && field.value.as_ptr() == value.as_ptr());
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &EncoderInstruction::Duplicate(
                            table
                                .insert_count()
                                .checked_sub(1)
                                .and_then(|last| last.checked_sub(0))
                                .ok_or(Error::Cut)?,
                        ),
                        &[][..],
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
            assert!(table.size() == table.len() as u64 * 41);
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &EncoderInstruction::SetCapacity(41),
                        &[][..],
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
            assert!(table.len() == 1 && table.get(0).is_none() && table.get(1).is_some());
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &EncoderInstruction::Duplicate(
                            table
                                .insert_count()
                                .checked_sub(1)
                                .and_then(|last| last.checked_sub(1))
                                .ok_or(Error::Cut)?,
                        ),
                        &[][..],
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
            assert!(table.get(1).is_none() && table.get(2).is_some());
            let snapshot = (table.len(), table.size(), table.insert_count());
            assert!(
                {
                    table.step(
                        Time(0),
                        &mut fictionet_codec::FromIter(core::iter::once((
                            [b'n'; 30].as_slice(),
                            [b'v'; 39].as_slice(),
                        ))),
                    );
                    table.next().ok_or(Error::Cut)?
                }
                .is_err()
            );
            assert!((table.len(), table.size(), table.insert_count()) == snapshot);
            assert!(
                {
                    table.step(
                        Time(0),
                        &mut fictionet_codec::FromIter(core::iter::once((
                            &EncoderInstruction::SetCapacity(101),
                            &[][..],
                        ))),
                    );
                    table.next().ok_or(Error::Cut)?
                }
                .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn references_obey_static_table_bounds_and_required_insert_count() -> Result<(), Error> {
        let mut table = Table::new(200);
        {
            table.step(
                Time(0),
                &mut fictionet_codec::FromIter(core::iter::once((
                    &EncoderInstruction::SetCapacity(200),
                    &[][..],
                ))),
            );
            table.next().ok_or(Error::Cut)?
        }?;
        for value in [b"a", b"b", b"c"] {
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        (b"name").as_slice(),
                        (value).as_slice(),
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            }?;
        }
        let at = Base {
            required: 2,
            base: 2,
        };
        for index in 0..=3 {
            let line = Section::Indexed {
                is_static: false,
                index,
            };
            assert!(table.field(at, &line, &[]).is_ok() == (index < 2));
        }
        assert!(table.field(at, &Section::IndexedPostBase(0), &[]).is_err());
        for index in 0..=99 {
            assert!(
                table
                    .field(
                        at,
                        &Section::Indexed {
                            is_static: true,
                            index
                        },
                        &[]
                    )
                    .is_ok()
                    == (index < STATIC_ENTRIES)
            );
        }
        {
            table.step(
                Time(0),
                &mut fictionet_codec::FromIter(core::iter::once((
                    &EncoderInstruction::SetCapacity(80),
                    &[][..],
                ))),
            );
            table.next().ok_or(Error::Cut)?
        }?;
        assert!(
            table
                .field(
                    at,
                    &Section::Indexed {
                        is_static: false,
                        index: 1
                    },
                    &[]
                )
                .is_err()
        );
        Ok(())
    }
    #[test]
    fn static_field_sections_agree_with_independent_decoding() -> Result<(), Error> {
        for coded in [false, true] {
            let bytes = b"custom value";
            let prefix = Section::Prefix(Prefix {
                insert_count: 0,
                sign: false,
                delta_base: 0,
            });
            let mut wire = drive::emit_in(prefix.emitter(&[], false)?, 1);
            let inputs = [
                Section::Indexed {
                    is_static: true,
                    index: 17,
                },
                Section::LiteralWithNameRef {
                    never_indexed: false,
                    is_static: true,
                    index: 1,
                    value: literal(bytes),
                },
                Section::LiteralWithLiteralName {
                    never_indexed: true,
                    name: literal(bytes),
                    value: literal(bytes),
                },
            ];
            for input in inputs {
                wire.extend(drive::emit_in(input.emitter(bytes, coded)?, 1));
            }
            let other = quiche::h3::qpack::Decoder::new()
                .decode(&wire, u64::MAX)
                .map_err(|_| Error::Text)?;
            let table = Table::new(0);
            let outputs = section(&wire, 2)?;
            let mut fields = Vec::new();
            for output in outputs {
                let field = table.field(
                    Base {
                        required: 0,
                        base: 0,
                    },
                    &output,
                    &wire,
                )?;
                if let Some(field) = field {
                    let (name, value) = match output {
                        Section::LiteralWithNameRef { value, .. } => {
                            (field.name.to_vec(), owned_text(value, &wire, 1024)?)
                        }
                        Section::LiteralWithLiteralName { name, value, .. } => (
                            owned_text(name, &wire, 1024)?,
                            owned_text(value, &wire, 1024)?,
                        ),
                        _ => (field.name.to_vec(), field.value.to_vec()),
                    };
                    fields.push((name, value));
                }
            }
            assert!(fields.len() == other.len());
            for ((name, value), header) in fields.iter().zip(other) {
                use quiche::h3::NameValue;
                assert!(name.as_slice() == header.name() && value.as_slice() == header.value());
            }
        }
        Ok(())
    }

    #[test]
    fn independently_encoded_fields_resolve_to_the_original_headers() -> Result<(), Error> {
        let headers = [
            quiche::h3::Header::new(b":method", b"GET"),
            quiche::h3::Header::new(b"x-custom", b"a literal value"),
        ];
        let mut wire = vec![0; 4096];
        let size = quiche::h3::qpack::Encoder::new()
            .encode(&headers, &mut wire)
            .map_err(|_| Error::Text)?;
        wire.truncate(size);
        let table = Table::new(0);
        for cut in 0..=wire.len() {
            let lines = section(&wire, cut)?;
            let mut expected = headers.iter();
            for line in lines {
                let Some(field) = table.field(
                    Base {
                        required: 0,
                        base: 0,
                    },
                    &line,
                    &wire,
                )?
                else {
                    continue;
                };
                let header = expected.next().ok_or(Error::Text)?;
                let (name, value) = match line {
                    Section::LiteralWithNameRef { value, .. } => {
                        (field.name.to_vec(), owned_text(value, &wire, 4096)?)
                    }
                    Section::LiteralWithLiteralName { name, value, .. } => (
                        owned_text(name, &wire, 4096)?,
                        owned_text(value, &wire, 4096)?,
                    ),
                    _ => (field.name.to_vec(), field.value.to_vec()),
                };
                use quiche::h3::NameValue;
                assert!(name.as_slice() == header.name() && value.as_slice() == header.value());
            }
            assert!(expected.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn tables_follow_an_independent_queue_through_inserts_references_and_eviction()
    -> Result<(), Error> {
        let mut encoder = Table::new(300);
        let mut decoder = Table::new(300);
        let mut model: VecDeque<(Vec<u8>, Vec<u8>)> = VecDeque::new();
        let mut capacity = 0u64;
        let mut inserted = 0u64;
        let mut seed = 83u64;
        for round in 0..20000usize {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let length = (seed % 120) as usize;
            let source = vec![(seed >> 32) as u8; length];
            let index = (seed >> 16) % 4;
            let instruction = match round % 6 {
                0 => EncoderInstruction::SetCapacity(seed % 301),
                1 => EncoderInstruction::Duplicate(index),
                2 => EncoderInstruction::InsertWithNameRef {
                    is_static: true,
                    index: seed % 99,
                    value: literal(&source),
                },
                3 => EncoderInstruction::InsertWithNameRef {
                    is_static: false,
                    index,
                    value: literal(&source),
                },
                _ => EncoderInstruction::InsertWithLiteralName {
                    name: literal(&source),
                    value: literal(&source),
                },
            };
            let relative = |index: u64| {
                model
                    .len()
                    .checked_sub(1)
                    .and_then(|top| top.checked_sub(index as usize))
                    .and_then(|at| model.get(at))
                    .cloned()
            };
            let pair = match instruction {
                EncoderInstruction::SetCapacity(_) => None,
                EncoderInstruction::Duplicate(index) => relative(index),
                EncoderInstruction::InsertWithNameRef {
                    is_static: true,
                    index,
                    ..
                } => {
                    let (name, _) = static_entry(index).ok_or(Error::StaticIndex(index))?;
                    Some((name.to_vec(), source.clone()))
                }
                EncoderInstruction::InsertWithNameRef { index, .. } => {
                    relative(index).map(|(name, _)| (name, source.clone()))
                }
                EncoderInstruction::InsertWithLiteralName { .. } => {
                    Some((source.clone(), source.clone()))
                }
            };
            let accepted = if let EncoderInstruction::SetCapacity(next) = instruction {
                capacity = next;
                true
            } else if let Some((name, value)) = pair {
                let size = (name.len() as u64)
                    .saturating_add(value.len() as u64)
                    .saturating_add(ENTRY_OVERHEAD);
                if size > capacity {
                    false
                } else {
                    let current = |model: &VecDeque<(Vec<u8>, Vec<u8>)>| {
                        model
                            .iter()
                            .map(|(name, value)| {
                                (name.len() as u64)
                                    .saturating_add(value.len() as u64)
                                    .saturating_add(ENTRY_OVERHEAD)
                            })
                            .sum::<u64>()
                    };
                    while current(&model).saturating_add(size) > capacity {
                        model.pop_front();
                    }
                    model.push_back((name, value));
                    inserted = inserted.checked_add(1).ok_or(Error::InsertCount)?;
                    true
                }
            } else {
                false
            };
            if matches!(instruction, EncoderInstruction::SetCapacity(_)) {
                while model
                    .iter()
                    .map(|(name, value)| {
                        (name.len() as u64)
                            .saturating_add(value.len() as u64)
                            .saturating_add(ENTRY_OVERHEAD)
                    })
                    .sum::<u64>()
                    > capacity
                {
                    model.pop_front();
                }
            }
            let result = {
                encoder.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        &instruction,
                        source.as_slice(),
                    ))),
                );
                encoder.next().ok_or(Error::Cut)?
            };
            assert!(result.is_ok() == accepted);
            if accepted {
                let wire =
                    drive::emit_in(instruction.emitter(&source, round.is_multiple_of(2))?, 3);
                let parsed = super::tests::instruction(&wire, wire.len() / 2)?;
                {
                    decoder.step(
                        Time(0),
                        &mut fictionet_codec::FromIter(core::iter::once((
                            &parsed,
                            wire.as_slice(),
                        ))),
                    );
                    decoder.next().ok_or(Error::Cut)?
                }?;
            }
            for table in [&encoder, &decoder] {
                assert!(
                    table.capacity() == capacity
                        && table.len() == model.len()
                        && table.insert_count() == inserted
                );
                let size = model
                    .iter()
                    .map(|(name, value)| {
                        (name.len() as u64)
                            .saturating_add(value.len() as u64)
                            .saturating_add(ENTRY_OVERHEAD)
                    })
                    .sum::<u64>();
                assert!(table.size() == size && size <= capacity);
                let first = inserted
                    .checked_sub(model.len() as u64)
                    .ok_or(Error::InsertCount)?;
                for (offset, (name, value)) in model.iter().enumerate() {
                    assert!(
                        table.get(first.saturating_add(offset as u64))
                            == Some((name.as_slice(), value.as_slice()))
                    );
                }
                assert!(table.get(inserted).is_none());
                assert!(
                    first
                        .checked_sub(1)
                        .is_none_or(|gone| table.get(gone).is_none())
                );
                assert!(table.slots.len() as u64 <= table.max_entries().saturating_mul(2));
            }
        }
        Ok(())
    }

    #[test]
    fn wire_views_use_the_section_origin_for_each_literal() -> Result<(), Error> {
        let bytes = b"field";
        let mut wire = drive::emit_in(
            Section::Prefix(Prefix {
                insert_count: 0,
                sign: false,
                delta_base: 0,
            })
            .emitter(&[], false)?,
            1,
        );
        for line in [
            Section::LiteralWithLiteralName {
                never_indexed: true,
                name: literal(bytes),
                value: literal(bytes),
            },
            Section::LiteralWithNameRef {
                never_indexed: false,
                is_static: true,
                index: 1,
                value: literal(bytes),
            },
            Section::LiteralWithPostBaseName {
                never_indexed: true,
                index: 17,
                value: literal(bytes),
            },
        ] {
            wire.extend(drive::emit_in(line.emitter(bytes, true)?, 1));
        }
        let mut tree = Tree::default();
        let used = fictionet_codec::view::read(&mut FieldSection::new(), &wire, 0, &mut tree)?;
        tree.closed();
        assert!(used == wire.len());
        for leaf in tree.leaves {
            assert!(leaf.span.end <= wire.len());
        }
        Ok(())
    }
    #[test]
    fn exhausted_insert_count_preserves_the_table() -> Result<(), Error> {
        let mut table = Table::new(128);
        {
            table.step(
                Time(0),
                &mut fictionet_codec::FromIter(core::iter::once((
                    &EncoderInstruction::SetCapacity(128),
                    &[][..],
                ))),
            );
            table.next().ok_or(Error::Cut)?
        }?;
        let name = b"name";
        let value = b"value";
        {
            table.step(
                Time(0),
                &mut fictionet_codec::FromIter(core::iter::once((
                    (name).as_slice(),
                    (value).as_slice(),
                ))),
            );
            table.next().ok_or(Error::Cut)?
        }?;
        table.inserted = u64::MAX;
        let before = (table.len(), table.size(), table.insert_count());
        assert!(matches!(
            {
                table.step(
                    Time(0),
                    &mut fictionet_codec::FromIter(core::iter::once((
                        (b"other").as_slice(),
                        (b"field").as_slice(),
                    ))),
                );
                table.next().ok_or(Error::Cut)?
            },
            Err(Error::TooLong)
        ));
        assert!((table.len(), table.size(), table.insert_count()) == before);
        let field = table.get(u64::MAX.saturating_sub(1)).ok_or(Error::Text)?;
        assert!(field.0 == name && field.1 == value);
        Ok(())
    }
}
