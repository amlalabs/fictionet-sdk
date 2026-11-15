//! QPACK, the field compression of HTTP/3, with no I/O.
//!
//! Messages, after RFC 9204, with the integers and the Huffman code of
//! RFC 7541:
//!
//! - The encoder stream (section 4.3): Set Dynamic Table Capacity, Insert
//!   with Name Reference, Insert with Literal Name, and Duplicate.
//! - The decoder stream (section 4.4): Section Acknowledgment, Stream
//!   Cancellation, and Insert Count Increment.
//! - An encoded field section (section 4.5): its prefix (the Required
//!   Insert Count and the Base), then field lines: Indexed, Indexed with
//!   Post-Base Index, Literal with Name Reference, Literal with Post-Base
//!   Name Reference, and Literal with Literal Name.
//!
//! HTTP/3 does not send fields as text. A field line names an entry in a
//! fixed table of 99 common fields (the static table), an entry in a table
//! the two ends build as they go (the dynamic table), or spells the field
//! out. The encoder fills the dynamic table with instructions on its
//! encoder stream, and the decoder applies the same instructions to its
//! copy, so the two stay in step.
//!
//! [`EncoderStream`], [`DecoderStream`] and [`FieldSection`] read the
//! three, cut anywhere. A field section runs to the end of its input, so
//! its last output comes when its reader is told the input is over. The
//! strings of an instruction or a field line are kept, decoded, in a
//! scratch of `CAP` bytes, and given as handles read with the reader's
//! `held`. Each value has an `emitter` that writes it.
//!
//! [`Table`] is the dynamic table, the same at both ends: instructions are
//! applied to it, and field lines are resolved against it and the static
//! table. Its storage comes from the allocator, charged to an account, and
//! grows as entries are inserted, up to what the capacity the two ends
//! agreed on needs.
//!
//! Each reader can feed a packet view: it shows an instruction, a prefix
//! or a field line as named fields, with the name and value of a static
//! entry beside its index.
//!
//! ```
//! use fictionet_codec::Parse;
//! use fictionet_core::Mem;
//! use fictionet_protocols::qpack::{Base, FieldSection, Section, Table};
//!
//! // RFC 9204 Appendix B.1: a literal value with static name entry 1.
//! let mut bytes = [0u8; 15];
//! bytes[..4].copy_from_slice(&[0x00, 0x00, 0x51, 0x0b]);
//! bytes[4..].copy_from_slice(b"/index.html");
//! let mem = Mem::heap(1 << 16);
//! let table = Table::new(mem.root(), 220);
//! let mut reader = FieldSection::<64>::new();
//! let mut at = 0;
//! let mut base = Base { required: 0, base: 0 };
//! while at < bytes.len() {
//!     let (used, fed) = reader.feed(&bytes[at..])?;
//!     at += used;
//!     match fed.found() {
//!         Some(Section::Prefix(prefix)) => {
//!             base = prefix.base(table.max_entries(), table.insert_count())?;
//!         }
//!         Some(line) => {
//!             let field = table.field(base, &line, reader.held())?;
//!             let field = field.ok_or(fictionet_protocols::qpack::Error::Cut)?;
//!             assert_eq!((field.name, field.value), (&b":path"[..], &b"/index.html"[..]));
//!         }
//!         None => {}
//!     }
//! }
//! assert_eq!(reader.end()?, Some(Section::End));
//! # Ok::<(), fictionet_protocols::qpack::Error>(())
//! ```

use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::{Arm, Fed, Parse, Seq, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Scratch, Text};
use fictionet_core::{AccountId, Backing, Mem, Table as Row};

use crate::huffman::{self, Decode, Encode};
use crate::prefix_int::{self, Integer, PutInteger};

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

/// The static table (RFC 9204 Appendix A): name and value by index.
pub const STATIC_TABLE: [(&str, &str); 99] = [
    (":authority", ""),
    (":path", "/"),
    ("age", "0"),
    ("content-disposition", ""),
    ("content-length", "0"),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("referer", ""),
    ("set-cookie", ""),
    (":method", "CONNECT"),
    (":method", "DELETE"),
    (":method", "GET"),
    (":method", "HEAD"),
    (":method", "OPTIONS"),
    (":method", "POST"),
    (":method", "PUT"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "103"),
    (":status", "200"),
    (":status", "304"),
    (":status", "404"),
    (":status", "503"),
    ("accept", "*/*"),
    ("accept", "application/dns-message"),
    ("accept-encoding", "gzip, deflate, br"),
    ("accept-ranges", "bytes"),
    ("access-control-allow-headers", "cache-control"),
    ("access-control-allow-headers", "content-type"),
    ("access-control-allow-origin", "*"),
    ("cache-control", "max-age=0"),
    ("cache-control", "max-age=2592000"),
    ("cache-control", "max-age=604800"),
    ("cache-control", "no-cache"),
    ("cache-control", "no-store"),
    ("cache-control", "public, max-age=31536000"),
    ("content-encoding", "br"),
    ("content-encoding", "gzip"),
    ("content-type", "application/dns-message"),
    ("content-type", "application/javascript"),
    ("content-type", "application/json"),
    ("content-type", "application/x-www-form-urlencoded"),
    ("content-type", "image/gif"),
    ("content-type", "image/jpeg"),
    ("content-type", "image/png"),
    ("content-type", "text/css"),
    ("content-type", "text/html; charset=utf-8"),
    ("content-type", "text/plain"),
    ("content-type", "text/plain;charset=utf-8"),
    ("range", "bytes=0-"),
    ("strict-transport-security", "max-age=31536000"),
    (
        "strict-transport-security",
        "max-age=31536000; includesubdomains",
    ),
    (
        "strict-transport-security",
        "max-age=31536000; includesubdomains; preload",
    ),
    ("vary", "accept-encoding"),
    ("vary", "origin"),
    ("x-content-type-options", "nosniff"),
    ("x-xss-protection", "1; mode=block"),
    (":status", "100"),
    (":status", "204"),
    (":status", "206"),
    (":status", "302"),
    (":status", "400"),
    (":status", "403"),
    (":status", "421"),
    (":status", "425"),
    (":status", "500"),
    ("accept-language", ""),
    ("access-control-allow-credentials", "FALSE"),
    ("access-control-allow-credentials", "TRUE"),
    ("access-control-allow-headers", "*"),
    ("access-control-allow-methods", "get"),
    ("access-control-allow-methods", "get, post, options"),
    ("access-control-allow-methods", "options"),
    ("access-control-expose-headers", "content-length"),
    ("access-control-request-headers", "content-type"),
    ("access-control-request-method", "get"),
    ("access-control-request-method", "post"),
    ("alt-svc", "clear"),
    ("authorization", ""),
    (
        "content-security-policy",
        "script-src 'none'; object-src 'none'; base-uri 'none'",
    ),
    ("early-data", "1"),
    ("expect-ct", ""),
    ("forwarded", ""),
    ("if-range", ""),
    ("origin", ""),
    ("purpose", "prefetch"),
    ("server", ""),
    ("timing-allow-origin", "*"),
    ("upgrade-insecure-requests", "1"),
    ("user-agent", ""),
    ("x-forwarded-for", ""),
    ("x-frame-options", "deny"),
    ("x-frame-options", "sameorigin"),
];

/// The static entry at `index`, if there is one.
pub fn static_entry(index: u64) -> Option<(&'static str, &'static str)> {
    usize::try_from(index)
        .ok()
        .and_then(|index| STATIC_TABLE.get(index))
        .copied()
}

/// The index of the static entry with this name and value.
pub fn static_find(name: &[u8], value: &[u8]) -> Option<u64> {
    STATIC_TABLE
        .iter()
        .position(|(n, v)| n.as_bytes() == name && v.as_bytes() == value)
        .map(|index| index as u64)
}

/// The index of the first static entry with this name.
pub fn static_find_name(name: &[u8]) -> Option<u64> {
    STATIC_TABLE
        .iter()
        .position(|(n, _)| n.as_bytes() == name)
        .map(|index| index as u64)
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
    /// reader's scratch.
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
    /// The account the table is charged to has no room for it to grow.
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

impl From<huffman::Error> for Error {
    fn from(_: huffman::Error) -> Error {
        Error::Huffman
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Cut => f.write_str("the input ended inside a QPACK value"),
            Error::Integer => f.write_str("an integer too large"),
            Error::TooLong => f.write_str("strings longer than the reader keeps"),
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

/// The smaller of a count of bytes there are and a count still to come.
fn within(there: usize, left: u64) -> usize {
    match usize::try_from(left) {
        Ok(left) => there.min(left),
        Err(_) => there,
    }
}

/// Where the reader of one string literal is.
#[derive(Clone, Copy, Debug)]
enum Word {
    /// Not in a string.
    Idle,
    /// In the length, which says whether the string is Huffman-coded.
    Length { coded: bool },
    /// In the bytes of a plain string, with this many to come.
    Plain { left: u64, start: usize },
    /// In the bytes of a coded string, with this many to come.
    Coded { left: u64, start: usize },
}

/// Reads the string literals of one instruction or field line (RFC 9204
/// section 4.1.2) into a scratch, decoded, and gives a handle to each.
#[derive(Clone, Copy, Debug)]
struct Words<const CAP: usize> {
    scratch: Scratch<CAP>,
    length: Integer,
    decode: Decode,
    word: Word,
}

impl<const CAP: usize> Words<CAP> {
    const fn new() -> Self {
        Words {
            scratch: Scratch::new(),
            length: Integer::new(7),
            decode: Decode::new(),
            word: Word::Idle,
        }
    }

    /// Starts a string whose length has a prefix of `prefix` bits. `first`
    /// is the byte the string starts with, which is not used here: the bit
    /// above its prefix says whether the string is Huffman-coded.
    fn begin(&mut self, prefix: u8, first: u8) {
        let flag = 1u8.checked_shl(u32::from(prefix));
        self.length = Integer::new(prefix);
        self.word = Word::Length {
            coded: flag.is_some_and(|flag| first & flag != 0),
        };
    }

    /// Takes bytes of the string. Gives the handle of the string once it
    /// is whole.
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<Text>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            match self.word {
                Word::Idle => return Ok((used, None)),
                Word::Length { coded } => {
                    let (count, fed) = self.length.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(left) = fed else {
                        return Ok((used, None));
                    };
                    let start = self.scratch.len();
                    // A plain string that cannot fit is refused at its
                    // length, wherever the input is cut.
                    let room = CAP.saturating_sub(start) as u64;
                    if !coded && left > room {
                        return Err(Error::TooLong);
                    }
                    self.decode.reset();
                    self.word = if coded {
                        Word::Coded { left, start }
                    } else {
                        Word::Plain { left, start }
                    };
                }
                Word::Plain { left, start } => {
                    let take = within(more.len(), left);
                    let bytes = more.get(..take).ok_or(Error::TooLong)?;
                    self.scratch.extend(bytes).map_err(|_| Error::TooLong)?;
                    used = used.saturating_add(take);
                    let left = left.saturating_sub(take as u64);
                    if left != 0 {
                        self.word = Word::Plain { left, start };
                        return Ok((used, None));
                    }
                    self.word = Word::Idle;
                    return Ok((used, Some(self.scratch.since(start))));
                }
                Word::Coded { left: 0, start } => {
                    self.decode.end()?;
                    self.word = Word::Idle;
                    return Ok((used, Some(self.scratch.since(start))));
                }
                Word::Coded { left, start } => {
                    let take = within(more.len(), left);
                    let window = more.get(..take).ok_or(Error::TooLong)?;
                    if window.is_empty() {
                        return Ok((used, None));
                    }
                    let (count, fed) = self.decode.feed(window)?;
                    if let Some(found) = fed.found() {
                        self.scratch
                            .extend(found.as_slice())
                            .map_err(|_| Error::TooLong)?;
                    }
                    used = used.saturating_add(count);
                    self.word = Word::Coded {
                        left: left.saturating_sub(count as u64),
                        start,
                    };
                }
            }
        }
    }

    fn reset(&mut self) {
        self.scratch.clear();
        self.word = Word::Idle;
    }
}

/// An instruction on the encoder stream (RFC 9204 section 4.3). Its texts
/// are read with [`EncoderStream::held`].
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
        value: Text,
    },
    /// Insert with Literal Name.
    InsertWithLiteralName {
        /// The name.
        name: Text,
        /// The value.
        value: Text,
    },
    /// Duplicate: the dynamic entry that many inserts back, inserted
    /// again.
    Duplicate(u64),
}

/// Where the reader of an encoder instruction is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Encoding {
    Start,
    Capacity,
    Duplicate,
    NameIndex,
    Name,
    ValueStart,
    Value,
    Given,
}

/// Reads the encoder stream, one instruction at a time. The strings of
/// one instruction may have up to `CAP` bytes together.
#[derive(Clone, Copy, Debug)]
pub struct EncoderStream<const CAP: usize> {
    words: Words<CAP>,
    number: Integer,
    step: Encoding,
    is_static: bool,
    index: u64,
    name: Option<Text>,
}

impl<const CAP: usize> EncoderStream<CAP> {
    /// A reader at the start of an instruction.
    pub const fn new() -> Self {
        EncoderStream {
            words: Words::new(),
            number: Integer::new(5),
            step: Encoding::Start,
            is_static: false,
            index: 0,
            name: None,
        }
    }

    /// The bytes the reader keeps: what the texts of an instruction are
    /// read with. They stay until the reader is reset.
    pub fn held(&self) -> &[u8] {
        self.words.scratch.bytes()
    }
}

impl<const CAP: usize> Default for EncoderStream<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> Parse for EncoderStream<CAP> {
    type Out<'a> = EncoderInstruction;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<EncoderInstruction>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            match self.step {
                Encoding::Given => return Ok((used, Fed::Nothing)),
                Encoding::Start => {
                    let Some(&first) = more.first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.step = if first & 0x80 != 0 {
                        self.is_static = first & 0x40 != 0;
                        self.number = Integer::new(6);
                        Encoding::NameIndex
                    } else if first & 0x40 != 0 {
                        self.words.begin(5, first);
                        Encoding::Name
                    } else {
                        self.number = Integer::new(5);
                        if first & 0x20 != 0 {
                            Encoding::Capacity
                        } else {
                            Encoding::Duplicate
                        }
                    };
                }
                Encoding::Capacity | Encoding::Duplicate | Encoding::NameIndex => {
                    let (count, fed) = self.number.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(number) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    let instruction = match self.step {
                        Encoding::Capacity => EncoderInstruction::SetCapacity(number),
                        Encoding::Duplicate => EncoderInstruction::Duplicate(number),
                        _ => {
                            self.index = number;
                            self.step = Encoding::ValueStart;
                            continue;
                        }
                    };
                    self.step = Encoding::Given;
                    return Ok((used, Fed::Last(instruction)));
                }
                Encoding::Name => {
                    let (count, text) = self.words.feed(more)?;
                    used = used.saturating_add(count);
                    let Some(text) = text else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.name = Some(text);
                    self.step = Encoding::ValueStart;
                }
                Encoding::ValueStart => {
                    let Some(&first) = more.first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.words.begin(7, first);
                    self.step = Encoding::Value;
                }
                Encoding::Value => {
                    let (count, text) = self.words.feed(more)?;
                    used = used.saturating_add(count);
                    let Some(value) = text else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.step = Encoding::Given;
                    let instruction = match self.name {
                        Some(name) => EncoderInstruction::InsertWithLiteralName { name, value },
                        None => EncoderInstruction::InsertWithNameRef {
                            is_static: self.is_static,
                            index: self.index,
                            value,
                        },
                    };
                    return Ok((used, Fed::Last(instruction)));
                }
            }
        }
    }

    fn end(&mut self) -> Result<Option<EncoderInstruction>, Error> {
        match self.step {
            Encoding::Start | Encoding::Given => Ok(None),
            _ => Err(Error::Cut),
        }
    }

    fn reset(&mut self) {
        self.words.reset();
        self.step = Encoding::Start;
        self.name = None;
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

/// Reads the decoder stream, one instruction at a time.
#[derive(Clone, Copy, Debug)]
pub struct DecoderStream {
    number: Integer,
    /// The first byte of the instruction being read, if it has started.
    first: Option<u8>,
    given: bool,
}

impl DecoderStream {
    /// A reader at the start of an instruction.
    pub const fn new() -> Self {
        DecoderStream {
            number: Integer::new(6),
            first: None,
            given: false,
        }
    }
}

impl Default for DecoderStream {
    fn default() -> Self {
        Self::new()
    }
}

impl Parse for DecoderStream {
    type Out<'a> = DecoderInstruction;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<DecoderInstruction>), Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let first = match self.first {
            Some(first) => first,
            None => {
                let Some(&first) = input.first() else {
                    return Ok((0, Fed::Nothing));
                };
                self.number = Integer::new(if first & 0x80 != 0 { 7 } else { 6 });
                self.first = Some(first);
                first
            }
        };
        let (used, fed) = self.number.feed(input)?;
        let Fed::Last(number) = fed else {
            return Ok((used, Fed::Nothing));
        };
        let instruction = if first & 0x80 != 0 {
            DecoderInstruction::SectionAck(number)
        } else if first & 0x40 != 0 {
            DecoderInstruction::StreamCancel(number)
        } else if number == 0 {
            return Err(Error::ZeroIncrement);
        } else {
            DecoderInstruction::InsertCountIncrement(number)
        };
        self.given = true;
        Ok((used, Fed::Last(instruction)))
    }

    fn end(&mut self) -> Result<Option<DecoderInstruction>, Error> {
        if self.given || self.first.is_none() {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = DecoderStream::new();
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

impl Prefix {
    /// What the prefix stands for, at a decoder whose table may hold
    /// `max_entries` entries and has had `inserted` inserts (RFC 9204
    /// sections 4.5.1.1 and 4.5.1.2).
    pub fn base(&self, max_entries: u64, inserted: u64) -> Result<Base, Error> {
        let required = if self.insert_count == 0 {
            0
        } else {
            let full = max_entries.checked_mul(2).ok_or(Error::InsertCount)?;
            if self.insert_count > full {
                return Err(Error::InsertCount);
            }
            let most = inserted
                .checked_add(max_entries)
                .ok_or(Error::InsertCount)?;
            let wrapped = most.checked_div(full).ok_or(Error::InsertCount)?;
            let wrapped = wrapped.checked_mul(full).ok_or(Error::InsertCount)?;
            let mut required = wrapped
                .checked_add(self.insert_count.saturating_sub(1))
                .ok_or(Error::InsertCount)?;
            if required > most {
                if required <= full {
                    return Err(Error::InsertCount);
                }
                required = required.saturating_sub(full);
            }
            if required == 0 {
                return Err(Error::InsertCount);
            }
            required
        };
        let base = if self.sign {
            required
                .checked_sub(self.delta_base)
                .and_then(|base| base.checked_sub(1))
        } else {
            required.checked_add(self.delta_base)
        };
        Ok(Base {
            required,
            base: base.ok_or(Error::Base)?,
        })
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
/// prefix, a field line, or its end. The texts of a line are read with
/// [`FieldSection::held`].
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
        value: Text,
    },
    /// Literal Field Line with Post-Base Name Reference.
    LiteralWithPostBaseName {
        /// Whether the field must never be put in a table.
        never_indexed: bool,
        /// The index of the name, as sent.
        index: u64,
        /// The value.
        value: Text,
    },
    /// Literal Field Line with Literal Name.
    LiteralWithLiteralName {
        /// Whether the field must never be put in a table.
        never_indexed: bool,
        /// The name.
        name: Text,
        /// The value.
        value: Text,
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

/// Reads one encoded field section. The strings of one field line may
/// have up to `CAP` bytes together.
#[derive(Clone, Copy, Debug)]
pub struct FieldSection<const CAP: usize> {
    words: Words<CAP>,
    number: Integer,
    step: Reading,
    kind: Kind,
    insert_count: u64,
    sign: bool,
    index: u64,
    name: Option<Text>,
}

impl<const CAP: usize> FieldSection<CAP> {
    /// A reader at the start of a section.
    pub const fn new() -> Self {
        FieldSection {
            words: Words::new(),
            number: Integer::new(8),
            step: Reading::Start,
            kind: Kind::PostBase,
            insert_count: 0,
            sign: false,
            index: 0,
            name: None,
        }
    }

    /// The bytes the reader keeps: what the texts of a field line are read
    /// with. They stay until the next call.
    pub fn held(&self) -> &[u8] {
        self.words.scratch.bytes()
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
    fn line(&self, value: Text) -> Section {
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
                    None => Text::EMPTY,
                },
                value,
            },
        }
    }
}

impl<const CAP: usize> Default for FieldSection<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> Parse for FieldSection<CAP> {
    type Out<'a> = Section;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Section>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            match self.step {
                Reading::Given => return Ok((used, Fed::Nothing)),
                Reading::Start | Reading::Sign | Reading::Line | Reading::ValueStart => {
                    let Some(&first) = more.first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.step = match self.step {
                        Reading::Start => {
                            self.number = Integer::new(8);
                            Reading::Count
                        }
                        Reading::Sign => {
                            self.sign = first & 0x80 != 0;
                            self.number = Integer::new(7);
                            Reading::Delta
                        }
                        Reading::Line => {
                            // The texts of the line before are given up.
                            self.words.reset();
                            self.name = None;
                            let (kind, prefix) = Self::kind(first);
                            self.kind = kind;
                            if let Kind::LiteralName { .. } = kind {
                                self.words.begin(prefix, first);
                                Reading::Name
                            } else {
                                self.number = Integer::new(prefix);
                                Reading::Index
                            }
                        }
                        _ => {
                            self.words.begin(7, first);
                            Reading::Value
                        }
                    };
                }
                Reading::Count | Reading::Delta | Reading::Index => {
                    let (count, fed) = self.number.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(number) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    match self.step {
                        Reading::Count => {
                            self.insert_count = number;
                            self.step = Reading::Sign;
                        }
                        Reading::Delta => {
                            self.step = Reading::Line;
                            let prefix = Prefix {
                                insert_count: self.insert_count,
                                sign: self.sign,
                                delta_base: number,
                            };
                            return Ok((used, Fed::More(Section::Prefix(prefix))));
                        }
                        _ => {
                            self.index = number;
                            if let Kind::Indexed { .. } | Kind::PostBase = self.kind {
                                self.step = Reading::Line;
                                return Ok((used, Fed::More(self.line(Text::EMPTY))));
                            }
                            self.step = Reading::ValueStart;
                        }
                    }
                }
                Reading::Name | Reading::Value => {
                    let (count, text) = self.words.feed(more)?;
                    used = used.saturating_add(count);
                    let Some(text) = text else {
                        return Ok((used, Fed::Nothing));
                    };
                    if self.step == Reading::Name {
                        self.name = Some(text);
                        self.step = Reading::ValueStart;
                    } else {
                        self.step = Reading::Line;
                        return Ok((used, Fed::More(self.line(text))));
                    }
                }
            }
        }
    }

    fn end(&mut self) -> Result<Option<Section>, Error> {
        match self.step {
            Reading::Start | Reading::Given => Ok(None),
            Reading::Line => {
                self.step = Reading::Given;
                Ok(Some(Section::End))
            }
            _ => Err(Error::Cut),
        }
    }

    fn reset(&mut self) {
        *self = FieldSection::new();
    }
}

/// A string literal being written: its length, under a flag that says
/// whether it is Huffman-coded, then its bytes.
type PutText<'a> = Seq<PutInteger, Arm<PutBytes<'a>, Encode<'a>>>;

/// A string literal with a length prefix of `prefix` bits, under the
/// higher bits `flags`.
fn put_text(prefix: u8, flags: u8, bytes: &[u8], coded: bool) -> Result<PutText<'_>, Error> {
    let flag = match 1u8.checked_shl(u32::from(prefix)) {
        Some(flag) if coded => flag,
        _ => 0,
    };
    let (length, body) = if coded {
        (huffman::encoded_len(bytes), Arm::B(Encode::new(bytes)))
    } else {
        (bytes.len(), Arm::A(PutBytes::new(bytes)))
    };
    let length = PutInteger::new(prefix, flags | flag, length as u64)?;
    Ok(Seq::new(length, body))
}

/// The bytes a text points at, in `bytes`.
fn text_in(text: Text, bytes: &[u8]) -> Result<&[u8], Error> {
    text.of(bytes, bytes).ok_or(Error::Text)
}

/// Writes one instruction or one part of a field section.
#[derive(Clone, Copy, Debug)]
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
                    put_text(7, 0, text_in(value, bytes)?, coded)?,
                ))
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => Put::Literal(Seq::new(
                put_text(5, 0x40, text_in(name, bytes)?, coded)?,
                put_text(7, 0, text_in(value, bytes)?, coded)?,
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
        let never = |never_indexed: bool, bit: u8| if never_indexed { bit } else { 0 };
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
                let flags = 0x40 | never(never_indexed, 0x20) | if is_static { 0x10 } else { 0 };
                Put::Named(Seq::new(
                    PutInteger::new(4, flags, index)?,
                    put_text(7, 0, text_in(value, bytes)?, coded)?,
                ))
            }
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => Put::Named(Seq::new(
                PutInteger::new(3, never(never_indexed, 0x08), index)?,
                put_text(7, 0, text_in(value, bytes)?, coded)?,
            )),
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => Put::Literal(Seq::new(
                put_text(
                    3,
                    0x20 | never(never_indexed, 0x10),
                    text_in(name, bytes)?,
                    coded,
                )?,
                put_text(7, 0, text_in(value, bytes)?, coded)?,
            )),
        })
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

/// Values in a row from the allocator, in the order they joined: they
/// join at the back and leave at the front. The row grows as values join.
/// When it may grow no further, the values still held are moved to its
/// front.
#[derive(Clone, Debug)]
struct Run<T> {
    row: Row<T>,
    /// The values held are the ones from `head` up to `tail`.
    head: usize,
    tail: usize,
}

impl<T: Copy + Default> Run<T> {
    fn new(account: AccountId) -> Self {
        Run {
            row: Row::new(account),
            head: 0,
            tail: 0,
        }
    }

    /// The values held, oldest first.
    fn held(&self) -> &[T] {
        match self.row.as_slice().get(self.head..self.tail) {
            Some(held) => held,
            None => &[],
        }
    }

    fn held_mut(&mut self) -> &mut [T] {
        match self.row.as_mut_slice().get_mut(self.head..self.tail) {
            Some(held) => held,
            None => &mut [],
        }
    }

    /// Lets the `count` oldest values go.
    fn leave(&mut self, count: usize) {
        self.head = self.head.saturating_add(count).min(self.tail);
    }

    /// Makes room for `more` values after the ones held, in a row of at
    /// most `most` values. Gives how far the values held were moved
    /// toward the front, which is 0 unless the row was at its most.
    fn room<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        more: usize,
        most: usize,
    ) -> Result<usize, Error> {
        let mut end = self.tail.checked_add(more).ok_or(Error::EntryTooLarge)?;
        let mut moved = 0;
        if end > self.row.len() && end > most {
            let (head, tail) = (self.head, self.tail);
            if head <= tail && tail <= self.row.len() {
                self.row.as_mut_slice().copy_within(head..tail, 0);
            }
            moved = head;
            self.head = 0;
            self.tail = tail.saturating_sub(head);
            end = self.tail.saturating_add(more);
        }
        while self.row.len() < end {
            self.row
                .push(mem, T::default())
                .map_err(|_| Error::Memory)?;
        }
        Ok(moved)
    }

    /// The `count` values after the ones held join them. They are the
    /// ones [`Run::room`] made room for.
    fn join(&mut self, count: usize) {
        self.tail = self.tail.saturating_add(count).min(self.row.len());
    }
}

/// Where one entry of the dynamic table is in the table's bytes.
#[derive(Clone, Copy, Debug, Default)]
struct Slot {
    at: usize,
    name: usize,
    value: usize,
}

/// Bytes for a new entry: given, or already in the table.
#[derive(Clone, Copy)]
enum Source<'a> {
    Given(&'a [u8]),
    Kept { at: usize, len: usize },
}

impl Source<'_> {
    fn len(&self) -> usize {
        match *self {
            Source::Given(bytes) => bytes.len(),
            Source::Kept { len, .. } => len,
        }
    }

    /// The same bytes after the table's bytes moved `by` toward the front.
    fn moved(self, by: usize) -> Self {
        match self {
            Source::Kept { at, len } => Source::Kept {
                at: at.saturating_sub(by),
                len,
            },
            given => given,
        }
    }
}

/// The dynamic table (RFC 9204 section 3.2), as both ends keep it: the
/// encoder applies each instruction it sends, the decoder each one it
/// reads, and the two tables then hold the same entries.
///
/// The table takes its storage from the allocator and is charged to one
/// account. It starts with none and grows as entries are inserted. The
/// bytes of its entries grow to at most twice the capacity: with that
/// much, the entries still held are moved only once for every capacity's
/// worth of bytes inserted. Its record of the entries grows to at most
/// twice the entries the capacity can hold. An insert the account has no
/// room for is refused with [`Error::Memory`] and leaves the table as it
/// was. Closing the account gives the storage back. [`Table::free`] gives
/// it back sooner.
#[derive(Clone, Debug)]
pub struct Table {
    /// The names and values of the entries, oldest first.
    bytes: Run<u8>,
    /// Where each entry is in `bytes`, oldest first.
    slots: Run<Slot>,
    size: u64,
    capacity: u64,
    maximum: u64,
    inserted: u64,
}

impl Table {
    /// An empty table of capacity 0, charged to `account`, whose capacity
    /// may be set up to `maximum`: the SETTINGS_QPACK_MAX_TABLE_CAPACITY
    /// of the decoder.
    pub fn new(account: AccountId, maximum: u64) -> Self {
        Table {
            bytes: Run::new(account),
            slots: Run::new(account),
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

    /// The capacity: the most the size may be.
    pub fn capacity(&self) -> u64 {
        self.capacity
    }

    /// The size: for each entry, the bytes of its name and value and 32.
    pub fn size(&self) -> u64 {
        self.size
    }

    /// How many entries the table holds.
    pub fn len(&self) -> usize {
        self.slots.held().len()
    }

    /// Whether the table holds no entry.
    pub fn is_empty(&self) -> bool {
        self.slots.held().is_empty()
    }

    /// How many entries have ever been inserted: the absolute index the
    /// next entry gets.
    pub fn insert_count(&self) -> u64 {
        self.inserted
    }

    /// The most entries the table could hold at its maximum capacity,
    /// which the Required Insert Count is encoded with.
    pub fn max_entries(&self) -> u64 {
        self.maximum / ENTRY_OVERHEAD
    }

    /// The bytes the table's account is charged for it.
    pub fn charged(&self) -> usize {
        self.bytes
            .row
            .charged()
            .saturating_add(self.slots.row.charged())
    }

    /// Ends the table before its account ends, and gives its storage
    /// back.
    pub fn free<B: Backing>(self, mem: &mut Mem<B>) {
        self.bytes.row.free(mem);
        self.slots.row.free(mem);
    }

    /// The name and value of the entry with this absolute index, if the
    /// table holds it.
    pub fn get(&self, absolute: u64) -> Option<(&[u8], &[u8])> {
        let slot = self.slot(absolute)?;
        let value = slot.at.checked_add(slot.name)?;
        let bytes = self.bytes.row.as_slice();
        Some((
            bytes.get(slot.at..value)?,
            bytes.get(value..value.checked_add(slot.value)?)?,
        ))
    }

    /// The absolute index of the entry that many inserts back from the
    /// newest, as the encoder stream counts.
    pub fn back(&self, relative: u64) -> Option<u64> {
        self.inserted.checked_sub(1)?.checked_sub(relative)
    }

    fn slot(&self, absolute: u64) -> Option<Slot> {
        let held = self.slots.held();
        let first = self.inserted.checked_sub(held.len() as u64)?;
        let offset = usize::try_from(absolute.checked_sub(first)?).ok()?;
        held.get(offset).copied()
    }

    /// Sets the capacity, and evicts the oldest entries until the size is
    /// within it.
    pub fn set_capacity(&mut self, capacity: u64) -> Result<(), Error> {
        if capacity > self.maximum {
            return Err(Error::Capacity(capacity));
        }
        self.capacity = capacity;
        self.evict_to(capacity);
        Ok(())
    }

    /// Evicts the oldest entries until the size is at most `room`.
    fn evict_to(&mut self, room: u64) {
        while self.size > room {
            let Some(slot) = self.slots.held().first().copied() else {
                self.size = 0;
                break;
            };
            let bytes = slot.name.saturating_add(slot.value);
            self.size = self
                .size
                .saturating_sub((bytes as u64).saturating_add(ENTRY_OVERHEAD));
            self.slots.leave(1);
            self.bytes.leave(bytes);
        }
    }

    /// Inserts an entry, after evicting the oldest entries to make room.
    /// Gives its absolute index.
    pub fn insert<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        name: &[u8],
        value: &[u8],
    ) -> Result<u64, Error> {
        self.place(mem, Source::Given(name), Source::Given(value))
    }

    /// Inserts an entry with the name of the dynamic entry `absolute`,
    /// which may be one the insertion evicts.
    pub fn insert_named<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        absolute: u64,
        value: &[u8],
    ) -> Result<u64, Error> {
        let slot = self.slot(absolute).ok_or(Error::DynamicIndex(absolute))?;
        let name = Source::Kept {
            at: slot.at,
            len: slot.name,
        };
        self.place(mem, name, Source::Given(value))
    }

    /// Inserts the dynamic entry `absolute` again.
    pub fn duplicate<B: Backing>(&mut self, mem: &mut Mem<B>, absolute: u64) -> Result<u64, Error> {
        let slot = self.slot(absolute).ok_or(Error::DynamicIndex(absolute))?;
        let name = Source::Kept {
            at: slot.at,
            len: slot.name,
        };
        let value = Source::Kept {
            at: slot.at.saturating_add(slot.name),
            len: slot.value,
        };
        self.place(mem, name, value)
    }

    fn place<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        name: Source<'_>,
        value: Source<'_>,
    ) -> Result<u64, Error> {
        let bytes = name
            .len()
            .checked_add(value.len())
            .ok_or(Error::EntryTooLarge)?;
        let size = (bytes as u64)
            .checked_add(ENTRY_OVERHEAD)
            .ok_or(Error::EntryTooLarge)?;
        if size > self.capacity {
            return Err(Error::EntryTooLarge);
        }
        // Room first, for the bytes and for the record of them, so an
        // insert the account cannot hold changes nothing. The entry's
        // bytes are copied in before any entry is evicted, since they may
        // come from one that is.
        let capacity = match usize::try_from(self.capacity) {
            Ok(capacity) => capacity,
            Err(_) => usize::MAX,
        };
        let entries = capacity / (ENTRY_OVERHEAD as usize);
        let moved = self.bytes.room(mem, bytes, capacity.saturating_mul(2))?;
        for slot in self.slots.held_mut() {
            slot.at = slot.at.saturating_sub(moved);
        }
        self.slots
            .room(mem, 1, entries.saturating_mul(2).saturating_add(1))?;
        let at = self.bytes.tail;
        let middle = at.checked_add(name.len()).ok_or(Error::EntryTooLarge)?;
        self.put(name.moved(moved), at)?;
        self.put(value.moved(moved), middle)?;
        self.evict_to(self.capacity.saturating_sub(size));
        let slot = Slot {
            at,
            name: name.len(),
            value: value.len(),
        };
        *self
            .slots
            .row
            .as_mut_slice()
            .get_mut(self.slots.tail)
            .ok_or(Error::EntryTooLarge)? = slot;
        self.slots.join(1);
        self.bytes.join(bytes);
        self.size = self.size.saturating_add(size);
        let absolute = self.inserted;
        self.inserted = self.inserted.saturating_add(1);
        Ok(absolute)
    }

    /// Copies the bytes of `source` to position `to` of the table's
    /// bytes, past the entries held.
    fn put(&mut self, source: Source<'_>, to: usize) -> Result<(), Error> {
        let row = self.bytes.row.as_mut_slice();
        let end = to.checked_add(source.len()).ok_or(Error::EntryTooLarge)?;
        if end > row.len() {
            return Err(Error::EntryTooLarge);
        }
        match source {
            Source::Given(bytes) => row
                .get_mut(to..end)
                .ok_or(Error::EntryTooLarge)?
                .copy_from_slice(bytes),
            Source::Kept { at, len } => {
                let from_end = at.checked_add(len).ok_or(Error::EntryTooLarge)?;
                if from_end > row.len() {
                    return Err(Error::EntryTooLarge);
                }
                row.copy_within(at..from_end, to);
            }
        }
        Ok(())
    }

    /// Applies an instruction of the encoder stream, as the decoder does
    /// with each one it reads. The instruction's texts point into `held`.
    pub fn apply<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        instruction: &EncoderInstruction,
        held: &[u8],
    ) -> Result<(), Error> {
        let dynamic =
            |table: &Self, index: u64| table.back(index).ok_or(Error::DynamicIndex(index));
        // An entry that is not there is refused by the index as sent.
        let as_sent = |index: u64| {
            move |error: Error| match error {
                Error::DynamicIndex(_) => Error::DynamicIndex(index),
                other => other,
            }
        };
        match *instruction {
            EncoderInstruction::SetCapacity(capacity) => self.set_capacity(capacity)?,
            EncoderInstruction::InsertWithNameRef {
                is_static: true,
                index,
                value,
            } => {
                let (name, _) = static_entry(index).ok_or(Error::StaticIndex(index))?;
                self.insert(mem, name.as_bytes(), text_in(value, held)?)?;
            }
            EncoderInstruction::InsertWithNameRef {
                is_static: false,
                index,
                value,
            } => {
                let absolute = dynamic(self, index)?;
                self.insert_named(mem, absolute, text_in(value, held)?)
                    .map_err(as_sent(index))?;
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => {
                self.insert(mem, text_in(name, held)?, text_in(value, held)?)?;
            }
            EncoderInstruction::Duplicate(index) => {
                let absolute = dynamic(self, index)?;
                self.duplicate(mem, absolute).map_err(as_sent(index))?;
            }
        }
        Ok(())
    }

    /// The field a field line stands for, in a section whose prefix
    /// stands for `at`. The line's texts point into `held`. A prefix and
    /// the end of a section stand for no field. A reference to a dynamic
    /// entry at or past the Required Insert Count, or to one the table no
    /// longer holds, is refused (RFC 9204 section 4.5).
    pub fn field<'a>(
        &'a self,
        at: Base,
        line: &Section,
        held: &'a [u8],
    ) -> Result<Option<Field<'a>>, Error> {
        let fixed = |index: u64| {
            let (name, value) = static_entry(index).ok_or(Error::StaticIndex(index))?;
            Ok::<_, Error>((name.as_bytes(), value.as_bytes()))
        };
        let dynamic = |absolute: Option<u64>, index: u64| {
            absolute
                .filter(|&absolute| absolute < at.required)
                .and_then(|absolute| self.get(absolute))
                .ok_or(Error::DynamicIndex(index))
        };
        let below = |index: u64| {
            at.base
                .checked_sub(1)
                .and_then(|top| top.checked_sub(index))
        };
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
                let (name, value) = dynamic(below(index), index)?;
                (name, value, false)
            }
            Section::IndexedPostBase(index) => {
                let (name, value) = dynamic(at.base.checked_add(index), index)?;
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
                    dynamic(below(index), index)?
                };
                (name, text_in(value, held)?, never_indexed)
            }
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => {
                let (name, _) = dynamic(at.base.checked_add(index), index)?;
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
fn show_index<V: View>(is_static: bool, index: u64, both: bool, at: Place<'_>, view: &mut V) {
    view.field(Name::Is("static"), at.at, Value::Flag(is_static));
    view.field(Name::Is("index"), at.at, Value::Number(index.into()));
    if is_static && let Some((name, value)) = static_entry(index) {
        view.field(Name::Is("name"), at.at, Value::Text(name.as_bytes()));
        if both {
            view.field(Name::Is("value"), at.at, Value::Text(value.as_bytes()));
        }
    }
}

/// Shows a string of an instruction or a field line. The reader keeps
/// every string decoded, so its place is all the bytes of the line.
fn show_text<V: View>(name: &'static str, text: Text, held: &[u8], at: Place<'_>, view: &mut V) {
    let (span, value) = at.text(text, held);
    view.field(Name::Is(name), span, value);
}

impl<const CAP: usize> Show for EncoderStream<CAP> {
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
                show_index(is_static, index, false, place, view);
                show_text("value", value, self.held(), place, view);
                view.close();
            }
            EncoderInstruction::InsertWithLiteralName { name, value } => {
                view.open(Name::Is("insert with literal name"), at);
                show_text("name", name, self.held(), place, view);
                show_text("value", value, self.held(), place, view);
                view.close();
            }
        }
    }
}

impl Show for DecoderStream {
    fn show<V: View>(&self, found: &DecoderInstruction, place: Place<'_>, view: &mut V) {
        let (name, number) = match *found {
            DecoderInstruction::SectionAck(stream) => ("section acknowledgment", stream),
            DecoderInstruction::StreamCancel(stream) => ("stream cancellation", stream),
            DecoderInstruction::InsertCountIncrement(count) => ("insert count increment", count),
        };
        view.field(Name::Is(name), place.at, Value::Number(number.into()));
    }
}

impl<const CAP: usize> Show for FieldSection<CAP> {
    fn show<V: View>(&self, found: &Section, place: Place<'_>, view: &mut V) {
        let at = place.at;
        let never = |never_indexed: bool, view: &mut V| {
            view.field(Name::Is("never indexed"), at, Value::Flag(never_indexed));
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
                show_index(is_static, index, true, place, view);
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
                show_index(is_static, index, false, place, view);
                show_text("value", value, self.held(), place, view);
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
                view.field(Name::Is("index"), at, Value::Number(index.into()));
                show_text("value", value, self.held(), place, view);
                view.close();
            }
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => {
                view.open(Name::Is("literal field line with literal name"), at);
                never(never_indexed, view);
                show_text("name", name, self.held(), place, view);
                show_text("value", value, self.held(), place, view);
                view.close();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;
    use std::vec::Vec;

    use fictionet_codec::parse::Span;

    use fictionet_codec::view::read;
    use fictionet_core::Heap;

    use super::*;
    use crate::drive::{Kept, Token, Tree, Varied, emit_in, same_however_cut};

    fn hex(text: &str) -> Vec<u8> {
        let digits: Vec<u8> = text.bytes().filter(u8::is_ascii_hexdigit).collect();
        digits
            .chunks(2)
            .map(|pair| {
                u8::from_str_radix(std::str::from_utf8(pair).expect("hex"), 16).expect("hex")
            })
            .collect()
    }

    /// The bytes an emitter writes: the same into rooms of 1, 2, 7 and
    /// 4096 bytes.
    fn written(emitter: Put<'_>) -> Vec<u8> {
        let whole = emit_in(emitter, 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(emitter, room), whole, "rooms of {room}");
        }
        whole
    }

    /// A value to write, built by hand: its texts are spans of `store`.
    #[derive(Default)]
    struct Store(Vec<u8>);

    impl Store {
        fn text(&mut self, bytes: &[u8]) -> Text {
            let start = self.0.len();
            self.0.extend_from_slice(bytes);
            Text::input(Span {
                start,
                end: self.0.len(),
            })
        }
    }

    // What the tests expect of a reader, in a form that does not depend
    // on where a text is kept: each text as its bytes.
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Plain {
        Capacity(u64),
        NameRef(bool, u64, Vec<u8>),
        Literal(Vec<u8>, Vec<u8>),
        Duplicate(u64),
        Prefix(Prefix),
        Indexed(bool, u64),
        PostBase(u64),
        LineNameRef(bool, bool, u64, Vec<u8>),
        LinePostBaseName(bool, u64, Vec<u8>),
        LineLiteral(bool, Vec<u8>, Vec<u8>),
        End,
    }

    fn plain_instruction(instruction: EncoderInstruction, bytes: &[u8]) -> Plain {
        let read = |text: Text| text_in(text, bytes).expect("a text in its bytes").to_vec();
        match instruction {
            EncoderInstruction::SetCapacity(capacity) => Plain::Capacity(capacity),
            EncoderInstruction::InsertWithNameRef {
                is_static,
                index,
                value,
            } => Plain::NameRef(is_static, index, read(value)),
            EncoderInstruction::InsertWithLiteralName { name, value } => {
                Plain::Literal(read(name), read(value))
            }
            EncoderInstruction::Duplicate(index) => Plain::Duplicate(index),
        }
    }

    fn plain_section(part: Section, bytes: &[u8]) -> Plain {
        let read = |text: Text| text_in(text, bytes).expect("a text in its bytes").to_vec();
        match part {
            Section::Prefix(prefix) => Plain::Prefix(prefix),
            Section::Indexed { is_static, index } => Plain::Indexed(is_static, index),
            Section::IndexedPostBase(index) => Plain::PostBase(index),
            Section::LiteralWithNameRef {
                never_indexed,
                is_static,
                index,
                value,
            } => Plain::LineNameRef(never_indexed, is_static, index, read(value)),
            Section::LiteralWithPostBaseName {
                never_indexed,
                index,
                value,
            } => Plain::LinePostBaseName(never_indexed, index, read(value)),
            Section::LiteralWithLiteralName {
                never_indexed,
                name,
                value,
            } => Plain::LineLiteral(never_indexed, read(name), read(value)),
            Section::End => Plain::End,
        }
    }

    fn mark(plain: &Plain) -> Token {
        Token::Mark(format!("{plain:?}"))
    }

    fn marks(plain: &[Plain]) -> Result<Vec<Token>, Error> {
        Ok(plain.iter().map(mark).collect())
    }

    /// The instructions an encoder stream holds, read however it is cut.
    fn instructions(stream: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(
            EncoderStream::<64>::new,
            stream,
            |reader, _, instruction, last, tokens| {
                assert!(last, "each instruction is a whole value");
                tokens.push(mark(&plain_instruction(instruction, reader.held())));
            },
        )
    }

    /// The parts of a field section, read however it is cut.
    fn section(bytes: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(
            FieldSection::<64>::new,
            bytes,
            |reader, _, part, last, tokens| {
                assert_eq!(last, part == Section::End);
                tokens.push(mark(&plain_section(part, reader.held())));
            },
        )
    }

    fn acks(stream: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(
            DecoderStream::new,
            stream,
            |_, _, instruction, _, tokens| {
                tokens.push(Token::Mark(format!("{instruction:?}")));
            },
        )
    }

    /// Applies every instruction of an encoder stream to a table, as a
    /// decoder does.
    fn apply(mem: &mut Mem<Heap>, table: &mut Table, stream: &[u8]) -> Result<(), Error> {
        let mut reader = EncoderStream::<64>::new();
        let mut at = 0;
        while at < stream.len() {
            let (used, fed) = reader.feed(&stream[at..])?;
            at += used;
            if let Fed::Last(instruction) = fed {
                table.apply(mem, &instruction, reader.held())?;
                reader.reset();
            }
        }
        reader.end().map(|_| ())
    }

    /// A name and a value.
    type Pair = (Vec<u8>, Vec<u8>);

    /// The fields of a field section, resolved against a table.
    fn fields(table: &Table, bytes: &[u8]) -> Result<Vec<Pair>, Error> {
        let mut reader = FieldSection::<64>::new();
        let mut found = Vec::new();
        let mut base = None;
        let mut at = 0;
        while at < bytes.len() {
            let (used, fed) = reader.feed(&bytes[at..])?;
            at += used;
            match fed.found() {
                Some(Section::Prefix(prefix)) => {
                    base = Some(prefix.base(table.max_entries(), table.insert_count())?);
                }
                Some(line) => {
                    let base = base.expect("the prefix comes first");
                    let field = table.field(base, &line, reader.held())?.expect("a line");
                    found.push((field.name.to_vec(), field.value.to_vec()));
                }
                None => {}
            }
        }
        assert_eq!(reader.end()?, Some(Section::End));
        Ok(found)
    }

    fn pair(name: &str, value: &str) -> (Vec<u8>, Vec<u8>) {
        (name.as_bytes().to_vec(), value.as_bytes().to_vec())
    }

    #[test]
    fn qpack_the_examples_of_rfc_9204_appendix_b_read_as_the_rfc_says() {
        let mut mem = Mem::heap(1 << 16);
        let mut table = Table::new(mem.root(), 220);
        // B.1: a literal with a static name, and no dynamic table.
        let b1 = hex("0000 510b 2f69 6e64 6578 2e68 746d 6c");
        assert_eq!(fields(&table, &b1), Ok(vec![pair(":path", "/index.html")]));

        // B.2: the capacity and two inserts, then a section that uses
        // them by post-base index.
        let b2 = hex("3fbd01 c00f7777772e6578616d706c652e636f6d c10c2f73616d706c652f70617468");
        assert_eq!(
            instructions(&b2),
            marks(&[
                Plain::Capacity(220),
                Plain::NameRef(true, 0, b"www.example.com".to_vec()),
                Plain::NameRef(true, 1, b"/sample/path".to_vec()),
            ])
        );
        let s4 = hex("0381 10 11");
        // Before the inserts arrive, the section needs more than the
        // table has had.
        let Ok(Some(Token::Mark(_))) = section(&s4).map(|parts| parts.into_iter().next()) else {
            panic!("a prefix");
        };
        let prefix = Prefix {
            insert_count: 3,
            sign: true,
            delta_base: 1,
        };
        let needs = prefix.base(table.max_entries(), table.insert_count());
        assert_eq!(
            needs,
            Ok(Base {
                required: 2,
                base: 0
            })
        );
        assert!(needs.is_ok_and(|base| base.required > table.insert_count()));
        apply(&mut mem, &mut table, &b2).expect("the inserts fit");
        assert_eq!(table.size(), 106);
        assert_eq!(
            fields(&table, &s4),
            Ok(vec![
                pair(":authority", "www.example.com"),
                pair(":path", "/sample/path")
            ])
        );
        assert_eq!(
            acks(&hex("84")),
            Ok(vec![Token::Mark("SectionAck(4)".into())])
        );

        // B.3: an insert with a literal name.
        let b3 = hex("4a637573746f6d2d6b65790c637573746f6d2d76616c7565");
        assert_eq!(
            instructions(&b3),
            marks(&[Plain::Literal(
                b"custom-key".to_vec(),
                b"custom-value".to_vec()
            )])
        );
        apply(&mut mem, &mut table, &b3).expect("the insert fits");
        assert_eq!(table.size(), 160);
        assert_eq!(
            acks(&hex("01")),
            Ok(vec![Token::Mark("InsertCountIncrement(1)".into())])
        );

        // B.4: a duplicate, and a section with a static and two dynamic
        // references.
        assert_eq!(instructions(&hex("02")), marks(&[Plain::Duplicate(2)]));
        apply(&mut mem, &mut table, &hex("02")).expect("the duplicate fits");
        assert_eq!(table.size(), 217);
        assert_eq!(
            table.get(3),
            Some((&b":authority"[..], &b"www.example.com"[..]))
        );
        let s8 = hex("0500 80 c1 81");
        assert_eq!(
            fields(&table, &s8),
            Ok(vec![
                pair(":authority", "www.example.com"),
                pair(":path", "/"),
                pair("custom-key", "custom-value")
            ])
        );
        assert_eq!(
            acks(&hex("48")),
            Ok(vec![Token::Mark("StreamCancel(8)".into())])
        );

        // B.5: an insert that names a dynamic entry and evicts the oldest.
        let b5 = hex("810d637573746f6d2d76616c756532");
        assert_eq!(
            instructions(&b5),
            marks(&[Plain::NameRef(false, 1, b"custom-value2".to_vec())])
        );
        apply(&mut mem, &mut table, &b5).expect("the insert fits");
        assert_eq!(table.size(), 215);
        assert_eq!(table.get(0), None);
        assert_eq!(
            table.get(4),
            Some((&b"custom-key"[..], &b"custom-value2"[..]))
        );
    }

    /// Some bytes for a name or a value: text mostly, any bytes sometimes.
    fn word(varied: &mut Varied, most: usize) -> Vec<u8> {
        let length = (varied.next() as usize) % (most + 1);
        if varied.next().is_multiple_of(4) {
            varied.bytes(length)
        } else {
            varied.bytes(length).iter().map(|b| b'a' + b % 26).collect()
        }
    }

    /// A long encoder stream, written by the emitters from instructions
    /// built by hand, with the instructions as the tests expect them back.
    fn encoder_stream(varied: &mut Varied, count: usize) -> (Vec<u8>, Vec<Plain>) {
        let mut stream = Vec::new();
        let mut plain = Vec::new();
        for _ in 0..count {
            let mut store = Store::default();
            let instruction = match varied.next() % 6 {
                0 => EncoderInstruction::SetCapacity(varied.next() % 5000),
                1 => EncoderInstruction::Duplicate(varied.next() % 300),
                2 | 3 => EncoderInstruction::InsertWithNameRef {
                    is_static: varied.next().is_multiple_of(2),
                    index: varied.next() % 200,
                    value: store.text(&word(varied, 30)),
                },
                _ => EncoderInstruction::InsertWithLiteralName {
                    name: store.text(&word(varied, 20)),
                    value: store.text(&word(varied, 30)),
                },
            };
            let coded = varied.next().is_multiple_of(2);
            stream.extend(written(
                instruction.emitter(&store.0, coded).expect("writable"),
            ));
            plain.push(plain_instruction(instruction, &store.0));
        }
        (stream, plain)
    }

    /// The view of every value a reader reads from `bytes`: each value is
    /// viewed and the reader reset, until the bytes run out.
    fn viewed<P: Show>(mut reader: P, bytes: &[u8]) -> Tree
    where
        P::Error: core::fmt::Debug,
    {
        let mut tree = Tree::default();
        let mut at = 0;
        loop {
            at = read(&mut reader, bytes, at, &mut tree).expect("a value");
            reader.reset();
            if at >= bytes.len() {
                break;
            }
        }
        tree.closed();
        tree
    }

    /// The lines of a view that are in no group, in the order of their
    /// bytes: the name and the bytes of each.
    fn top(tree: &Tree) -> Vec<(Name, Span)> {
        let groups = tree.groups.iter().map(|(path, span)| (path, *span));
        let leaves = tree.leaves.iter().map(|leaf| (&leaf.path, leaf.span));
        let mut lines: Vec<(Name, Span)> = groups
            .chain(leaves)
            .filter(|(path, _)| path.len() == 1)
            .map(|(path, span)| (path[0], span))
            .collect();
        lines.sort_by_key(|(_, span)| span.start);
        lines
    }

    /// The spans of pieces of these lengths, one after another.
    fn spans(lengths: &[usize]) -> Vec<Span> {
        let mut start = 0;
        lengths
            .iter()
            .map(|length| {
                let span = Span {
                    start,
                    end: start + length,
                };
                start = span.end;
                span
            })
            .collect()
    }

    #[test]
    fn qpack_the_view_of_the_rfc_examples_names_what_each_line_stands_for() {
        // B.1: the prefix, then a literal value with static name entry 1.
        let b1 = hex("0000 510b 2f69 6e64 6578 2e68 746d 6c");
        let tree = viewed(FieldSection::<64>::new(), &b1);
        let line = Name::Is("literal field line with name reference");
        let field = |name| tree.one(&[line, Name::Is(name)]).value.clone();
        assert_eq!(field("static"), Kept::Flag(true));
        assert_eq!(field("index"), Kept::Number(1));
        assert_eq!(field("name"), Kept::Text(b":path".to_vec()));
        assert_eq!(field("value"), Kept::Text(b"/index.html".to_vec()));
        assert_eq!(field("never indexed"), Kept::Flag(false));
        let places = spans(&[2, b1.len() - 2]);
        assert_eq!(
            top(&tree),
            [(Name::Is("prefix"), places[0]), (line, places[1])]
        );

        // B.2: the capacity and two inserts that name static entries.
        let pieces = [
            hex("3fbd01"),
            hex("c00f7777772e6578616d706c652e636f6d"),
            hex("c10c2f73616d706c652f70617468"),
        ];
        let tree = viewed(EncoderStream::<64>::new(), &pieces.concat());
        let places = spans(&pieces.each_ref().map(Vec::len));
        let insert = Name::Is("insert with name reference");
        let capacity = Name::Is("set dynamic table capacity");
        assert_eq!(
            top(&tree),
            [
                (capacity, places[0]),
                (insert, places[1]),
                (insert, places[2])
            ]
        );
        assert_eq!(tree.one(&[capacity]).value, Kept::Number(220));
        let texts = |name| -> Vec<Kept> {
            let found = tree.at(&[insert, Name::Is(name)]);
            found.into_iter().map(|leaf| leaf.value.clone()).collect()
        };
        assert_eq!(
            texts("name"),
            [
                Kept::Text(b":authority".to_vec()),
                Kept::Text(b":path".to_vec())
            ]
        );
        assert_eq!(
            texts("value"),
            [
                Kept::Text(b"www.example.com".to_vec()),
                Kept::Text(b"/sample/path".to_vec())
            ]
        );

        // The decoder stream of B.2 to B.4: an acknowledgment of stream 4,
        // an increment of 1, and a cancellation of stream 8.
        let tree = viewed(DecoderStream::new(), &hex("84 01 48"));
        let shown: Vec<(Name, Kept)> = tree
            .leaves
            .iter()
            .map(|leaf| (leaf.path[0], leaf.value.clone()))
            .collect();
        assert_eq!(
            shown,
            [
                (Name::Is("section acknowledgment"), Kept::Number(4)),
                (Name::Is("insert count increment"), Kept::Number(1)),
                (Name::Is("stream cancellation"), Kept::Number(8)),
            ]
        );
        tree.covers(Span { start: 0, end: 3 });
    }

    #[test]
    fn qpack_the_view_of_an_encoder_stream_has_a_line_on_the_bytes_of_each_instruction() {
        let mut varied = Varied(87);
        let (stream, plain) = encoder_stream(&mut varied, 120);
        let tree = viewed(EncoderStream::<300>::new(), &stream);
        let lines = top(&tree);
        assert_eq!(lines.len(), plain.len());
        // The lines take every byte of the stream, in order.
        let mut at = 0;
        for (_, span) in &lines {
            assert_eq!(span.start, at);
            assert!(span.end > at, "an instruction has bytes");
            at = span.end;
        }
        assert_eq!(at, stream.len());
        // Every string an instruction carries is shown as it was sent.
        let sent: Vec<Vec<u8>> = plain
            .iter()
            .flat_map(|instruction| match instruction {
                Plain::NameRef(false, _, value) => vec![value.clone()],
                // An index past the static table names nothing to show.
                Plain::NameRef(true, index, value) => STATIC_TABLE
                    .get(*index as usize)
                    .map(|(name, _)| name.as_bytes().to_vec())
                    .into_iter()
                    .chain([value.clone()])
                    .collect(),
                Plain::Literal(name, value) => vec![name.clone(), value.clone()],
                _ => Vec::new(),
            })
            .collect();
        let shown: Vec<Vec<u8>> = tree
            .leaves
            .iter()
            .filter_map(|leaf| match &leaf.value {
                Kept::Text(text) => Some(text.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(shown, sent);
    }

    #[test]
    fn qpack_a_long_encoder_stream_split_at_every_position_gives_the_same_instructions() {
        let mut varied = Varied(81);
        let (stream, plain) = encoder_stream(&mut varied, 250);
        assert!(stream.len() > 2000);
        assert_eq!(instructions(&stream), marks(&plain));
    }

    #[test]
    fn qpack_a_long_field_section_split_at_every_position_gives_the_same_lines() {
        let mut varied = Varied(82);
        let mut bytes = Vec::new();
        let mut plain = Vec::new();
        let prefix = Section::Prefix(Prefix {
            insert_count: 77,
            sign: true,
            delta_base: 300,
        });
        bytes.extend(written(prefix.emitter(&[], false).expect("writable")));
        plain.push(plain_section(prefix, &[]));
        for _ in 0..300 {
            let mut store = Store::default();
            let never_indexed = varied.next().is_multiple_of(3);
            let index = varied.next() % 500;
            let line = match varied.next() % 5 {
                0 => Section::Indexed {
                    is_static: varied.next().is_multiple_of(2),
                    index,
                },
                1 => Section::IndexedPostBase(index),
                2 => Section::LiteralWithNameRef {
                    never_indexed,
                    is_static: varied.next().is_multiple_of(2),
                    index,
                    value: store.text(&word(&mut varied, 30)),
                },
                3 => Section::LiteralWithPostBaseName {
                    never_indexed,
                    index,
                    value: store.text(&word(&mut varied, 30)),
                },
                _ => Section::LiteralWithLiteralName {
                    never_indexed,
                    name: store.text(&word(&mut varied, 20)),
                    value: store.text(&word(&mut varied, 30)),
                },
            };
            let coded = varied.next().is_multiple_of(2);
            bytes.extend(written(line.emitter(&store.0, coded).expect("writable")));
            plain.push(plain_section(line, &store.0));
        }
        assert_eq!(
            written(Section::End.emitter(&[], false).expect("writable")),
            b""
        );
        plain.push(Plain::End);
        assert!(bytes.len() > 2000);
        assert_eq!(section(&bytes), marks(&plain));
    }

    #[test]
    fn qpack_decoder_instructions_read_back_however_cut() {
        let mut varied = Varied(83);
        let mut stream = Vec::new();
        let mut want = Vec::new();
        for round in 0..200 {
            let number = varied.next() >> (varied.next() % 64);
            let instruction = match round % 3 {
                0 => DecoderInstruction::SectionAck(number),
                1 => DecoderInstruction::StreamCancel(number),
                _ => DecoderInstruction::InsertCountIncrement(number.max(1)),
            };
            stream.extend(written(instruction.emitter().expect("writable")));
            want.push(Token::Mark(format!("{instruction:?}")));
        }
        assert_eq!(acks(&stream), Ok(want));
    }

    #[test]
    fn qpack_an_insert_count_increment_of_zero_is_refused() {
        assert_eq!(acks(&[0x00]), Err(Error::ZeroIncrement));
        assert_eq!(
            DecoderInstruction::InsertCountIncrement(0).emitter().err(),
            Some(Error::ZeroIncrement)
        );
        // The other two instructions may carry 0.
        assert!(acks(&[0x80, 0x40]).is_ok());
    }

    #[test]
    fn qpack_a_length_is_the_count_of_the_bytes_after_it() {
        let mut varied = Varied(84);
        for _ in 0..200 {
            let mut store = Store::default();
            // Letters, so that either length fits the seven bits.
            let mut value = word(&mut varied, 60);
            value.iter_mut().for_each(|byte| *byte = b'a' + *byte % 26);
            let line = Section::LiteralWithPostBaseName {
                never_indexed: false,
                index: 0,
                value: store.text(&value),
            };
            // One byte of line, then the length in a prefix of seven bits.
            let plain = written(line.emitter(&store.0, false).expect("writable"));
            assert_eq!(usize::from(plain[1] & 0x7f), value.len());
            assert_eq!(plain.len() - 2, value.len());
            assert_eq!(plain[1] & 0x80, 0);
            let coded = written(line.emitter(&store.0, true).expect("writable"));
            assert_eq!(usize::from(coded[1] & 0x7f), huffman::encoded_len(&value));
            assert_eq!(coded.len() - 2, huffman::encoded_len(&value));
            assert_eq!(coded[1] & 0x80, 0x80);
        }
    }

    #[test]
    fn qpack_strings_longer_than_the_scratch_are_refused_however_cut() {
        let read = |stream: &[u8]| {
            same_however_cut(EncoderStream::<16>::new, stream, |_, _, _, _, tokens| {
                tokens.push(Token::Mark("instruction".into()))
            })
        };
        for (name, value, fits) in [
            (6usize, 10usize, true),
            (7, 10, false),
            (0, 16, true),
            (17, 0, false),
        ] {
            for coded in [false, true] {
                let mut store = Store::default();
                let instruction = EncoderInstruction::InsertWithLiteralName {
                    name: store.text(&vec![b'n'; name]),
                    value: store.text(&vec![b'v'; value]),
                };
                let stream = written(instruction.emitter(&store.0, coded).expect("writable"));
                let found = read(&stream).map(|tokens| tokens.len());
                assert_eq!(found, if fits { Ok(1) } else { Err(Error::TooLong) });
            }
        }
    }

    #[test]
    fn qpack_a_bad_string_or_integer_is_refused() {
        // A Huffman string with a zero in its padding, and one that ends
        // in the end-of-string code.
        assert_eq!(instructions(&[0x61, 0x1e, 0x00]), Err(Error::Huffman));
        assert_eq!(
            section(&[0, 0, 0x21, b'n', 0x84, 0xff, 0xff, 0xff, 0xff]),
            Err(Error::Huffman)
        );
        // An integer of more than 64 bits.
        let mut long = vec![0x3f];
        long.extend([0xff; 10]);
        assert_eq!(instructions(&long), Err(Error::Integer));
        // The end of the input inside an instruction or a line.
        let mut reader = EncoderStream::<16>::new();
        assert_eq!(reader.feed(&[0x4a, b'c']), Ok((2, Fed::Nothing)));
        assert_eq!(reader.end(), Err(Error::Cut));
        let mut reader = FieldSection::<16>::new();
        assert_eq!(reader.end(), Ok(None));
        assert!(reader.feed(&[0x00]).is_ok());
        assert_eq!(reader.end(), Err(Error::Cut));
    }

    #[test]
    fn qpack_the_required_insert_count_reads_back_for_every_count_a_decoder_can_see() {
        // RFC 9204 section 4.5.1.1: a decoder that has had `inserted`
        // inserts reads back any count within `max_entries` of it.
        for max_entries in [1u64, 2, 6, 128] {
            for inserted in 0..4 * max_entries + 3 {
                let least = inserted.saturating_sub(max_entries).saturating_add(1);
                for required in least..=inserted + max_entries {
                    let at = Base {
                        required,
                        base: required,
                    };
                    let prefix = Prefix::of(at, max_entries).expect("a count");
                    assert!(prefix.insert_count <= 2 * max_entries);
                    assert_eq!(prefix.base(max_entries, inserted), Ok(at));
                }
                let none = Prefix::of(
                    Base {
                        required: 0,
                        base: 0,
                    },
                    max_entries,
                );
                assert_eq!(none.map(|prefix| prefix.insert_count), Ok(0));
            }
        }
        // An encoded count no count could have.
        let over = Prefix {
            insert_count: 5,
            sign: false,
            delta_base: 0,
        };
        assert_eq!(over.base(2, 0), Err(Error::InsertCount));
        let stale = Prefix {
            insert_count: 4,
            sign: false,
            delta_base: 0,
        };
        assert_eq!(stale.base(2, 0), Err(Error::InsertCount));
        assert_eq!(over.base(0, 0), Err(Error::InsertCount));
    }

    #[test]
    fn qpack_the_base_is_the_count_plus_or_minus_its_delta() {
        for required in 1..20u64 {
            for base in 0..40u64 {
                let at = Base { required, base };
                let prefix = Prefix::of(at, 64).expect("a prefix");
                assert_eq!(prefix.sign, base < required);
                assert_eq!(prefix.base(64, required), Ok(at));
            }
        }
        // A Base below zero.
        let below = Prefix {
            insert_count: 3,
            sign: true,
            delta_base: 2,
        };
        assert_eq!(below.base(64, 2), Err(Error::Base));
    }

    #[test]
    fn qpack_a_reference_must_be_to_an_entry_the_section_may_use() {
        let mut mem = Mem::heap(1 << 16);
        let mut table = Table::new(mem.root(), 200);
        table.set_capacity(200).expect("within the maximum");
        for value in ["a", "b", "c"] {
            table
                .insert(&mut mem, b"name", value.as_bytes())
                .expect("room");
        }
        let at = Base {
            required: 2,
            base: 2,
        };
        let field = |line: Section| {
            table
                .field(at, &line, &[])
                .map(|field| field.map(|f| f.value.to_vec()))
        };
        let indexed = |index| Section::Indexed {
            is_static: false,
            index,
        };
        // Below the Base: entry 1, then entry 0.
        assert_eq!(field(indexed(0)), Ok(Some(b"b".to_vec())));
        assert_eq!(field(indexed(1)), Ok(Some(b"a".to_vec())));
        assert_eq!(field(indexed(2)), Err(Error::DynamicIndex(2)));
        // Entry 2 is in the table, and past the Required Insert Count.
        assert_eq!(
            field(Section::IndexedPostBase(0)),
            Err(Error::DynamicIndex(0))
        );
        // The static table has 99 entries.
        let fixed = |index| Section::Indexed {
            is_static: true,
            index,
        };
        assert_eq!(field(fixed(98)), Ok(Some(b"sameorigin".to_vec())));
        assert_eq!(field(fixed(99)), Err(Error::StaticIndex(99)));
        // An entry that was evicted.
        table.set_capacity(80).expect("within the maximum");
        assert_eq!(table.len(), 2);
        let field = |line: Section| {
            table
                .field(at, &line, &[])
                .map(|field| field.map(|f| f.value.to_vec()))
        };
        assert_eq!(field(indexed(1)), Err(Error::DynamicIndex(1)));
        assert_eq!(field(indexed(0)), Ok(Some(b"b".to_vec())));
    }

    #[test]
    fn qpack_the_table_refuses_what_its_capacity_cannot_hold() {
        let mut mem = Mem::heap(1 << 16);
        let mut table = Table::new(mem.root(), 100);
        assert_eq!(table.set_capacity(101), Err(Error::Capacity(101)));
        // The capacity starts at 0, where nothing fits.
        assert_eq!(table.insert(&mut mem, b"", b""), Err(Error::EntryTooLarge));
        table.set_capacity(100).expect("within the maximum");
        // Name, value and 32 must be within the capacity.
        assert_eq!(table.insert(&mut mem, &[b'n'; 30], &[b'v'; 38]), Ok(0));
        assert_eq!(table.size(), 100);
        assert_eq!(
            table.insert(&mut mem, &[b'n'; 30], &[b'v'; 39]),
            Err(Error::EntryTooLarge)
        );
        // What does not fit leaves the table as it was.
        assert_eq!(
            (table.len(), table.size(), table.insert_count()),
            (1, 100, 1)
        );
        // An instruction that names an entry that is not there.
        let none = EncoderInstruction::Duplicate(1);
        assert_eq!(
            table.apply(&mut mem, &none, &[]),
            Err(Error::DynamicIndex(1))
        );
        let far = EncoderInstruction::InsertWithNameRef {
            is_static: true,
            index: 99,
            value: Text::EMPTY,
        };
        assert_eq!(
            table.apply(&mut mem, &far, &[]),
            Err(Error::StaticIndex(99))
        );
    }

    #[test]
    fn qpack_the_table_takes_its_storage_from_its_account_and_gives_it_back() {
        let mut mem = Mem::heap(1 << 16);
        let account = mem.open(mem.root(), 4096).expect("an account");
        let mut table = Table::new(account, 1000);
        table.set_capacity(1000).expect("within the maximum");
        // An empty table holds nothing of its account.
        assert_eq!((table.charged(), mem.used(account)), (0, 0));
        // It grows with what is inserted, and what the account is charged
        // is what the table says it holds.
        let mut before = 0;
        for round in 0..200u64 {
            let value = vec![b'v'; (round % 90) as usize];
            table.insert(&mut mem, b"name", &value).expect("room");
            assert_eq!(mem.used(account), table.charged());
            assert!(table.charged() >= before, "the storage never shrinks");
            before = table.charged();
        }
        // The entries are a row of at most twice the capacity, and the
        // record of them one of at most twice the entries the capacity
        // holds and one more. The allocator's row doubles its room as it
        // grows, so the charge is under twice those.
        let entries = 2 * (1000 / 32) + 1;
        let most = 2 * (2 * 1000 + entries * 3 * size_of::<usize>());
        assert!(table.charged() <= most, "{} bytes charged", table.charged());
        table.free(&mut mem);
        assert_eq!(mem.used(account), 0);
    }

    #[test]
    fn qpack_an_insert_the_account_has_no_room_for_leaves_the_table_as_it_was() {
        let mut mem = Mem::heap(1 << 16);
        let account = mem.open(mem.root(), 300).expect("an account");
        let mut table = Table::new(account, 4000);
        table.set_capacity(4000).expect("within the maximum");
        let mut held = Vec::new();
        let refused = loop {
            let value = vec![b'a' + (held.len() % 26) as u8; 20];
            match table.insert(&mut mem, b"name", &value) {
                Ok(absolute) => held.push((absolute, value)),
                Err(error) => break error,
            }
            assert!(held.len() < 100, "an account of 300 bytes holds the table");
        };
        // The capacity would hold more: it is the account that is full.
        assert_eq!(refused, Error::Memory);
        assert!(!held.is_empty());
        assert!(table.size() + 56 <= table.capacity());
        assert_eq!(table.len(), held.len());
        assert_eq!(table.insert_count(), held.len() as u64);
        for (absolute, value) in &held {
            assert_eq!(table.get(*absolute), Some((&b"name"[..], &value[..])));
        }
        assert!(mem.used(account) <= 300);
    }

    /// The dynamic table by its definition: a queue of entries.
    #[derive(Default)]
    struct Model {
        entries: VecDeque<(Vec<u8>, Vec<u8>)>,
        capacity: u64,
        inserted: u64,
    }

    impl Model {
        fn size(&self) -> u64 {
            self.entries
                .iter()
                .map(|(name, value)| (name.len() + value.len()) as u64 + 32)
                .sum()
        }

        fn insert(&mut self, name: Vec<u8>, value: Vec<u8>) -> bool {
            let size = (name.len() + value.len()) as u64 + 32;
            if size > self.capacity {
                return false;
            }
            while self.size() + size > self.capacity {
                self.entries.pop_front();
            }
            self.entries.push_back((name, value));
            self.inserted += 1;
            true
        }

        fn back(&self, relative: u64) -> Option<(Vec<u8>, Vec<u8>)> {
            let place = self.entries.len().checked_sub(1 + relative as usize)?;
            self.entries.get(place).cloned()
        }
    }

    fn same(table: &Table, model: &Model) {
        assert_eq!(table.size(), model.size());
        assert_eq!(table.capacity(), model.capacity);
        assert_eq!(table.insert_count(), model.inserted);
        assert_eq!(table.len(), model.entries.len());
        let first = model.inserted - model.entries.len() as u64;
        for (place, (name, value)) in model.entries.iter().enumerate() {
            let entry = table.get(first + place as u64);
            assert_eq!(entry, Some((&name[..], &value[..])));
        }
        assert_eq!(table.get(model.inserted), None);
        assert_eq!(
            first.checked_sub(1).and_then(|before| table.get(before)),
            None
        );
    }

    #[test]
    fn qpack_both_ends_keep_the_table_in_step_and_as_its_definition_says() {
        // An encoder applies each instruction to its table and writes it.
        // A decoder reads the stream, cut into pieces, and applies each
        // one to its own. After every instruction the two tables and a
        // queue kept by the definition hold the same entries. Each table
        // has an account of its own in one allocator.
        let mut varied = Varied(85);
        let mut mem = Mem::heap(1 << 16);
        let ends = [mem.root(), mem.root()].map(|root| mem.open(root, 4096));
        let [Some(sender), Some(receiver)] = ends else {
            panic!("two accounts");
        };
        let mut encoder = Table::new(sender, 300);
        let mut decoder = Table::new(receiver, 300);
        let mut model = Model::default();
        let mut reader = EncoderStream::<300>::new();
        let mut applied = 0;
        for round in 0..20_000 {
            let mut store = Store::default();
            let instruction = match varied.next() % 12 {
                0 => EncoderInstruction::SetCapacity(varied.next() % 301),
                1 | 2 => EncoderInstruction::Duplicate(varied.next() % 4),
                3..=5 => EncoderInstruction::InsertWithNameRef {
                    is_static: false,
                    // Often the oldest entry, which the insert may evict.
                    index: if varied.next().is_multiple_of(2) {
                        (model.entries.len() as u64).saturating_sub(1)
                    } else {
                        varied.next() % 4
                    },
                    value: store.text(&word(&mut varied, 120)),
                },
                6 => EncoderInstruction::InsertWithNameRef {
                    is_static: true,
                    index: varied.next() % 99,
                    value: store.text(&word(&mut varied, 60)),
                },
                _ => EncoderInstruction::InsertWithLiteralName {
                    name: store.text(&word(&mut varied, 60)),
                    value: store.text(&word(&mut varied, 150)),
                },
            };
            // The definition's answer.
            let expected = match plain_instruction(instruction, &store.0) {
                Plain::Capacity(capacity) => {
                    model.capacity = capacity;
                    while model.size() > capacity {
                        model.entries.pop_front();
                    }
                    true
                }
                Plain::Duplicate(index) => match model.back(index) {
                    Some((name, value)) => model.insert(name, value),
                    None => false,
                },
                Plain::NameRef(true, index, value) => {
                    let (name, _) = STATIC_TABLE[index as usize];
                    model.insert(name.as_bytes().to_vec(), value)
                }
                Plain::NameRef(false, index, value) => match model.back(index) {
                    Some((name, _)) => model.insert(name, value),
                    None => false,
                },
                Plain::Literal(name, value) => model.insert(name, value),
                other => panic!("not an instruction: {other:?}"),
            };
            let did = encoder.apply(&mut mem, &instruction, &store.0);
            assert_eq!(did.is_ok(), expected, "round {round}: {instruction:?}");
            same(&encoder, &model);
            if !expected {
                continue;
            }
            // The decoder reads what the encoder wrote, in two pieces.
            let coded = varied.next().is_multiple_of(2);
            let wire = written(instruction.emitter(&store.0, coded).expect("writable"));
            let cut = varied.next() as usize % (wire.len() + 1);
            for piece in [&wire[..cut], &wire[cut..]] {
                let (used, fed) = reader.feed(piece).expect("an instruction");
                assert_eq!(used, piece.len());
                if let Fed::Last(read) = fed {
                    decoder
                        .apply(&mut mem, &read, reader.held())
                        .expect("as the encoder did");
                    reader.reset();
                    applied += 1;
                }
            }
            same(&decoder, &model);
        }
        assert!(applied > 10_000);
    }

    #[test]
    fn qpack_agrees_with_quiche_on_field_sections() {
        let mut varied = Varied(86);
        let mem = Mem::heap(0);
        let table = Table::new(mem.root(), 0);
        for _ in 0..200 {
            let mut headers = Vec::new();
            for _ in 0..1 + varied.next() % 8 {
                let (name, value) = match varied.next() % 3 {
                    0 => {
                        let (name, value) = STATIC_TABLE[varied.next() as usize % 99];
                        (name.as_bytes().to_vec(), value.as_bytes().to_vec())
                    }
                    1 => {
                        let (name, _) = STATIC_TABLE[varied.next() as usize % 99];
                        (name.as_bytes().to_vec(), word(&mut varied, 40))
                    }
                    _ => {
                        let mut name = word(&mut varied, 20);
                        name.iter_mut().for_each(|byte| *byte = b'a' + *byte % 26);
                        name.push(b'x');
                        (name, word(&mut varied, 40))
                    }
                };
                headers.push(quiche::h3::Header::new(&name, &value));
            }
            // What quiche writes, this module reads as the same fields.
            let mut out = vec![0u8; 4096];
            let length = quiche::h3::qpack::Encoder::new()
                .encode(&headers, &mut out)
                .expect("quiche writes the section");
            let ours = fields(&table, &out[..length]).expect("a section");
            let theirs: Vec<(Vec<u8>, Vec<u8>)> = headers
                .iter()
                .map(|header| {
                    use quiche::h3::NameValue;
                    (header.name().to_vec(), header.value().to_vec())
                })
                .collect();
            assert_eq!(ours, theirs);
            assert_eq!(
                section(&out[..length]).map(|parts| parts.len()),
                Ok(headers.len() + 2)
            );

            // What this module writes, quiche reads as the same fields.
            let mut bytes = written(
                Section::Prefix(Prefix {
                    insert_count: 0,
                    sign: false,
                    delta_base: 0,
                })
                .emitter(&[], false)
                .expect("writable"),
            );
            for (name, value) in &theirs {
                let mut store = Store::default();
                let line = match (static_find(name, value), static_find_name(name)) {
                    (Some(index), _) => Section::Indexed {
                        is_static: true,
                        index,
                    },
                    (None, Some(index)) => Section::LiteralWithNameRef {
                        never_indexed: false,
                        is_static: true,
                        index,
                        value: store.text(value),
                    },
                    (None, None) => Section::LiteralWithLiteralName {
                        never_indexed: false,
                        name: store.text(name),
                        value: store.text(value),
                    },
                };
                let coded = varied.next().is_multiple_of(2);
                bytes.extend(written(line.emitter(&store.0, coded).expect("writable")));
            }
            let read = quiche::h3::qpack::Decoder::new()
                .decode(&bytes, u64::MAX)
                .expect("quiche reads the section");
            assert_eq!(read, headers);
        }
    }
}
