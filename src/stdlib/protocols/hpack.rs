//! HPACK header compression for HTTP/2 (RFC 7541).
//!
//! Keep one [`Table`] and [`Encoder`] per direction. Pass complete header
//! blocks to [`Table::decode_block`]; HTTP/2 framing supplies their boundaries.
//! [`Table::set_settings_limit`] applies an acknowledged header table setting.
//! [`Representations`] and [`DynamicTable`] supply neutral parsing and storage
//! for capture reconstruction in [`dissect::http2`](crate::stdlib::dissect::http2).
//! Names and values stay as octets. Text conversion belongs to the caller.
//! A server using this module must advertise SETTINGS_HEADER_TABLE_SIZE
//! at most [`MAX_TABLE`].
//!
//! ```
//! use fictionet::Budget;
//! use fictionet::stdlib::protocols::{fields::Fields, hpack::{Table, Encoder, Field, MAX_DECODED}};
//! let mut encoder = Encoder::new(4096);
//! let fields = [Field::new(":method", "GET"), Field::new("x-color", "blue")];
//! let mut bytes = Vec::new();
//! encoder.encode_block(&fields, &mut bytes)?;
//! let mut block = Fields::new();
//! Table::new(4096).decode_block(&bytes, &mut block, &Budget::unlimited(), MAX_DECODED)?;
//! assert_eq!(block.get(b"x-color"), Some(&b"blue"[..]));
//! # Ok::<(), fictionet::stdlib::protocols::hpack::Error>(())
//! ```

use fictionet::Budget;
use fictionet::stdlib::codec::{Pieces, Trailing, Truncated};

use fictionet::stdlib::{
    codec::Wire,
    protocols::{
        fields::{self, Fields},
        huffman, prefix_int,
    },
};
use std::collections::VecDeque;
use std::sync::Arc;

/// The most headers retained from a decoded block or accepted by the encoder.
pub const MAX_HEADERS: usize = 256;
/// The most retained name and value octets in one decoded or encoded block.
pub const MAX_DECODED: usize = 64 << 10;
/// The largest encoded block accepted by the decoder.
pub const MAX_BLOCK: usize = 256 << 10;
/// The largest encoded or decoded string literal accepted by an endpoint.
pub const MAX_STRING: usize = huffman::MAX_STRING;
/// The most entry bytes retained in a dynamic table, including overhead.
pub const MAX_TABLE: usize = 64 << 10;
/// The size added to each table entry besides its name and value.
pub const ENTRY_OVERHEAD: usize = 32;

/// Why an HPACK value or block could not be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ends inside an integer or string.
    Truncated,
    /// Bytes follow a complete wire value.
    Trailing,
    /// An integer exceeds `u64` or its prefix width is invalid.
    IntegerOverflow,
    /// A string exceeds its supplied encoded or decoded limit.
    /// Endpoints use [`MAX_STRING`].
    StringTooLong,
    /// A Huffman string has invalid codes, EOS, or padding.
    Huffman,
    /// An index is zero or is absent from a known table.
    Index,
    /// A size update exceeds the acknowledged settings limit.
    TableSize,
    /// Size updates must precede fields. Endpoint validation also permits at most
    /// two updates in nondecreasing order. Those count and order checks are
    /// stricter than RFC 7541 requires of decoders.
    SizeUpdateOrder,
    /// A settings reduction requires a size update at the next block's start.
    MissingSizeUpdate,
    /// The encoded block exceeds [`MAX_BLOCK`].
    BlockTooLong,
    /// A standalone field reads or changes table state, or is not a literal.
    ContextRequired,
    /// The value cannot be written exactly within its limits.
    Unwritable,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Truncated => "truncated HPACK value",
            Self::Trailing => "trailing HPACK bytes",
            Self::IntegerOverflow => "HPACK integer overflow or invalid prefix",
            Self::StringTooLong => "HPACK string exceeds its limit",
            Self::Huffman => "invalid HPACK Huffman string",
            Self::Index => "invalid HPACK index",
            Self::TableSize => "HPACK size exceeds the settings limit",
            Self::SizeUpdateOrder => "invalid HPACK size update order",
            Self::MissingSizeUpdate => "missing HPACK table size reduction",
            Self::BlockTooLong => "HPACK block exceeds its limit",
            Self::ContextRequired => "HPACK field needs a table context",
            Self::Unwritable => "HPACK value cannot be written",
        })
    }
}
impl core::error::Error for Error {}

/// RFC 7541 Appendix A, in one-based index order.
pub const STATIC_TABLE: [(&str, &str); 61] = [
    (":authority", ""),
    (":method", "GET"),
    (":method", "POST"),
    (":path", "/"),
    (":path", "/index.html"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "200"),
    (":status", "204"),
    (":status", "206"),
    (":status", "304"),
    (":status", "400"),
    (":status", "404"),
    (":status", "500"),
    ("accept-charset", ""),
    ("accept-encoding", "gzip, deflate"),
    ("accept-language", ""),
    ("accept-ranges", ""),
    ("accept", ""),
    ("access-control-allow-origin", ""),
    ("age", ""),
    ("allow", ""),
    ("authorization", ""),
    ("cache-control", ""),
    ("content-disposition", ""),
    ("content-encoding", ""),
    ("content-language", ""),
    ("content-length", ""),
    ("content-location", ""),
    ("content-range", ""),
    ("content-type", ""),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("expect", ""),
    ("expires", ""),
    ("from", ""),
    ("host", ""),
    ("if-match", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("if-range", ""),
    ("if-unmodified-since", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("max-forwards", ""),
    ("proxy-authenticate", ""),
    ("proxy-authorization", ""),
    ("range", ""),
    ("referer", ""),
    ("refresh", ""),
    ("retry-after", ""),
    ("server", ""),
    ("set-cookie", ""),
    ("strict-transport-security", ""),
    ("transfer-encoding", ""),
    ("user-agent", ""),
    ("vary", ""),
    ("via", ""),
    ("www-authenticate", ""),
];

/// The next octet of a block, which is read past.
fn octet(block: &mut Pieces<'_>) -> Result<u8, Error> {
    let octet = block.peek().ok_or(Error::Truncated)?;
    block.split_to(1);
    Ok(octet)
}

/// An RFC 7541 section 5.1 integer whose first octet has `prefix` bits of
/// it, read across the block's pieces: at most [`prefix_int::MAX_BYTES`]
/// octets, copied out to be read.
fn integer(block: &mut Pieces<'_>, prefix: u8) -> Result<u64, Error> {
    let mut head = [0; prefix_int::MAX_BYTES];
    let mut n = 0;
    for (slot, octet) in head.iter_mut().zip(block.bytes()) {
        *slot = *octet;
        n += 1;
    }
    let (value, used) = prefix_int::read(&head[..n], prefix).map_err(|error| match error {
        prefix_int::Error::Truncated => Error::Truncated,
        _ => Error::IntegerOverflow,
    })?;
    block.split_to(used).ok_or(Error::Truncated)?;
    Ok(value)
}

/// A string literal of at most `limit` encoded octets, borrowed where its
/// octets lie in the block.
fn text<'a>(block: &mut Pieces<'a>, limit: usize) -> Result<Text<'a>, Error> {
    let coded = block.peek().ok_or(Error::Truncated)? & 0x80 != 0;
    let len = usize::try_from(integer(block, 7)?).map_err(|_| Error::StringTooLong)?;
    if len > limit {
        return Err(Error::StringTooLong);
    }
    let octets = block.split_to(len).ok_or(Error::Truncated)?;
    Ok(if coded {
        Text::Huffman(octets)
    } else {
        Text::Raw(octets)
    })
}

/// Refuses octets left after a value that must end its block.
fn finish(block: &Pieces<'_>) -> Result<(), Error> {
    if block.is_empty() {
        Ok(())
    } else {
        Err(Error::Trailing)
    }
}

/// A string literal as it is on the wire, borrowed: raw octets, or a
/// Huffman code to decode. Nothing is decoded or copied until the reader
/// says where the octets go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Text<'a> {
    /// The octets themselves.
    Raw(Pieces<'a>),
    /// The Huffman code of the octets.
    Huffman(Pieces<'a>),
}
impl Text<'_> {
    /// How many octets the string decodes to, checking its code, with at
    /// most `limit` of them. Allocates nothing.
    pub fn decoded_len(&self, limit: usize) -> Result<usize, Error> {
        match self {
            Text::Raw(octets) if octets.len() > limit => Err(Error::StringTooLong),
            Text::Raw(octets) => Ok(octets.len()),
            Text::Huffman(code) => huffman::decoded_len(code.bytes(), limit).map_err(huffman_error),
        }
    }

    /// Decodes the string into the start of `out` and returns how many
    /// octets it wrote; one longer than `out` is
    /// [`StringTooLong`](Error::StringTooLong). Allocates nothing.
    pub fn decode_into(&self, out: &mut [u8]) -> Result<usize, Error> {
        match self {
            Text::Raw(octets) => {
                let mut room = out.get_mut(..octets.len()).ok_or(Error::StringTooLong)?;
                for piece in octets.slices() {
                    let (here, rest) = room.split_at_mut(piece.len());
                    here.copy_from_slice(piece);
                    room = rest;
                }
                Ok(octets.len())
            }
            Text::Huffman(code) => huffman::decode_into(code.bytes(), out).map_err(huffman_error),
        }
    }

    /// The decoded octets, at most `limit` of them, in a vector of their
    /// own.
    pub fn to_vec(&self, limit: usize) -> Result<Vec<u8>, Error> {
        let mut out = vec![0; self.decoded_len(limit)?];
        self.decode_into(&mut out)?;
        Ok(out)
    }
}

fn huffman_error(error: huffman::Error) -> Error {
    match error {
        huffman::Error::TooLong => Error::StringTooLong,
        _ => Error::Huffman,
    }
}

fn put_integer(out: &mut impl Extend<u8>, prefix: u8, flags: u8, value: u64) -> Result<(), Error> {
    prefix_int::write(out, prefix, flags, value).map_err(|_| Error::Unwritable)
}
fn put_string(out: &mut impl Extend<u8>, bytes: &[u8], coded: bool) -> Result<(), Error> {
    let len = huffman::encoded_len(bytes).map_err(|_| Error::Unwritable)?;
    if coded && len < bytes.len() {
        put_integer(out, 7, 0x80, len as u64)?;
        huffman::encode(bytes, out).map_err(|_| Error::Unwritable)?;
    } else {
        put_integer(out, 7, 0, bytes.len() as u64)?;
        out.extend(bytes.iter().copied());
    }
    Ok(())
}

/// A string literal, including its length prefix and Huffman flag on the wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StringLiteral(
    /// Decoded octets, at most [`MAX_STRING`].
    pub Vec<u8>,
);
impl Wire for StringLiteral {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one string. Refuses truncation, trailing bytes, overflow, bad Huffman, and limits.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut c = Pieces::from(bytes);
        let value = text(&mut c, MAX_STRING)?.to_vec(MAX_STRING)?;
        finish(&c)?;
        Ok(Self(value))
    }

    /// Writes a string, using Huffman when shorter. Refuses more than [`MAX_STRING`] octets.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        put_string(out, &self.0, true)
    }
}

/// A complete header field. Its standalone form uses a literal name without indexing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    /// Name octets, at most [`MAX_STRING`].
    pub name: Vec<u8>,
    /// Value octets, at most [`MAX_STRING`].
    pub value: Vec<u8>,
    /// Preserve the never-indexed representation when forwarding this field.
    pub never_index: bool,
}
impl Field {
    /// Copies a name and value. The writer checks their lengths.
    pub fn new(name: impl AsRef<[u8]>, value: impl AsRef<[u8]>) -> Self {
        Self {
            name: name.as_ref().to_vec(),
            value: value.as_ref().to_vec(),
            never_index: false,
        }
    }
}

/// A header field to encode, borrowed from wherever its octets live, so
/// encoding a block copies nothing before it writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldRef<'a> {
    /// Name octets, at most [`MAX_STRING`].
    pub name: &'a [u8],
    /// Value octets, at most [`MAX_STRING`].
    pub value: &'a [u8],
    /// Keep the field out of every table.
    pub never_index: bool,
}
impl<'a> FieldRef<'a> {
    /// A field with this name and value, which a table may keep.
    pub fn new(name: &'a [u8], value: &'a [u8]) -> Self {
        Self {
            name,
            value,
            never_index: false,
        }
    }
}
impl<'a> From<&'a Field> for FieldRef<'a> {
    fn from(field: &'a Field) -> Self {
        Self {
            name: &field.name,
            value: &field.value,
            never_index: field.never_index,
        }
    }
}
impl Wire for Field {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one literal with a new name. Refuses incremental indexing,
    /// table references, nonliterals,
    /// truncation, trailing bytes, bad Huffman, integer overflow, and string limits.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let mut c = Pieces::from(bytes);
        let first = octet(&mut c)?;
        if !matches!(first, 0 | 0x10) {
            return Err(Error::ContextRequired);
        }
        let name = text(&mut c, MAX_STRING)?.to_vec(MAX_STRING)?;
        let value = text(&mut c, MAX_STRING)?.to_vec(MAX_STRING)?;
        finish(&c)?;
        Ok(Self {
            name,
            value,
            never_index: first == 0x10,
        })
    }

    /// Writes a literal with a new name. Refuses names or values above [`MAX_STRING`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.name.len() > MAX_STRING || self.value.len() > MAX_STRING {
            return Err(Error::Unwritable);
        }
        let start = out.len();
        let result = (|| {
            out.push(if self.never_index { 0x10 } else { 0 });
            put_string(out, &self.name, true)?;
            put_string(out, &self.value, true)
        })();
        if result.is_err() {
            out.truncate(start);
        }
        result
    }
}

/// A name literal or table reference in an HPACK representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name<'a> {
    /// The name carried in this representation, not yet decoded.
    Literal(Text<'a>),
    /// A one-based static or dynamic table index.
    Index(u64),
}

/// The indexing instruction carried by a literal field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Indexing {
    /// Insert the field into the dynamic table.
    Incremental,
    /// Leave the table unchanged.
    Without,
    /// Leave the table unchanged and preserve the never-indexed instruction.
    Never,
}

/// One representation as read, before resolving table references or
/// decoding its strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Representation<'a> {
    /// A complete field referenced by its one-based table index.
    Indexed(u64),
    /// A literal field, possibly referencing an existing name.
    Literal {
        /// The literal name or its table index.
        name: Name<'a>,
        /// The value, not yet decoded.
        value: Text<'a>,
        /// The wire instruction for indexing this field.
        indexing: Indexing,
    },
    /// A dynamic table capacity update at the start of a block.
    SizeUpdate(usize),
}

/// Reads a complete block's representations without choosing a table or settings.
/// Integer, string length and block grammar checks are shared by endpoints
/// and captures. Each consumer decodes the strings it uses, which checks
/// their Huffman codes. Settings validation and table knowledge belong to
/// the consumer.
#[derive(Debug)]
pub struct Representations<'a> {
    reader: Pieces<'a>,
    string_limit: usize,
    fields_started: bool,
    failed: bool,
}
impl<'a> Representations<'a> {
    /// Bounds the encoded block by [`MAX_BLOCK`] and each encoded
    /// string by `string_limit`; a reader bounds decoded strings as it
    /// decodes them ([`Text`]). Updates must precede every field.
    pub fn new(block: impl Into<Pieces<'a>>, string_limit: usize) -> Result<Self, Error> {
        let block = block.into();
        if block.len() > MAX_BLOCK {
            return Err(Error::BlockTooLong);
        }
        Ok(Self {
            reader: block,
            string_limit,
            fields_started: false,
            failed: false,
        })
    }

    fn read(&mut self) -> Result<Representation<'a>, Error> {
        let first = self.reader.peek().ok_or(Error::Truncated)?;
        if first & 0xe0 == 0x20 {
            if self.fields_started {
                return Err(Error::SizeUpdateOrder);
            }
            let size =
                usize::try_from(integer(&mut self.reader, 5)?).map_err(|_| Error::TableSize)?;
            return Ok(Representation::SizeUpdate(size));
        }
        self.fields_started = true;
        if first & 0x80 != 0 {
            let index = integer(&mut self.reader, 7)?;
            if index == 0 {
                return Err(Error::Index);
            }
            return Ok(Representation::Indexed(index));
        }
        let indexing = if first & 0x40 != 0 {
            Indexing::Incremental
        } else if first & 0x10 != 0 {
            Indexing::Never
        } else {
            Indexing::Without
        };
        let prefix = if indexing == Indexing::Incremental {
            6
        } else {
            4
        };
        let index = integer(&mut self.reader, prefix)?;
        let name = if index == 0 {
            Name::Literal(text(&mut self.reader, self.string_limit)?)
        } else {
            Name::Index(index)
        };
        let value = text(&mut self.reader, self.string_limit)?;
        Ok(Representation::Literal {
            name,
            value,
            indexing,
        })
    }
}
impl<'a> Iterator for Representations<'a> {
    type Item = Result<Representation<'a>, Error>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.failed || self.reader.is_empty() {
            return None;
        }
        let result = self.read();
        self.failed = result.is_err();
        Some(result)
    }
}

/// A known static or dynamic table entry, borrowed without copying its octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry<'a> {
    /// Header name octets.
    pub name: &'a [u8],
    /// Header value octets.
    pub value: &'a [u8],
}

/// Known dynamic entries, newest first, with shared name storage.
/// Consumers supply the capacity and track whether older entries are known.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DynamicTable {
    entries: VecDeque<Slot>,
    size: usize,
}
impl DynamicTable {
    /// Resolves a static or retained dynamic index. A missing dynamic entry
    /// returns `None`; index zero is always an error.
    pub fn get(&self, index: u64) -> Result<Option<Entry<'_>>, Error> {
        if index == 0 {
            return Err(Error::Index);
        }
        if let Some((name, value)) = index
            .checked_sub(1)
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|n| STATIC_TABLE.get(n))
        {
            return Ok(Some(Entry {
                name: name.as_bytes(),
                value: value.as_bytes(),
            }));
        }
        Ok(index
            .checked_sub(62)
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|n| self.entries.get(n))
            .map(|(name, value)| Entry { name, value }))
    }

    /// Resolves a name, sharing storage when it names a retained dynamic entry.
    pub fn name(&self, index: u64) -> Result<Option<Arc<[u8]>>, Error> {
        if index == 0 {
            return Err(Error::Index);
        }
        if let Some((name, _)) = index
            .checked_sub(1)
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|n| STATIC_TABLE.get(n))
        {
            return Ok(Some(name.as_bytes().into()));
        }
        Ok(index
            .checked_sub(62)
            .and_then(|n| usize::try_from(n).ok())
            .and_then(|n| self.entries.get(n))
            .map(|(name, _)| Arc::clone(name)))
    }

    /// Inserts a known field. Call [`Self::evict`] with the consumer's capacity.
    pub fn insert(&mut self, name: Arc<[u8]>, value: Vec<u8>) {
        // The value keeps exactly its own octets.
        let value = value.into_boxed_slice();
        self.size += name.len() + value.len() + ENTRY_OVERHEAD;
        if self.entries.len() == self.entries.capacity() {
            // The slots double, from four, so [`Self::most_held`] bounds
            // them.
            self.entries.reserve_exact(self.entries.capacity().max(4));
        }
        self.entries.push_front((name, value));
    }

    /// Removes oldest entries until their total size fits. Returns whether any
    /// entries were removed, including an inserted entry larger than capacity.
    pub fn evict(&mut self, capacity: usize) -> bool {
        let mut removed = false;
        while self.size > capacity {
            let Some((name, value)) = self.entries.pop_back() else {
                break;
            };
            self.size -= name.len() + value.len() + ENTRY_OVERHEAD;
            removed = true;
        }
        removed
    }

    /// Releases all retained entries and allocated slots.
    pub fn clear(&mut self) {
        self.entries = VecDeque::new();
        self.size = 0;
    }
    /// Retained entry bytes, including [`ENTRY_OVERHEAD`] per entry.
    pub fn size(&self) -> usize {
        self.size
    }
    /// Number of retained entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    /// The name and value octets of the largest retained entry.
    pub fn largest(&self) -> usize {
        self.entries
            .iter()
            .map(|(name, value)| name.len() + value.len())
            .max()
            .unwrap_or(0)
    }
    /// Whether there are no retained entries.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    /// Allocated dynamic-table storage: the entry slots, each value, and
    /// each name in its shared allocation, with that allocation's header
    /// and padding. A name entries share is counted for each of them.
    pub fn held(&self) -> usize {
        self.entries.capacity() * size_of::<Slot>()
            + self
                .entries
                .iter()
                .map(|(name, value)| shared_len(name.len()) + value.len())
                .sum::<usize>()
    }
    /// The most the table allocates at any moment from now while each
    /// insert comes after an [`evict`](Self::evict) to `capacity`:
    /// [`most_held`](Self::most_held)`(capacity)`, or more when the slots
    /// grew for a larger capacity before. Slots are never given back, so
    /// those stay beside entries of at most `capacity`. Slots at least as
    /// many as the entries that fit `capacity` never double again; fewer
    /// are a count `most_held` already covers.
    pub fn most_held_at(&self, capacity: usize) -> usize {
        Self::most_held(capacity).max(
            self.entries
                .capacity()
                .saturating_mul(size_of::<Slot>())
                .saturating_add(capacity),
        )
    }
    /// The most the table allocates at any moment while each insert comes
    /// after an [`evict`](Self::evict) that made room for its entry within
    /// `capacity`, as [`Table`] and [`Encoder`] do, if its capacity was
    /// never larger ([`most_held_at`](Self::most_held_at) if it was). The
    /// entries fit `capacity`: at most `capacity / ENTRY_OVERHEAD` of them,
    /// whose octets, with each name's header, come to at most `capacity`.
    /// The slots start at four and double only when an insert finds them
    /// all full, so they reach at most twice the entries. While they
    /// double, the old slots and the new are both allocated. Room was made
    /// first, so the old ones were fewer than the entries that fit: the
    /// most such count of four doubled, three times over, for that moment.
    pub fn most_held(capacity: usize) -> usize {
        let entries = capacity / ENTRY_OVERHEAD;
        let mut old: usize = 0;
        if entries > 4 {
            old = 4;
            while old.saturating_mul(2) < entries {
                old *= 2;
            }
        }
        entries
            .saturating_mul(2)
            .max(4)
            .max(old.saturating_mul(3))
            .saturating_mul(size_of::<Slot>())
            .saturating_add(capacity)
    }
}

/// One dynamic table entry: its name, which entries may share, and its
/// value.
type Slot = (Arc<[u8]>, Box<[u8]>);

/// The most a block decoded from some number of encoded bytes can keep,
/// from [`Table::most_block`]: a bound known before the block is decoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockBound {
    /// The most headers it keeps.
    pub headers: usize,
    /// The most name and value octets it keeps.
    pub octets: usize,
}
impl BlockBound {
    /// The most the block holds in a [`Fields`] block: its octets, and a
    /// record of their lengths for each header.
    pub fn bytes(&self) -> usize {
        self.headers
            .saturating_mul(fields::RECORD)
            .saturating_add(self.octets)
    }
}

/// The octets of the largest entry in the static table.
fn largest_static() -> usize {
    STATIC_TABLE
        .iter()
        .map(|(name, value)| name.len() + value.len())
        .max()
        .unwrap_or(0)
}

/// An endpoint's complete dynamic table and acknowledged settings.
/// Capture reconstruction uses the neutral [`Representations`] and [`DynamicTable`]
/// primitives with its own incomplete evidence.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Table {
    table: DynamicTable,
    max: usize,
    settings: usize,
    required_min: Option<usize>,
}
impl Default for Table {
    fn default() -> Self {
        Self::new(4096)
    }
}
impl Table {
    /// Starts with the agreed settings limit, capped at [`MAX_TABLE`].
    /// The table starts at 4096. A limit below 4096 requires a size update
    /// at or below that limit at the start of the first block.
    pub fn new(settings_limit: usize) -> Self {
        let settings_limit = settings_limit.min(MAX_TABLE);
        Self {
            table: DynamicTable::default(),
            max: 4096,
            settings: settings_limit,
            required_min: (settings_limit < 4096).then_some(settings_limit),
        }
    }
    /// Applies an acknowledged SETTINGS_HEADER_TABLE_SIZE, capped at [`MAX_TABLE`].
    /// Multiple changes retain the smallest required reduction.
    pub fn set_settings_limit(&mut self, limit: usize) {
        let limit = limit.min(MAX_TABLE);
        self.settings = limit;
        if limit < self.max {
            self.required_min = Some(self.required_min.map_or(limit, |old| old.min(limit)));
        }
    }
    /// The acknowledged settings bound.
    pub fn settings_limit(&self) -> usize {
        self.settings
    }
    /// The current table maximum.
    pub fn table_capacity(&self) -> usize {
        self.max
    }
    /// Retained entry bytes, including [`ENTRY_OVERHEAD`] per entry.
    pub fn table_size(&self) -> usize {
        self.table.size()
    }
    /// Allocated dynamic-table storage, including spare entry slots.
    pub fn held(&self) -> usize {
        self.table.held()
    }
    /// The most [`held`](Self::held) reaches while neither the settings
    /// limit nor the table's capacity rises above what it is now: the
    /// peer can raise the capacity to the settings limit at any block.
    /// Slots grown before the capacity fell stay, and are counted
    /// ([`DynamicTable::most_held_at`]).
    pub fn most_held(&self) -> usize {
        self.table.most_held_at(self.settings.max(self.max))
    }
    /// The number of retained table entries.
    pub fn table_len(&self) -> usize {
        self.table.len()
    }

    /// The most a block of `len` encoded bytes keeps when
    /// [`decode_block`](Self::decode_block) reads it with `limit`, as the
    /// table is now. Every representation takes at least a byte, so there
    /// are at most `len` of them, and each keeps at most one header. A
    /// string literal decodes to at most eight octets for every five bits
    /// it takes, the shortest Huffman code, so the block's literals come
    /// to at most `8 * len / 5` octets. A reference keeps at most the
    /// largest entry it can name: one in the static table, one in the
    /// dynamic table now, or one the block inserts, whose name is a
    /// literal or a name already there and whose value is a literal.
    pub fn most_block(&self, len: usize, limit: usize) -> BlockBound {
        let literals = len.saturating_mul(8) / 5;
        let entry = largest_static()
            .max(self.table.largest())
            .saturating_add(literals.saturating_mul(2));
        BlockBound {
            headers: len.min(MAX_HEADERS),
            octets: len
                .saturating_mul(entry)
                .saturating_add(literals)
                .min(limit.min(MAX_DECODED)),
        }
    }

    /// Reads one complete block into `out`, where it lies: one slice, or
    /// the pieces it was kept in when it came split ([`Pieces`]), never
    /// joined. It keeps at most `limit.min(MAX_DECODED)` name and value
    /// octets and [`MAX_HEADERS`] headers; `out`'s room is charged to
    /// `budget` as it grows. Each kept
    /// field is decoded straight into `out`'s block, its literals from the
    /// wire and its references from the table, and nothing else is
    /// allocated for it. A field left out, past the limits or for want of
    /// room, is counted in `out` and still checked, and still updates the
    /// table, so the table stays in step. Only an insertion into the table
    /// allocates: its value, and its name unless it shares an entry's.
    /// Errors clear retained entries, and leave `out` with the fields read
    /// before them; an endpoint must close the connection after a
    /// compression error.
    pub fn decode_block<'a>(
        &mut self,
        block: impl Into<Pieces<'a>>,
        out: &mut Fields,
        budget: &Budget,
        limit: usize,
    ) -> Result<(), Error> {
        let result = self.read_block(block.into(), out, budget, limit.min(MAX_DECODED));
        if result.is_err() {
            self.table.clear();
        }
        result
    }

    fn read_block(
        &mut self,
        block: Pieces<'_>,
        out: &mut Fields,
        budget: &Budget,
        limit: usize,
    ) -> Result<(), Error> {
        let mut updates = 0;
        let mut previous = 0;
        for representation in Representations::new(block, MAX_STRING)? {
            match representation? {
                Representation::SizeUpdate(size) => {
                    // Endpoint validation deliberately also bounds the number and
                    // order of initial updates, beyond the shared wire grammar.
                    if updates == 2 || (updates == 1 && size < previous) {
                        return Err(Error::SizeUpdateOrder);
                    }
                    if size > self.settings {
                        return Err(Error::TableSize);
                    }
                    if self.required_min.is_some_and(|min| size > min) {
                        return Err(Error::MissingSizeUpdate);
                    }
                    self.required_min = None;
                    self.max = size;
                    self.table.evict(size);
                    updates += 1;
                    previous = size;
                }
                field => {
                    if self.required_min.is_some() {
                        return Err(Error::MissingSizeUpdate);
                    }
                    match field {
                        Representation::Indexed(index) => {
                            let entry = self.table.get(index)?.ok_or(Error::Index)?;
                            let (name, value) =
                                (Text::Raw(entry.name.into()), Text::Raw(entry.value.into()));
                            keep(out, budget, limit, name, value, false)?;
                        }
                        Representation::Literal {
                            name,
                            value,
                            indexing,
                        } => {
                            let never = indexing == Indexing::Never;
                            let text = match name {
                                Name::Literal(text) => text,
                                Name::Index(index) => Text::Raw(
                                    self.table.get(index)?.ok_or(Error::Index)?.name.into(),
                                ),
                            };
                            let size = text.decoded_len(MAX_STRING)?
                                + value.decoded_len(MAX_STRING)?
                                + ENTRY_OVERHEAD;
                            keep(out, budget, limit, text, value, never)?;
                            if indexing == Indexing::Incremental {
                                self.index(name, value, size)?;
                            }
                        }
                        Representation::SizeUpdate(_) => unreachable!(),
                    }
                }
            }
        }
        if self.required_min.is_some() {
            return Err(Error::MissingSizeUpdate);
        }
        Ok(())
    }

    /// Adds a field with incremental indexing whose entry takes `size`
    /// (its name and value octets and [`ENTRY_OVERHEAD`]) to the table.
    fn index(&mut self, name: Name<'_>, value: Text<'_>, size: usize) -> Result<(), Error> {
        if size > self.max {
            // An entry larger than the table empties it and is not added
            // (RFC 7541 section 4.4): nothing is copied for it.
            self.table.evict(0);
            return Ok(());
        }
        // A name the dynamic table holds is shared before the eviction that
        // makes room may remove its entry, which allocates nothing. Any
        // other name is copied after the eviction, so no copy sits beside
        // the entries about to leave, and the table never holds more than
        // its size.
        let held = match name {
            Name::Index(index) if index > STATIC_TABLE.len() as u64 => {
                Some(self.table.name(index)?.ok_or(Error::Index)?)
            }
            _ => None,
        };
        self.table.evict(self.max - size);
        let name = match (held, name) {
            (Some(name), _) => name,
            (None, Name::Literal(text)) => shared(text)?,
            (None, Name::Index(index)) => self.table.name(index)?.ok_or(Error::Index)?,
        };
        self.table.insert(name, value.to_vec(MAX_STRING)?);
        Ok(())
    }
}

/// Keeps a field in `out` if the limits and `budget` allow, decoding its
/// name and value straight into the block. A field left out is still
/// decoded far enough to check it.
fn keep(
    out: &mut Fields,
    budget: &Budget,
    limit: usize,
    name: Text<'_>,
    value: Text<'_>,
    never_index: bool,
) -> Result<(), Error> {
    let n = name.decoded_len(MAX_STRING)?;
    let v = value.decoded_len(MAX_STRING)?;
    if out.len() >= MAX_HEADERS || n.saturating_add(v) > limit.saturating_sub(out.octets()) {
        // At most one omitted header per byte of bounded block input.
        out.leave_out(true);
        return Ok(());
    }
    out.write::<Error>(budget, n + v, never_index, |room| {
        name.decode_into(&mut room[..n])?;
        value.decode_into(&mut room[n..n + v])?;
        Ok((n, v))
    })?;
    Ok(())
}

/// What a shared name of `len` octets allocates: its two counts, then its
/// octets, padded to the counts' alignment.
fn shared_len(len: usize) -> usize {
    (2 * size_of::<usize>() + len).next_multiple_of(align_of::<usize>())
}

/// The most a shared name allocates beyond its octets: its two counts and
/// the padding after its octets.
pub const NAME_HEADER: usize = 2 * size_of::<usize>() + align_of::<usize>() - 1;

// A name's header and padding fit within the overhead each entry is
// counted with, so the entries' storage stays within their size.
const _: () = assert!(NAME_HEADER <= ENTRY_OVERHEAD);

/// The octets of the longest name in [`STATIC_TABLE`], the most a name
/// given by a static index copies into a table entry.
pub const LONGEST_STATIC_NAME: usize = {
    let mut longest = 0;
    let mut index = 0;
    while index < STATIC_TABLE.len() {
        let len = STATIC_TABLE[index].0.len();
        if len > longest {
            longest = len;
        }
        index += 1;
    }
    longest
};

/// A name for a table entry, decoded into an allocation of its own that
/// entries can share.
fn shared(text: Text<'_>) -> Result<Arc<[u8]>, Error> {
    let len = text.decoded_len(MAX_STRING)?;
    let mut name: Arc<[u8]> = std::iter::repeat_n(0, len).collect();
    let place = Arc::get_mut(&mut name).expect("a new name has one holder");
    text.decode_into(place)?;
    Ok(name)
}

/// Encodes complete blocks, using static matches and incremental dynamic entries.
/// Never-indexed fields always remain literals. Huffman is used when shorter.
#[derive(Clone, Debug)]
pub struct Encoder {
    table: Table,
    pending_min: Option<usize>,
    huffman: bool,
}
impl Default for Encoder {
    fn default() -> Self {
        Self::new(4096)
    }
}
impl Encoder {
    /// Starts with an agreed settings limit, capped at [`MAX_TABLE`].
    /// The table starts at 4096. A lower limit queues a size update
    /// at the start of the first block.
    pub fn new(settings_limit: usize) -> Self {
        let mut encoder = Self {
            table: Table::default(),
            pending_min: None,
            huffman: true,
        };
        encoder.set_settings_limit(settings_limit);
        encoder
    }
    /// Enables Huffman coding when it is shorter. Disabling it emits raw literals.
    pub fn set_huffman(&mut self, enabled: bool) {
        self.huffman = enabled;
    }
    /// The retained dynamic table size, including entry overhead.
    pub fn table_size(&self) -> usize {
        self.table.table.size()
    }
    /// Allocated dynamic-table storage, including spare entry slots.
    pub fn held(&self) -> usize {
        self.table.held()
    }
    /// The most [`held`](Self::held) reaches while the table's capacity
    /// stays at most what it is now: it rises only by
    /// [`set_capacity`](Self::set_capacity). Slots grown before the
    /// capacity fell stay, and are counted
    /// ([`DynamicTable::most_held_at`]).
    pub fn most_held(&self) -> usize {
        self.table.table.most_held_at(self.table.max)
    }
    /// Applies the peer's settings limit, capped at [`MAX_TABLE`].
    /// A reduction shrinks the table and queues the required size update.
    /// Send the SETTINGS acknowledgment before the next block: the update
    /// must follow it (RFC 7541 section 4.2). Sent before it, the update can
    /// leave a decoder that follows the RFC, as [`Table`] does, waiting for
    /// a reduction this encoder never sends again.
    pub fn set_settings_limit(&mut self, limit: usize) {
        let limit = limit.min(MAX_TABLE);
        self.table.settings = limit;
        if self.table.max > limit {
            self.resize(limit);
        }
    }
    /// Chooses a table capacity. Refuses a size above the peer's settings limit
    /// or [`MAX_TABLE`], leaving the encoder unchanged.
    pub fn set_capacity(&mut self, capacity: usize) -> Result<(), Error> {
        if capacity > self.table.settings || capacity > MAX_TABLE {
            return Err(Error::TableSize);
        }
        self.resize(capacity);
        Ok(())
    }
    fn resize(&mut self, capacity: usize) {
        self.pending_min = Some(self.pending_min.map_or(capacity, |old| old.min(capacity)));
        self.table.max = capacity;
        self.table.table.evict(capacity);
    }

    /// Appends a complete block. Refuses more than [`MAX_HEADERS`] fields,
    /// strings above [`MAX_STRING`], or total name and value bytes above
    /// [`MAX_DECODED`], with [`Error::Unwritable`]. Both output and table stay
    /// unchanged on error. Field order and never-indexed flags are preserved.
    ///
    /// `fields` is read twice, to check them and then to write them, so it
    /// is anything that can be gone through again: a slice of [`Field`]s,
    /// or a cheap view of fields that live elsewhere, borrowed as
    /// [`FieldRef`]s, so nothing is copied before the block is written.
    pub fn encode_block<'a, I>(&mut self, fields: I, out: &mut Vec<u8>) -> Result<(), Error>
    where
        I: IntoIterator + Clone,
        I::Item: Into<FieldRef<'a>>,
    {
        checked(fields.clone())?;
        // Length checks and fixed prefixes cover all fallible writes below.
        let pending_min = self.pending_min;
        let start = out.len();
        match self.write_block(fields, out) {
            Ok(()) => Ok(()),
            Err(_) => {
                self.pending_min = pending_min;
                out.truncate(start);
                Err(Error::Unwritable)
            }
        }
    }
    /// The most bytes [`encode_block`](Self::encode_block) appends for
    /// `fields` now, found without writing: any size update still owed,
    /// and each field as a literal with a new name behind the largest
    /// index the block can reach, its strings without Huffman coding,
    /// which is used only when shorter. `None` if `encode_block` would
    /// refuse the fields.
    pub fn block_bound<'a, I>(&self, fields: I) -> Option<usize>
    where
        I: IntoIterator,
        I::Item: Into<FieldRef<'a>>,
    {
        let (count, strings) = checked(fields).ok()?;
        let updates = self.pending_min.map_or(0, |min| {
            let capacity = self.table.max;
            prefix_int::len(5, min as u64)
                + if capacity != min {
                    prefix_int::len(5, capacity as u64)
                } else {
                    0
                }
        });
        // Each field the block writes may add an entry before the next.
        let index = STATIC_TABLE.len() + self.table.table.len() + count;
        count
            .checked_mul(prefix_int::len(4, index as u64))?
            .checked_add(strings)?
            .checked_add(updates)
    }
    /// Writes a complete block into the start of `room`, as
    /// [`encode_block`](Self::encode_block) appends one, and returns its
    /// length. Room of [`block_bound`](Self::block_bound) bytes always
    /// holds it. On error, including room too short, `room` may hold part
    /// of a block, and the encoder's table may hold what the part added:
    /// give it room of the bound, or none of what was written goes out.
    /// Allocates nothing but what the table keeps.
    pub fn encode_block_into<'a, I>(&mut self, fields: I, room: &mut [u8]) -> Result<usize, Error>
    where
        I: IntoIterator + Clone,
        I::Item: Into<FieldRef<'a>>,
    {
        checked(fields.clone())?;
        let pending_min = self.pending_min;
        let mut out = Room {
            room,
            at: 0,
            short: false,
        };
        match self.write_block(fields, &mut out) {
            Ok(()) if !out.short => Ok(out.at),
            _ => {
                self.pending_min = pending_min;
                Err(Error::Unwritable)
            }
        }
    }
    fn write_block<'a, I>(&mut self, fields: I, out: &mut impl Extend<u8>) -> Result<(), Error>
    where
        I: IntoIterator,
        I::Item: Into<FieldRef<'a>>,
    {
        if let Some(min) = self.pending_min.take() {
            put_integer(out, 5, 0x20, min as u64)?;
            let capacity = self.table.max;
            if capacity != min {
                put_integer(out, 5, 0x20, capacity as u64)?;
            }
        }
        for field in fields {
            let field: FieldRef<'_> = field.into();
            let entries = STATIC_TABLE
                .iter()
                .map(|(n, v)| (n.as_bytes(), v.as_bytes()))
                .chain(
                    self.table
                        .table
                        .entries
                        .iter()
                        .map(|(n, v)| (n.as_ref(), v.as_ref())),
                );
            let mut name_index = 0;
            let mut exact = None;
            for (i, (name, value)) in entries.enumerate() {
                if name == field.name {
                    if name_index == 0 {
                        name_index = i + 1;
                    }
                    if value == field.value {
                        exact = Some(i + 1);
                        break;
                    }
                }
            }
            if let Some(index) = exact.filter(|_| !field.never_index) {
                put_integer(out, 7, 0x80, index as u64)?;
                continue;
            }
            let (prefix, flags) = if field.never_index {
                (4, 0x10)
            } else if self.table.max == 0 {
                (4, 0)
            } else {
                (6, 0x40)
            };
            put_integer(out, prefix, flags, name_index as u64)?;
            if name_index == 0 {
                put_string(out, field.name, self.huffman)?;
            }
            put_string(out, field.value, self.huffman)?;
            if !field.never_index && self.table.max != 0 {
                let size = field.name.len() + field.value.len() + ENTRY_OVERHEAD;
                if size > self.table.max {
                    // An entry larger than the table empties it and is
                    // not added (RFC 7541 section 4.4), as the decoder
                    // does: nothing is copied for it.
                    self.table.table.evict(0);
                } else {
                    // Room is made first, so the table never holds more
                    // than its size.
                    self.table.table.evict(self.table.max - size);
                    self.table
                        .table
                        .insert(field.name.into(), field.value.to_vec());
                }
            }
        }
        Ok(())
    }
}

/// Room an encoder writes into from its start, noting when it runs short.
struct Room<'a> {
    room: &'a mut [u8],
    at: usize,
    short: bool,
}

impl Extend<u8> for Room<'_> {
    fn extend<T: IntoIterator<Item = u8>>(&mut self, bytes: T) {
        for byte in bytes {
            match self.room.get_mut(self.at) {
                Some(place) => {
                    *place = byte;
                    self.at += 1;
                }
                None => self.short = true,
            }
        }
    }
}

/// Checks fields an encoder would write: at most [`MAX_HEADERS`], no
/// string above [`MAX_STRING`], and at most [`MAX_DECODED`] name and value
/// bytes in all. Returns how many there are, and the most bytes their
/// strings take written, length prefixes included.
fn checked<'a, I>(fields: I) -> Result<(usize, usize), Error>
where
    I: IntoIterator,
    I::Item: Into<FieldRef<'a>>,
{
    let (mut count, mut size, mut strings) = (0usize, 0usize, 0usize);
    for field in fields {
        let field: FieldRef<'_> = field.into();
        count += 1;
        size = size
            .checked_add(field.name.len())
            .and_then(|n| n.checked_add(field.value.len()))
            .ok_or(Error::Unwritable)?;
        if count > MAX_HEADERS
            || field.name.len() > MAX_STRING
            || field.value.len() > MAX_STRING
            || size > MAX_DECODED
        {
            return Err(Error::Unwritable);
        }
        for string in [field.name, field.value] {
            strings += prefix_int::len(7, string.len() as u64) + string.len();
        }
    }
    Ok((count, strings))
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

fictionet::codec_from!(Error, Trailing, |_| Error::Trailing);



