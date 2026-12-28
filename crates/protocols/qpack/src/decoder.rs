//! QPACK decoding (RFC 9204): the decoder's side of one connection.
//!
//! `Decoder` is the spec's `Qpack.DecoderState` without the feedback the
//! decoder owes (acknowledgments and cancellations are the caller's to
//! send): the dynamic table on the shared ring (`fictionet_proto_hpack::table`),
//! its capacity and insert count, the settings it advertised, and the field
//! sections it holds on blocked streams. `Decoder::encoder_stream` applies
//! the peer's encoder stream (`Qpack.processEncoderStream`),
//! `Decoder::decode_section` decodes one encoded field section
//! (`Qpack.decodeSection`), `Decoder::resume` decodes a held section once
//! its stream is unblocked (`Qpack.resumeSection`), and `read_feedback` reads
//! one decoder instruction (`Qpack.parseDecoderInstr`).
//!
//! Every read is two passes over its octets, both linear: the first checks
//! the syntax as the spec's parsers do (integers through the prefix-int
//! reader, Huffman strings through the Huffman decoder, counting the octets
//! they decode to), the second copies the octets of a field line or a table
//! entry once its references resolve and it fits. Decoded field lines go
//! into a `Lines` arena, and the table and a scratch entry live in memory
//! the caller provides, sized by [`layout`] and [`lines_layout`]. Nothing
//! is allocated.

use crate::qpack::{STATIC_BYTES, STATIC_ROWS};
use fictionet_codec::parse::Parse;
use fictionet_codec::parse::{Bytewise, Fed};
use fictionet_proto_hpack::table::{self, Row, Table};
use fictionet_proto_huffman::huffman::{decode_into, decoded_len};
use fictionet_proto_prefix_int::prefix_int::Integer;

/// The largest integer a reader accepts, 2^62 - 1: RFC 9204 section 4.1.1
/// requires 62 bits.
pub const VALUE_MAX: u64 = 4_611_686_018_427_387_903;

/// What each entry or field line adds to a size over its octets (RFC 9204
/// section 3.2.1; RFC 9114 section 4.2.2).
const OVERHEAD: usize = 32;

/// The number of static table entries (RFC 9204 Appendix A).
const STATIC_COUNT: u64 = 99;

/// Why octets do not read as a QPACK element (`Qpack.Fail`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    /// The octets end inside the element.
    Truncated,
    /// An integer or a string length is past the limits.
    OverLimit,
    /// Huffman-coded octets that encode no string.
    BadHuffman,
}

/// A reader's limits (`Qpack.Limits`): every integer is at most
/// `VALUE_MAX`, with at most `octets_max` continuation octets, and every
/// string literal has at most `string_max` octets on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most continuation octets an integer may have; at least 9, which
    /// every 62-bit value needs at most.
    pub octets_max: usize,
    /// The longest string literal, in octets on the wire.
    pub string_max: u64,
}

/// A string literal on the wire: its data octets `start..end`, whether
/// they are Huffman-coded, and the length of the string they decode to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Text {
    /// The first data octet.
    pub start: usize,
    /// The octet after the data.
    pub end: usize,
    /// Whether the data is Huffman-coded.
    pub huffman: bool,
    /// The decoded string's length.
    pub length: usize,
}

/// A table reference in a field line (`Qpack.FieldRef`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reference {
    /// A static table index.
    Static(u64),
    /// An index relative to the Base: 0 is absolute index Base - 1.
    Relative(u64),
    /// A post-Base index: 0 is absolute index Base.
    PostBase(u64),
}

/// A field line representation (`Qpack.Rep`).
#[derive(Clone, Copy, Debug, Eq)]
pub enum Representation {
    /// An indexed field line.
    Indexed(Reference),
    /// A literal field line with a name reference.
    NameReference {
        /// The N bit.
        never: bool,
        /// The name's entry.
        name: Reference,
        /// The value.
        value: Text,
    },
    /// A literal field line with a literal name.
    Literal {
        /// The N bit.
        never: bool,
        /// The name.
        name: Text,
        /// The value.
        value: Text,
    },
}

// Written out, not derived: the derived comparison compares the N bits
// through references, which Aeneas translates to an axiom.
impl PartialEq for Representation {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Indexed(a), Self::Indexed(b)) => a == b,
            (
                Self::NameReference { never, name, value },
                Self::NameReference {
                    never: other_never,
                    name: other_name,
                    value: other_value,
                },
            ) => never == other_never && name == other_name && value == other_value,
            (
                Self::Literal { never, name, value },
                Self::Literal {
                    never: other_never,
                    name: other_name,
                    value: other_value,
                },
            ) => never == other_never && name == other_name && value == other_value,
            _ => false,
        }
    }
}

/// The name reference of an insert (`Qpack.InsRef`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    /// A static table index.
    Static(u64),
    /// A dynamic entry, 0 the newest.
    Dynamic(u64),
}

/// An encoder instruction (`Qpack.EncoderInstr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    /// Set Dynamic Table Capacity.
    SetCapacity(u64),
    /// Insert with Name Reference.
    InsertNameRef {
        /// The name's entry.
        name: Name,
        /// The value.
        value: Text,
    },
    /// Insert with Literal Name.
    InsertLiteral {
        /// The name.
        name: Text,
        /// The value.
        value: Text,
    },
    /// Duplicate the dynamic entry this many inserts back.
    Duplicate(u64),
}

/// A decoder instruction (`Qpack.DecoderInstr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feedback {
    /// Section Acknowledgment for a stream.
    SectionAck(u64),
    /// Stream Cancellation for a stream.
    StreamCancel(u64),
    /// Insert Count Increment.
    Increment(u64),
}

/// Section 4.1.1: the integer with a `prefix`-bit prefix starting at `at`,
/// and the position after it.
///
/// QPACK's reading (`Qpack.readInt`) waits while the octets end inside an
/// integer that has not yet passed a limit, even when the next octet would
/// pass the octet limit; the prefix-int reader reports that integer as a
/// decoding error at once. So the reader gets room for one more
/// continuation octet than the limit, and the count is checked here.
fn read_int(block: &[u8], at: usize, prefix: u8, limits: Limits) -> Result<(u64, usize), Fail> {
    let mut reader = Integer::with_limits(prefix, VALUE_MAX, limits.octets_max + 2);
    let mut position = at;
    while position < block.len() {
        if reader.full() {
            break;
        }
        reader.byte(block[position]);
        position += 1;
    }
    match reader.next() {
        Some(Ok(Fed::Last(value))) => {
            if position - at > limits.octets_max + 1 {
                return Err(Fail::OverLimit);
            }
            Ok((value, position))
        }
        Some(_) => Err(Fail::OverLimit),
        None => Err(Fail::Truncated),
    }
}

/// The Huffman flag of a string literal with an `prefix`-bit prefix: the
/// bit worth 2^(prefix - 1). QPACK uses prefixes 8, 6 and 4.
fn huffman_flag(prefix: u8) -> u8 {
    if prefix == 8 {
        return 128;
    }
    if prefix == 6 {
        return 32;
    }
    8
}

/// Section 4.1.2: the string literal with a `prefix`-bit prefix whose first
/// octet is at `at`, and the position after it.
fn read_str(block: &[u8], at: usize, prefix: u8, limits: Limits) -> Result<(Text, usize), Fail> {
    if at >= block.len() {
        return Err(Fail::Truncated);
    }
    let huffman = block[at] & huffman_flag(prefix) != 0;
    let found = match read_int(block, at, prefix - 1, limits) {
        Ok(found) => found,
        Err(fail) => return Err(fail),
    };
    let length = found.0;
    let start = found.1;
    if length > limits.string_max {
        return Err(Fail::OverLimit);
    }
    if length > (block.len() - start) as u64 {
        return Err(Fail::Truncated);
    }
    let end = start + length as usize;
    if !huffman {
        let text = Text {
            start,
            end,
            huffman: false,
            length: end - start,
        };
        return Ok((text, end));
    }
    match huffman_length(block, start, end) {
        Ok(decoded) => Ok((
            Text {
                start,
                end,
                huffman: true,
                length: decoded,
            },
            end,
        )),
        Err(fail) => Err(fail),
    }
}

/// RFC 7541 section 5.2 and Appendix B: the length of the string the
/// Huffman-coded octets `start..end` decode to.
fn huffman_length(block: &[u8], start: usize, end: usize) -> Result<usize, Fail> {
    match decoded_len(&block[start..end]) {
        Ok(count) => Ok(count),
        Err(_) => Err(Fail::BadHuffman),
    }
}

/// Decodes the Huffman-coded octets `start..end`, already read by
/// `huffman_length`, into `to`, which is as long as the string they decode
/// to: so the decoder neither refuses them nor runs out of room.
fn huffman_copy(block: &[u8], start: usize, end: usize, to: &mut [u8]) {
    let _ = decode_into(&block[start..end], to);
}

/// An 8-bit prefix string literal at `at`.
fn read_str8(block: &[u8], at: usize, limits: Limits) -> Result<(Text, usize), Fail> {
    read_str(block, at, 8, limits)
}

/// Section 4.5: the field line representation at `at`, which is inside the
/// block, and the position after it (`Qpack.parseRep`).
pub fn read_representation(
    block: &[u8],
    at: usize,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    let byte = block[at];
    if byte & 128 != 0 {
        return read_indexed(block, at, byte, limits);
    }
    if byte & 64 != 0 {
        return read_name_reference(block, at, byte, limits);
    }
    if byte & 32 != 0 {
        return read_literal(block, at, byte, limits);
    }
    if byte & 16 != 0 {
        return read_post_base_indexed(block, at, limits);
    }
    read_post_base_name_reference(block, at, byte, limits)
}

/// Section 4.5.2: `1 T` and an index (6+).
fn read_indexed(
    block: &[u8],
    at: usize,
    byte: u8,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    let found = match read_int(block, at, 6, limits) {
        Ok(found) => found,
        Err(fail) => return Err(fail),
    };
    let reference = if byte & 64 != 0 {
        Reference::Static(found.0)
    } else {
        Reference::Relative(found.0)
    };
    Ok((Representation::Indexed(reference), found.1))
}

/// Section 4.5.4: `01 N T`, a name index (4+), then the value.
fn read_name_reference(
    block: &[u8],
    at: usize,
    byte: u8,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    let found = match read_int(block, at, 4, limits) {
        Ok(found) => found,
        Err(fail) => return Err(fail),
    };
    let value = match read_str8(block, found.1, limits) {
        Ok(value) => value,
        Err(fail) => return Err(fail),
    };
    let name = if byte & 16 != 0 {
        Reference::Static(found.0)
    } else {
        Reference::Relative(found.0)
    };
    let representation = Representation::NameReference {
        never: byte & 32 != 0,
        name,
        value: value.0,
    };
    Ok((representation, value.1))
}

/// Section 4.5.6: `001 N`, the name (4-bit prefix string), then the value.
fn read_literal(
    block: &[u8],
    at: usize,
    byte: u8,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    let name = match read_str(block, at, 4, limits) {
        Ok(name) => name,
        Err(fail) => return Err(fail),
    };
    let value = match read_str8(block, name.1, limits) {
        Ok(value) => value,
        Err(fail) => return Err(fail),
    };
    let representation = Representation::Literal {
        never: byte & 16 != 0,
        name: name.0,
        value: value.0,
    };
    Ok((representation, value.1))
}

/// Section 4.5.3: `0001` and a post-Base index (4+).
fn read_post_base_indexed(
    block: &[u8],
    at: usize,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    match read_int(block, at, 4, limits) {
        Ok(found) => Ok((
            Representation::Indexed(Reference::PostBase(found.0)),
            found.1,
        )),
        Err(fail) => Err(fail),
    }
}

/// Section 4.5.5: `0000 N`, a post-Base name index (3+), then the value.
fn read_post_base_name_reference(
    block: &[u8],
    at: usize,
    byte: u8,
    limits: Limits,
) -> Result<(Representation, usize), Fail> {
    let found = match read_int(block, at, 3, limits) {
        Ok(found) => found,
        Err(fail) => return Err(fail),
    };
    let value = match read_str8(block, found.1, limits) {
        Ok(value) => value,
        Err(fail) => return Err(fail),
    };
    let representation = Representation::NameReference {
        never: byte & 8 != 0,
        name: Reference::PostBase(found.0),
        value: value.0,
    };
    Ok((representation, value.1))
}

/// Section 4.3: the encoder instruction at `at`, which is inside the block,
/// and the position after it (`Qpack.parseEncoderInstr`).
pub fn read_instruction(
    block: &[u8],
    at: usize,
    limits: Limits,
) -> Result<(Instruction, usize), Fail> {
    let byte = block[at];
    if byte & 128 != 0 {
        return read_insert_name_ref(block, at, byte, limits);
    }
    if byte & 64 != 0 {
        return read_insert_literal(block, at, limits);
    }
    if byte & 32 != 0 {
        return match read_int(block, at, 5, limits) {
            Ok(found) => Ok((Instruction::SetCapacity(found.0), found.1)),
            Err(fail) => Err(fail),
        };
    }
    match read_int(block, at, 5, limits) {
        Ok(found) => Ok((Instruction::Duplicate(found.0), found.1)),
        Err(fail) => Err(fail),
    }
}

/// Section 4.3.2: `1 T`, a name index (6+), then the value.
fn read_insert_name_ref(
    block: &[u8],
    at: usize,
    byte: u8,
    limits: Limits,
) -> Result<(Instruction, usize), Fail> {
    let found = match read_int(block, at, 6, limits) {
        Ok(found) => found,
        Err(fail) => return Err(fail),
    };
    let value = match read_str8(block, found.1, limits) {
        Ok(value) => value,
        Err(fail) => return Err(fail),
    };
    let name = if byte & 64 != 0 {
        Name::Static(found.0)
    } else {
        Name::Dynamic(found.0)
    };
    Ok((
        Instruction::InsertNameRef {
            name,
            value: value.0,
        },
        value.1,
    ))
}

/// Section 4.3.3: `01`, the name (6-bit prefix string), then the value.
fn read_insert_literal(
    block: &[u8],
    at: usize,
    limits: Limits,
) -> Result<(Instruction, usize), Fail> {
    let name = match read_str(block, at, 6, limits) {
        Ok(name) => name,
        Err(fail) => return Err(fail),
    };
    let value = match read_str8(block, name.1, limits) {
        Ok(value) => value,
        Err(fail) => return Err(fail),
    };
    Ok((
        Instruction::InsertLiteral {
            name: name.0,
            value: value.0,
        },
        value.1,
    ))
}

/// Section 4.4: the decoder instruction at `at`, which is inside the block,
/// and the position after it (`Qpack.parseDecoderInstr`). The encoder reads
/// its peer's decoder stream with it.
pub fn read_feedback(block: &[u8], at: usize, limits: Limits) -> Result<(Feedback, usize), Fail> {
    let byte = block[at];
    if byte & 128 != 0 {
        return match read_int(block, at, 7, limits) {
            Ok(found) => Ok((Feedback::SectionAck(found.0), found.1)),
            Err(fail) => Err(fail),
        };
    }
    if byte & 64 != 0 {
        return match read_int(block, at, 6, limits) {
            Ok(found) => Ok((Feedback::StreamCancel(found.0), found.1)),
            Err(fail) => Err(fail),
        };
    }
    match read_int(block, at, 6, limits) {
        Ok(found) => Ok((Feedback::Increment(found.0), found.1)),
        Err(fail) => Err(fail),
    }
}

/// Where a field line's or an entry's name or value octets are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Piece {
    /// `STATIC_BYTES[start..start + length]`.
    Fixed { start: usize, length: usize },
    /// `length` octets of the table's ring from `start`.
    Ring { start: usize, length: usize },
    /// A string literal on the wire.
    Wire(Text),
}

/// The length of a piece's octets.
fn piece_length(piece: Piece) -> usize {
    match piece {
        Piece::Fixed { length, .. } => length,
        Piece::Ring { length, .. } => length,
        Piece::Wire(text) => text.length,
    }
}

/// Writes a piece's octets into all of `to`, which is as long as the piece.
fn fill<O: AsRef<[u8]> + AsMut<[u8]>, R: AsRef<[Row]> + AsMut<[Row]>>(
    piece: Piece,
    wire: &[u8],
    table: &Table<O, R>,
    to: &mut [u8],
) {
    match piece {
        Piece::Fixed { start, length } => {
            to.copy_from_slice(&STATIC_BYTES[start..start + length]);
        }
        Piece::Ring { start, .. } => table.read(start, to),
        Piece::Wire(text) => {
            if text.huffman {
                huffman_copy(wire, text.start, text.end, to);
            } else {
                to.copy_from_slice(&wire[text.start..text.end]);
            }
        }
    }
}

/// An entry's name and value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pair {
    name: Piece,
    value: Piece,
}

/// Section 3.1: the static entry at `index`, if there is one.
fn static_pair(index: u64) -> Option<Pair> {
    if index >= STATIC_COUNT {
        return None;
    }
    let row = STATIC_ROWS[index as usize];
    Some(Pair {
        name: Piece::Fixed {
            start: usize::from(row.0),
            length: usize::from(row.1),
        },
        value: Piece::Fixed {
            start: usize::from(row.2),
            length: usize::from(row.3),
        },
    })
}

/// The dynamic entry `newer` places before the newest, 0 the newest.
fn ring_pair<O: AsRef<[u8]> + AsMut<[u8]>, R: AsRef<[Row]> + AsMut<[Row]>>(
    table: &Table<O, R>,
    newer: u64,
) -> Option<Pair> {
    if newer >= table.len() as u64 {
        return None;
    }
    let row = match table.row(newer as usize) {
        Some(row) => row,
        None => return None,
    };
    Some(Pair {
        name: Piece::Ring {
            start: row.start,
            length: row.name,
        },
        value: Piece::Ring {
            start: table.value_start(row),
            length: row.value,
        },
    })
}

/// One decoded field line: where its octets are in the arena (the name,
/// then the value), their lengths, and its N bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line {
    /// The arena position of the name's first octet.
    pub start: usize,
    /// The name's length.
    pub name: usize,
    /// The value's length.
    pub value: usize,
    /// The N bit: whether it must stay a literal (sections 4.5.4, 7.1.3).
    pub never: bool,
}

/// The memory a `Lines` with a budget of `budget` needs: `budget` octets
/// and `budget / 32` rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinesLayout {
    /// The octets of the lines.
    pub octets: usize,
    /// The rows, one per line.
    pub rows: usize,
}

/// The memory a `Lines` with a budget of `budget` needs.
#[must_use]
pub const fn lines_layout(budget: usize) -> LinesLayout {
    LinesLayout {
        octets: budget,
        rows: budget / OVERHEAD,
    }
}

/// The field lines of the last decoded section, in section order, within a
/// budget on their size: each line's octets plus 32, the size RFC 9114
/// section 4.2.2 limits with SETTINGS_MAX_FIELD_SECTION_SIZE. Its octets
/// `O` and rows `L` are memory the caller provides.
#[derive(Clone, Debug)]
pub struct Lines<O, L> {
    octets: O,
    used: usize,
    rows: L,
    count: usize,
    charged: usize,
    budget: usize,
}

impl<O: AsRef<[u8]> + AsMut<[u8]>, L: AsRef<[Line]> + AsMut<[Line]>> Lines<O, L> {
    /// Room for lines whose sizes sum to at most the length of `octets`,
    /// the budget. `None` unless `rows` is the length [`lines_layout`]
    /// gives for the budget.
    pub fn new(octets: O, rows: L) -> Option<Self> {
        let budget = octets.as_ref().len();
        if rows.as_ref().len() != lines_layout(budget).rows {
            return None;
        }
        Some(Self {
            octets,
            used: 0,
            rows,
            count: 0,
            charged: 0,
            budget,
        })
    }

    /// The number of lines.
    pub fn len(&self) -> usize {
        self.count
    }

    /// Whether there are no lines.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The lines' sizes summed.
    pub fn charged(&self) -> usize {
        self.charged
    }

    /// The `index`th line.
    pub fn row(&self, index: usize) -> Option<Line> {
        if index >= self.count {
            return None;
        }
        Some(self.rows.as_ref()[index])
    }

    /// The octets of the `index`th line, its name then its value.
    pub fn octets(&self, index: usize) -> &[u8] {
        if index >= self.count {
            return &[];
        }
        let row = self.rows.as_ref()[index];
        &self.octets.as_ref()[row.start..row.start + row.name + row.value]
    }

    fn clear(&mut self) {
        self.used = 0;
        self.count = 0;
        self.charged = 0;
    }

    /// Appends the line `pair` gives, if its size fits the budget.
    fn put<TO: AsRef<[u8]> + AsMut<[u8]>, TR: AsRef<[Row]> + AsMut<[Row]>>(
        &mut self,
        pair: Pair,
        never: bool,
        wire: &[u8],
        table: &Table<TO, TR>,
    ) -> Result<(), Fault> {
        let name = piece_length(pair.name);
        let value = piece_length(pair.value);
        let room = self.budget - self.charged;
        if room < OVERHEAD {
            return Err(Fault::TooLarge);
        }
        if name > room - OVERHEAD {
            return Err(Fault::TooLarge);
        }
        if value > room - OVERHEAD - name {
            return Err(Fault::TooLarge);
        }
        if self.count >= self.rows.as_ref().len() {
            return Err(Fault::TooLarge);
        }
        let start = self.used;
        let middle = start + name;
        let end = middle + value;
        fill(
            pair.name,
            wire,
            table,
            &mut self.octets.as_mut()[start..middle],
        );
        fill(
            pair.value,
            wire,
            table,
            &mut self.octets.as_mut()[middle..end],
        );
        self.rows.as_mut()[self.count] = Line {
            start,
            name,
            value,
            never,
        };
        self.count += 1;
        self.used = end;
        self.charged += name + value + OVERHEAD;
        Ok(())
    }
}

/// The scope of a QPACK_DECOMPRESSION_FAILED error (`Qpack.Scope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    /// A connection error.
    Connection,
    /// A stream error.
    Stream,
    /// The RFC names the code but not the scope.
    Either,
}

/// Why a section's representations do not decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// QPACK_DECOMPRESSION_FAILED, with its scope.
    Failed(Scope),
    /// The decoded lines exceed the `Lines` budget.
    TooLarge,
}

/// The stream a field section arrives on: a request stream (a
/// client-initiated bidirectional stream) or another, a push stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carrier {
    /// A request stream.
    Request,
    /// Any other stream.
    Push,
}

/// Section 7.4 (`Qpack.sectionFail`): a reading failure in a field section.
fn section_fail(fail: Fail, carrier: Carrier) -> Scope {
    match fail {
        Fail::OverLimit => match carrier {
            Carrier::Request => Scope::Stream,
            Carrier::Push => Scope::Either,
        },
        Fail::Truncated | Fail::BadHuffman => Scope::Either,
    }
}

/// RFC 9114 sections 6.1 and 6.2 (`Qpack.isRequestStream`).
fn carrier_of(stream: u64) -> Carrier {
    if stream.is_multiple_of(4) {
        Carrier::Request
    } else {
        Carrier::Push
    }
}

/// A section's Required Insert Count and Base.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    /// The Required Insert Count.
    pub required: u64,
    /// The Base.
    pub base: u64,
}

/// Section 4.5.1.1 (`Qpack.decodeRequiredInsertCount`): the Required Insert
/// Count an encoded value stands for, given the decoder's maximum capacity
/// and insert count.
fn required_insert_count(max_capacity: usize, inserted: u64, encoded: u64) -> Option<u64> {
    if encoded == 0 {
        return Some(0);
    }
    let max_entries = (max_capacity / OVERHEAD) as u64;
    let full_range = 2 * max_entries;
    if encoded > full_range {
        return None;
    }
    let max_value = inserted + max_entries;
    let max_wrapped = max_value / full_range * full_range;
    let required = max_wrapped + encoded - 1;
    if required > max_value {
        if required <= full_range {
            return None;
        }
        return nonzero(required - full_range);
    }
    nonzero(required)
}

fn nonzero(count: u64) -> Option<u64> {
    if count == 0 { None } else { Some(count) }
}

/// Section 4.5.1.2 (`Qpack.decodeBase`).
fn base_of(required: u64, negative: bool, delta: u64) -> Option<u64> {
    if negative {
        if required <= delta {
            return None;
        }
        return Some(required - delta - 1);
    }
    Some(required + delta)
}

/// What the decoder does with an encoded Required Insert Count larger than
/// the section needs (section 2.2.1, MAY: `Qpack.DecoderPolicy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Excess {
    /// Decode the section.
    Accept,
    /// A connection error.
    Reject,
}

/// A section held on a blocked stream: its stream, Required Insert Count
/// and Base. The caller keeps its representations' octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    /// The stream.
    pub stream: u64,
    /// The Required Insert Count.
    pub required: u64,
    /// The Base.
    pub base: u64,
}

/// The outcome of a field section (`Qpack.SectionOutcome`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The stream is blocked; the section is held. Its representations are
    /// the section's octets from `at`, for the caller to keep.
    Blocked {
        /// The Required Insert Count.
        required: u64,
        /// The Base.
        base: u64,
        /// Where the representations start.
        at: usize,
    },
    /// The section decoded into the `Lines`, with this Required Insert
    /// Count.
    Decoded {
        /// The Required Insert Count.
        required: u64,
    },
    /// QPACK_DECOMPRESSION_FAILED.
    Failed(Scope),
    /// The decoded lines exceed the `Lines` budget.
    TooLarge,
    /// The section would be held, and the decoder already holds as many
    /// sections as it was made for.
    Full,
}

/// One encoder instruction with the octets `Decoder::read` read it from.
/// Only `read` makes one, so the instruction's string positions always name
/// those octets.
#[derive(Clone, Copy, Debug)]
pub struct ParsedInstruction<'a> {
    bytes: &'a [u8],
    instruction: Instruction,
}

impl ParsedInstruction<'_> {
    /// The instruction.
    #[must_use]
    pub const fn instruction(&self) -> Instruction {
        self.instruction
    }
}

/// QPACK_ENCODER_STREAM_ERROR, a connection error (section 4.3, 7.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncoderStreamError;

/// The memory a decoder with a table of at most `max_capacity` octets,
/// holding at most `held_max` sections, needs: the table's octets and rows
/// (`fictionet_proto_hpack::table::layout`), a scratch entry of
/// `max_capacity` octets, and `held_max` held rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The table's octets.
    pub table_octets: usize,
    /// The table's rows.
    pub table_rows: usize,
    /// The scratch entry's octets.
    pub scratch: usize,
    /// The held sections.
    pub held: usize,
}

/// The memory a decoder with a table of at most `max_capacity` octets,
/// holding at most `held_max` sections, needs.
#[must_use]
pub const fn layout(max_capacity: usize, held_max: usize) -> Layout {
    let ring = table::layout(max_capacity);
    Layout {
        table_octets: ring.octets,
        table_rows: ring.rows,
        scratch: max_capacity,
        held: held_max,
    }
}

/// The decoder of one connection. Its table's octets `O` and rows `R`, its
/// scratch entry `S` and its held sections `H` are memory the caller
/// provides.
#[derive(Clone, Debug)]
pub struct Decoder<O, R, S, H> {
    table: Table<O, R>,
    scratch: S,
    capacity: usize,
    max_capacity: usize,
    inserted: u64,
    blocked_streams: usize,
    held: H,
    held_count: usize,
    limits: Limits,
    excess: Excess,
}

impl<
    O: AsRef<[u8]> + AsMut<[u8]>,
    R: AsRef<[Row]> + AsMut<[Row]>,
    S: AsRef<[u8]> + AsMut<[u8]>,
    H: AsRef<[Held]> + AsMut<[Held]>,
> Decoder<O, R, S, H>
{
    /// A decoder whose table is on `octets` and `rows`, with `scratch` for
    /// the entry being inserted and `held` for the sections it holds on
    /// blocked streams. It advertised the length of `octets` as
    /// SETTINGS_QPACK_MAX_TABLE_CAPACITY and `blocked_streams` as
    /// SETTINGS_QPACK_BLOCKED_STREAMS, and holds at most `held.len()`
    /// sections. `None` when `rows` and `scratch` are not the lengths
    /// [`layout`] gives, or when the limits admit fewer than nine
    /// continuation octets, fewer than 62-bit integers need, or more than
    /// the reader can count.
    pub fn new(
        octets: O,
        rows: R,
        scratch: S,
        held: H,
        blocked_streams: usize,
        limits: Limits,
        excess: Excess,
    ) -> Option<Self> {
        if limits.octets_max < 9 {
            return None;
        }
        if limits.octets_max > usize::MAX - 2 {
            return None;
        }
        let max_capacity = octets.as_ref().len();
        if scratch.as_ref().len() != max_capacity {
            return None;
        }
        let Some(dynamic) = Table::new(octets, rows) else {
            return None;
        };
        Some(Self {
            table: dynamic,
            scratch,
            capacity: 0,
            max_capacity,
            inserted: 0,
            blocked_streams,
            held,
            held_count: 0,
            limits,
            excess,
        })
    }

    /// The dynamic table.
    pub const fn table(&self) -> &Table<O, R> {
        &self.table
    }

    /// The table's capacity.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// The insert count.
    pub fn insert_count(&self) -> u64 {
        self.inserted
    }

    /// The `index`th held section, oldest first.
    pub fn held(&self, index: usize) -> Option<Held> {
        if index >= self.held_count {
            return None;
        }
        Some(self.held.as_ref()[index])
    }

    /// Sections 4.3 and 7.4 (`Qpack.processEncoderStream`): applies the
    /// complete instructions at the front of `bytes`, in order, and gives
    /// the position of the first octet of an instruction the octets end
    /// inside, or their length.
    pub fn encoder_stream(&mut self, bytes: &[u8]) -> Result<usize, EncoderStreamError> {
        let mut at = 0;
        while at < bytes.len() {
            match read_instruction(bytes, at, self.limits) {
                Ok(found) => match self.apply_read(bytes, found.0) {
                    Ok(()) => at = found.1,
                    Err(error) => return Err(error),
                },
                Err(Fail::Truncated) => return Ok(at),
                Err(_) => return Err(EncoderStreamError),
            }
        }
        Ok(at)
    }

    /// Section 4.3 (`Qpack.parseEncoderInstr`): the encoder instruction at
    /// `at` in `bytes`, read under this decoder's limits, and the position
    /// after it. `Truncated` when `at` is past the octets.
    ///
    /// # Errors
    ///
    /// The reason the octets at `at` are not an instruction.
    pub fn read<'a>(
        &self,
        bytes: &'a [u8],
        at: usize,
    ) -> Result<(ParsedInstruction<'a>, usize), Fail> {
        if at >= bytes.len() {
            return Err(Fail::Truncated);
        }
        match read_instruction(bytes, at, self.limits) {
            Ok(found) => Ok((
                ParsedInstruction {
                    bytes,
                    instruction: found.0,
                },
                found.1,
            )),
            Err(fail) => Err(fail),
        }
    }

    /// Sections 3.2.2, 3.2.3 and 4.3 (`Qpack.applyEncoderInstr`): one
    /// instruction `read` gave. An error leaves the decoder as it was, so a
    /// caller that takes one instruction per event can refuse it whole;
    /// `encoder_stream` applies a run of them.
    ///
    /// # Errors
    ///
    /// QPACK_ENCODER_STREAM_ERROR when the instruction names no entry, sets
    /// a capacity above the maximum, or inserts an entry larger than the
    /// capacity. Under a maximum of zero the capacity stays zero, so every
    /// insertion is refused and only a capacity of zero is applied (RFC
    /// 9204 sections 3.2.3 and 4.3.1).
    pub fn apply(&mut self, parsed: ParsedInstruction<'_>) -> Result<(), EncoderStreamError> {
        self.apply_read(parsed.bytes, parsed.instruction)
    }

    /// `apply` on an instruction `read_instruction` read from `bytes`.
    fn apply_read(
        &mut self,
        bytes: &[u8],
        instruction: Instruction,
    ) -> Result<(), EncoderStreamError> {
        match instruction {
            Instruction::SetCapacity(capacity) => self.set_capacity(capacity),
            Instruction::InsertNameRef { name, value } => {
                let entry = match name {
                    Name::Static(index) => static_pair(index),
                    Name::Dynamic(relative) => ring_pair(&self.table, relative),
                };
                match entry {
                    Some(entry) => self.insert(
                        bytes,
                        Pair {
                            name: entry.name,
                            value: Piece::Wire(value),
                        },
                    ),
                    None => Err(EncoderStreamError),
                }
            }
            Instruction::InsertLiteral { name, value } => self.insert(
                bytes,
                Pair {
                    name: Piece::Wire(name),
                    value: Piece::Wire(value),
                },
            ),
            Instruction::Duplicate(relative) => match ring_pair(&self.table, relative) {
                Some(entry) => self.insert(bytes, entry),
                None => Err(EncoderStreamError),
            },
        }
    }

    /// Section 4.3.1: a new capacity, at most the maximum, evicting the
    /// oldest entries until the table fits it.
    fn set_capacity(&mut self, capacity: u64) -> Result<(), EncoderStreamError> {
        if capacity > self.max_capacity as u64 {
            return Err(EncoderStreamError);
        }
        self.capacity = capacity as usize;
        self.table.evict_to(self.capacity);
        Ok(())
    }

    /// Section 3.2.2: adds the entry, if it fits the capacity, after
    /// evicting the oldest entries until it fits. Its octets are copied
    /// into the scratch entry first, since its name may be in an entry the
    /// insertion evicts.
    fn insert(&mut self, bytes: &[u8], entry: Pair) -> Result<(), EncoderStreamError> {
        let name = piece_length(entry.name);
        let value = piece_length(entry.value);
        let capacity = self.capacity;
        if capacity < OVERHEAD {
            return Err(EncoderStreamError);
        }
        if name > capacity - OVERHEAD {
            return Err(EncoderStreamError);
        }
        if value > capacity - OVERHEAD - name {
            return Err(EncoderStreamError);
        }
        fill(
            entry.name,
            bytes,
            &self.table,
            &mut self.scratch.as_mut()[..name],
        );
        fill(
            entry.value,
            bytes,
            &self.table,
            &mut self.scratch.as_mut()[name..name + value],
        );
        self.table
            .insert(capacity, self.scratch.as_ref(), 0, name, value);
        self.inserted += 1;
        Ok(())
    }

    /// Section 4.5 (`Qpack.decodeLines`): the representations of `body`
    /// against the table, with the section's Required Insert Count and
    /// Base, decoded into `out` in order. Gives one more than the largest
    /// dynamic absolute index referenced, or 0.
    pub fn decode_lines<LO: AsRef<[u8]> + AsMut<[u8]>, LL: AsRef<[Line]> + AsMut<[Line]>>(
        &self,
        body: &[u8],
        prefix: Prefix,
        carrier: Carrier,
        out: &mut Lines<LO, LL>,
    ) -> Result<u64, Fault> {
        out.clear();
        let mut at = 0;
        let mut need = 0;
        while at < body.len() {
            match self.line(body, at, prefix, carrier, out) {
                Ok(found) => {
                    at = found.0;
                    if found.1 > need {
                        need = found.1;
                    }
                }
                Err(fault) => return Err(fault),
            }
        }
        Ok(need)
    }

    /// One representation at `at`: the position after it, and one more
    /// than the dynamic absolute index it references, or 0.
    fn line<LO: AsRef<[u8]> + AsMut<[u8]>, LL: AsRef<[Line]> + AsMut<[Line]>>(
        &self,
        body: &[u8],
        at: usize,
        prefix: Prefix,
        carrier: Carrier,
        out: &mut Lines<LO, LL>,
    ) -> Result<(usize, u64), Fault> {
        let found = match read_representation(body, at, self.limits) {
            Ok(found) => found,
            Err(fail) => return Err(Fault::Failed(section_fail(fail, carrier))),
        };
        let resolved = match self.resolve_line(found.0, prefix) {
            Ok(resolved) => resolved,
            Err(scope) => return Err(Fault::Failed(scope)),
        };
        match out.put(resolved.0, resolved.1, body, &self.table) {
            Ok(()) => Ok((found.1, resolved.2)),
            Err(fault) => Err(fault),
        }
    }

    /// Sections 4.5.2 to 4.5.6 (`Qpack.resolveRep`): a representation's
    /// name and value, its N bit, and one more than the dynamic absolute
    /// index it references, or 0.
    fn resolve_line(
        &self,
        representation: Representation,
        prefix: Prefix,
    ) -> Result<(Pair, bool, u64), Scope> {
        match representation {
            Representation::Indexed(reference) => match self.resolve(reference, prefix) {
                Ok(found) => Ok((found.0, false, found.1)),
                Err(scope) => Err(scope),
            },
            Representation::NameReference { never, name, value } => {
                match self.resolve(name, prefix) {
                    Ok(found) => {
                        let pair = Pair {
                            name: found.0.name,
                            value: Piece::Wire(value),
                        };
                        Ok((pair, never, found.1))
                    }
                    Err(scope) => Err(scope),
                }
            }
            Representation::Literal { never, name, value } => {
                let pair = Pair {
                    name: Piece::Wire(name),
                    value: Piece::Wire(value),
                };
                Ok((pair, never, 0))
            }
        }
    }

    /// Sections 2.2.3, 3.1, 3.2.5 and 3.2.6 (`Qpack.resolveFieldRef`): the
    /// entry a reference names, and one more than its absolute index if it
    /// is dynamic, or 0.
    fn resolve(&self, reference: Reference, prefix: Prefix) -> Result<(Pair, u64), Scope> {
        match reference {
            Reference::Static(index) => match static_pair(index) {
                Some(pair) => Ok((pair, 0)),
                None => Err(Scope::Connection),
            },
            Reference::Relative(index) => {
                if index >= prefix.base {
                    return Err(Scope::Either);
                }
                self.resolve_absolute(prefix.base - 1 - index, prefix)
            }
            Reference::PostBase(index) => self.resolve_absolute(prefix.base + index, prefix),
        }
    }

    /// Section 2.2.3: the dynamic entry with absolute index `absolute`,
    /// which must be below the Required Insert Count and not evicted.
    fn resolve_absolute(&self, absolute: u64, prefix: Prefix) -> Result<(Pair, u64), Scope> {
        if absolute >= prefix.required {
            return Err(Scope::Connection);
        }
        if absolute >= self.inserted {
            return Err(Scope::Connection);
        }
        match ring_pair(&self.table, self.inserted - 1 - absolute) {
            Some(pair) => Ok((pair, absolute + 1)),
            None => Err(Scope::Connection),
        }
    }

    /// Section 4.5 (`Qpack.decodeBody`): the representations decoded, and
    /// the Required Insert Count checked against the largest reference.
    fn decode_body<LO: AsRef<[u8]> + AsMut<[u8]>, LL: AsRef<[Line]> + AsMut<[Line]>>(
        &self,
        body: &[u8],
        prefix: Prefix,
        carrier: Carrier,
        out: &mut Lines<LO, LL>,
    ) -> Outcome {
        match self.decode_lines(body, prefix, carrier, out) {
            Ok(need) => {
                let excess = self.excess;
                if prefix.required > need {
                    if matches!(excess, Excess::Reject) {
                        return Outcome::Failed(Scope::Connection);
                    }
                }
                Outcome::Decoded {
                    required: prefix.required,
                }
            }
            Err(Fault::Failed(scope)) => Outcome::Failed(scope),
            Err(Fault::TooLarge) => Outcome::TooLarge,
        }
    }

    /// Sections 2.1.2, 2.2.1, 4.5.1 and 4.5 (`Qpack.decodeSection`): one
    /// encoded field section on `stream`. A section whose Required Insert
    /// Count is above the insert count, or that arrives while the stream
    /// holds a section, is held, unless that would block more streams than
    /// the decoder allows.
    pub fn decode_section<LO: AsRef<[u8]> + AsMut<[u8]>, LL: AsRef<[Line]> + AsMut<[Line]>>(
        &mut self,
        stream: u64,
        section: &[u8],
        out: &mut Lines<LO, LL>,
    ) -> Outcome {
        out.clear();
        let carrier = carrier_of(stream);
        let first = match read_int(section, 0, 8, self.limits) {
            Ok(found) => found,
            Err(fail) => return Outcome::Failed(section_fail(fail, carrier)),
        };
        let required = match required_insert_count(self.max_capacity, self.inserted, first.0) {
            Some(required) => required,
            None => return Outcome::Failed(Scope::Connection),
        };
        let second = match read_int(section, first.1, 7, self.limits) {
            Ok(found) => found,
            Err(fail) => return Outcome::Failed(section_fail(fail, carrier)),
        };
        let negative = section[first.1] & 128 != 0;
        let base = match base_of(required, negative, second.0) {
            Some(base) => base,
            None => return Outcome::Failed(Scope::Either),
        };
        let prefix = Prefix { required, base };
        if required > self.inserted {
            return self.hold(stream, prefix, second.1);
        }
        if self.holds(stream) {
            return self.hold(stream, prefix, second.1);
        }
        self.decode_body(&section[second.1..], prefix, carrier, out)
    }

    /// Section 2.2.1: holds the section, if the streams it leaves blocked
    /// are within SETTINGS_QPACK_BLOCKED_STREAMS (section 2.1.2).
    fn hold(&mut self, stream: u64, prefix: Prefix, at: usize) -> Outcome {
        let inserted = self.inserted;
        let mut blocked = self.blocked_count(inserted);
        if prefix.required > inserted {
            if !self.blocks(stream, inserted) {
                blocked += 1;
            }
        }
        if blocked > self.blocked_streams {
            return Outcome::Failed(Scope::Connection);
        }
        if self.held_count >= self.held.as_ref().len() {
            return Outcome::Full;
        }
        self.held.as_mut()[self.held_count] = Held {
            stream,
            required: prefix.required,
            base: prefix.base,
        };
        self.held_count += 1;
        Outcome::Blocked {
            required: prefix.required,
            base: prefix.base,
            at,
        }
    }

    /// Whether some held section is on `stream`.
    fn holds(&self, stream: u64) -> bool {
        let mut index = 0;
        while index < self.held_count {
            if self.held.as_ref()[index].stream == stream {
                return true;
            }
            index += 1;
        }
        false
    }

    /// Whether some held section on `stream` needs more than `inserted`.
    fn blocks(&self, stream: u64, inserted: u64) -> bool {
        let mut index = 0;
        while index < self.held_count {
            let row = self.held.as_ref()[index];
            if row.stream == stream {
                if row.required > inserted {
                    return true;
                }
            }
            index += 1;
        }
        false
    }

    /// The number of streams with a held section that needs more than
    /// `inserted` (`Qpack.blockedStreamIds`).
    fn blocked_count(&self, inserted: u64) -> usize {
        let mut count = 0;
        let mut index = 0;
        while index < self.held_count {
            if self.first_blocked(index, inserted) {
                count += 1;
            }
            index += 1;
        }
        count
    }

    /// Whether the held section at `index` needs more than `inserted` and
    /// no earlier one on its stream does.
    fn first_blocked(&self, index: usize, inserted: u64) -> bool {
        let row = self.held.as_ref()[index];
        if row.required <= inserted {
            return false;
        }
        let mut earlier = 0;
        while earlier < index {
            let other = self.held.as_ref()[earlier];
            if other.stream == row.stream {
                if other.required > inserted {
                    return false;
                }
            }
            earlier += 1;
        }
        true
    }

    /// The index of the earliest section held on `stream`, or the number
    /// held.
    fn earliest(&self, stream: u64) -> usize {
        let mut index = 0;
        while index < self.held_count {
            if self.held.as_ref()[index].stream == stream {
                return index;
            }
            index += 1;
        }
        self.held_count
    }

    /// Drops the held section at `index`, keeping the others in order.
    fn drop_held(&mut self, index: usize) {
        let mut at = index;
        while at + 1 < self.held_count {
            let next = self.held.as_ref()[at + 1];
            self.held.as_mut()[at] = next;
            at += 1;
        }
        self.held_count -= 1;
    }

    /// Section 2.2.1 (`Qpack.resumeSection`): once `stream` is unblocked,
    /// decodes its earliest held section, whose representations the caller
    /// kept as `body`. `None` while the stream is blocked or holds nothing.
    pub fn resume<LO: AsRef<[u8]> + AsMut<[u8]>, LL: AsRef<[Line]> + AsMut<[Line]>>(
        &mut self,
        stream: u64,
        body: &[u8],
        out: &mut Lines<LO, LL>,
    ) -> Option<Outcome> {
        out.clear();
        if self.blocks(stream, self.inserted) {
            return None;
        }
        let index = self.earliest(stream);
        if index >= self.held_count {
            return None;
        }
        let held = self.held.as_ref()[index];
        let prefix = Prefix {
            required: held.required,
            base: held.base,
        };
        let outcome = self.decode_body(body, prefix, carrier_of(stream), out);
        if matches!(outcome, Outcome::Decoded { .. }) {
            self.drop_held(index);
        }
        Some(outcome)
    }

    /// Sections 2.2.2.2 and 4.4.2 (`Qpack.DecoderState.onAbandon`): the
    /// stream was reset or abandoned; its held sections are dropped.
    pub fn abandon(&mut self, stream: u64) {
        let mut kept = 0;
        let mut index = 0;
        while index < self.held_count {
            let row = self.held.as_ref()[index];
            if row.stream != stream {
                self.held.as_mut()[kept] = row;
                kept += 1;
            }
            index += 1;
        }
        self.held_count = kept;
    }
}
