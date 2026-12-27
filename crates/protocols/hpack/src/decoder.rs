//! HPACK field block decoding (RFC 7541 sections 3 to 6; RFC 9113 section
//! 4.3).
//!
//! `Decoder` is the decoding context of one connection, `Hpack.Ctx` in the
//! spec, and `Decoder::decode` decodes one complete field block as
//! `Hpack.Decodes` with `strict` set.
//!
//! The block is read once, front to back. Integers go through the
//! prefix-int reader and Huffman strings through the Huffman decoder, one
//! octet at a time. Decoded fields go into a `Fields` arena the caller
//! allocates once and reuses for every block; nothing is allocated per
//! block.

use crate::hpack::{ENTRY_OVERHEAD, Indexing, static_entry};
use crate::table::{Row, Table};
use alloc::vec;
use alloc::vec::Vec;
use fictionet_codec::parse::Parse;
use fictionet_codec::parse::{Bytewise, Fed};
use fictionet_proto_huffman::huffman::Decode;
use fictionet_proto_prefix_int::prefix_int::Integer;

/// The static table's last index (RFC 7541 Appendix A).
const STATIC_LAST: u64 = 61;

/// Why a field block does not decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// RFC 7541 sections 2.3.3, 4.2, 5.1, 5.2 and 6: the block is not a
    /// valid HPACK block for this context, the decoding error; HTTP/2 makes
    /// it a connection `COMPRESSION_ERROR` (RFC 9113 section 4.3).
    Compression,
    /// The decoded fields exceed the `Fields` budget (`Hpack.Exceeds`).
    TooLarge,
}

/// The largest value and encoded length, in octets with the prefix octet,
/// a decoder accepts for one use of an integer (RFC 7541 sections 5.1 and
/// 7.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    /// The largest value.
    pub value_max: u64,
    /// The most octets.
    pub octets_max: usize,
}

/// A decoder's integer limits, one per use (`Hpack.Limits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The index of an indexed field (section 6.1).
    pub field_index: Bound,
    /// The name index of a literal field (section 6.2).
    pub name_index: Bound,
    /// A string literal's length (section 5.2).
    pub string_length: Bound,
    /// The new maximum of a size update (section 6.3).
    pub max_size: Bound,
}

impl Limits {
    /// The limits every prefix-int reader has by default: any 64-bit value,
    /// in at most 11 octets.
    #[must_use]
    pub const fn wide() -> Self {
        let bound = Bound {
            value_max: u64::MAX,
            octets_max: 11,
        };
        Self {
            field_index: bound,
            name_index: bound,
            string_length: bound,
            max_size: bound,
        }
    }
}

/// One decoded field: where its octets are in the arena, its name and
/// value lengths, and whether it must never be indexed (section 6.2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldRow {
    /// The arena position of the name's first octet; the value follows.
    pub start: usize,
    /// The name's length.
    pub name: usize,
    /// The value's length.
    pub value: usize,
    /// Whether it arrived as a never-indexed literal.
    pub never: bool,
}

/// The fields of the last decoded block, in block order.
#[derive(Clone, Debug)]
pub struct Fields {
    octets: Vec<u8>,
    used: usize,
    rows: Vec<FieldRow>,
    count: usize,
    /// The decoded fields' sizes so far, each its octets plus 32.
    charged: usize,
    /// The most `charged` may reach.
    budget: usize,
}

impl Fields {
    /// Room for fields whose sizes sum to at most `budget`, allocated now.
    #[must_use]
    pub fn with_budget(budget: usize) -> Self {
        Self {
            octets: vec![0; budget],
            used: 0,
            rows: vec![
                FieldRow {
                    start: 0,
                    name: 0,
                    value: 0,
                    never: false,
                };
                budget / ENTRY_OVERHEAD
            ],
            count: 0,
            charged: 0,
            budget,
        }
    }

    /// The number of fields.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.count
    }

    /// Whether there are no fields.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The decoded fields' sizes summed (each its octets plus 32).
    #[must_use]
    pub const fn charged(&self) -> usize {
        self.charged
    }

    /// The `index`th field's row.
    #[must_use]
    pub fn row(&self, index: usize) -> Option<FieldRow> {
        if index >= self.count {
            return None;
        }
        Some(self.rows[index])
    }

    /// The octets of the `index`th field, its name then its value.
    #[must_use]
    pub fn octets(&self, index: usize) -> &[u8] {
        if index >= self.count {
            return &[];
        }
        let row = self.rows[index];
        &self.octets[row.start..row.start + row.name + row.value]
    }

    /// Appends the field `name: value` after the fields held, never indexed
    /// when `never` (RFC 7541 section 6.2.3): the header list an
    /// [`crate::encoder::Encoder`] encodes is built this way.
    ///
    /// # Errors
    ///
    /// `TooLarge` when the field does not fit the budget; the fields held
    /// are then as they were.
    pub fn push_field(
        &mut self,
        name: &[u8],
        value: &[u8],
        never: bool,
    ) -> Result<(), DecodeError> {
        let start = self.end();
        self.used = start;
        match self.extend(name) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match self.extend(value) {
            Ok(()) => {}
            Err(error) => {
                self.used = start;
                return Err(error);
            }
        }
        match self.close(start, name.len(), never) {
            Ok(()) => Ok(()),
            Err(error) => {
                self.used = start;
                Err(error)
            }
        }
    }

    /// Where the octets of the fields held end.
    fn end(&self) -> usize {
        if self.count == 0 {
            return 0;
        }
        let row = self.rows[self.count - 1];
        row.start + row.name + row.value
    }

    const fn clear(&mut self) {
        self.used = 0;
        self.count = 0;
        self.charged = 0;
    }

    /// Appends one octet of the field being written.
    fn push(&mut self, byte: u8) -> Result<(), DecodeError> {
        if self.used >= self.octets.len() {
            return Err(DecodeError::TooLarge);
        }
        self.octets[self.used] = byte;
        self.used += 1;
        Ok(())
    }

    /// Appends octets of the field being written.
    fn extend(&mut self, bytes: &[u8]) -> Result<(), DecodeError> {
        let length = bytes.len();
        if length > self.octets.len() - self.used {
            return Err(DecodeError::TooLarge);
        }
        self.octets[self.used..self.used + length].copy_from_slice(bytes);
        self.used += length;
        Ok(())
    }

    /// Appends `length` octets of the table `ring` from position `start`.
    fn extend_from<O: AsRef<[u8]> + AsMut<[u8]>, R: AsRef<[Row]> + AsMut<[Row]>>(
        &mut self,
        ring: &Table<O, R>,
        start: usize,
        length: usize,
    ) -> Result<(), DecodeError> {
        if length > self.octets.len() - self.used {
            return Err(DecodeError::TooLarge);
        }
        ring.read(start, &mut self.octets[self.used..self.used + length]);
        self.used += length;
        Ok(())
    }

    /// Records the field written since `start`, `name` octets of it the
    /// name, and charges its size against the budget.
    fn close(&mut self, start: usize, name: usize, never: bool) -> Result<(), DecodeError> {
        let octets = self.used - start;
        let room = self.budget - self.charged;
        if room < ENTRY_OVERHEAD {
            return Err(DecodeError::TooLarge);
        }
        if octets > room - ENTRY_OVERHEAD {
            return Err(DecodeError::TooLarge);
        }
        if self.count >= self.rows.len() {
            return Err(DecodeError::TooLarge);
        }
        self.rows[self.count] = FieldRow {
            start,
            name,
            value: octets - name,
            never,
        };
        self.count += 1;
        self.charged += octets + ENTRY_OVERHEAD;
        Ok(())
    }
}

/// An HPACK decoding context (`Hpack.Ctx`).
///
/// It holds the dynamic table, its maximum size, the protocol's limit on
/// it, the smallest limit signalled since the last block when that fell
/// below the maximum, and the integer limits. The table is on the octets
/// `O` and rows `R` the caller provides (`crate::table::layout`).
#[derive(Debug)]
pub struct Decoder<O, R> {
    table: Table<O, R>,
    max_size: usize,
    limit: usize,
    pending_min: Option<usize>,
    limits: Limits,
}

/// Where the decoder is in a block: the next octet, whether a field
/// representation has come, and whether a pending reduction was met.
#[derive(Clone, Copy, Debug)]
struct Cursor {
    at: usize,
    started: bool,
    met: bool,
}

impl<O: AsRef<[u8]> + AsMut<[u8]>, R: AsRef<[Row]> + AsMut<[Row]>> Decoder<O, R> {
    /// An empty context (`Ctx.initial limit`) whose table is on `octets`
    /// and `rows` and so never needs more than `octets.len()` octets, the
    /// room: `limit` and every later limit are at most the room. `None`
    /// when `rows` is not the length `crate::table::layout` gives for the
    /// room, when `limit` is above the room, or when the name index limits
    /// admit no one-octet integer: a literal with a new name carries a zero
    /// index in one octet, which RFC 7541 section 6.2 never subjects to a
    /// limit.
    #[must_use]
    pub fn new(octets: O, rows: R, limit: usize, limits: Limits) -> Option<Self> {
        let Some(ring) = Table::new(octets, rows) else {
            return None;
        };
        if limit > ring.room() {
            return None;
        }
        if limits.name_index.octets_max == 0 {
            return None;
        }
        Some(Self {
            table: ring,
            max_size: limit,
            limit,
            pending_min: None,
            limits,
        })
    }

    /// The dynamic table.
    #[must_use]
    pub const fn table(&self) -> &Table<O, R> {
        &self.table
    }

    /// The table's maximum size, as the last size update set it.
    #[must_use]
    pub const fn max_size(&self) -> usize {
        self.max_size
    }

    /// The protocol's limit on the maximum size.
    #[must_use]
    pub const fn limit(&self) -> usize {
        self.limit
    }

    /// The smallest limit since the last block, when it fell below the
    /// maximum size.
    #[must_use]
    pub const fn pending_min(&self) -> Option<usize> {
        self.pending_min
    }

    /// RFC 7541 section 4.2 and RFC 9113 section 4.3.1 (`Ctx.setLimit`):
    /// the protocol's limit changed. A limit below the maximum size obliges
    /// the next block to start with a size update no larger than the
    /// smallest limit since. A limit above the room the table was made with
    /// is refused and changes nothing.
    pub fn set_limit(&mut self, limit: usize) -> bool {
        if limit > self.table.room() {
            return false;
        }
        if limit < self.max_size {
            self.pending_min = Some(lower(self.pending_min, limit));
        }
        self.limit = limit;
        true
    }

    /// Decodes one complete field block into `out` (`Hpack.Decodes` with
    /// `strict`): size updates only first, a pending reduction met by the
    /// first representation, every index naming an entry, every integer
    /// within the limits, and every Huffman string valid. On success the
    /// context is `endBlock` of the spec's.
    ///
    /// # Errors
    ///
    /// `Compression` when the block does not decode; `TooLarge` when its
    /// fields do not fit `out`. After an error the context is not to be used
    /// again: the connection fails.
    pub fn decode(&mut self, block: &[u8], out: &mut Fields) -> Result<(), DecodeError> {
        out.clear();
        let mut cursor = Cursor {
            at: 0,
            started: false,
            met: unconstrained(self.pending_min),
        };
        while cursor.at < block.len() {
            match self.representation(block, &mut cursor, out) {
                Ok(()) => {}
                Err(error) => return Err(error),
            }
        }
        if !cursor.met {
            return Err(DecodeError::Compression);
        }
        self.pending_min = None;
        Ok(())
    }

    /// One representation (section 6), from `cursor.at`, which is inside
    /// the block.
    fn representation(
        &mut self,
        block: &[u8],
        cursor: &mut Cursor,
        out: &mut Fields,
    ) -> Result<(), DecodeError> {
        let byte = block[cursor.at];
        if byte & 128 != 0 {
            cursor.started = true;
            return self.indexed(block, cursor, out);
        }
        if byte & 64 != 0 {
            cursor.started = true;
            return self.literal(block, cursor, 6, Indexing::Incremental, out);
        }
        if byte & 32 != 0 {
            return self.size_update(block, cursor);
        }
        cursor.started = true;
        if byte & 16 != 0 {
            return self.literal(block, cursor, 4, Indexing::Never, out);
        }
        self.literal(block, cursor, 4, Indexing::Without, out)
    }

    /// Section 6.1: an indexed field.
    fn indexed(
        &self,
        block: &[u8],
        cursor: &mut Cursor,
        out: &mut Fields,
    ) -> Result<(), DecodeError> {
        let found = read_integer(block, cursor.at, 7, self.limits.field_index)?;
        cursor.at = found.1;
        let start = out.used;
        match self.put_indexed(found.0, true, out) {
            Ok(name) => out.close(start, name, false),
            Err(error) => Err(error),
        }
    }

    /// Sections 4.2 and 6.3: a maximum size update. Above the limit, or
    /// after a field representation, it is a decoding error.
    fn size_update(&mut self, block: &[u8], cursor: &mut Cursor) -> Result<(), DecodeError> {
        if cursor.started {
            return Err(DecodeError::Compression);
        }
        let first = cursor.at == 0;
        let found = read_integer(block, cursor.at, 5, self.limits.max_size)?;
        cursor.at = found.1;
        if found.0 > self.limit as u64 {
            return Err(DecodeError::Compression);
        }
        let size = found.0 as usize;
        if first {
            cursor.met = meets(self.pending_min, size);
        }
        self.max_size = size;
        self.table.evict_to(size);
        Ok(())
    }

    /// Section 6.2: a literal field. The name is resolved against the table
    /// as it is before the insertion's evictions (section 4.4).
    fn literal(
        &mut self,
        block: &[u8],
        cursor: &mut Cursor,
        prefix: u8,
        indexing: Indexing,
        out: &mut Fields,
    ) -> Result<(), DecodeError> {
        let found = read_integer(block, cursor.at, prefix, self.limits.name_index)?;
        let start = out.used;
        let named = self.name(block, found.0, found.1, out)?;
        let name = named.0;
        let end = read_string(block, named.1, self.limits.string_length, out)?;
        cursor.at = end;
        match out.close(start, name, matches!(indexing, Indexing::Never)) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        if matches!(indexing, Indexing::Incremental) {
            let value = out.used - start - name;
            self.table
                .insert(self.max_size, &out.octets, start, name, value);
        }
        Ok(())
    }

    /// A literal's name: the string at `at` when `index` is 0, else the
    /// name of the entry at `index`. Gives the name's length and where the
    /// value starts.
    fn name(
        &self,
        block: &[u8],
        index: u64,
        at: usize,
        out: &mut Fields,
    ) -> Result<(usize, usize), DecodeError> {
        if index == 0 {
            let start = out.used;
            return match read_string(block, at, self.limits.string_length, out) {
                Ok(end) => Ok((out.used - start, end)),
                Err(error) => Err(error),
            };
        }
        match self.put_indexed(index, false, out) {
            Ok(name) => Ok((name, at)),
            Err(error) => Err(error),
        }
    }

    /// Section 2.3.3 (`lookup`): writes the name of the entry at `index`,
    /// and its value too when `whole`, and gives the name's length. An
    /// index naming nothing is a decoding error.
    fn put_indexed(&self, index: u64, whole: bool, out: &mut Fields) -> Result<usize, DecodeError> {
        if index <= STATIC_LAST {
            return put_static(index, whole, out);
        }
        let newer = index - STATIC_LAST - 1;
        if newer >= self.table.len() as u64 {
            return Err(DecodeError::Compression);
        }
        let Some(row) = self.table.row(newer as usize) else {
            return Err(DecodeError::Compression);
        };
        match out.extend_from(&self.table, row.start, row.name) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        if whole {
            let value = self.table.value_start(row);
            match out.extend_from(&self.table, value, row.value) {
                Ok(()) => {}
                Err(error) => return Err(error),
            }
        }
        Ok(row.name)
    }
}

/// The smaller of a pending minimum and a new limit.
const fn lower(pending: Option<usize>, limit: usize) -> usize {
    match pending {
        Some(least) => {
            if limit < least {
                limit
            } else {
                least
            }
        }
        None => limit,
    }
}

/// Whether no reduction is pending.
const fn unconstrained(pending: Option<usize>) -> bool {
    pending.is_none()
}

/// Whether a first size update of `size` meets the pending reduction; with
/// none pending, every one does.
const fn meets(pending: Option<usize>, size: usize) -> bool {
    match pending {
        Some(least) => size <= least,
        None => true,
    }
}

/// Writes a static table entry's name, and its value when `whole`, and
/// gives the name's length. Index 0 names nothing.
fn put_static(index: u64, whole: bool, out: &mut Fields) -> Result<usize, DecodeError> {
    let Some(entry) = static_entry(index) else {
        return Err(DecodeError::Compression);
    };
    match out.extend(entry.0) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    if whole {
        match out.extend(entry.1) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(entry.0.len())
}

/// Section 5.1: the integer with a `prefix`-bit prefix at `at`, read by the
/// prefix-int reader under `bound`, and the position after it. One that
/// exceeds the bound, or that the block ends inside, is a decoding error.
fn read_integer(
    block: &[u8],
    at: usize,
    prefix: u8,
    bound: Bound,
) -> Result<(u64, usize), DecodeError> {
    let mut reader = Integer::with_limits(prefix, bound.value_max, bound.octets_max);
    let mut position = at;
    while position < block.len() {
        if reader.full() {
            break;
        }
        reader.byte(block[position]);
        position += 1;
    }
    match reader.next() {
        Some(Ok(Fed::Last(value))) => Ok((value, position)),
        _ => Err(DecodeError::Compression),
    }
}

/// Section 5.2: the string literal at `at`, its octets written to `out`
/// (Huffman-decoded when its flag is set), and the position after it.
fn read_string(
    block: &[u8],
    at: usize,
    bound: Bound,
    out: &mut Fields,
) -> Result<usize, DecodeError> {
    if at >= block.len() {
        return Err(DecodeError::Compression);
    }
    let coded = block[at] & 128 != 0;
    let found = read_integer(block, at, 7, bound)?;
    let start = found.1;
    if found.0 > (block.len() - start) as u64 {
        return Err(DecodeError::Compression);
    }
    let end = start + found.0 as usize;
    let written = if coded {
        put_huffman(block, start, end, out)
    } else {
        out.extend(&block[start..end])
    };
    match written {
        Ok(()) => Ok(end),
        Err(error) => Err(error),
    }
}

/// Section 5.2 and Appendix B: Huffman-coded data, decoded into `out`, its
/// padding checked at the end.
fn put_huffman(
    block: &[u8],
    start: usize,
    end: usize,
    out: &mut Fields,
) -> Result<(), DecodeError> {
    let mut decode = Decode::new();
    let mut at = start;
    while at < end {
        decode.byte(block[at]);
        match drain(&mut decode, out) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        at += 1;
    }
    match decode.end() {
        Ok(()) => Ok(()),
        Err(_) => Err(DecodeError::Compression),
    }
}

/// Moves the symbols the Huffman decoder holds into `out`; EOS in the data
/// is a decoding error.
fn drain(decode: &mut Decode, out: &mut Fields) -> Result<(), DecodeError> {
    loop {
        match decode.symbol() {
            Some(Ok(symbol)) => match out.push(symbol) {
                Ok(()) => {}
                Err(error) => return Err(error),
            },
            Some(Err(_)) => return Err(DecodeError::Compression),
            None => return Ok(()),
        }
    }
}
