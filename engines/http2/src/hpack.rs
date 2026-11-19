//! The HPACK decoding context of one connection (RFC 7541; RFC 9113
//! section 4.3), written from `Http2EngineSpec/Hpack.lean`: `Table` is the
//! spec's `Hpack.Ctx` and `Table::decode` is `Hpack.Decodes` with `strict`
//! set, computed.
//!
//! The dynamic table is core's weighted FIFO (`Admission.keepNewest` with
//! the entry size as the weight, `Hpack.evictTo_eq_keepNewest`): entries in
//! a ring, their octets in a second ring, both allocated at setup and sized
//! from the largest table size the connection will ever allow. Inserting
//! and evicting copy only the inserted entry's octets.
//!
//! Decoded fields go into a `Fields` arena the caller allocates once and
//! reuses for every block.

use alloc::vec::Vec;
use fictionet_codec::Parse;
use fictionet_codec::parse::{Bytewise, rest};
use fictionet_core::Source;
use fictionet_proto_hpack::hpack::{ENTRY_OVERHEAD, static_entry};
use fictionet_proto_hpack::hpack::{Indexing, Literal, Name, Representation, Representations};
use fictionet_proto_huffman::huffman::Decode;

/// The static table's last index (RFC 7541 Appendix A).
const STATIC_LAST: u64 = 61;

/// One dynamic table entry: where its octets start in the octet ring, and
/// the lengths of its name and value.
#[derive(Clone, Copy)]
struct Entry {
    start: usize,
    name: usize,
    value: usize,
}

/// Why a field block does not decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// RFC 7541 sections 2.3.3, 4.2, 5.2 and 6: the block is not a valid
    /// HPACK block for this context; HTTP/2 makes it a connection
    /// COMPRESSION_ERROR (RFC 9113 section 4.3).
    Compression,
    /// The decoded fields exceed the decoder's budget (`Hpack.Exceeds`).
    TooLarge,
}

/// An HPACK context (`Hpack.Ctx`): the dynamic table, newest last, its
/// maximum size, the protocol's limit, and the smallest limit signalled
/// since the last block when it fell below the maximum.
pub struct Table {
    octets: Vec<u8>,
    entries: Vec<Entry>,
    /// The ring position of the oldest entry.
    oldest: usize,
    count: usize,
    /// `tableSize`: the entries' sizes, each its octets plus 32.
    size: usize,
    max_size: usize,
    limit: usize,
    pending_min: Option<usize>,
}

/// One decoded field: where its octets are in the arena, its name and
/// value lengths, and whether it must never be indexed (RFC 7541 6.2.3).
#[derive(Clone, Copy)]
pub struct FieldRow {
    pub start: usize,
    pub name: usize,
    pub value: usize,
    pub never: bool,
}

/// The fields of the last decoded block, in block order.
pub struct Fields {
    octets: Vec<u8>,
    used: usize,
    rows: Vec<FieldRow>,
    count: usize,
    /// The sum of the decoded fields' sizes (name, value and 32 each), and
    /// the most it may reach.
    charged: usize,
    budget: usize,
}

impl Fields {
    /// Room for fields whose sizes sum to at most `budget`, allocated now.
    pub fn with_budget(budget: usize) -> Fields {
        let mut octets = Vec::with_capacity(budget);
        while octets.len() < budget {
            octets.push(0);
        }
        let rows_room = budget / ENTRY_OVERHEAD;
        let mut rows = Vec::with_capacity(rows_room);
        while rows.len() < rows_room {
            rows.push(FieldRow {
                start: 0,
                name: 0,
                value: 0,
                never: false,
            });
        }
        Fields {
            octets,
            used: 0,
            rows,
            count: 0,
            charged: 0,
            budget,
        }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    /// The `index`th field's row.
    pub fn row(&self, index: usize) -> Option<FieldRow> {
        if index < self.count {
            Some(self.rows[index])
        } else {
            None
        }
    }

    /// The octets of the `index`th field's name, then its value.
    pub fn field(&self, index: usize) -> (&[u8], &[u8]) {
        if index >= self.count {
            return (&[], &[]);
        }
        let row = self.rows[index];
        let middle = row.start + row.name;
        (
            &self.octets[row.start..middle],
            &self.octets[middle..middle + row.value],
        )
    }

    fn clear(&mut self) {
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

    /// Records the field written since `start`, `name` octets of it the
    /// name, and charges its size against the budget.
    fn close(&mut self, start: usize, name: usize, never: bool) -> Result<(), DecodeError> {
        let value = self.used - start - name;
        let size = name + value + ENTRY_OVERHEAD;
        if size > self.budget - self.charged {
            return Err(DecodeError::TooLarge);
        }
        if self.count >= self.rows.len() {
            return Err(DecodeError::TooLarge);
        }
        self.rows[self.count] = FieldRow {
            start,
            name,
            value,
            never,
        };
        self.count += 1;
        self.charged += size;
        Ok(())
    }
}

impl Table {
    /// An empty context (`Ctx.initial limit`) whose table never needs
    /// more than `room` octets: `limit` and every later limit are at most
    /// `room`. `None` when `limit` is above `room`.
    pub fn new(room: usize, limit: usize) -> Option<Table> {
        if limit > room {
            return None;
        }
        let mut octets = Vec::with_capacity(room);
        while octets.len() < room {
            octets.push(0);
        }
        let slots = room / ENTRY_OVERHEAD + 1;
        let mut entries = Vec::with_capacity(slots);
        while entries.len() < slots {
            entries.push(Entry {
                start: 0,
                name: 0,
                value: 0,
            });
        }
        Some(Table {
            octets,
            entries,
            oldest: 0,
            count: 0,
            size: 0,
            max_size: limit,
            limit,
            pending_min: None,
        })
    }

    /// The number of dynamic table entries.
    pub fn len(&self) -> usize {
        self.count
    }

    /// `tableSize` of the dynamic table.
    pub fn size(&self) -> usize {
        self.size
    }

    pub fn max_size(&self) -> usize {
        self.max_size
    }

    pub fn limit(&self) -> usize {
        self.limit
    }

    pub fn pending_min(&self) -> Option<usize> {
        self.pending_min
    }

    /// The ring position of the entry `newer` places after the oldest.
    fn slot(&self, newer: usize) -> usize {
        let room = self.entries.len() - self.oldest;
        if newer < room {
            self.oldest + newer
        } else {
            newer - room
        }
    }

    /// The `index`th newest entry (0 is the newest; RFC 7541 2.3.3).
    fn entry(&self, index: usize) -> Entry {
        self.entries[self.slot(self.count - 1 - index)]
    }

    /// The octet ring position `offset` octets after `start`.
    fn wrap(&self, start: usize, offset: usize) -> usize {
        let room = self.octets.len() - start;
        if offset < room {
            start + offset
        } else {
            offset - room
        }
    }

    /// Where the next entry's octets go.
    fn tail(&self) -> usize {
        if self.count == 0 {
            return 0;
        }
        let newest = self.entries[self.slot(self.count - 1)];
        self.wrap(newest.start, newest.name + newest.value)
    }

    /// Drops the oldest entry.
    fn evict_oldest(&mut self) {
        let entry = self.entries[self.oldest];
        self.size -= entry.name + entry.value + ENTRY_OVERHEAD;
        self.oldest += 1;
        if self.oldest == self.entries.len() {
            self.oldest = 0;
        }
        self.count -= 1;
    }

    /// RFC 7541 sections 4.3 and 4.4 (`evictTo`): drop the oldest entries
    /// until the table size is at most `max`.
    fn evict_to(&mut self, max: usize) {
        while self.size > max {
            self.evict_oldest();
        }
    }

    /// RFC 7541 section 4.4 (`insertEntry`): adds the field whose octets
    /// are `source[start..start + name + value]`. An entry larger than the
    /// maximum empties the table and is not added.
    fn insert(&mut self, source: &[u8], start: usize, name: usize, value: usize) {
        let size = name + value + ENTRY_OVERHEAD;
        if size > self.max_size {
            self.evict_to(0);
            return;
        }
        self.evict_to(self.max_size - size);
        let at = self.tail();
        let length = name + value;
        let room = self.octets.len() - at;
        if length <= room {
            self.octets[at..at + length].copy_from_slice(&source[start..start + length]);
        } else {
            self.octets[at..].copy_from_slice(&source[start..start + room]);
            self.octets[..length - room].copy_from_slice(&source[start + room..start + length]);
        }
        let slot = self.slot(self.count);
        self.entries[slot] = Entry {
            start: at,
            name,
            value,
        };
        self.count += 1;
        self.size += size;
    }

    /// RFC 7541 section 4.2 and RFC 9113 section 4.3.1 (`Ctx.setLimit`):
    /// the protocol's limit changed. A limit below the maximum size obliges
    /// the next block to start with a size update no larger than the
    /// smallest limit since. A limit above the room the table was made
    /// with is refused and changes nothing: every maximum size the peer may
    /// then choose must fit the storage `new` allocated (section 4.2).
    pub fn set_limit(&mut self, limit: usize) -> bool {
        if limit > self.octets.len() {
            return false;
        }
        if limit < self.max_size {
            self.pending_min = match self.pending_min {
                Some(least) => {
                    if limit < least {
                        Some(limit)
                    } else {
                        Some(least)
                    }
                }
                None => Some(limit),
            };
        }
        self.limit = limit;
        true
    }

    /// Copies `length` octets of the octet ring from `start` into `out`.
    fn copy_out(&self, start: usize, length: usize, out: &mut Fields) -> Result<(), DecodeError> {
        let room = self.octets.len() - start;
        if length <= room {
            return out.extend(&self.octets[start..start + length]);
        }
        match out.extend(&self.octets[start..]) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        out.extend(&self.octets[..length - room])
    }

    /// RFC 7541 section 2.3.3 (`lookup`): writes the name of the field at
    /// `index`, and its value too when `whole`. An index naming nothing is
    /// a decoding error.
    fn put_indexed(&self, index: u64, whole: bool, out: &mut Fields) -> Result<usize, DecodeError> {
        if index == 0 {
            return Err(DecodeError::Compression);
        }
        if index <= STATIC_LAST {
            return put_static(index, whole, out);
        }
        let newer = index - STATIC_LAST - 1;
        if newer >= self.count as u64 {
            return Err(DecodeError::Compression);
        }
        let entry = self.entry(newer as usize);
        match self.copy_out(entry.start, entry.name, out) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        if whole {
            let value = self.wrap(entry.start, entry.name);
            match self.copy_out(value, entry.value, out) {
                Ok(()) => {}
                Err(error) => return Err(error),
            }
        }
        Ok(entry.name)
    }

    /// RFC 7541 section 3.2 (`step`): one representation of a block. `first`
    /// says it opens the block; `met` records whether a pending reduction
    /// was signalled (`PendingMet`).
    fn apply(
        &mut self,
        representation: Representation,
        block: &[u8],
        out: &mut Fields,
        first: bool,
        met: &mut bool,
    ) -> Result<(), DecodeError> {
        match representation {
            Representation::Indexed(index) => {
                let start = out.used;
                match self.put_indexed(index, true, out) {
                    Ok(name) => out.close(start, name, false),
                    Err(error) => Err(error),
                }
            }
            Representation::SizeUpdate(size) => self.size_update(size, first, met),
            Representation::Literal {
                name,
                value,
                indexing,
            } => self.literal(name, value, indexing, block, out),
            Representation::End => Ok(()),
        }
    }

    /// RFC 7541 sections 4.2 and 6.3: a maximum size update. Above the
    /// limit it is a decoding error.
    fn size_update(&mut self, size: u64, first: bool, met: &mut bool) -> Result<(), DecodeError> {
        if size > self.limit as u64 {
            return Err(DecodeError::Compression);
        }
        let size = size as usize;
        if first {
            match self.pending_min {
                Some(least) => {
                    if size <= least {
                        *met = true;
                    }
                }
                None => {}
            }
        }
        self.max_size = size;
        self.evict_to(size);
        Ok(())
    }

    /// RFC 7541 section 6.2: a literal field. The name is resolved against
    /// the table as it is before the insertion's evictions (section 4.4).
    fn literal(
        &mut self,
        name: Name,
        value: Literal,
        indexing: Indexing,
        block: &[u8],
        out: &mut Fields,
    ) -> Result<(), DecodeError> {
        let start = out.used;
        let named = match name {
            Name::Index(index) => self.put_indexed(index, false, out),
            Name::Literal(literal) => put_literal(literal, block, out),
        };
        let name_length = match named {
            Ok(length) => length,
            Err(error) => return Err(error),
        };
        match put_literal(value, block, out) {
            Ok(_) => {}
            Err(error) => return Err(error),
        }
        let never = match indexing {
            Indexing::Never => true,
            _ => false,
        };
        match out.close(start, name_length, never) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match indexing {
            Indexing::Incremental => {
                let value_length = out.used - start - name_length;
                self.insert(&out.octets, start, name_length, value_length);
            }
            _ => {}
        }
        Ok(())
    }

    /// Decodes one complete field block into `out` (`Hpack.Decodes` with
    /// `strict`): size updates only first, a pending reduction signalled by
    /// the first representation, every index naming an entry, and every
    /// Huffman string valid. On success the context is `endBlock`. On an
    /// error the context is not to be used again: the connection fails.
    pub fn decode(&mut self, block: &[u8], out: &mut Fields) -> Result<(), DecodeError> {
        out.clear();
        let mut parser = Representations::new();
        let mut met = self.pending_min.is_none();
        let mut first = true;
        let mut at = 0;
        while at < block.len() {
            parser.byte(block[at]);
            at += 1;
            at += parser.run(rest(block, at));
            match self.take(&mut parser, block, out, first, &mut met) {
                Ok(taken) => {
                    if taken {
                        first = false;
                    }
                }
                Err(error) => return Err(error),
            }
        }
        match parser.end() {
            Ok(()) => {}
            Err(_) => return Err(DecodeError::Compression),
        }
        if !met {
            return Err(DecodeError::Compression);
        }
        self.pending_min = None;
        Ok(())
    }

    /// Applies the representation the parser has finished, if any; true
    /// when there was one.
    fn take(
        &mut self,
        parser: &mut Representations,
        block: &[u8],
        out: &mut Fields,
        first: bool,
        met: &mut bool,
    ) -> Result<bool, DecodeError> {
        match parser.next() {
            None => Ok(false),
            Some(Err(_)) => Err(DecodeError::Compression),
            Some(Ok(fed)) => match self.apply(fed.found(), block, out, first, met) {
                Ok(()) => Ok(true),
                Err(error) => Err(error),
            },
        }
    }
}

/// Writes a static table field's name, and its value when `whole`.
fn put_static(index: u64, whole: bool, out: &mut Fields) -> Result<usize, DecodeError> {
    match static_entry(index) {
        Some((name, value)) => {
            match out.extend(name) {
                Ok(()) => {}
                Err(error) => return Err(error),
            }
            if whole {
                match out.extend(value) {
                    Ok(()) => {}
                    Err(error) => return Err(error),
                }
            }
            Ok(name.len())
        }
        None => Err(DecodeError::Compression),
    }
}

/// RFC 7541 section 5.2: writes a string literal of `block`, decoding
/// Huffman text, and gives its decoded length.
fn put_literal(literal: Literal, block: &[u8], out: &mut Fields) -> Result<usize, DecodeError> {
    let start = literal.value.start;
    let end = literal.value.end;
    if (end < start) | (end > block.len()) {
        return Err(DecodeError::Compression);
    }
    let before = out.used;
    if literal.huffman {
        match put_huffman(&block[start..end], out) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
    } else {
        match out.extend(&block[start..end]) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(out.used - before)
}

/// RFC 7541 section 5.2: Huffman text, its padding checked at the end.
fn put_huffman(coded: &[u8], out: &mut Fields) -> Result<(), DecodeError> {
    let mut decode = Decode::new();
    let mut at = 0;
    while at < coded.len() {
        decode.byte(coded[at]);
        match take_symbols(&mut decode, out) {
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

/// Moves the symbols the Huffman decoder holds (at most two) into `out`.
fn take_symbols(decode: &mut Decode, out: &mut Fields) -> Result<(), DecodeError> {
    let mut taken = 0;
    while taken < 2 {
        match decode.next() {
            Some(Ok(symbol)) => match out.push(symbol) {
                Ok(()) => {}
                Err(error) => return Err(error),
            },
            Some(Err(_)) => return Err(DecodeError::Compression),
            None => return Ok(()),
        }
        taken += 1;
    }
    Ok(())
}
