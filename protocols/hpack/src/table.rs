//! A dynamic table of name-value entries, oldest evicted first.
//!
//! HPACK (RFC 7541 sections 2.3.2, 4.1, 4.3 and 4.4) and QPACK (RFC 9204
//! sections 3.2.1 and 3.2.2) keep it this way: entries are evicted from the
//! end until the table's size fits, an entry's size being its name and
//! value octets plus 32.
//!
//! The storage is two rings the caller provides, sized by [`layout`] for the
//! largest size the table may ever have: the entries' octets in one, each
//! entry's place and lengths in the other. Nothing is allocated. Inserting
//! copies only the new entry's octets; evicting moves a position.

use crate::hpack::ENTRY_OVERHEAD;

/// The memory a table whose size never exceeds `room` octets needs: `room`
/// octets and `room / 32 + 1` rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The octets of the octet ring.
    pub octets: usize,
    /// The rows of the row ring.
    pub rows: usize,
}

/// The memory a table whose size never exceeds `room` octets needs.
#[must_use]
pub const fn layout(room: usize) -> Layout {
    Layout {
        octets: room,
        rows: room / ENTRY_OVERHEAD + 1,
    }
}

/// Where an entry's octets start in the octet ring, and the lengths of its
/// name and value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    /// The octet ring position of the name's first octet.
    pub start: usize,
    /// The name's length in octets.
    pub name: usize,
    /// The value's length in octets.
    pub value: usize,
}

/// The dynamic table, on the octets `O` and the rows `R` the caller
/// provides.
#[derive(Clone, Debug)]
pub struct Table<O, R> {
    octets: O,
    rows: R,
    /// The row ring position of the oldest entry.
    oldest: usize,
    /// The number of entries.
    count: usize,
    /// The table size: the entries' octets plus 32 for each.
    size: usize,
}

impl<O: AsRef<[u8]> + AsMut<[u8]>, R: AsRef<[Row]> + AsMut<[Row]>> Table<O, R> {
    /// An empty table on `octets` and `rows`, whose size will never exceed
    /// the length of `octets`. `None` unless there are as many rows as
    /// [`layout`] gives for that length.
    #[must_use]
    pub fn new(octets: O, rows: R) -> Option<Self> {
        let room = octets.as_ref().len();
        if rows.as_ref().len() != layout(room).rows {
            return None;
        }
        Some(Self {
            octets,
            rows,
            oldest: 0,
            count: 0,
            size: 0,
        })
    }

    /// The largest size the table may have.
    #[must_use]
    pub fn room(&self) -> usize {
        self.octets.as_ref().len()
    }

    /// The number of entries.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.count
    }

    /// Whether the table has no entries.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The table size (RFC 7541 section 4.1, RFC 9204 section 3.2.1).
    #[must_use]
    pub const fn size(&self) -> usize {
        self.size
    }

    /// The row ring position of the entry `newer` places after the oldest.
    fn slot(&self, newer: usize) -> usize {
        let room = self.rows.as_ref().len() - self.oldest;
        if newer < room {
            self.oldest + newer
        } else {
            newer - room
        }
    }

    /// The `index`th newest entry, 0 the newest, if there is one.
    #[must_use]
    pub fn row(&self, index: usize) -> Option<Row> {
        if index >= self.count {
            return None;
        }
        Some(self.rows.as_ref()[self.slot(self.count - 1 - index)])
    }

    /// The octet ring position `offset` octets after `start`.
    fn wrap(&self, start: usize, offset: usize) -> usize {
        let room = self.octets.as_ref().len() - start;
        if offset < room {
            start + offset
        } else {
            offset - room
        }
    }

    /// The octet ring position after the newest entry: where the next
    /// entry's octets go.
    fn tail(&self) -> usize {
        if self.count == 0 {
            return 0;
        }
        let newest = self.rows.as_ref()[self.slot(self.count - 1)];
        self.wrap(newest.start, newest.name + newest.value)
    }

    /// Drops the oldest entry, if there is one.
    fn evict_oldest(&mut self) {
        if self.count == 0 {
            return;
        }
        let entry = self.rows.as_ref()[self.oldest];
        self.size -= entry.name + entry.value + ENTRY_OVERHEAD;
        self.oldest += 1;
        if self.oldest == self.rows.as_ref().len() {
            self.oldest = 0;
        }
        self.count -= 1;
    }

    /// RFC 7541 sections 4.3 and 4.4, RFC 9204 section 3.2.2: drops the
    /// oldest entries until the size is at most `max`.
    pub fn evict_to(&mut self, max: usize) {
        while self.size > max {
            self.evict_oldest();
        }
    }

    /// Adds the entry whose name is `source[start..start + name]` and whose
    /// value follows it, `value` octets long, as the newest, after evicting
    /// the oldest entries until it fits in `max`. An entry larger than `max`
    /// empties the table and is not added (RFC 7541 section 4.4). `max` is
    /// at most `room`.
    pub fn insert(&mut self, max: usize, source: &[u8], start: usize, name: usize, value: usize) {
        let length = name + value;
        if length > max {
            self.evict_to(0);
            return;
        }
        let left = max - length;
        if left < ENTRY_OVERHEAD {
            self.evict_to(0);
            return;
        }
        self.evict_to(left - ENTRY_OVERHEAD);
        let at = self.tail();
        self.write(at, &source[start..start + length]);
        let slot = self.slot(self.count);
        self.rows.as_mut()[slot] = Row {
            start: at,
            name,
            value,
        };
        self.count += 1;
        self.size += length + ENTRY_OVERHEAD;
    }

    /// Copies `bytes` into the octet ring from position `at`.
    fn write(&mut self, at: usize, bytes: &[u8]) {
        let octets = self.octets.as_mut();
        let room = octets.len() - at;
        let length = bytes.len();
        if length <= room {
            octets[at..at + length].copy_from_slice(bytes);
        } else {
            octets[at..].copy_from_slice(&bytes[..room]);
            octets[..length - room].copy_from_slice(&bytes[room..]);
        }
    }

    /// Copies the ring's octets from position `start` into all of `to`.
    pub fn read(&self, start: usize, to: &mut [u8]) {
        let octets = self.octets.as_ref();
        let room = octets.len() - start;
        let length = to.len();
        if length <= room {
            to.copy_from_slice(&octets[start..start + length]);
        } else {
            to[..room].copy_from_slice(&octets[start..]);
            to[room..].copy_from_slice(&octets[..length - room]);
        }
    }

    /// The octet ring position of `row`'s value.
    #[must_use]
    pub fn value_start(&self, row: Row) -> usize {
        self.wrap(row.start, row.name)
    }
}
