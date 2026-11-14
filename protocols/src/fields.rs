//! Header fields held in one block of bytes.
//!
//! A decoder writes each field it keeps straight into the block, once:
//! HPACK decodes a literal, Huffman coded or raw, into the place it keeps
//! it, and copies a table entry there. Reading the fields walks the block;
//! nothing else is allocated per field or per head.
//!
//! The block is room its holder gives. [`Fields`] writes into any
//! [`Storage`]: [`Fixed`](crate::codec::Fixed) room, such as the bytes of
//! a block a layer took from its proc, or a vector that grows. [`Records`] reads
//! the written bytes back, wherever they are kept.
//!
//! ```
//! use fictionet_protocols::codec::Fixed;
//! use fictionet_protocols::fields::{Fields, Records};
//! let mut fields = Fields::new();
//! assert!(fields.push(b":method", b"GET"));
//! assert!(fields.push(b"accept", b"*/*"));
//! assert_eq!(fields.get(b"accept"), Some(&b"*/*"[..]));
//! assert_eq!(fields.iter().count(), 2);
//!
//! // The same fields written into fixed room, and read from its bytes.
//! let mut room = [0; 64];
//! let mut fixed = Fields::in_room(Fixed::new(&mut room));
//! assert!(fixed.push(b":method", b"GET"));
//! let written = fixed.written();
//! assert_eq!(Records::new(&room[..written]).get(b":method"), Some(&b"GET"[..]));
//! ```

use crate::codec::Storage;

/// The bytes a field takes in a block besides its name and value: the
/// lengths of the two.
pub const RECORD: usize = 8;

/// The least room a block grows to, so a few short fields written one at
/// a time do not each grow it.
const FIRST_ROOM: usize = 256;

/// The bit of a record's name length that marks the field sensitive.
const SENSITIVE: u32 = 1 << 31;
/// The bits of a record's lengths that hold them.
const LENGTH: u32 = SENSITIVE - 1;

/// Header fields, in order, in one block of bytes kept in `S`: for each
/// field its name's length, its value's length, its name and its value.
///
/// A field is written only into room the storage has or grows to. Fixed
/// room never grows, so a field past its end is left out and counted
/// ([`refused`](Self::refused)), and so is a field past the writer's
/// limits ([`over`](Self::over)). A decoder goes on past a field it left
/// out, so its own state, such as an HPACK table, stays in step.
#[derive(Clone, Default)]
#[cfg_attr(feature = "explore", derive(Hash))]
pub struct Fields<S = Vec<u8>> {
    /// The records, from the start, and room after them.
    room: S,
    /// The bytes of `room` the records take.
    written: usize,
    count: usize,
    /// Name and value bytes kept.
    octets: usize,
    /// Fields left out for the writer's limits.
    over: usize,
    /// Fields left out for want of room.
    refused: usize,
}

impl Fields {
    /// No fields, in a vector that grows as they are written.
    pub fn new() -> Fields {
        Fields::default()
    }

    /// `fields`, in order, in a vector of exactly their size. Panics past
    /// what a record can hold.
    pub fn of<N, V, I>(fields: I) -> Fields
    where
        N: AsRef<[u8]>,
        V: AsRef<[u8]>,
        I: IntoIterator<Item = (N, V)>,
        I::IntoIter: Clone,
    {
        let fields = fields.into_iter();
        let size: usize = fields
            .clone()
            .map(|(name, value)| {
                record_size(name.as_ref().len(), value.as_ref().len())
                    .expect("a field within a record's lengths")
            })
            .sum();
        let mut made = Fields::in_room(vec![0; size]);
        for (name, value) in fields {
            assert!(made.push(name.as_ref(), value.as_ref()));
        }
        made
    }
}

impl<S: Storage> Fields<S> {
    /// No fields, to be written from the start of `room`. What `room`
    /// held is written over.
    pub fn in_room(room: S) -> Fields<S> {
        Fields {
            room,
            written: 0,
            count: 0,
            octets: 0,
            over: 0,
            refused: 0,
        }
    }

    /// The storage, and how many of its bytes the records take.
    pub fn into_room(self) -> (S, usize) {
        (self.room, self.written)
    }

    /// The bytes the records take, from the start of the storage.
    pub fn written(&self) -> usize {
        self.written
    }

    /// The written records, to read.
    pub fn records(&self) -> Records<'_> {
        Records {
            bytes: &self.room.bytes()[..self.written],
        }
    }

    /// How many fields are kept.
    pub fn len(&self) -> usize {
        self.count
    }

    /// Whether no field is kept.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The name and value bytes kept.
    pub fn octets(&self) -> usize {
        self.octets
    }

    /// Fields left out because they were past the writer's limits.
    pub fn over(&self) -> usize {
        self.over
    }

    /// Fields left out because the storage had no room for them.
    pub fn refused(&self) -> usize {
        self.refused
    }

    /// Fields left out, for either reason.
    pub fn left_out(&self) -> usize {
        self.over.saturating_add(self.refused)
    }

    /// The fields, as names and values, in order.
    pub fn iter(&self) -> Iter<'_> {
        Iter {
            rest: &self.room.bytes()[..self.written],
            left: self.count,
        }
    }

    /// The fields in order, each with whether it is sensitive.
    pub fn iter_marked(&self) -> impl Iterator<Item = (&[u8], &[u8], bool)> + '_ {
        let records = self.records();
        records.iter_marked()
    }

    /// The value of the first field named exactly `name`.
    pub fn get(&self, name: &[u8]) -> Option<&[u8]> {
        self.iter().find(|(n, _)| *n == name).map(|(_, v)| v)
    }

    /// The value of the first field named `name`, ignoring ASCII case.
    pub fn field(&self, name: &[u8]) -> Option<&[u8]> {
        self.iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v)
    }

    /// Counts a field the writer left out: past its limits when `over`,
    /// or for want of room.
    pub fn leave_out(&mut self, over: bool) {
        if over {
            self.over = self.over.saturating_add(1);
        } else {
            self.refused = self.refused.saturating_add(1);
        }
    }

    /// Writes a field, copying `name` and `value`. Returns whether it was
    /// kept; one the storage had no room for is counted as
    /// [`refused`](Self::refused).
    pub fn push(&mut self, name: &[u8], value: &[u8]) -> bool {
        let most = name.len().saturating_add(value.len());
        let written = self.write(most, false, |room| {
            let (n, rest) = room.split_at_mut(name.len());
            n.copy_from_slice(name);
            rest[..value.len()].copy_from_slice(value);
            Ok::<_, core::convert::Infallible>((name.len(), value.len()))
        });
        matches!(written, Ok(true))
    }

    /// Writes a field that `write` puts in place: given room for at most
    /// `most` bytes, it writes the name from the start, the value right
    /// after it, and returns their lengths. When the storage has no room
    /// and grows to none, `write` is not called, the field is counted as
    /// [`refused`](Self::refused), and this returns `Ok(false)`. An error
    /// from `write` leaves the fields as they were. A `sensitive` field is
    /// one its sender asked never to be compressed into a table, which a
    /// forwarder keeps so ([`iter_marked`](Self::iter_marked)). Names and
    /// values are each at most 2^31 - 1 bytes.
    pub fn write<E>(
        &mut self,
        most: usize,
        sensitive: bool,
        write: impl FnOnce(&mut [u8]) -> Result<(usize, usize), E>,
    ) -> Result<bool, E> {
        let need = most
            .checked_add(RECORD)
            .filter(|_| most <= LENGTH as usize)
            .and_then(|need| self.written.checked_add(need));
        let Some(end) = need.filter(|end| self.room_to(*end)) else {
            self.leave_out(false);
            return Ok(false);
        };
        let room = &mut self.room.bytes_mut()[self.written..end];
        let (lengths, rest) = room.split_at_mut(RECORD);
        let (name, value) = write(rest)?;
        assert!(
            name.saturating_add(value) <= most,
            "a field writer wrote past its room"
        );
        let mark = if sensitive { SENSITIVE } else { 0 };
        lengths[..4].copy_from_slice(&(name as u32 | mark).to_le_bytes());
        lengths[4..].copy_from_slice(&(value as u32).to_le_bytes());
        self.written += RECORD + name + value;
        self.count += 1;
        self.octets += name + value;
        Ok(true)
    }

    /// Makes sure the storage holds `end` initialized bytes, growing it
    /// when it is short and can grow. `false`, changing nothing the
    /// records need, when it cannot.
    fn room_to(&mut self, end: usize) -> bool {
        if end <= self.room.bytes().len() {
            return true;
        }
        // Doubling, so a block written a field at a time grows a few times.
        let most = end.max(self.written.saturating_mul(2)).max(FIRST_ROOM);
        if !self.room.grow_within(end..=most) {
            return false;
        }
        let grown = self.room.capacity().min(most);
        self.room.resize_within(grown)
    }
}

/// The bytes a field of these lengths takes in a block, record and all.
/// `None` past what a record can hold.
pub fn record_size(name: usize, value: usize) -> Option<usize> {
    let octets = name.checked_add(value)?;
    (name <= LENGTH as usize && value <= LENGTH as usize)
        .then_some(octets)?
        .checked_add(RECORD)
}

impl<S: Storage, T: Storage> PartialEq<Fields<T>> for Fields<S> {
    /// The same fields in the same order, and as many left out for each
    /// reason, wherever the bytes are.
    fn eq(&self, other: &Fields<T>) -> bool {
        self.over == other.over
            && self.refused == other.refused
            && self.count == other.count
            && self.iter().eq(other.iter())
    }
}

impl<S: Storage> Eq for Fields<S> {}

impl<S: Storage> std::fmt::Debug for Fields<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut list = f.debug_list();
        for (name, value) in self.iter() {
            list.entry(&(
                String::from_utf8_lossy(name),
                String::from_utf8_lossy(value),
            ));
        }
        list.finish()?;
        if self.left_out() > 0 {
            write!(f, " and {} left out", self.left_out())?;
        }
        Ok(())
    }
}

impl<'a, S: Storage> IntoIterator for &'a Fields<S> {
    type Item = (&'a [u8], &'a [u8]);
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

/// The records of a field block, read from its written bytes: what
/// [`Fields::written`] counts, wherever its holder keeps them.
#[derive(Clone, Copy, Debug)]
pub struct Records<'a> {
    bytes: &'a [u8],
}

impl<'a> Records<'a> {
    /// The records in `bytes`, which a [`Fields`] wrote. Bytes that end
    /// inside a record read as the records before it.
    pub fn new(bytes: &'a [u8]) -> Records<'a> {
        Records { bytes }
    }

    /// The fields, as names and values, in order.
    pub fn iter(&self) -> impl Iterator<Item = (&'a [u8], &'a [u8])> + use<'a> {
        self.iter_marked().map(|(name, value, _)| (name, value))
    }

    /// The fields in order, each with whether it is sensitive.
    pub fn iter_marked(&self) -> impl Iterator<Item = (&'a [u8], &'a [u8], bool)> + use<'a> {
        let mut rest = self.bytes;
        core::iter::from_fn(move || {
            let ((name, value), sensitive, after) = record(rest)?;
            rest = after;
            Some((name, value, sensitive))
        })
    }

    /// The value of the first field named exactly `name`.
    pub fn get(&self, name: &[u8]) -> Option<&'a [u8]> {
        self.iter().find(|(n, _)| *n == name).map(|(_, v)| v)
    }

    /// The value of the first field named `name`, ignoring ASCII case.
    pub fn field(&self, name: &[u8]) -> Option<&'a [u8]> {
        self.iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v)
    }
}

/// The fields of a [`Fields`] block, as names and values, in order.
#[derive(Clone)]
pub struct Iter<'a> {
    rest: &'a [u8],
    /// The records not yet read.
    left: usize,
}

impl<'a> Iterator for Iter<'a> {
    type Item = (&'a [u8], &'a [u8]);

    fn next(&mut self) -> Option<(&'a [u8], &'a [u8])> {
        let (field, _, rest) = record(self.rest)?;
        self.rest = rest;
        self.left -= 1;
        Some(field)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl ExactSizeIterator for Iter<'_> {}

/// The first record of `bytes`, as its field and whether it is sensitive,
/// and the bytes after it. `None` when `bytes` hold no whole record.
#[allow(clippy::type_complexity)]
fn record(bytes: &[u8]) -> Option<((&[u8], &[u8]), bool, &[u8])> {
    let (lengths, rest) = bytes.split_first_chunk::<RECORD>()?;
    let [n0, n1, n2, n3, v0, v1, v2, v3] = *lengths;
    let name = u32::from_le_bytes([n0, n1, n2, n3]);
    let value = u32::from_le_bytes([v0, v1, v2, v3]) as usize;
    let (n, rest) = rest.split_at_checked((name & LENGTH) as usize)?;
    let (v, rest) = rest.split_at_checked(value)?;
    Some(((n, v), name & SENSITIVE != 0, rest))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::{Fixed, Lcg};

    fn random_fields(rng: &mut Lcg) -> Vec<(Vec<u8>, Vec<u8>, bool)> {
        (0..rng.below(40))
            .map(|_| {
                let name = (0..rng.below(300)).map(|i| b'a' + (i % 26) as u8).collect();
                (name, rng.bytes(300), rng.coin())
            })
            .collect()
    }

    fn write_all<S: Storage>(
        fields: &mut Fields<S>,
        all: &[(Vec<u8>, Vec<u8>, bool)],
    ) -> Vec<bool> {
        all.iter()
            .map(|(name, value, sensitive)| {
                fields
                    .write(name.len() + value.len(), *sensitive, |room| {
                        room[..name.len()].copy_from_slice(name);
                        room[name.len()..][..value.len()].copy_from_slice(value);
                        Ok::<_, ()>((name.len(), value.len()))
                    })
                    .unwrap()
            })
            .collect()
    }

    /// Whatever the room, the fields read back are exactly the ones kept,
    /// in order, and the rest are counted.
    #[test]
    fn fields_read_back_as_kept_in_any_room() {
        let mut rng = Lcg::new(11);
        for _ in 0..300 {
            let all = random_fields(&mut rng);
            let mut grown = Fields::new();
            assert!(write_all(&mut grown, &all).iter().all(|kept| *kept));

            let mut room = vec![0xee; rng.below(6000) as usize];
            let mut fixed = Fields::in_room(Fixed::new(&mut room));
            let kept = write_all(&mut fixed, &all);
            let expected: Vec<_> = all
                .iter()
                .zip(&kept)
                .filter(|(_, kept)| **kept)
                .map(|((name, value, sensitive), _)| (&name[..], &value[..], *sensitive))
                .collect();
            assert!(fixed.iter_marked().eq(expected.iter().copied()));
            assert_eq!(fixed.len(), expected.len());
            assert_eq!(fixed.refused(), all.len() - expected.len());
            assert_eq!(
                fixed.octets(),
                expected
                    .iter()
                    .map(|(n, v, _)| n.len() + v.len())
                    .sum::<usize>()
            );
            assert_eq!(fixed.written(), fixed.octets() + RECORD * fixed.len());
            assert_eq!(fixed.left_out() == 0, fixed == grown);

            let written = fixed.written();
            assert!(
                Records::new(&room[..written])
                    .iter_marked()
                    .eq(expected.iter().copied())
            );
        }
    }

    #[test]
    fn a_failed_writer_leaves_the_fields_as_they_were() {
        let mut fields = Fields::new();
        assert!(fields.push(b"a", b"1"));
        let before = fields.clone();
        assert_eq!(
            fields.write(64, false, |_| Err::<(usize, usize), _>("bad")),
            Err("bad")
        );
        assert_eq!(fields, before);
        assert_eq!(fields.written(), before.written());
    }

    #[test]
    fn fields_made_whole_take_exactly_their_size() {
        let fields = Fields::of([("host", "example.com"), ("accept", "")]);
        let (room, written) = fields.clone().into_room();
        assert_eq!(room.len(), written);
        assert_eq!(fields.field(b"HOST"), Some(&b"example.com"[..]));
        assert_eq!(fields.get(b"HOST"), None);
        assert_eq!(fields.records().get(b"accept"), Some(&b""[..]));
    }

    #[test]
    fn records_cut_short_read_as_the_whole_ones_before() {
        let fields = Fields::of([("a", "1"), ("bb", "22")]);
        let (room, written) = fields.into_room();
        for cut in 0..written {
            let read = Records::new(&room[..cut]).iter().count();
            assert_eq!(read, usize::from(cut >= RECORD + 2));
        }
    }
}
