//! Reading and writing TLS structures whole.
//!
//! A reader and a writer over one structure's bytes, and the [`Wire`]
//! trait every structure implements with them. Fixed-size structures are
//! `fictionet-pz` structs; the variable-size ones are read in order, field
//! by field, with their vectors behind one-, two- or three-octet lengths
//! (RFC 8446 section 3.4).
//!
//! Every span a reader gives counts from the start of the bytes it was
//! made over, so the spans of a structure refer to the whole structure.

use core::marker::PhantomData;

use fictionet_codec::error::Flaw;
use fictionet_codec::parse::Span;
use fictionet_pz::{FromBytes, IntoBytes};

use super::Error;

/// A position in one structure's bytes and the end of the part being read.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    end: usize,
}

impl<'a> Reader<'a> {
    /// A reader at the start of `bytes`, which reads to their end.
    #[must_use]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            at: 0,
            end: bytes.len(),
        }
    }

    /// A reader over the octets of `bytes` at `span`, with the positions of
    /// `bytes`.
    ///
    /// # Errors
    ///
    /// [`Flaw::Span`] when `span` is outside `bytes`.
    pub const fn over(bytes: &'a [u8], span: Span) -> Result<Self, Error> {
        if span.start > span.end || span.end > bytes.len() {
            return Err(Error::Shape(Flaw::Span));
        }
        Ok(Self {
            bytes,
            at: span.start,
            end: span.end,
        })
    }

    /// The position of the next octet, from the start of the structure.
    #[must_use]
    pub const fn at(&self) -> usize {
        self.at
    }

    /// The count of octets left in the part being read.
    #[must_use]
    pub const fn left(&self) -> usize {
        self.end.saturating_sub(self.at)
    }

    /// The span of the next `count` octets, which the reader passes.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than `count` octets are left.
    pub const fn span(&mut self, count: usize) -> Result<Span, Error> {
        if count > self.left() {
            return Err(Error::Cut);
        }
        let start = self.at;
        self.at += count;
        Ok(Span {
            start,
            end: self.at,
        })
    }

    /// The span of every octet left, which the reader passes.
    pub const fn rest(&mut self) -> Span {
        let start = self.at;
        self.at = self.end;
        Span {
            start,
            end: self.end,
        }
    }

    /// The next octet.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when no octet is left.
    pub const fn byte(&mut self) -> Result<u8, Error> {
        if self.left() == 0 {
            return Err(Error::Cut);
        }
        let byte = self.bytes[self.at];
        self.at += 1;
        Ok(byte)
    }

    /// The next `width` octets as a big-endian number; `width` is at most 8.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than `width` octets are left.
    pub fn number(&mut self, width: usize) -> Result<u64, Error> {
        let span = self.span(width)?;
        let mut value = 0u64;
        let mut at = span.start;
        while at < span.end {
            value = (value << 8) | u64::from(self.bytes[at]);
            at += 1;
        }
        Ok(value)
    }

    /// The next two octets as a big-endian number.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than two octets are left.
    pub fn u16(&mut self) -> Result<u16, Error> {
        Ok(self.number(2)? as u16)
    }

    /// The next four octets as a big-endian number.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than four octets are left.
    pub fn u32(&mut self) -> Result<u32, Error> {
        Ok(self.number(4)? as u32)
    }

    /// The next `N` octets.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than `N` octets are left.
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], Error> {
        let span = self.span(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(&self.bytes[span.start..span.end]);
        Ok(out)
    }

    /// The `fictionet-pz` struct the next octets give.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer octets are left than the struct takes.
    pub fn read<T: FromBytes>(&mut self) -> Result<T, Error> {
        let span = self.span(T::SIZE)?;
        match T::read_from_prefix(&self.bytes[span.start..span.end]) {
            Ok((value, _)) => Ok(value),
            Err(_) => Err(Error::Cut),
        }
    }

    /// A reader over the next `count` octets, with the same positions; this
    /// reader passes them.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than `count` octets are left.
    pub const fn part(&mut self, count: usize) -> Result<Self, Error> {
        match self.span(count) {
            Ok(span) => Ok(Self {
                bytes: self.bytes,
                at: span.start,
                end: span.end,
            }),
            Err(error) => Err(error),
        }
    }

    /// A length of `width` octets, then the span of that many octets.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when the length or the octets run past the part.
    pub fn vector(&mut self, width: usize) -> Result<Span, Error> {
        let length = self.number(width)?;
        if length > self.left() as u64 {
            return Err(Error::Cut);
        }
        self.span(length as usize)
    }

    /// A length of `width` octets, then the items it covers.
    ///
    /// # Errors
    ///
    /// As [`Self::vector`], and the error of an item that does not read.
    pub fn list<T: Wire>(&mut self, width: usize) -> Result<List<T>, Error> {
        let length = self.number(width)?;
        if length > self.left() as u64 {
            return Err(Error::Cut);
        }
        self.list_of(length as usize)
    }

    /// The items in the next `length` octets.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when fewer than `length` octets are left, and the
    /// error of an item that does not read.
    pub fn list_of<T: Wire>(&mut self, length: usize) -> Result<List<T>, Error> {
        let span = self.span(length)?;
        let count = count_items::<T>(&mut Self::over(self.bytes, span)?)?;
        Ok(List::new(span, count))
    }

    /// The items in every octet left.
    ///
    /// # Errors
    ///
    /// The error of an item that does not read.
    pub fn list_rest<T: Wire>(&mut self) -> Result<List<T>, Error> {
        let span = self.rest();
        let count = count_items::<T>(&mut Self::over(self.bytes, span)?)?;
        Ok(List::new(span, count))
    }
}

/// Reads items until the part ends, and gives their count.
///
/// # Errors
///
/// The error of the first item that does not read, and [`Flaw::Empty`] for
/// an item that takes no octets.
pub fn count_items<T: Wire>(reader: &mut Reader<'_>) -> Result<usize, Error> {
    let mut count = 0usize;
    let mut failed = None;
    while reader.left() != 0 {
        match pass_item::<T>(reader) {
            Ok(()) => count += 1,
            Err(error) => {
                failed = Some(error);
                reader.rest();
            }
        }
    }
    match failed {
        Some(error) => Err(error),
        None => Ok(count),
    }
}

/// Reads one item and passes it.
///
/// # Errors
///
/// The item's error, and [`Flaw::Empty`] when it takes no octets.
fn pass_item<T: Wire>(reader: &mut Reader<'_>) -> Result<(), Error> {
    let before = reader.at();
    T::read_from(reader)?;
    if reader.at() == before {
        return Err(Error::Shape(Flaw::Empty));
    }
    Ok(())
}

/// A position in the room a structure is written into.
pub struct Writer<'o> {
    out: &'o mut [u8],
    at: usize,
}

impl<'o> Writer<'o> {
    /// A writer at the start of `out`.
    pub const fn new(out: &'o mut [u8]) -> Self {
        Self { out, at: 0 }
    }

    /// The count of octets written.
    #[must_use]
    pub const fn written(&self) -> usize {
        self.at
    }

    /// Writes `data`.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when the room left is shorter than `data`.
    pub fn bytes(&mut self, data: &[u8]) -> Result<(), Error> {
        let room = self.out.len().saturating_sub(self.at);
        if data.len() > room {
            return Err(Error::Shape(Flaw::Size));
        }
        let stop = self.at + data.len();
        self.out[self.at..stop].copy_from_slice(data);
        self.at = stop;
        Ok(())
    }

    /// Writes the octets of `bytes` at `span`.
    ///
    /// # Errors
    ///
    /// [`Flaw::Span`] when `span` is outside `bytes`, else as [`Self::bytes`].
    pub fn span(&mut self, bytes: &[u8], span: Span) -> Result<(), Error> {
        if span.start > span.end || span.end > bytes.len() {
            return Err(Error::Shape(Flaw::Span));
        }
        self.bytes(&bytes[span.start..span.end])
    }

    /// Writes one octet.
    ///
    /// # Errors
    ///
    /// As [`Self::bytes`].
    pub fn byte(&mut self, byte: u8) -> Result<(), Error> {
        self.bytes(&[byte])
    }

    /// Writes `value` in `width` octets, most significant first; `width` is
    /// at most 8.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when `value` does not fit `width` octets, else as
    /// [`Self::bytes`].
    pub fn number(&mut self, value: u64, width: usize) -> Result<(), Error> {
        if width < 8 && value >> (width * 8) != 0 {
            return Err(Error::Shape(Flaw::Size));
        }
        let all = value.to_be_bytes();
        self.bytes(&all[8 - width..])
    }

    /// Writes the length of `span` in `width` octets, then its octets.
    ///
    /// # Errors
    ///
    /// As [`Self::number`] and [`Self::span`].
    pub fn vector(&mut self, bytes: &[u8], span: Span, width: usize) -> Result<(), Error> {
        if span.start > span.end || span.end > bytes.len() {
            return Err(Error::Shape(Flaw::Span));
        }
        self.number(span.len() as u64, width)?;
        self.span(bytes, span)
    }

    /// Writes the length of the list in `width` octets, then its items.
    ///
    /// # Errors
    ///
    /// As [`List::check`] and [`Self::vector`].
    pub fn list<T: Wire>(
        &mut self,
        bytes: &[u8],
        list: &List<T>,
        width: usize,
    ) -> Result<(), Error> {
        list.check(bytes)?;
        self.vector(bytes, list.span, width)
    }

    /// Writes the items of the list with no length before them.
    ///
    /// # Errors
    ///
    /// As [`List::check`] and [`Self::span`].
    pub fn list_rest<T: Wire>(&mut self, bytes: &[u8], list: &List<T>) -> Result<(), Error> {
        list.check(bytes)?;
        self.span(bytes, list.span)
    }

    /// Writes a `fictionet-pz` struct.
    ///
    /// # Errors
    ///
    /// As [`Self::bytes`].
    pub fn put<T: FromBytes + IntoBytes>(&mut self, value: &T) -> Result<(), Error> {
        let room = self.out.len().saturating_sub(self.at);
        if T::SIZE > room {
            return Err(Error::Shape(Flaw::Size));
        }
        match value.write_to_prefix(&mut self.out[self.at..]) {
            Ok(()) => {
                self.at += T::SIZE;
                Ok(())
            }
            Err(_) => Err(Error::Shape(Flaw::Size)),
        }
    }
}

/// A TLS structure read and written whole.
pub trait Wire: Sized {
    /// Reads one structure at the reader's position. Its spans count from
    /// the start of the reader's bytes.
    ///
    /// # Errors
    ///
    /// Why the octets are not one such structure.
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error>;

    /// Writes the structure; its spans are into `bytes`.
    ///
    /// # Errors
    ///
    /// Why the structure cannot be written: a rule it breaks, a span
    /// outside `bytes`, or too little room.
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error>;

    /// The count of octets the structure takes.
    fn size(&self) -> usize;
}

/// The structure at the start of `bytes`, and the count of octets it takes.
///
/// # Errors
///
/// Why the octets do not start with such a structure.
pub fn read<T: Wire>(bytes: &[u8]) -> Result<(T, usize), Error> {
    let mut reader = Reader::new(bytes);
    let value = T::read_from(&mut reader)?;
    Ok((value, reader.at()))
}

/// Writes `value`, whose spans are into `bytes`, at the start of `out`, and
/// gives the count of octets written.
///
/// # Errors
///
/// Why the structure cannot be written.
pub fn write<T: Wire>(value: &T, bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer::new(out);
    value.write_to(bytes, &mut writer)?;
    Ok(writer.written())
}

impl Wire for u8 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.byte()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.byte(*self)
    }
    fn size(&self) -> usize {
        1
    }
}

impl Wire for u16 {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.u16()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.number(u64::from(*self), 2)
    }
    fn size(&self) -> usize {
        2
    }
}

/// Items of one type, back to back at a span, and their count.
#[derive(Debug)]
pub struct List<T> {
    /// Span of the items.
    pub span: Span,
    /// Count of items.
    pub count: usize,
    item: PhantomData<T>,
}

impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for List<T> {}

impl<T> PartialEq for List<T> {
    fn eq(&self, other: &Self) -> bool {
        self.span == other.span && self.count == other.count
    }
}

impl<T> Eq for List<T> {}

impl<T> List<T> {
    /// No items, at position zero.
    pub const EMPTY: Self = Self::new(Span::EMPTY, 0);

    /// `count` items at `span`.
    #[must_use]
    pub const fn new(span: Span, count: usize) -> Self {
        Self {
            span,
            count,
            item: PhantomData,
        }
    }
}

impl<T: Wire> List<T> {
    /// The items, read from `bytes` at the list's span.
    #[must_use]
    pub const fn items<'a>(&self, bytes: &'a [u8]) -> Items<'a, T> {
        let stop = if self.span.end > bytes.len() {
            bytes.len()
        } else {
            self.span.end
        };
        Items {
            reader: Reader {
                bytes,
                at: self.span.start,
                end: stop,
            },
            left: self.count,
            item: PhantomData,
        }
    }

    /// Checks that the octets of `bytes` at the list's span are `count`
    /// items exactly.
    ///
    /// # Errors
    ///
    /// [`Flaw::Span`] when the span is outside `bytes`, the error of an
    /// item that does not read, and [`Flaw::Size`] for another count.
    pub fn check(&self, bytes: &[u8]) -> Result<(), Error> {
        let count = count_items::<T>(&mut Reader::over(bytes, self.span)?)?;
        if count != self.count {
            return Err(Error::Shape(Flaw::Size));
        }
        Ok(())
    }
}

/// The items of a [`List`], read one at a time.
pub struct Items<'a, T> {
    reader: Reader<'a>,
    left: usize,
    item: PhantomData<T>,
}

impl<T: Wire> Iterator for Items<'_, T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        if self.left == 0 {
            return None;
        }
        let Ok(item) = T::read_from(&mut self.reader) else {
            self.left = 0;
            return None;
        };
        self.left -= 1;
        Some(item)
    }
}
