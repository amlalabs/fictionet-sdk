//! Reading and writing QUIC messages whole.
//!
//! A reader and a writer over one
//! message's bytes, and the [`Wire`] trait every message implements with
//! them. Fixed-size parts are `fictionet-pz` structs; the variable-size
//! parts are read in order, field by field.
//!
//! Every span a reader gives counts from the start of the bytes it was
//! made over, so the spans of a message refer to the whole message.

use core::marker::PhantomData;

use fictionet_codec::error::Flaw;
use fictionet_codec::parse::Span;
use fictionet_pz::{FromBytes, IntoBytes};

use super::{Error, VarInt};

/// A position in one message's bytes and the end of the part being read.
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

    /// The position of the next octet, from the start of the message.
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

    /// The next variable-length integer (RFC 9000 section 16): the top two
    /// bits of its first octet give its width.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when the integer runs past the part.
    pub fn varint(&mut self) -> Result<VarInt, Error> {
        if self.left() == 0 {
            return Err(Error::Cut);
        }
        let first = self.bytes[self.at];
        let width = 1usize << (first >> 6);
        let value = self.number(width)?;
        let shift = width * 8 - 2;
        Ok(VarInt {
            value: value & ((1u64 << shift) - 1),
            width: width as u8,
        })
    }

    /// A variable-length integer, then that many octets.
    ///
    /// # Errors
    ///
    /// [`Error::Cut`] when the integer or the octets run past the part.
    pub fn octets(&mut self) -> Result<Octets, Error> {
        let length = self.varint()?;
        if length.value > self.left() as u64 {
            return Err(Error::Cut);
        }
        let data = self.span(length.value as usize)?;
        Ok(Octets {
            data,
            width: length.width,
        })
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
}

/// A position in the room a message is written into.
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

    /// Writes the low `width` octets of `value`, most significant first;
    /// `width` is at most 8.
    ///
    /// # Errors
    ///
    /// As [`Self::bytes`].
    pub fn number(&mut self, value: u64, width: usize) -> Result<(), Error> {
        let all = value.to_be_bytes();
        self.bytes(&all[8 - width..])
    }

    /// Writes a variable-length integer in the width it carries.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when the width cannot hold the value, else as
    /// [`Self::bytes`].
    pub fn varint(&mut self, value: VarInt) -> Result<(), Error> {
        if !value.valid() {
            return Err(Error::Shape(Flaw::Size));
        }
        let width = usize::from(value.width);
        let tag: u64 = match value.width {
            1 => 0,
            2 => 0x4000,
            4 => 0x8000_0000,
            _ => 0xc000_0000_0000_0000,
        };
        self.number(value.value | tag, width)
    }

    /// Writes `data`'s length as a variable-length integer of `width`
    /// octets, then the octets of `data`.
    ///
    /// # Errors
    ///
    /// As [`Self::varint`] and [`Self::span`].
    pub fn octets(&mut self, bytes: &[u8], data: &Octets) -> Result<(), Error> {
        self.varint(VarInt {
            value: data.data.len() as u64,
            width: data.width,
        })?;
        self.span(bytes, data.data)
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

/// A QUIC message read and written whole.
pub trait Wire: Sized {
    /// Reads one message at the reader's position. Its spans count from the
    /// start of the reader's bytes.
    ///
    /// # Errors
    ///
    /// Why the octets are not one such message.
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error>;

    /// Writes the message; its spans are into `bytes`.
    ///
    /// # Errors
    ///
    /// Why the message cannot be written: a rule it breaks, a span outside
    /// `bytes`, or too little room.
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error>;

    /// The count of octets the message takes.
    fn size(&self) -> usize;
}

/// The message at the start of `bytes`, and the count of octets it takes.
///
/// # Errors
///
/// Why the octets do not start with such a message.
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
/// Why the message cannot be written.
pub fn write<T: Wire>(value: &T, bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer::new(out);
    value.write_to(bytes, &mut writer)?;
    Ok(writer.written())
}

/// A variable-length integer, then that many octets. The original width of
/// the length is kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Octets {
    /// Span of the octets after the length.
    pub data: Span,
    /// Width in octets of the length.
    pub width: u8,
}

impl Octets {
    /// No octets, after a one-octet length.
    pub const EMPTY: Self = Self {
        data: Span::EMPTY,
        width: 1,
    };
}

impl Wire for Octets {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.octets()
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.octets(bytes, self)
    }
    fn size(&self) -> usize {
        usize::from(self.width).saturating_add(self.data.len())
    }
}

impl Wire for VarInt {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.varint()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(*self)
    }
    fn size(&self) -> usize {
        usize::from(self.width)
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

    /// Writes the items, read from `bytes`.
    ///
    /// # Errors
    ///
    /// [`Flaw::Size`] when the span does not hold `count` items exactly,
    /// else as [`Writer::span`].
    pub fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        let mut reader = Reader::over(bytes, self.span)?;
        let mut count = 0;
        let mut whole = true;
        while whole && reader.left() != 0 {
            if T::read_from(&mut reader).is_ok() {
                count += 1;
            } else {
                whole = false;
            }
        }
        if !whole || count != self.count {
            return Err(Error::Shape(Flaw::Size));
        }
        writer.span(bytes, self.span)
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
