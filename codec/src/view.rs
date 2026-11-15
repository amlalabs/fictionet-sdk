//! Views: what a codec read or wrote, as named fields over the bytes.
//!
//! A packet view shows a message as a tree. Each line has a name, the
//! bytes it stands for, and a value, and a line can hold more lines. A
//! [`View`] is whatever draws that tree: it is told when a group opens and
//! closes and what each field is. [`Print`] is one, which writes the tree
//! as text.
//!
//! Every parser can feed a view. A parser that implements [`Show`] turns
//! what it found into fields, and [`read`] feeds a parser the bytes there
//! are and shows each thing it finds, with the bytes it was read from:
//!
//! ```
//! use fictionet_codec::layout;
//! use fictionet_codec::layout::Layout;
//! use fictionet_codec::view::{Print, read};
//!
//! layout! {
//!     pub struct Record {
//!         kind: u8,
//!         serial: u16 be,
//!         name: bytes(u8),
//!     }
//! }
//!
//! let wire = [7, 0x01, 0x02, 2, b'h', b'i'];
//! let mut print = Print::new(String::new());
//! let used = read(&mut Record::parser(), &wire, 0, &mut print)?;
//! assert_eq!(used, wire.len());
//! let Ok(text) = print.finish() else {
//!     panic!("a string takes every line");
//! };
//! // One line for the record, one for each field, and two inside `name`:
//! // its length and its bytes.
//! assert_eq!(text.lines().count(), 6);
//! # Ok::<(), fictionet_codec::Flaw>(())
//! ```
//!
//! A layout shows a value without reading anything:
//! [`Layout::show`](crate::layout::Layout::show) works out where each
//! field is from the value. So what an emitter is about to write can be
//! shown at the place it will be written. Anything else an emitter wrote
//! is shown by reading it back with the parser that matches the emitter.
//!
//! A view costs a parser nothing: no parser keeps anything for it, and
//! `feed` does not know it exists.

use core::fmt;

use crate::ber::{Base128, Extent, Length};
use crate::held::Text;
use crate::layout::{Counted, Layout, ListOf, Listed, Prefixed, Tail, ToEnd};
use crate::leb128::Leb128;
use crate::parse::{
    Alt, Arm, Array, Bytes, Endian, Item, Parse, Part, Repeat, Rest, Seq, Side, Span, Uint, Until,
    rest,
};

/// What a line of a view is called.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    /// A field, a message or a choice, by its name.
    Is(&'static str),
    /// A value of a list, by its place, counted from zero.
    Nth(usize),
}

/// What a field holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value<'a> {
    /// A number.
    Number(u128),
    /// Some bits of the number at the field's bytes: `width` of them, with
    /// `below` bits of the number under them.
    Bits {
        /// The bits, as a number.
        value: u64,
        /// The count of bits of the number under these.
        below: u32,
        /// The count of bits.
        width: u32,
    },
    /// Something that is so or is not.
    Flag(bool),
    /// One of a closed set, by its name.
    Word(&'static str),
    /// Bytes with no meaning as text.
    Bytes(&'a [u8]),
    /// Bytes that are meant as text. They need not be UTF-8.
    Text(&'a [u8]),
    /// The field's bytes are not in the bytes the view was given.
    Missing,
}

/// Something that draws a message as a tree of named fields. Every span
/// it is given counts from the first of the bytes being viewed.
pub trait View {
    /// A group begins: a message, a header, a list. The fields and groups
    /// up to the matching [`View::close`] are inside it. `span` is all of
    /// its bytes.
    fn open(&mut self, name: Name, span: Span);

    /// One field: its name, its bytes and its value.
    fn field(&mut self, name: Name, span: Span, value: Value<'_>);

    /// The group opened last, and not yet closed, ends.
    fn close(&mut self);
}

/// A view of bytes that begin `by` bytes into the bytes another view
/// shows: every span is moved that far.
#[derive(Debug)]
pub struct Moved<'v, V> {
    view: &'v mut V,
    by: usize,
}

impl<'v, V: View> Moved<'v, V> {
    /// A view that moves every span `by` bytes on and passes it to `view`.
    pub fn new(view: &'v mut V, by: usize) -> Self {
        Moved { view, by }
    }

    fn moved(&self, span: Span) -> Span {
        Span {
            start: span.start.saturating_add(self.by),
            end: span.end.saturating_add(self.by),
        }
    }
}

impl<V: View> View for Moved<'_, V> {
    fn open(&mut self, name: Name, span: Span) {
        self.view.open(name, self.moved(span));
    }

    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        self.view.field(name, self.moved(span), value);
    }

    fn close(&mut self) {
        self.view.close();
    }
}

/// Where a parser found something, in the bytes being viewed.
#[derive(Clone, Copy, Debug)]
pub struct Place<'a> {
    /// The bytes being viewed.
    pub input: &'a [u8],
    /// Where in them the input of the call that found the thing began.
    /// The spans and texts of what a parser finds count from there.
    pub fed: usize,
    /// The bytes the thing was read from: every byte the parser used
    /// since the thing before it.
    pub at: Span,
}

impl<'a> Place<'a> {
    /// A span a parser gave, counted from the first of the bytes viewed.
    pub fn span(&self, span: Span) -> Span {
        Span {
            start: span.start.saturating_add(self.fed),
            end: span.end.saturating_add(self.fed),
        }
    }

    /// The bytes viewed at `span`, which counts from the first of them.
    pub fn bytes(&self, span: Span) -> Value<'a> {
        match span.of(self.input) {
            Some(bytes) => Value::Bytes(bytes),
            None => Value::Missing,
        }
    }

    /// Where a text a parser gave is, and its bytes. `held` is what that
    /// parser keeps. A text the parser keeps is in no one place of the
    /// bytes viewed: it was cut across inputs, or decoded. Its place is
    /// then all the bytes the thing it belongs to was read from.
    pub fn text<'b>(&self, text: Text, held: &'b [u8]) -> (Span, Value<'b>)
    where
        'a: 'b,
    {
        if text.is_held() {
            let value = match text.of(held, &[]) {
                Some(bytes) => Value::Text(bytes),
                None => Value::Missing,
            };
            return (self.at, value);
        }
        let span = self.span(text.span);
        let value = match span.of(self.input) {
            Some(bytes) => Value::Text(bytes),
            None => Value::Missing,
        };
        (span, value)
    }
}

/// A parser that can show what it found.
pub trait Show: Parse {
    /// Shows `found`, which this parser gave from the bytes at `place`, to
    /// `view`. Call it before the parser is fed again: a text in `found`
    /// may point at bytes the parser keeps only until then.
    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V);
}

/// Reads one value from `input`, from position `from` on, and shows each
/// thing the parser finds. `input` is all the bytes there are: if they run
/// out before the value has ended, the parser is told the input is over.
/// Gives the position after the last byte used.
///
/// To view the next value, reset the parser and call this again from that
/// position.
pub fn read<P: Show, V: View>(
    parser: &mut P,
    input: &[u8],
    from: usize,
    view: &mut V,
) -> Result<usize, P::Error> {
    let mut used = from;
    let mut start = from;
    loop {
        let fed = used;
        let (count, found) = parser.feed(rest(input, fed))?;
        used = used.saturating_add(count);
        let last = found.is_last();
        match found.found() {
            Some(found) => {
                let at = Span { start, end: used };
                parser.show(&found, Place { input, fed, at }, view);
                start = used;
            }
            None if count == 0 => break,
            None => {}
        }
        if last {
            return Ok(used);
        }
    }
    if let Some(found) = parser.end()? {
        let at = Span { start, end: used };
        let place = Place {
            input,
            fed: used,
            at,
        };
        parser.show(&found, place, view);
    }
    Ok(used)
}

/// Shows a value that the parser of the layout `L` found at `place`.
/// `layout!` uses it for the parsers it writes.
pub fn laid_out<L: Layout, V: View>(value: &L::Value, name: Name, place: Place<'_>, view: &mut V) {
    let message = match place.at.of(place.input) {
        Some(message) => message,
        None => &[],
    };
    L::show(
        value,
        name,
        0,
        message,
        &mut Moved::new(view, place.at.start),
    );
}

impl<const N: usize, E: Endian, T> Show for Uint<N, E, T>
where
    T: TryFrom<u64> + Copy,
    u128: TryFrom<T>,
{
    fn show<V: View>(&self, found: &T, place: Place<'_>, view: &mut V) {
        let value = match u128::try_from(*found) {
            Ok(number) => Value::Number(number),
            Err(_) => Value::Missing,
        };
        view.field(Name::Is("number"), place.at, value);
    }
}

impl<const N: usize> Show for Array<N> {
    fn show<V: View>(&self, found: &[u8; N], place: Place<'_>, view: &mut V) {
        view.field(Name::Is("bytes"), place.at, Value::Bytes(found));
    }
}

impl Show for Bytes {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        let span = place.span(*found);
        view.field(Name::Is("bytes"), span, place.bytes(span));
    }
}

impl Show for Rest {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        let span = place.span(*found);
        view.field(Name::Is("bytes"), span, place.bytes(span));
    }
}

impl<const DELIM: u8, const CAP: usize> Show for Until<DELIM, CAP> {
    fn show<V: View>(&self, found: &Text, place: Place<'_>, view: &mut V) {
        let (span, value) = place.text(*found, self.held());
        view.field(Name::Is("line"), span, value);
    }
}

impl<A: Show, B: Show> Show for Seq<A, B> {
    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Part::First(found) => self.first.show(found, place, view),
            Part::Second(found) => self.second.show(found, place, view),
        }
    }
}

impl<A: Show, B: Show, F: Fn(u8) -> Option<Side>> Show for Alt<A, B, F> {
    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Arm::A(found) => self.a.show(found, place, view),
            Arm::B(found) => self.b.show(found, place, view),
        }
    }
}

impl<P: Show> Show for Repeat<P> {
    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        if let Item::Nth(nth, found) = found {
            view.open(Name::Nth(*nth), place.at);
            self.part.show(found, place, view);
            view.close();
        }
    }
}

impl Show for Length {
    fn show<V: View>(&self, found: &Extent, place: Place<'_>, view: &mut V) {
        let value = match *found {
            Extent::Definite(length) => Value::Number(length as u128),
            Extent::Indefinite => Value::Word("indefinite"),
        };
        view.field(Name::Is("length"), place.at, value);
    }
}

impl Show for Base128 {
    fn show<V: View>(&self, found: &u128, place: Place<'_>, view: &mut V) {
        view.field(Name::Is("number"), place.at, Value::Number(*found));
    }
}

impl Show for Leb128 {
    fn show<V: View>(&self, found: &u64, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("number"),
            place.at,
            Value::Number(u128::from(*found)),
        );
    }
}

impl<P: Layout<Error = crate::error::Flaw>> Show for Counted<P>
where
    P::Value: Into<u64> + TryFrom<u64>,
{
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        laid_out::<Prefixed<P>, V>(found, Name::Is("bytes"), place, view);
    }
}

impl Show for Tail {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        laid_out::<ToEnd, V>(found, Name::Is("bytes"), place, view);
    }
}

impl<T: Layout> Show for Listed<T> {
    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        laid_out::<ListOf<T>, V>(found, Name::Is("list"), place, view);
    }
}

/// A view that writes the tree as text, one line for each group and each
/// field, with the lines inside a group set in under it:
///
/// ```text
/// Record [0..6]
///   kind [0..1]: 7 (0x7)
///   serial [1..3]: 258 (0x102)
///   name [3..6]
///     length [3..4]: 2 (0x2)
///     bytes [4..6]: 68 69
/// ```
#[derive(Debug)]
pub struct Print<W> {
    out: W,
    depth: usize,
    sound: fmt::Result,
}

impl<W: fmt::Write> Print<W> {
    /// A view that writes to `out`.
    pub fn new(out: W) -> Self {
        Print {
            out,
            depth: 0,
            sound: Ok(()),
        }
    }

    /// What was written to, or the error of the first write that failed.
    pub fn finish(self) -> Result<W, fmt::Error> {
        self.sound.map(|()| self.out)
    }

    fn line(&mut self, name: Name, span: Span, value: Option<Value<'_>>) -> fmt::Result {
        for _ in 0..self.depth {
            self.out.write_str("  ")?;
        }
        match name {
            Name::Is(name) => self.out.write_str(name)?,
            Name::Nth(nth) => write!(self.out, "#{nth}")?,
        }
        write!(self.out, " [{}..{}]", span.start, span.end)?;
        if let Some(value) = value {
            self.out.write_str(": ")?;
            self.value(value)?;
        }
        self.out.write_char('\n')
    }

    fn value(&mut self, value: Value<'_>) -> fmt::Result {
        match value {
            Value::Number(number) => write!(self.out, "{number} (0x{number:x})"),
            Value::Bits {
                value,
                below,
                width,
            } => {
                let top = below.saturating_add(width);
                write!(self.out, "{value} (bits {below}..{top})")
            }
            Value::Flag(true) => self.out.write_str("yes"),
            Value::Flag(false) => self.out.write_str("no"),
            Value::Word(word) => self.out.write_str(word),
            Value::Bytes([]) => self.out.write_str("(none)"),
            Value::Bytes(bytes) => {
                let mut between = "";
                for byte in bytes {
                    write!(self.out, "{between}{byte:02x}")?;
                    between = " ";
                }
                Ok(())
            }
            Value::Text(text) => {
                self.out.write_char('"')?;
                for &byte in text {
                    match byte {
                        b'"' | b'\\' => write!(self.out, "\\{}", char::from(byte))?,
                        0x20..=0x7e => self.out.write_char(char::from(byte))?,
                        _ => write!(self.out, "\\x{byte:02x}")?,
                    }
                }
                self.out.write_char('"')
            }
            Value::Missing => self.out.write_str("(not in these bytes)"),
        }
    }
}

impl<W: fmt::Write> View for Print<W> {
    fn open(&mut self, name: Name, span: Span) {
        if self.sound.is_ok() {
            self.sound = self.line(name, span, None);
        }
        self.depth = self.depth.saturating_add(1);
    }

    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        if self.sound.is_ok() {
            self.sound = self.line(name, span, Some(value));
        }
    }

    fn close(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }
}
