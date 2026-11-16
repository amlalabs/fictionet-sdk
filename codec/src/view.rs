//! Packet views borrow the bytes from their owner.
use crate::layout::Layout;
use crate::parse::{Parse, Span, rest};
use core::fmt;
use fictionet_core::{Piece, Time};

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
    /// Where the value begins. Its spans count from here.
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
}

/// Reads and shows one value. The input belongs to the caller.
pub fn read<P: Parse, V: View>(
    parser: &mut P,
    input: &[u8],
    from: usize,
    view: &mut V,
) -> Result<usize, P::Error> {
    let mut piece = Piece::new(rest(input, from));
    let mut start = from;
    let mut ended = false;
    loop {
        let progress = parser.step(Time(0), &mut piece);
        let out = match parser.next() {
            Some(out) => Some(out),
            None if piece.is_empty() && !ended => {
                parser.end()?;
                ended = true;
                parser.next()
            }
            None => None,
        };
        let used = from.saturating_add(piece.start());
        match out {
            Some(out) => {
                let fed = out?;
                let last = fed.is_last();
                parser.show(
                    &fed.found(),
                    Place {
                        input,
                        fed: from,
                        at: Span { start, end: used },
                    },
                    view,
                );
                start = used;
                if last {
                    return Ok(used);
                }
            }
            None if ended || progress.is_none() => return Ok(used),
            None => {}
        }
    }
}

/// Shows a layout whose spans count from the beginning of its value.
pub fn laid_out<L: Layout<'static>, V: View>(value: &L::Value, name: Name, place: Place<'_>, view: &mut V) {
    L::show(
        value,
        name,
        0,
        rest(place.input, place.fed),
        &mut Moved::new(view, place.fed),
    );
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
