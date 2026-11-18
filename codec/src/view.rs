//! Packet views borrow the bytes from their owner.

use crate::layout::Layout;
use crate::parse::{Borrowed, Parse, Span, rest};
use fictionet_core::{Piece, Time};

mod text;

pub use text::Print;

/// The name of a field or group in a view.
#[derive(Clone, Copy, Debug)]
pub enum Name {
    /// A name that is a word.
    Is(&'static str),
    /// An item of a list, named by its place counted from zero.
    Nth(usize),
}

/// A field's value as a view gets it. Bytes are borrowed from their owner.
#[derive(Clone, Copy, Debug)]
pub enum Value<'a> {
    /// A number.
    Number(u128),
    /// A number held in some of the bits of a wider number.
    Bits {
        /// The number the bits hold.
        value: u64,
        /// The count of bits below the lowest of these bits.
        below: u32,
        /// The count of bits.
        width: u32,
    },
    /// Yes or no, such as a flag bit.
    Flag(bool),
    /// A fixed word, such as the name of a form a value takes.
    Word(&'static str),
    /// Bytes, which a text view prints in hex.
    Bytes(&'a [u8]),
    /// Bytes that are text, such as a line.
    Text(&'a [u8]),
    /// The value's span is outside the bytes the view was given.
    Missing,
}

/// A tree of fields with positions in the caller's bytes.
pub trait View {
    /// Starts a group named `name` over `span`. The fields until the
    /// matching `close` are inside it.
    fn open(&mut self, name: Name, span: Span);
    /// One field named `name` over `span`, holding `value`.
    fn field(&mut self, name: Name, span: Span, value: Value<'_>);
    /// Ends the last group that is still open.
    fn close(&mut self);
}

/// A view that passes each group and field on to another view, with its
/// span moved a fixed count of bytes later.
#[derive(Debug)]
pub struct Moved<V> {
    output: V,
    by: usize,
}

impl<V: View> Moved<V> {
    /// A view that moves each span `by` bytes later and passes it on to
    /// `output`.
    pub const fn new(output: V, by: usize) -> Self {
        Self { output, by }
    }

    /// The view the groups and fields were passed on to.
    pub fn finish(self) -> V {
        self.output
    }

    const fn moved(&self, span: Span) -> Span {
        Span {
            start: span.start.saturating_add(self.by),
            end: span.end.saturating_add(self.by),
        }
    }
}

impl<V: View> View for Moved<V> {
    fn open(&mut self, name: Name, span: Span) {
        self.output.open(name, self.moved(span));
    }
    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        self.output.field(name, self.moved(span), value);
    }
    fn close(&mut self) {
        self.output.close();
    }
}

/// Where a parser's output came from, for [`Parse::show`].
#[derive(Clone, Copy, Debug)]
pub struct Place<'a> {
    /// The bytes being read.
    pub input: &'a [u8],
    /// The position in `input` that the spans in an output are counted
    /// from.
    pub fed: usize,
    /// The span in `input` of the bytes the parser took for this output.
    pub at: Span,
}

impl<'a> Place<'a> {
    /// `span`, counted from `fed`, as a span of `input`.
    #[must_use]
    pub const fn span(&self, span: Span) -> Span {
        Span {
            start: span.start.saturating_add(self.fed),
            end: span.end.saturating_add(self.fed),
        }
    }
    /// The bytes of `input` at `span`, or [`Value::Missing`] if the span
    /// is outside them.
    #[must_use]
    pub fn bytes(&self, span: Span) -> Value<'a> {
        match span.of(self.input) {
            Some(bytes) => Value::Bytes(bytes),
            None => Value::Missing,
        }
    }
}

/// Read and show one value without transferring ownership of the input.
/// The parser starts at position `from` of `input`. On success it returns
/// the position after the last byte the parser took.
///
/// # Errors
///
/// Returns the parser's error when it refuses the input, or when the input
/// ends inside the value.
pub fn read<P: Parse, V: View>(
    parser: &mut P,
    input: &[u8],
    from: usize,
    output: &mut V,
) -> Result<usize, P::Error> {
    let mut piece = Piece::new(Borrowed(rest(input, from)));
    let mut start = from;
    let mut ended = false;
    let mut done = false;
    let mut result = Ok(from);
    while !done {
        let progress = parser.step(Time(0), &mut piece);
        let out = match parser.next() {
            Some(out) => Some(out),
            None if piece.is_empty() && !ended => {
                ended = true;
                match parser.end() {
                    Ok(()) => parser.next(),
                    Err(error) => {
                        result = Err(error);
                        done = true;
                        None
                    }
                }
            }
            None => None,
        };
        let used = from.saturating_add(piece.start());
        match out {
            Some(Ok(fed)) => {
                done = fed.is_last();
                parser.show(
                    &fed.found(),
                    Place {
                        input,
                        fed: from,
                        at: Span { start, end: used },
                    },
                    output,
                );
                start = used;
                result = Ok(used);
            }
            Some(Err(error)) => {
                result = Err(error);
                done = true;
            }
            None if !done => {
                result = Ok(used);
                done = ended || progress.is_none();
            }
            None => {}
        }
    }
    result
}

/// Shows `value`, a value of the layout `L`, as the field `name`. Its first
/// byte is at `place.fed`, and its spans are counted in the bytes of
/// `place.input` from there.
pub fn laid_out<'a, L: Layout<'a>, V: View>(
    value: &L::Value,
    name: Name,
    place: Place<'_>,
    output: &mut V,
) {
    L::show(value, name, place.fed, rest(place.input, place.fed), output);
}
