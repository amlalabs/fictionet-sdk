//! Packet views borrow the bytes from their owner.

use crate::layout::Layout;
use crate::parse::{Borrowed, Parse, Span, rest};
use fictionet_core::{Piece, Time};

mod text;

pub use text::Print;

#[derive(Clone, Copy, Debug)]
pub enum Name {
    Is(&'static str),
    Nth(usize),
}

#[derive(Clone, Copy, Debug)]
pub enum Value<'a> {
    Number(u128),
    Bits { value: u64, below: u32, width: u32 },
    Flag(bool),
    Word(&'static str),
    Bytes(&'a [u8]),
    Text(&'a [u8]),
    Missing,
}

/// A tree of fields with positions in the caller's bytes.
pub trait View {
    fn open(&mut self, name: Name, span: Span);
    fn field(&mut self, name: Name, span: Span, value: Value<'_>);
    fn close(&mut self);
}

#[derive(Debug)]
pub struct Moved<V> {
    output: V,
    by: usize,
}

impl<V: View> Moved<V> {
    pub fn new(output: V, by: usize) -> Self {
        Self { output, by }
    }

    pub fn finish(self) -> V {
        self.output
    }

    fn moved(&self, span: Span) -> Span {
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

#[derive(Clone, Copy, Debug)]
pub struct Place<'a> {
    pub input: &'a [u8],
    pub fed: usize,
    pub at: Span,
}

impl<'a> Place<'a> {
    pub fn span(&self, span: Span) -> Span {
        Span {
            start: span.start.saturating_add(self.fed),
            end: span.end.saturating_add(self.fed),
        }
    }
    pub fn bytes(&self, span: Span) -> Value<'a> {
        match span.of(self.input) {
            Some(bytes) => Value::Bytes(bytes),
            None => Value::Missing,
        }
    }
}

/// Read and show one value without transferring ownership of the input.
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

pub fn laid_out<'a, L: Layout<'a>, V: View>(
    value: &L::Value,
    name: Name,
    place: Place<'_>,
    output: &mut V,
) {
    L::show(value, name, place.fed, rest(place.input, place.fed), output);
}
