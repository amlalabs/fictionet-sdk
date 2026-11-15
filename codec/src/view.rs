//! Packet views borrow the bytes from their owner.

use crate::layout::Layout;
use crate::parse::{Parse, Span, rest};
use core::fmt;
use fictionet_core::{Piece, Time};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    Is(&'static str),
    Nth(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
pub struct Moved<'v, V> {
    view: &'v mut V,
    by: usize,
}

impl<'v, V: View> Moved<'v, V> {
    pub fn new(view: &'v mut V, by: usize) -> Self {
        Self { view, by }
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
    view: &mut V,
) -> Result<usize, P::Error> {
    let mut piece = Piece::new(rest(input, from));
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
                    view,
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
    view: &mut V,
) {
    L::show(
        value,
        name,
        0,
        rest(place.input, place.fed),
        &mut Moved::new(view, place.fed),
    );
}

/// Write a packet tree as indented text, preserving the first output error.
#[derive(Debug)]
pub struct Print<W> {
    out: W,
    depth: usize,
    sound: fmt::Result,
}

impl<W: fmt::Write> Print<W> {
    pub fn new(out: W) -> Self {
        Self {
            out,
            depth: 0,
            sound: Ok(()),
        }
    }
    pub fn finish(self) -> Result<W, fmt::Error> {
        match self.sound {
            Ok(()) => Ok(self.out),
            Err(error) => Err(error),
        }
    }

    fn text(&mut self, text: &str) {
        if self.sound.is_ok() {
            self.sound = self.out.write_str(text);
        }
    }

    fn character(&mut self, character: char) {
        if self.sound.is_ok() {
            self.sound = self.out.write_char(character);
        }
    }

    fn number(&mut self, mut number: u128, hex: bool) {
        let radix = if hex { 16 } else { 10 };
        let mut digits = [0u8; 39];
        let mut count = 0usize;
        loop {
            if let Some(slot) = digits.get_mut(count) {
                *slot = (number % radix) as u8;
            }
            count = count.saturating_add(1);
            number /= radix;
            if number == 0 {
                break;
            }
        }
        while count != 0 {
            count = count.saturating_sub(1);
            if let Some(&digit) = digits.get(count) {
                self.character(char::from(crate::ascii::hex_lower(digit)));
            }
        }
    }

    fn octet(&mut self, byte: u8) {
        self.character(char::from(crate::ascii::hex_lower(byte >> 4)));
        self.character(char::from(crate::ascii::hex_lower(byte)));
    }

    fn line(&mut self, name: Name, span: Span, value: Option<Value<'_>>) {
        for _ in 0..self.depth {
            if self.sound.is_err() {
                break;
            }
            self.text("  ");
        }
        match name {
            Name::Is(name) => self.text(name),
            Name::Nth(nth) => {
                self.text("#");
                self.number(nth as u128, false);
            }
        }
        self.text(" [");
        self.number(span.start as u128, false);
        self.text("..");
        self.number(span.end as u128, false);
        self.text("]");
        if let Some(value) = value {
            self.text(": ");
            self.value(value);
        }
        self.text("\n");
    }

    fn value(&mut self, value: Value<'_>) {
        match value {
            Value::Number(number) => {
                self.number(number, false);
                self.text(" (0x");
                self.number(number, true);
                self.text(")");
            }
            Value::Bits {
                value,
                below,
                width,
            } => {
                self.number(u128::from(value), false);
                self.text(" (bits ");
                self.number(u128::from(below), false);
                self.text("..");
                self.number(u128::from(below.saturating_add(width)), false);
                self.text(")");
            }
            Value::Flag(flag) => self.text(if flag { "yes" } else { "no" }),
            Value::Word(word) => self.text(word),
            Value::Bytes([]) => self.text("(none)"),
            Value::Bytes(bytes) => {
                let mut between = false;
                for &byte in bytes {
                    if self.sound.is_err() {
                        break;
                    }
                    if between {
                        self.text(" ");
                    }
                    self.octet(byte);
                    between = true;
                }
            }
            Value::Text(text) => {
                self.text("\"");
                for &byte in text {
                    if self.sound.is_err() {
                        break;
                    }
                    match byte {
                        b'"' | b'\\' => {
                            self.text("\\");
                            self.character(char::from(byte));
                        }
                        0x20..=0x7e => self.character(char::from(byte)),
                        _ => {
                            self.text("\\x");
                            self.octet(byte);
                        }
                    }
                }
                self.text("\"");
            }
            Value::Missing => self.text("(not in these bytes)"),
        }
    }
}

impl<W: fmt::Write> View for Print<W> {
    fn open(&mut self, name: Name, span: Span) {
        if self.sound.is_ok() {
            self.line(name, span, None);
        }
        self.depth = self.depth.saturating_add(1);
    }
    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        if self.sound.is_ok() {
            self.line(name, span, Some(value));
        }
    }
    fn close(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }
}
