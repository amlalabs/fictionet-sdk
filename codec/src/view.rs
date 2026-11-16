//! Packet views borrow the bytes from their owner.

use crate::layout::Layout;
use crate::parse::{Parse, Span, rest};
use core::fmt;
use fictionet_core::{Piece, Time};

#[derive(Clone, Copy, Eq)]
pub enum Name {
    Is(&'static str),
    Nth(usize),
}

#[derive(Clone, Copy, Eq)]
pub enum Value<'a> {
    Number(u128),
    Bits { value: u64, below: u32, width: u32 },
    Flag(bool),
    Word(&'static str),
    Bytes(&'a [u8]),
    Text(&'a [u8]),
    Missing,
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Is(a), Self::Is(b)) => <str as PartialEq>::eq(a, b),
            (Self::Nth(a), Self::Nth(b)) => a == b,
            _ => false,
        }
    }
}

impl PartialEq for Value<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Number(a), Self::Number(b)) => a == b,
            (
                Self::Bits {
                    value: a,
                    below: ab,
                    width: aw,
                },
                Self::Bits {
                    value: b,
                    below: bb,
                    width: bw,
                },
            ) => a == b && ab == bb && aw == bw,
            (Self::Flag(a), Self::Flag(b)) => a == b,
            (Self::Word(a), Self::Word(b)) => <str as PartialEq>::eq(a, b),
            (Self::Bytes(a), Self::Bytes(b)) | (Self::Text(a), Self::Text(b)) => {
                <[u8] as PartialEq>::eq(a, b)
            }
            (Self::Missing, Self::Missing) => true,
            _ => false,
        }
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_name(*self, f)
    }
}

fn debug_name(name: Name, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match name {
        Name::Is(name) => {
            f.write_str("Is(")?;
            <str as fmt::Debug>::fmt(name, f)?;
            f.write_str(")")
        }
        Name::Nth(nth) => {
            f.write_str("Nth(")?;
            fmt::Debug::fmt(&nth, f)?;
            f.write_str(")")
        }
    }
}

impl fmt::Debug for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_value(*self, f)
    }
}

fn debug_value(value: Value<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match value {
        Value::Number(number) => {
            f.write_str("Number(")?;
            fmt::Debug::fmt(&number, f)?;
            f.write_str(")")
        }
        Value::Bits {
            value,
            below,
            width,
        } => {
            #[derive(Debug)]
            #[expect(dead_code, reason = "Fields are read by the derived formatter.")]
            struct Bits {
                value: u64,
                below: u32,
                width: u32,
            }
            fmt::Debug::fmt(
                &Bits {
                    value,
                    below,
                    width,
                },
                f,
            )
        }
        Value::Flag(flag) => {
            f.write_str("Flag(")?;
            fmt::Debug::fmt(&flag, f)?;
            f.write_str(")")
        }
        Value::Word(word) => {
            f.write_str("Word(")?;
            <str as fmt::Debug>::fmt(word, f)?;
            f.write_str(")")
        }
        Value::Bytes(bytes) => {
            f.write_str("Bytes(")?;
            <[u8] as fmt::Debug>::fmt(bytes, f)?;
            f.write_str(")")
        }
        Value::Text(text) => {
            f.write_str("Text(")?;
            <[u8] as fmt::Debug>::fmt(text, f)?;
            f.write_str(")")
        }
        Value::Missing => f.write_str("Missing"),
    }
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
        let mut depth = 0usize;
        while depth < self.depth && self.sound.is_ok() {
            self.text("  ");
            depth = depth.saturating_add(1);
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
        match value {
            Some(value) => {
                self.text(": ");
                self.value(value);
                self.text("\n");
            }
            None => self.text("\n"),
        }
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
            Value::Bytes(bytes) if bytes.is_empty() => self.text("(none)"),
            Value::Bytes(bytes) => {
                let mut at = 0usize;
                while at < bytes.len() && self.sound.is_ok() {
                    if let Some(byte) = bytes.get(at).copied() {
                        if at != 0 {
                            self.text(" ");
                        }
                        self.octet(byte);
                    }
                    at = at.saturating_add(1);
                }
            }
            Value::Text(text) => {
                self.character(char::from(34));
                let mut at = 0usize;
                while at < text.len() && self.sound.is_ok() {
                    if let Some(byte) = text.get(at).copied() {
                        match byte {
                            b'"' | b'\\' => {
                                self.character(char::from(92));
                                self.character(char::from(byte));
                            }
                            0x20..=0x7e => self.character(char::from(byte)),
                            _ => {
                                self.text("\\x");
                                self.octet(byte);
                            }
                        }
                    }
                    at = at.saturating_add(1);
                }
                self.character(char::from(34));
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
