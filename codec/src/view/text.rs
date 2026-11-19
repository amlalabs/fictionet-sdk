//! The parts of views that compare or print text: equality of names and
//! values (their words are `str`) and the indented text printer. Aeneas's
//! library models no `str` or `fmt::Write` operation, so `cargo xtask aeneas`
//! leaves this module out of codec's translation; no parse or emit path uses it.

use super::{Name, Value, View};
use crate::parse::Span;
use core::fmt;

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Is(a), Self::Is(b)) => <str as PartialEq>::eq(a, b),
            (Self::Nth(a), Self::Nth(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Name {}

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

impl Eq for Value<'_> {}

/// Write a packet tree as indented text, preserving the first output error.
#[derive(Debug)]
pub struct Print<W> {
    out: W,
    depth: usize,
    sound: fmt::Result,
}

impl<W: fmt::Write> Print<W> {
    /// A printer that writes to `out`, starting with no indent.
    pub const fn new(out: W) -> Self {
        Self {
            out,
            depth: 0,
            sound: Ok(()),
        }
    }
    /// The writer, with every line printed so far.
    ///
    /// # Errors
    ///
    /// Returns the first [`fmt::Error`] that writing to `out` gave. The
    /// printer writes nothing more after that error.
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
                *slot = (number % radix).to_le_bytes()[0];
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
            Value::Bytes([]) => self.text("(none)"),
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
