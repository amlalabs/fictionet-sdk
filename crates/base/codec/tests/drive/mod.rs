//! Shared parser, emitter, and view helpers for codec tests.
//!
//! These helpers check that message boundaries and encodings stay the same
//! when input is split or output buffer sizes change.

use core::fmt::Debug;
use fictionet_codec::parse::Feed;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Value, View};
use fictionet_codec::{
    emit::Emit,
    error::Flaw,
    parse::{Fed, Parse},
};
use fictionet_core::Piece;
use std::vec::Vec;

/// Drives several messages through the same parser and the same piece.
///
/// # Errors
///
/// Returns any error reported by the parser.
///
/// # Panics
///
/// Panics if an unfinished parser stops making progress, or a finished parser
/// changes the remaining bytes or produces another output before reset.
pub fn run<P: Parse>(mut parser: P, chunks: &[&[u8]]) -> Result<Vec<Fed<P::Out>>, P::Error> {
    let mut found = Vec::new();
    for chunk in chunks {
        let mut piece = Piece::new(*chunk);
        loop {
            let before = piece.len();
            let progress = parser.feed(&mut piece);
            match parser.next() {
                Some(out) => {
                    let out = out?;
                    let last = out.is_last();
                    found.push(out);
                    if last {
                        let left = piece.len();
                        assert!(!parser.feed(&mut piece));
                        assert!(parser.next().is_none());
                        assert!(parser.end().is_ok());
                        assert_eq!(
                            piece.len(),
                            left,
                            "completed parsers leave the next message alone"
                        );
                        parser.reset();
                        if piece.is_empty() {
                            break;
                        }
                    }
                }
                None if piece.is_empty() => break,
                None => {
                    assert!(progress);
                    assert!(
                        piece.len() < before,
                        "an unfinished parser consumes input or produces output"
                    );
                }
            }
        }
    }
    parser.end()?;
    while let Some(out) = parser.next() {
        found.push(out?);
    }
    Ok(found)
}

/// Checks every pair of cuts, including empty chunks and message boundaries.
///
/// # Errors
///
/// Returns an error if the parse of the whole input fails.
///
/// # Panics
///
/// Panics if cutting the input changes the parse result or violates the
/// parser progress checks.
pub fn same_however_cut<P: Parse>(
    make: impl Fn() -> P,
    input: &[u8],
) -> Result<Vec<Fed<P::Out>>, P::Error>
where
    P::Out: Debug + PartialEq,
    P::Error: Debug + PartialEq,
{
    let whole = run(make(), &[input]);
    for first in 0..=input.len() {
        let (before, rest) = input.split_at(first);
        for second in 0..=rest.len() {
            let (middle, after) = rest.split_at(second);
            assert_eq!(
                run(make(), &[before, middle, after]),
                whole,
                "cuts at {first} and {second}"
            );
        }
    }
    let bytes: Vec<&[u8]> = input.chunks(1).collect();
    assert_eq!(run(make(), &bytes), whole, "one byte per piece");
    whole
}

/// Collects an emitter's output using buffers of the given size.
///
/// # Panics
///
/// Panics if the emitter reports too many bytes, stops making progress before
/// finishing, or reports more output after finishing.
pub fn emit_in<E: Emit>(mut emitter: E, size: usize) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut buffer = vec![0; size];
        let (written, done) = emitter.emit(&mut buffer);
        assert!(written <= size);
        out.extend(buffer.into_iter().take(written));
        if done {
            let (extra, finished) = emitter.emit(&mut []);
            assert!(finished && extra == 0, "finished emitters stay finished");
            return out;
        }
        assert!(written > 0);
    }
}
/// Checks that output is identical at each buffer size.
///
/// # Panics
///
/// Panics if the encoding changes with the buffer size, or if an emitter
/// violates the progress checks.
pub fn same_in_any_room<E: Emit>(make: impl Fn() -> E) -> Vec<u8> {
    let whole = emit_in(make(), 4096);
    for size in 1..=whole.len().saturating_add(1) {
        assert_eq!(
            emit_in(make(), size),
            whole,
            "output room does not change the encoding"
        );
    }
    whole
}

/// What a view was told a field holds, kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kept {
    /// An unsigned numeric field.
    Number(u128),
    /// A bit field within a number.
    Bits {
        /// The field value.
        value: u64,
        /// The number of lower bits.
        below: u32,
        /// The width of the bit field.
        width: u32,
    },
    /// A Boolean flag.
    Flag(bool),
    /// A named value.
    Word(&'static str),
    /// An uninterpreted byte string.
    Bytes(Vec<u8>),
    /// A byte string presented as text.
    Text(Vec<u8>),
    /// An absent field.
    Missing,
}

/// One field a view was shown: the names of the groups it is in and its
/// own, its bytes, and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf {
    /// Group names followed by the field name.
    pub path: Vec<Name>,
    /// The range of bytes presented for the field.
    pub span: Span,
    /// The value presented for the field.
    pub value: Kept,
}

/// A view that keeps what it is shown, and checks as it goes that the
/// tree is well formed: every line is inside the group it is in, and no
/// line starts before the line before it in the same group.
#[derive(Default)]
pub struct Tree {
    /// The groups open now: name, span, and the span of the last line
    /// inside.
    open: Vec<(Name, Span, Option<Span>)>,
    /// Every group that was opened: its path and its span.
    pub groups: Vec<(Vec<Name>, Span)>,
    /// Every field, in the order shown.
    pub leaves: Vec<Leaf>,
}

impl Tree {
    fn path(&self, name: Name) -> Vec<Name> {
        let mut path: Vec<Name> = self.open.iter().map(|(name, _, _)| *name).collect();
        path.push(name);
        path
    }

    #[allow(
        clippy::suspicious_operation_groupings,
        reason = "a line either starts after the one before or is the same span"
    )]
    fn inside(&mut self, name: Name, span: Span) {
        assert!(span.start <= span.end, "{name:?} ends before it starts");
        if let Some((group, within, before)) = self.open.last_mut() {
            assert!(
                within.start <= span.start && span.end <= within.end,
                "{name:?} at {span:?} is outside {group:?} at {within:?}"
            );
            // Bits of one number are lines over the same bytes.
            assert!(
                before.is_none_or(|before| before.end <= span.start || before == span),
                "{name:?} at {span:?} starts before the line before it ended"
            );
            *before = Some(span);
        }
    }

    /// Checks that every group was closed.
    ///
    /// # Panics
    ///
    /// Panics if a group is still open.
    pub fn closed(&self) {
        assert!(self.open.is_empty(), "a group was left open");
    }

    /// The fields with this path of names, in order.
    #[must_use]
    pub fn at(&self, path: &[Name]) -> Vec<&Leaf> {
        self.leaves
            .iter()
            .filter(|leaf| leaf.path == path)
            .collect()
    }

    /// The one field with this path of names.
    ///
    /// # Panics
    ///
    /// Panics unless exactly one field has this path.
    #[must_use]
    pub fn one(&self, path: &[Name]) -> &Leaf {
        match self.at(path).as_slice() {
            [leaf] => leaf,
            found => panic!("{} fields at {path:?}", found.len()),
        }
    }

    /// The one field with this path of names whose bytes are inside
    /// `span`: a field of one of several groups with the same name.
    ///
    /// # Panics
    ///
    /// Panics unless exactly one field with this path is inside the span.
    #[must_use]
    pub fn one_in(&self, path: &[Name], span: Span) -> &Leaf {
        let inside = |leaf: &&Leaf| span.start <= leaf.span.start && leaf.span.end <= span.end;
        match self
            .at(path)
            .into_iter()
            .filter(inside)
            .collect::<Vec<_>>()
            .as_slice()
        {
            [leaf] => leaf,
            found => panic!("{} fields at {path:?} inside {span:?}", found.len()),
        }
    }

    /// The span of the one group with this path of names.
    ///
    /// # Panics
    ///
    /// Panics unless exactly one group has this path.
    #[must_use]
    pub fn group(&self, path: &[Name]) -> Span {
        let found: Vec<Span> = self
            .groups
            .iter()
            .filter(|(at, _)| at == path)
            .map(|(_, span)| *span)
            .collect();
        match found.as_slice() {
            [span] => *span,
            found => panic!("{} groups at {path:?}", found.len()),
        }
    }

    /// Checks that the fields, in order, take every byte of `span` once:
    /// the first starts where it starts, each next one starts where the
    /// one before ended, and the last ends where it ends. Fields that are
    /// bits of one number share its bytes.
    ///
    /// # Panics
    ///
    /// Panics if the fields do not cover the span in order.
    pub fn covers(&self, span: Span) {
        let mut at = span.start;
        let mut number = None;
        for leaf in &self.leaves {
            if matches!(leaf.value, Kept::Bits { .. }) && number == Some(leaf.span) {
                continue;
            }
            assert_eq!(leaf.span.start, at, "{:?} leaves a gap", leaf.path);
            at = leaf.span.end;
            number = Some(leaf.span);
        }
        assert_eq!(at, span.end, "the fields end before their bytes do");
    }
}

impl View for Tree {
    fn open(&mut self, name: Name, span: Span) {
        self.inside(name, span);
        self.groups.push((self.path(name), span));
        self.open.push((name, span, None));
    }

    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        self.inside(name, span);
        let value = match value {
            Value::Number(number) => Kept::Number(number),
            Value::Bits {
                value,
                below,
                width,
            } => Kept::Bits {
                value,
                below,
                width,
            },
            Value::Flag(flag) => Kept::Flag(flag),
            Value::Word(word) => Kept::Word(word),
            Value::Bytes(bytes) => Kept::Bytes(bytes.to_vec()),
            Value::Text(text) => Kept::Text(text.to_vec()),
            Value::Missing => Kept::Missing,
        };
        self.leaves.push(Leaf {
            path: self.path(name),
            span,
            value,
        });
    }

    fn close(&mut self) {
        assert!(
            self.open.pop().is_some(),
            "a group closed that was not open"
        );
    }
}

/// A small generator of varied numbers, the same on every run.
pub struct Varied(
    /// The generator state, initialized with the test's seed.
    pub u64,
);

impl Varied {
    /// Advances the generator and returns its next value.
    pub const fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 ^ self.0 >> 29
    }

    /// The low byte of the next number.
    pub const fn next_u8(&mut self) -> u8 {
        self.next().to_le_bytes()[0]
    }

    /// The low two bytes of the next number.
    pub const fn next_u16(&mut self) -> u16 {
        let [a, b, ..] = self.next().to_le_bytes();
        u16::from_le_bytes([a, b])
    }

    /// The low four bytes of the next number.
    pub const fn next_u32(&mut self) -> u32 {
        let [a, b, c, d, ..] = self.next().to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }

    /// Produces the requested number of bytes.
    pub fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len)
            .map(|_| (self.next() >> 24).to_le_bytes()[0])
            .collect()
    }
}

/// Parses a single complete input and rejects unconsumed bytes.
///
/// # Errors
///
/// Returns the parser error, or a spare-input or cut-input error if the parser
/// leaves bytes unconsumed or has no complete output.
pub fn read<P: Parse>(mut parser: P, bytes: &[u8]) -> Result<P::Out, P::Error>
where
    P::Error: From<Flaw>,
{
    let mut piece = Piece::new(bytes);
    parser.feed(&mut piece);
    parser.end()?;
    if !piece.is_empty() {
        return Err(Flaw::Spare.into());
    }
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(value),
        Some(Err(error)) => Err(error),
        _ => Err(Flaw::Cut.into()),
    }
}
