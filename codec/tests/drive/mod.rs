#![allow(dead_code)]
use core::fmt::Debug;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Value, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Piece, Time};
use std::vec::Vec;

/// Drives several messages through the same parser and the same piece.
pub fn run<P: Parse>(mut parser: P, chunks: &[&[u8]]) -> Result<Vec<Fed<P::Out>>, P::Error> {
    let mut found = Vec::new();
    for chunk in chunks {
        let mut piece = Piece::new(*chunk);
        loop {
            let before = piece.len();
            let progress = parser.step(Time(7), &mut piece);
            match parser.next() {
                Some(out) => {
                    let out = out?;
                    let last = out.is_last();
                    found.push(out);
                    if last {
                        let left = piece.len();
                        assert!(parser.step(Time(7), &mut piece).is_none());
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
                    assert!(progress.is_some());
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
    Number(u128),
    Bits { value: u64, below: u32, width: u32 },
    Flag(bool),
    Word(&'static str),
    Bytes(Vec<u8>),
    Text(Vec<u8>),
    Missing,
}

/// One field a view was shown: the names of the groups it is in and its
/// own, its bytes, and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf {
    pub path: Vec<Name>,
    pub span: Span,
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
    pub fn closed(&self) {
        assert!(self.open.is_empty(), "a group was left open");
    }

    /// The fields with this path of names, in order.
    pub fn at(&self, path: &[Name]) -> Vec<&Leaf> {
        self.leaves
            .iter()
            .filter(|leaf| leaf.path == path)
            .collect()
    }

    /// The one field with this path of names.
    pub fn one(&self, path: &[Name]) -> &Leaf {
        match self.at(path).as_slice() {
            [leaf] => leaf,
            found => panic!("{} fields at {path:?}", found.len()),
        }
    }

    /// The one field with this path of names whose bytes are inside
    /// `span`: a field of one of several groups with the same name.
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
pub struct Varied(pub u64);

impl Varied {
    pub fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 ^ self.0 >> 29
    }

    pub fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() >> 24) as u8).collect()
    }
}
