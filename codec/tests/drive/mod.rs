//! What the tests share: a driver for parsers, one for emitters, and a
//! source of varied bytes.

#![allow(dead_code)]

use core::fmt::Debug;
use std::string::String;
use std::vec::Vec;

use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Value, View};
use fictionet_codec::{Emit, Fed, Parse};

/// What a parser found, in a form that does not depend on where the input
/// was cut: payload as its bytes, anything else as a note.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Token {
    Data(Vec<u8>),
    Mark(String),
}

/// Reads a stream of values: feeds each chunk in turn, as the module docs
/// of `parse` say to, resets the parser after each value, and says the
/// input is over after the last chunk. It gathers what `note` makes of each
/// thing found: `note` is told whether the thing is the last of its value.
/// Payload found in pieces is joined, so two runs compare equal when they
/// found the same things.
///
/// After every last output it checks that the parser gives nothing more
/// until it is reset.
pub fn run<P, F>(parser: &mut P, chunks: &[&[u8]], mut note: F) -> Result<Vec<Token>, P::Error>
where
    P: Parse,
    P::Error: Debug,
    F: for<'a> FnMut(&P, &'a [u8], P::Out<'a>, bool, &mut Vec<Token>),
{
    let mut tokens = Vec::new();
    for chunk in chunks {
        let mut rest: &[u8] = chunk;
        loop {
            let (used, fed) = parser.feed(rest)?;
            assert!(used <= rest.len(), "a feed used more than it was given");
            let last = fed.is_last();
            let found = fed.found();
            assert!(
                rest.is_empty() || used > 0 || found.is_some(),
                "a feed with input used nothing and found nothing"
            );
            let nothing = found.is_none();
            if let Some(found) = found {
                note(parser, rest, found, last, &mut tokens);
            }
            rest = &rest[used..];
            if last {
                assert!(
                    matches!(parser.feed(rest), Ok((0, Fed::Nothing))),
                    "a finished parser used or found something"
                );
                assert!(
                    matches!(parser.end(), Ok(None)),
                    "a finished parser found something at the end"
                );
                parser.reset();
            }
            if rest.is_empty() && (last || nothing) {
                break;
            }
        }
    }
    if let Some(found) = parser.end()? {
        note(parser, &[], found, true, &mut tokens);
        assert!(
            matches!(parser.end(), Ok(None)),
            "a finished parser found something at the end"
        );
    }
    let mut joined: Vec<Token> = Vec::new();
    for token in tokens {
        match (joined.last_mut(), token) {
            (_, Token::Data(more)) if more.is_empty() => {}
            (Some(Token::Data(data)), Token::Data(more)) => data.extend(more),
            (_, token) => joined.push(token),
        }
    }
    Ok(joined)
}

/// Checks that feeding `input` whole and feeding it cut at every position
/// find the same things, and gives what they found.
pub fn same_however_cut<P, F>(
    make: impl Fn() -> P,
    input: &[u8],
    note: F,
) -> Result<Vec<Token>, P::Error>
where
    P: Parse,
    P::Error: Debug + PartialEq,
    F: for<'a> FnMut(&P, &'a [u8], P::Out<'a>, bool, &mut Vec<Token>) + Copy,
{
    let whole = run(&mut make(), &[input], note);
    for cut in 0..=input.len() {
        let (before, after) = input.split_at(cut);
        let pieces = run(&mut make(), &[before, after], note);
        assert_eq!(pieces, whole, "cut at {cut} of {input:?}");
    }
    if !input.is_empty() {
        let single: Vec<&[u8]> = input.chunks(1).collect();
        assert_eq!(run(&mut make(), &single, note), whole, "one byte at a time");
    }
    whole
}

/// Writes everything an emitter holds into buffers of `size` bytes.
pub fn emit_in<E: Emit>(mut emitter: E, size: usize) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut buffer = vec![0xa5; size];
        let (written, done) = emitter.emit(&mut buffer);
        assert!(written <= size, "an emitter wrote past its room");
        out.extend_from_slice(&buffer[..written]);
        if done {
            assert_eq!(
                emitter.emit(&mut buffer),
                (0, true),
                "a finished emitter wrote more"
            );
            return out;
        }
        assert!(written > 0, "an emitter with room wrote nothing");
    }
}

/// Checks that an emitter writes the same bytes into buffers of every size
/// from one byte up as into one large buffer, and gives those bytes.
pub fn same_in_any_room<E: Emit>(make: impl Fn() -> E) -> Vec<u8> {
    let whole = emit_in(make(), 4096);
    for size in 1..=whole.len() + 1 {
        assert_eq!(emit_in(make(), size), whole, "buffers of {size}");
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
