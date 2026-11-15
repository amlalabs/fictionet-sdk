//! What the tests share: a driver for parsers, one for emitters, and a
//! source of varied bytes.

#![allow(dead_code)]

use core::fmt::Debug;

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
