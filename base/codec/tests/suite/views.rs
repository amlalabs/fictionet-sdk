//! Views of parsed messages: the fields they show, their spans and values,
//! and the tree a printed view keeps.

use crate::drive;
use drive::{Kept, Tree, emit_in};
use fictionet_codec::ber::{Base128, PutBase128};
use fictionet_codec::leb128::{Leb128, PutLeb128};
use fictionet_codec::parse::{Be, Bytewise, Repeat, Seq, Span, Uint, Until, pull};
use fictionet_codec::view::{Moved, Name, Place, Print, View, read};
use fictionet_codec::{Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};

/// Every byte to the end of the input: a parser whose only output comes
/// from `end`, with the span of the bytes it counted.
#[derive(Debug, Default)]
struct Tail {
    len: usize,
    given: bool,
    out: Option<Result<Fed<Span>, Flaw>>,
}

impl Bytewise for Tail {
    fn full(&self) -> bool {
        self.given
    }
    fn byte(&mut self, _: u8) {
        self.run(&[0]);
    }
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.given {
            return 0;
        }
        self.len = self.len.saturating_add(bytes.len());
        bytes.len()
    }
}

impl SM<u8> for Tail {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Span>, Flaw>> for Tail {
    fn next(&mut self) -> Option<Result<Fed<Span>, Flaw>> {
        self.out.take()
    }
}

impl Parse for Tail {
    type Out = Span;
    type Error = Flaw;
    fn end(&mut self) -> Result<(), Flaw> {
        if !self.given {
            self.out = Some(Ok(Fed::Last(Span {
                start: 0,
                end: self.len,
            })));
            self.given = true;
        }
        Ok(())
    }
    fn reset(&mut self) {
        *self = Self::default();
    }
    fn show<V: View>(&self, _: &Span, place: Place<'_>, output: &mut V) {
        output.field(Name::Is("bytes"), place.at, place.bytes(place.at));
    }
}

#[test]
fn split_lines_are_shown_from_the_owners_bytes() -> Result<(), fictionet_codec::parse::LineError> {
    let input = b"a line across pieces\nnext";
    let end = input
        .iter()
        .position(|byte| *byte == b'\n')
        .into_iter()
        .sum::<usize>();
    for cut in 0..=end {
        let (before, after) = input.split_at(cut);
        let mut parser = Until::<b'\n'>::new();
        parser.step(Time(0), &mut Piece::new(before));
        let mut piece = Piece::new(after);
        parser.step(Time(0), &mut piece);
        let out = parser.next().transpose()?;
        assert!(out.is_some());
        if let Some(Fed::Last(span)) = out {
            let mut tree = Tree::default();
            parser.show(
                &span,
                Place {
                    input,
                    fed: 0,
                    at: Span {
                        start: 0,
                        end: end.saturating_add(1),
                    },
                },
                &mut tree,
            );
            tree.closed();
            assert!(
                matches!(tree.leaves.as_slice(), [leaf] if matches!(&leaf.value, Kept::Text(bytes) if Some(bytes.as_slice()) == span.of(input)))
            );
        }
        assert_eq!(piece.start().saturating_add(cut), end.saturating_add(1));
    }
    Ok(())
}

#[test]
fn numeric_views_show_the_values_given_to_the_emitters()
-> Result<(), fictionet_codec::ber::Base128Error> {
    for number in [0u64, 127, 128, u64::MAX] {
        let wire = emit_in(PutLeb128::new(number), 1);
        let mut tree = Tree::default();
        assert_eq!(
            read(&mut Leb128::new(10, u64::MAX), &wire, 0, &mut tree).ok(),
            Some(wire.len())
        );
        assert!(
            matches!(tree.leaves.as_slice(), [leaf] if leaf.value == Kept::Number(number.into()))
        );
        let wire = emit_in(PutBase128::new(number.into(), u128::MAX)?, 1);
        let mut tree = Tree::default();
        assert_eq!(
            read(&mut Base128::new(u128::MAX), &wire, 0, &mut tree)?,
            wire.len()
        );
        assert!(
            matches!(tree.leaves.as_slice(), [leaf] if leaf.value == Kept::Number(number.into()))
        );
    }
    Ok(())
}

#[test]
fn sequential_and_repeated_values_show_contiguous_fields() -> Result<
    (),
    fictionet_codec::parse::RepeatError<
        fictionet_codec::parse::SeqError<
            fictionet_codec::parse::UintError,
            fictionet_codec::parse::LineError,
        >,
    >,
> {
    let input = b"\0\x01one\n\0\x02two\n";
    let item = Seq::new(Uint::<2, Be, u16>::new(), Until::<b'\n'>::new());
    let mut tree = Tree::default();
    assert_eq!(
        read(&mut Repeat::new(item, 2), input, 0, &mut tree)?,
        input.len()
    );
    tree.closed();
    for leaf in &tree.leaves {
        assert!(leaf.span.of(input).is_some());
        if let Kept::Text(bytes) = &leaf.value {
            assert_eq!(Some(bytes.as_slice()), leaf.span.of(input));
        }
    }
    assert_eq!(tree.leaves.len(), 4);
    Ok(())
}

#[test]
fn end_outputs_survive_until_the_owner_takes_them()
-> Result<(), fictionet_codec::parse::SeqError<fictionet_codec::parse::UintError, Flaw>> {
    let input = b"\x09payload";
    let mut parser = Seq::new(Uint::<1, Be>::new(), Tail::default());
    let mut tree = Tree::default();
    assert_eq!(read(&mut parser, input, 0, &mut tree)?, input.len());
    tree.closed();
    assert!(
        tree.leaves
            .iter()
            .any(|leaf| matches!(&leaf.value, Kept::Bytes(bytes) if input.ends_with(bytes)))
    );
    assert!(parser.next().is_none());
    Ok(())
}

#[test]
fn moved_views_preserve_values_and_printed_views_preserve_tree_shape()
-> Result<(), fictionet_codec::parse::UintError> {
    let input = 123_456_u32.to_be_bytes();
    let mut tree = Tree::default();
    read(&mut Uint::<4, Be>::new(), &input, 0, &mut tree)?;
    for by in [0usize, 1, 1000] {
        let mut moved = Moved::new(Tree::default(), by);
        read(&mut Uint::<4, Be>::new(), &input, 0, &mut moved)?;
        let moved = moved.finish();
        for (far, near) in moved.leaves.iter().zip(&tree.leaves) {
            assert_eq!(far.value, near.value);
            assert_eq!(Some(far.span), near.span.shifted(by));
        }
    }
    let mut print = Print::new(String::new());
    read(&mut Uint::<4, Be>::new(), &input, 0, &mut print)?;
    let text = print.finish();
    assert!(text.is_ok());
    if let Ok(text) = text {
        assert_eq!(text.lines().count(), tree.leaves.len() + tree.groups.len());
    }
    assert!(
        tree.leaves
            .iter()
            .all(|leaf| leaf.path.contains(&Name::Is("number")))
    );
    Ok(())
}
