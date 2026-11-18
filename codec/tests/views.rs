//! Views of parsed messages: the fields they show, their spans and values,
//! and the tree a printed view keeps.

mod drive;
use drive::{Kept, Tree, emit_in};
use fictionet_codec::ber::{Base128, PutBase128};
use fictionet_codec::layout::{Layout, ToEnd};
use fictionet_codec::leb128::{Leb128, PutLeb128};
use fictionet_codec::parse::{Be, Repeat, Seq, Span, Uint, Until};
use fictionet_codec::view::{Moved, Name, Place, Print, read};
use fictionet_codec::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};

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
fn end_outputs_survive_until_the_owner_takes_them() -> Result<
    (),
    fictionet_codec::parse::SeqError<fictionet_codec::parse::UintError, fictionet_codec::Flaw>,
> {
    let input = b"\x09payload";
    let mut parser = Seq::new(Uint::<1, Be>::new(), ToEnd::parser());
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
