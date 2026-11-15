//! Views of the building blocks: each thing a parser finds is shown on
//! the bytes it was read from, what an emitter wrote is shown by reading
//! it back, and a printed view has one line for each group and field.

mod drive;

use drive::{Kept, Tree, Varied, emit_in};
use fictionet_codec::ber::{Base128, Length, PutBase128};
use fictionet_codec::emit::{PutBytes, PutLine, PutUint};
use fictionet_codec::layout::{Layout, Prefixed};
use fictionet_codec::leb128::{Leb128, PutLeb128};
use fictionet_codec::parse::{
    Alt, Array, Be, Bytes, Le, Repeat, Rest, Seq, Side, Span, Uint, Until,
};
use fictionet_codec::view::{Moved, Name, Place, Print, Show, View, read};
use fictionet_codec::{Fed, Parse};

/// The view of the one value `parser` reads from all of `input`.
fn viewed<P: Show>(mut parser: P, input: &[u8]) -> Tree
where
    P::Error: core::fmt::Debug,
{
    let mut tree = Tree::default();
    let end = read(&mut parser, input, 0, &mut tree).expect("a value");
    assert_eq!(end, input.len(), "the value takes every byte");
    tree.closed();
    tree
}

fn whole(input: &[u8]) -> Span {
    Span {
        start: 0,
        end: input.len(),
    }
}

#[test]
fn a_list_of_numbers_and_lines_is_shown_value_by_value() {
    let mut varied = Varied(51);
    let mut input = Vec::new();
    let mut made = Vec::new();
    for _ in 0..4 {
        let number = varied.next() as u16;
        let length = (varied.next() % 9) as usize;
        let line: Vec<u8> = varied
            .bytes(length)
            .into_iter()
            .map(|byte| b'a' + byte % 26)
            .collect();
        let start = input.len();
        input.extend(number.to_be_bytes());
        input.extend(&line);
        input.push(b'\n');
        made.push((start, number, line));
    }
    let item = Seq::new(Uint::<2, Be, u16>::new(), Until::<b'\n', 16>::new());
    let tree = viewed(Repeat::new(item, made.len()), &input);
    for (nth, (start, number, line)) in made.iter().enumerate() {
        let shown = tree.one(&[Name::Nth(nth), Name::Is("number")]);
        assert_eq!(shown.value, Kept::Number((*number).into()));
        assert_eq!(
            shown.span,
            Span {
                start: *start,
                end: start + 2
            }
        );
        // A line is shown without the byte that ends it.
        let shown = tree.one(&[Name::Nth(nth), Name::Is("line")]);
        assert_eq!(shown.value, Kept::Text(line.clone()));
        assert_eq!(&input[shown.span.start..shown.span.end], &line[..]);
        assert_eq!(input[shown.span.end], b'\n');
    }
    assert_eq!(tree.leaves.len(), 2 * made.len());
}

#[test]
fn payload_is_shown_piece_by_piece_on_its_own_bytes() {
    let mut varied = Varied(52);
    let input = varied.bytes(40);
    // A fixed field, a counted payload, then a payload to the end.
    let parser = Seq::new(Array::<6>::new(), Seq::new(Bytes::new(10), Rest::new()));
    let tree = viewed(parser, &input);
    let pieces: Vec<Vec<u8>> = tree
        .leaves
        .iter()
        .map(|leaf| {
            assert_eq!(leaf.path, [Name::Is("bytes")]);
            let Kept::Bytes(bytes) = &leaf.value else {
                panic!("payload is bytes");
            };
            assert_eq!(bytes, &input[leaf.span.start..leaf.span.end]);
            bytes.clone()
        })
        .collect();
    assert_eq!(pieces.concat(), input);
    tree.covers(whole(&input));
}

#[test]
fn one_of_two_is_shown_by_the_parser_that_was_chosen() {
    let pick = |byte: u8| Some(if byte < 0x80 { Side::A } else { Side::B });
    let make = || Alt::new(Uint::<1, Be, u8>::new(), Uint::<4, Le, u32>::new(), pick);
    let small = viewed(make(), &[0x12]);
    assert_eq!(small.one(&[Name::Is("number")]).value, Kept::Number(0x12));
    let wide = viewed(make(), &[0x90, 1, 2, 3]);
    let shown = wide.one(&[Name::Is("number")]);
    assert_eq!(shown.value, Kept::Number(0x0302_0190));
    assert_eq!(shown.span, Span { start: 0, end: 4 });
}

#[test]
fn a_line_cut_across_inputs_is_shown_whole() {
    let mut lines = Until::<b'\n', 16>::new();
    assert!(matches!(lines.feed(b"cut in "), Ok((7, Fed::Nothing))));
    let input = b"two\nrest";
    let Ok((used, Fed::Last(line))) = lines.feed(input) else {
        panic!("a line ends in this input");
    };
    // The viewer has only the second input. The line is in neither input
    // whole, so it is placed on every byte of this input that it used.
    let at = Span {
        start: 0,
        end: used,
    };
    let mut tree = Tree::default();
    lines.show(&line, Place { input, fed: 0, at }, &mut tree);
    let shown = tree.one(&[Name::Is("line")]);
    assert_eq!(shown.value, Kept::Text(b"cut in two".to_vec()));
    assert_eq!(shown.span, at);
}

#[test]
fn what_an_emitter_wrote_is_shown_by_the_parser_that_reads_it_back() {
    let mut varied = Varied(53);
    for _ in 0..50 {
        let number = varied.next() >> (varied.next() % 64);

        let wire = emit_in(PutUint::<4, Le>::new(number), 3);
        let tree = viewed(Uint::<4, Le, u32>::new(), &wire);
        assert_eq!(
            tree.one(&[Name::Is("number")]).value,
            Kept::Number(u128::from(number as u32))
        );
        tree.covers(whole(&wire));

        let wire = emit_in(PutLeb128::new(number), 2);
        let tree = viewed(Leb128::new(10, u64::MAX), &wire);
        assert_eq!(
            tree.one(&[Name::Is("number")]).value,
            Kept::Number(number.into())
        );
        tree.covers(whole(&wire));

        let wide = u128::from(number) << (varied.next() % 60);
        let wire = emit_in(
            PutBase128::new(wide, u128::MAX).expect("within the most"),
            2,
        );
        let tree = viewed(Base128::new(u128::MAX), &wire);
        assert_eq!(tree.one(&[Name::Is("number")]).value, Kept::Number(wide));
        tree.covers(whole(&wire));
    }

    let line = b"a line of text";
    let wire = emit_in(PutLine::<b'\n'>::new(line).expect("no newline in it"), 5);
    let tree = viewed(Until::<b'\n', 32>::new(), &wire);
    assert_eq!(
        tree.one(&[Name::Is("line")]).value,
        Kept::Text(line.to_vec())
    );

    // Bytes after their length, written by hand and read by the layout's
    // wire type.
    let payload = varied.bytes(9);
    let mut wire = emit_in(PutUint::<2, Be>::new(payload.len() as u64), 1);
    wire.extend(emit_in(PutBytes::new(&payload), 4));
    type Counted = Prefixed<fictionet_codec::layout::Int<u16, Be>>;
    let tree = viewed(Counted::parser(), &wire);
    let bytes = [Name::Is("bytes"), Name::Is("bytes")];
    assert_eq!(tree.one(&bytes).value, Kept::Bytes(payload));
    tree.covers(whole(&wire));
}

#[test]
fn a_ber_length_is_shown_as_its_number_or_as_indefinite() {
    let tree = viewed(Length::new(4, false), &[0x82, 0x01, 0x00]);
    assert_eq!(tree.one(&[Name::Is("length")]).value, Kept::Number(256));
    let tree = viewed(Length::new(4, false), &[0x80]);
    assert_eq!(
        tree.one(&[Name::Is("length")]).value,
        Kept::Word("indefinite")
    );
}

#[test]
fn a_moved_view_shows_the_same_tree_that_many_bytes_on() {
    let mut varied = Varied(54);
    let input = varied.bytes(24);
    let make = || Repeat::new(Uint::<3, Be, u32>::new(), 8);
    let plain = viewed(make(), &input);
    for by in [0usize, 1, 7, 1000] {
        let mut tree = Tree::default();
        let mut moved = Moved::new(&mut tree, by);
        read(&mut make(), &input, 0, &mut moved).expect("eight numbers");
        tree.closed();
        assert_eq!(tree.leaves.len(), plain.leaves.len());
        for (far, near) in tree.leaves.iter().zip(&plain.leaves) {
            assert_eq!((&far.path, &far.value), (&near.path, &near.value));
            assert_eq!(far.span.start, near.span.start + by);
            assert_eq!(far.span.end, near.span.end + by);
        }
    }
}

/// A view that shows two views the same things.
struct Both<'a, A, B>(&'a mut A, &'a mut B);

impl<A: View, B: View> View for Both<'_, A, B> {
    fn open(&mut self, name: Name, span: Span) {
        self.0.open(name, span);
        self.1.open(name, span);
    }

    fn field(&mut self, name: Name, span: Span, value: fictionet_codec::view::Value<'_>) {
        self.0.field(name, span, value);
        self.1.field(name, span, value);
    }

    fn close(&mut self) {
        self.0.close();
        self.1.close();
    }
}

#[test]
fn a_printed_view_has_one_line_for_each_group_and_field_set_in_by_its_depth() {
    let mut varied = Varied(55);
    let input = varied.bytes(12);
    let item = Seq::new(Uint::<1, Be, u8>::new(), Array::<2>::new());
    let mut tree = Tree::default();
    let mut print = Print::new(String::new());
    let mut both = Both(&mut tree, &mut print);
    read(&mut Repeat::new(item, 4), &input, 0, &mut both).expect("four items");
    let text = print.finish().expect("a string takes every line");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), tree.groups.len() + tree.leaves.len());
    // A group's line is set in two spaces for each group it is in, and a
    // field's two for each group it is in.
    let mut groups = tree.groups.iter();
    let mut leaves = tree.leaves.iter();
    for line in lines {
        let depth = (line.len() - line.trim_start().len()) / 2;
        let span = if line.contains(": ") {
            let leaf = leaves.next().expect("a line for each field");
            assert_eq!(depth, leaf.path.len() - 1);
            leaf.span
        } else {
            let (path, span) = groups.next().expect("a line for each group");
            assert_eq!(depth, path.len() - 1);
            *span
        };
        assert!(line.contains(&format!("[{}..{}]", span.start, span.end)));
    }
}
