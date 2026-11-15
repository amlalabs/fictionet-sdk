//! Streams whose buffers are handed over, and the two compositions that
//! build the machine they go on with: `Then` from the machine that
//! finished, `Either` from the facts.

use fictionet_core::{Cx, Driver, Either, Mem, Over, Rise, Size, Then, stream};

use crate::machines::{Carry, Greeter, Mirror, Sink, Sniff};
use crate::send;
use crate::stack::Note;

/// A world with memory for one small buffer and no more. A machine that
/// copied bytes to keep them would need a second buffer.
#[test]
fn a_stream_goes_up_and_comes_back_in_the_buffer_it_arrived_in() {
    let root = Over::new(Mirror::default(), Carry::default());
    let mut world = Driver::new(root, Mem::heap(Size::Small.bytes()));
    for n in 0..20u8 {
        let frame = vec![n; 100];
        assert_eq!(send(&mut world, std::slice::from_ref(&frame)), [frame]);
    }
    assert_eq!(world.dropped, 0);
    assert_eq!(world.mem.used(world.mem.root()), 0);
    assert_eq!(world.mem.audit(), Ok(()));
}

type Upgrade = Then<Greeter, Mirror, fn(Greeter, &Cx) -> Mirror>;

/// The echo that follows the greeting starts with what the greeter was
/// handed and did not use.
fn echo_after(greeter: Greeter, _cx: &Cx) -> Mirror {
    Mirror::with(greeter.rest())
}

fn upgrade() -> Driver<Over<Upgrade, Carry>> {
    let then: Upgrade = Then::new(Greeter::default(), echo_after);
    Driver::new(Over::new(then, Carry::default()), Mem::heap(1 << 16))
}

#[test]
fn the_second_machine_starts_with_the_rest_of_the_firsts_last_buffer() {
    for pieces in [
        vec![&b"hello\nworld"[..], b" and more"],
        vec![b"hel", b"lo\nwor", b"ld"],
        vec![b"hello\n", b"world"],
        vec![b"hello", b"\n", b"world"],
    ] {
        let mut world = upgrade();
        let frames: Vec<Vec<u8>> = pieces.iter().map(|piece| piece.to_vec()).collect();
        let sent = frames.concat();
        let end = sent.iter().position(|&byte| byte == b'\n').unwrap() + 1;
        let back = send(&mut world, &frames).concat();
        assert_eq!(
            back,
            sent[end..],
            "each byte after the line, once, in order"
        );
        assert!(world.root.upper.first().is_none());
        assert!(world.root.upper.second().is_some());
        assert_eq!(world.mem.used(world.mem.root()), 0);
        assert_eq!(world.mem.audit(), Ok(()));
    }
}

#[test]
fn until_the_first_machine_finishes_the_second_does_not_exist() {
    let mut world = upgrade();
    let back = send(&mut world, &[b"no end of line yet".to_vec()]);
    assert!(back.is_empty());
    let greeter = world.root.upper.first().expect("the greeter still runs");
    assert_eq!(greeter.line, b"no end of line yet");
    assert!(world.root.upper.second().is_none());
}

type Choice = fn(&stream::Up<Note>, &Cx) -> Option<Either<Mirror, Sink>>;
type Chooses = Over<Either<Mirror, Sink, Choice>, Over<Sniff, Carry>>;

/// An echo for a stream whose first byte is odd, and a sink for one whose
/// first byte is even. Each is made knowing that byte.
fn by_first(item: &stream::Up<Note>, _cx: &Cx) -> Option<Either<Mirror, Sink>> {
    let Rise::Fact(first) = item else {
        return None;
    };
    Some(if first % 2 == 1 {
        Either::A(Mirror::told(*first))
    } else {
        Either::B(Sink::told(*first))
    })
}

fn chooses() -> Driver<Chooses> {
    let root = Over::new(
        Either::Open(by_first as Choice),
        Over::new(Sniff::default(), Carry::default()),
    );
    Driver::new(root, Mem::heap(1 << 16))
}

#[test]
fn an_either_builds_the_machine_the_fact_chooses_and_no_byte_is_replayed_or_lost() {
    let mut world = chooses();
    assert!(matches!(world.root.upper, Either::Open(_)));
    let frames = [vec![7, 1, 2], vec![3, 4], vec![5]];
    let back = send(&mut world, &frames);
    assert_eq!(back.concat(), frames.concat());
    let Either::A(mirror) = &world.root.upper else {
        panic!("an odd first byte chooses the echo");
    };
    assert_eq!(mirror.first, Some(7), "it was made from the fact");
    assert_eq!(mirror.facts, 0, "and was not given the fact again");
    assert_eq!(world.mem.used(world.mem.root()), 0);

    let mut world = chooses();
    let frames = [vec![8, 1, 2], vec![3, 4]];
    assert!(send(&mut world, &frames).is_empty());
    let Either::B(sink) = &world.root.upper else {
        panic!("an even first byte chooses the sink");
    };
    assert_eq!((sink.first, sink.facts), (Some(8), 0));
    assert_eq!(sink.bytes, 5, "each byte once");
    assert_eq!(world.root.lower.upper.keeps(), 0);
    assert_eq!(world.mem.audit(), Ok(()));
}

/// A choice function that never settles.
fn never(_item: &stream::Up<Note>, _cx: &Cx) -> Option<Either<Mirror, Sink>> {
    None
}

#[test]
fn an_either_that_has_not_chosen_takes_nothing() {
    let root: Chooses = Over::new(
        Either::Open(never as Choice),
        Over::new(Sniff::default(), Carry::default()),
    );
    let mut world = Driver::new(root, Mem::heap(1 << 16));
    let frames = [vec![1, 2], vec![3], vec![4]];
    assert!(send(&mut world, &frames).is_empty());
    assert!(matches!(world.root.upper, Either::Open(_)));
    assert_eq!(
        world.root.lower.upper.keeps(),
        frames.len(),
        "the bytes stay in the machine below"
    );
}
