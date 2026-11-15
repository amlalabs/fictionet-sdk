//! Streams whose buffers are handed over, and the two compositions that
//! build the machine they go on with: `Then` from the machine that
//! finished, including an `Either` selected from the facts.

use core::convert::Infallible;

use fictionet_core::Bytes;
use fictionet_core::{
    Cx, Driver, Either, Fork, In, Input, Machine, Mem, Next, Out, Output, Over, Rise, Size, Then,
};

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

/// Collects a first-byte fact without taking ownership of stream bytes.
#[derive(Default, Fork)]
struct First {
    byte: Option<Note>,
    ready: bool,
}

impl Machine for First {
    type FromBelow = Rise<Bytes, Note>;
    type ToBelow = Bytes;
    type FromAbove = Infallible;
    type ToAbove = Rise<Infallible, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Input::Below(Rise::Fact(byte)) = input {
            self.byte = Some(byte);
        }
        Output::of(Next {
            done: self.ready && self.byte.is_some(),
            ..Next::IDLE
        })
    }
}

type Choice = fn(First, &Cx) -> Either<Mirror, Sink>;
type Chooses = Over<Then<First, Either<Mirror, Sink>, Choice>, Over<Sniff, Carry>>;

#[test]
fn a_delayed_arm_owns_the_unused_remainder_of_the_selecting_buffer() {
    fn after_line(first: Greeter, _cx: &Cx) -> Either<Mirror, Mirror> {
        let byte = first.line.first().copied();
        let mut mirror = Mirror::with(first.rest());
        mirror.first = byte;
        if byte.is_some_and(|byte| byte % 2 == 1) {
            Either::A(mirror)
        } else {
            Either::B(mirror)
        }
    }

    for byte in 0..=u8::MAX {
        let line = [byte, b'\n'];
        let payload = [byte, 1, 2, 3, 4];
        let sent = [line.as_slice(), payload.as_slice()].concat();
        for cut in 0..=sent.len() {
            let (head, tail) = sent.split_at(cut);
            let first = Then::new(Greeter::default(), after_line);
            let mut world = Driver::new(Over::new(first, Carry::default()), Mem::heap(1 << 16));
            let back = send(&mut world, &[head.to_vec(), tail.to_vec()]);
            // A newline in the selecting byte ends the line immediately.
            let rest = if byte == b'\n' {
                &sent[1..]
            } else {
                payload.as_slice()
            };
            assert_eq!(back.concat(), rest, "the owned remainder is delivered once");
            match world.root.upper.second() {
                Some(Either::A(mirror)) => {
                    assert!(byte % 2 == 1);
                    assert_eq!(mirror.first, Some(byte));
                }
                Some(Either::B(mirror)) => {
                    assert!(byte % 2 == 0);
                    assert_eq!(mirror.first, Some(byte));
                }
                None => assert!(world.root.upper.second().is_some()),
            }
            assert!(world.mem.used(world.mem.root()) == 0);
            assert!(world.mem.audit().is_ok());
        }
    }
}

/// Only the selected arm is constructed, with the fact collected by the first machine.
fn by_first(first: First, _cx: &Cx) -> Either<Mirror, Sink> {
    match first.byte {
        Some(byte) if byte % 2 == 1 => Either::A(Mirror::told(byte)),
        Some(byte) => Either::B(Sink::told(byte)),
        None => Either::B(Sink::default()),
    }
}

fn chooses() -> Driver<Chooses> {
    let root = Over::new(
        Then::new(
            First {
                ready: true,
                ..First::default()
            },
            by_first as Choice,
        ),
        Over::new(Sniff::default(), Carry::default()),
    );
    Driver::new(root, Mem::heap(1 << 16))
}

#[test]
fn delayed_choice_uses_the_fact_at_construction_and_delivers_every_byte_once() {
    for byte in 0..=u8::MAX {
        let mut world = chooses();
        assert!(world.root.upper.second().is_none());
        let frames = [vec![byte, 1, 2], vec![3, 4], vec![5]];
        let back = send(&mut world, &frames);
        match world.root.upper.second() {
            Some(Either::A(mirror)) => {
                assert!(byte % 2 == 1);
                assert_eq!(back.concat(), frames.concat());
                assert_eq!(mirror.first, Some(byte), "constructed from the fact");
                assert!(mirror.facts == 0, "the construction fact is consumed once");
            }
            Some(Either::B(sink)) => {
                assert!(byte % 2 == 0);
                assert!(back.is_empty());
                assert_eq!(sink.first, Some(byte), "constructed from the fact");
                assert!(sink.facts == 0, "the construction fact is consumed once");
                assert_eq!(sink.bytes, frames.iter().map(Vec::len).sum::<usize>());
            }
            None => assert!(world.root.upper.second().is_some()),
        }
        assert!(world.root.lower.upper.keeps() == 0);
        assert!(world.mem.used(world.mem.root()) == 0);
        assert!(world.mem.audit().is_ok());
    }
}

#[test]
fn until_the_first_machine_finishes_bytes_stay_below_and_neither_arm_exists() {
    let root: Chooses = Over::new(
        Then::new(First::default(), by_first as Choice),
        Over::new(Sniff::default(), Carry::default()),
    );
    let mut world = Driver::new(root, Mem::heap(1 << 16));
    let frames = [vec![1, 2], vec![3], vec![4]];
    assert!(send(&mut world, &frames).is_empty());
    assert!(
        world
            .root
            .upper
            .first()
            .is_some_and(|first| first.byte.is_some())
    );
    assert!(world.root.upper.second().is_none());
    assert_eq!(
        world.root.lower.upper.keeps(),
        frames.len(),
        "the bytes stay in the machine below"
    );
}
