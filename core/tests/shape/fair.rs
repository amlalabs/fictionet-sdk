//! Steps with no count. A step is a bounded amount of work, a machine
//! with more to do is stepped again, and children take turns: a child
//! with a great deal to do holds no other child back, and the world still
//! runs until nothing at that time is left.

use fictionet_core::Buffer;
use fictionet_core::{Cx, Driver, Each, Input, Machine, Mem, Over, Rise, Told};

use crate::machines::{Burst, Pass, Tag};
use crate::stack::Note;
use crate::{Hand, T0, step};

type Make<C> = fn(&u8, &Cx) -> Option<C>;

fn burst(_key: &u8, _cx: &Cx) -> Option<Burst> {
    Some(Burst::default())
}

/// A source over a machine that keeps whatever it is given, so the
/// source has something to carry inside its own child for as long as it
/// has frames.
type Piped = Over<Burst, Pass>;

fn piped(_key: &u8, _cx: &Cx) -> Option<Piped> {
    Some(Over::new(Burst::default(), Pass::new(usize::MAX)))
}

/// A frame that arms the source of `key` with `count` frames, due one
/// nanosecond on.
fn arm(key: u8, count: u16) -> Vec<u8> {
    let [high, low] = count.to_be_bytes();
    vec![key, high, low, 1]
}

/// Arms a busy child with `busy` frames and a quiet child with one, lets
/// their time come, and returns the frames the world then sends in one
/// call.
fn race<C>(make: Make<C>, busy: u16) -> Vec<Vec<u8>>
where
    C: Machine<
            FromBelow = fictionet_core::Rise<Buffer, Note>,
            ToBelow = fictionet_core::Buffer,
            Fact = Note,
        >,
    C::LowerKey: Copy,
    C::UpperKey: Copy,
    C::FromAbove: fictionet_core::Lossy,
{
    let mut world = Driver::new(
        Over::new(Each::new(make).lossy(), Tag::at(0)),
        Mem::heap(1 << 20),
    );
    let (quiet, at) = step(&mut world, T0, &[arm(1, busy), arm(2, 1)]);
    assert!(quiet.is_empty(), "nothing is due yet");
    let at = at.expect("the children asked for a time");
    let (out, next) = step(&mut world, at, &[]);
    assert_eq!(next, None, "nothing is left to do");
    assert!(!world.next().more);
    assert_eq!(world.mem.audit(), Ok(()));
    out
}

/// How many frames came out before the quiet child's one frame.
fn before_quiet(out: &[Vec<u8>]) -> usize {
    out.iter()
        .position(|frame| frame[0] == 2)
        .expect("the quiet child's frame came out")
}

#[test]
fn a_step_runs_until_nothing_at_that_time_is_left() {
    for busy in [1, 64, 65, 5_000] {
        let out = race(burst as Make<Burst>, busy);
        assert_eq!(out.len(), usize::from(busy) + 1, "all of it, in one call");
    }
}

#[test]
fn a_busy_child_does_not_hold_a_quiet_child_back() {
    let few = before_quiet(&race(burst as Make<Burst>, 50));
    let many = before_quiet(&race(burst as Make<Burst>, 5_000));
    assert_eq!(
        few, many,
        "the wait does not grow with the busy child's work"
    );
    assert!(many < 50, "and the quiet child did not wait for all of it");
}

#[test]
fn a_child_busy_inside_itself_does_not_hold_a_quiet_child_back() {
    let few = before_quiet(&race(piped as Make<Piped>, 50));
    let many = before_quiet(&race(piped as Make<Piped>, 5_000));
    assert_eq!(
        few, many,
        "the wait does not grow with the busy child's work"
    );
    assert!(many < 50, "and the quiet child did not wait for all of it");
    let out = race(piped as Make<Piped>, 5_000);
    assert_eq!(out.len(), 5_001, "all of it, in one call");
}

/// Stepped with the time alone and never pulled, every child with more to
/// do is stepped in its turn: while two children both have frames left to
/// carry, neither has carried two more than the other.
#[test]
fn children_with_more_to_do_are_stepped_in_turn() {
    let mut hand = Hand::new(1 << 22);
    let mut each: Each<u8, Piped, Make<Piped>> = Each::new(piped as Make<Piped>);
    let counts = [(1u8, 900u16), (2, 7), (3, 40)];
    for (key, count) in counts {
        hand.step(&mut each, Input::Below(Told::Ready(key)));
        let frame = hand.buffer(&arm(key, count));
        hand.step(&mut each, Input::Below(Told::Item(key, Rise::Item(frame))));
    }
    hand.cx.now = fictionet_core::Time(T0.0 + 1);
    let mut next = hand.step(&mut each, Input::Time).next;
    let mut steps = 0u32;
    while next.due(hand.cx.now) {
        next = hand.step(&mut each, Input::Time).next;
        steps += 1;
        let carried = |key: u8| each.get(&key).map_or(0, |child| child.lower.keeps());
        let left = |key: u8| each.get(&key).map_or(0, |child| child.upper.left());
        for (one, _) in counts {
            for (other, _) in counts {
                if left(one) > 0 && left(other) > 0 {
                    assert!(
                        carried(one) <= carried(other) + 1,
                        "child {one} ran ahead of child {other} after {steps} steps"
                    );
                }
            }
        }
    }
    for (key, count) in counts {
        let child = each.get(&key).expect("the child");
        assert_eq!(child.lower.keeps(), usize::from(count), "all of it carried");
    }
    assert!(steps >= 900, "one step carries a bounded amount");
}
