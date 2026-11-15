//! What the four compositions guarantee, explored: every sequence of
//! choices the environment of a composition may make, up to a depth, with
//! the property checked in every state.
//!
//! The property of every walk is the same. What goes in on a line comes
//! out in order, each thing once, with every fact in its place. No
//! machine is given a number on a side it did not take from. A machine
//! that can carry something says it has more to do, and stepped until it
//! says it has no more, which takes finitely many steps, it has nothing
//! left to carry.
//!
//! Each composition has a case and a control. A case passes when no state
//! breaks the property and the walk reached states the property is about.
//! A control is the same walk with one fault, and it passes only when the
//! walk finds a state that breaks what the control names.

mod kit;

use core::convert::Infallible;

use fictionet_core::{
    Cx, Either, Fork, In, Input, Machine, Mem, Next, Out, Output, Over, Rise, Then,
};

use kit::{Broke, Found, Hushed, Look, Make, Note, OneLine, Pipe, TwoKeys, Up, World, explore};

/// A case: the walk finds no state that breaks the property, and it
/// reaches states the property is about.
fn holds<W: World>(world: &W, depth: usize) {
    let walked = match explore(world, depth) {
        Ok(walked) => walked,
        Err(Found { broke, path }) => panic!("{broke:?} after {path:?}"),
    };
    assert!(
        walked.witnesses > 0,
        "the walk of {} states never reached what the property is about",
        walked.states
    );
    println!(
        "{} states, {} of them witnesses",
        walked.states, walked.witnesses
    );
}

/// A control: the walk finds a state that breaks `property`.
fn breaks<W: World>(world: &W, depth: usize, property: Broke) {
    match explore(world, depth) {
        Ok(walked) => panic!(
            "the fault was not found in {} states: the check cannot see it",
            walked.states
        ),
        Err(found) => assert_eq!(found.broke, property, "after {:?}", found.path),
    }
}

type Stack = Over<Pipe, Pipe>;
type Three = Over<Pipe, Over<Pipe, Pipe>>;

fn stack() -> Stack {
    Over::new(Pipe::new(2), Pipe::new(2))
}

#[test]
fn over_carries_everything_in_order_and_comes_to_rest() {
    holds(&OneLine::new(stack(), 3, 0), 9);
}

#[test]
fn over_three_deep_carries_everything_in_order_and_comes_to_rest() {
    let three: Three = Over::new(Pipe::new(1), Over::new(Pipe::new(2), Pipe::new(1)));
    holds(&OneLine::new(three, 2, 0), 9);
}

/// A stack whose lower part keeps what it took until it is told the
/// time, and then has all of it to carry at once.
fn gated() -> Stack {
    Over::new(Pipe::new(2), Pipe::new(2).gated())
}

/// One step carries one thing each way. With more than one thing to
/// carry, the `Over` says it has more and is stepped until it has none.
#[test]
fn over_says_it_has_more_while_there_is_more_to_carry() {
    holds(&OneLine::new(gated(), 3, 0), 9);
}

/// The first thing this fault moves is a number, past the fact that
/// went in ahead of it.
#[test]
fn a_part_that_gives_a_number_ahead_of_a_fact_is_caught() {
    let faulty = Over::new(Pipe::new(2).newest_first(), Pipe::new(2));
    breaks(&OneLine::new(faulty, 3, 0), 9, Broke::Place);
}

#[test]
fn a_machine_that_stops_saying_it_has_more_is_caught() {
    breaks(&OneLine::new(Hushed(gated()), 3, 0), 9, Broke::Restless);
}

#[test]
fn a_part_that_hides_what_it_holds_is_caught() {
    let faulty = Over::new(Pipe::new(2), Pipe::new(2).silent());
    breaks(&OneLine::new(faulty, 3, 0), 9, Broke::Restless);
}

/// Consumes the selecting fact while numbers remain owned by the pipe below.
#[derive(Default, Fork)]
struct First {
    note: Option<Note>,
}

impl Machine for First {
    type FromBelow = Up;
    type ToBelow = u32;
    type FromAbove = u32;
    type ToAbove = Up;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Input::Below(Rise::Fact(note)) = input {
            self.note = Some(note);
        }
        Output::of(Next {
            done: self.note.is_some(),
            ..Next::IDLE
        })
    }
}

impl Look for First {
    fn pipes<'a>(&'a self, _into: &mut Vec<&'a Pipe>) {}
}

type Choice = fn(First, &Cx) -> Either<Stack, Pipe>;
type Chooses = Over<Then<First, Either<Stack, Pipe>, Choice>, Pipe>;

/// The first fact chooses: a stack for an even fact, a pipe for an odd.
fn by_fact(first: First, _cx: &Cx) -> Either<Stack, Pipe> {
    if first.note.is_some_and(|note| note % 2 == 0) {
        Either::A(stack())
    } else {
        Either::B(Pipe::new(2))
    }
}

/// Numbers stay below until the first machine consumes the selecting fact.
/// Both arms must deliver every remaining item in order.
#[test]
fn either_takes_nothing_until_it_chooses_and_then_loses_nothing() {
    let root: Chooses = Over::new(Then::new(First::default(), by_fact as Choice), Pipe::new(3));
    holds(&OneLine::new(root, 3, 0).chooses(), 9);
}

#[test]
fn an_arm_that_gives_out_of_order_is_caught() {
    fn faulty(_first: First, _cx: &Cx) -> Either<Stack, Pipe> {
        Either::B(Pipe::new(2).newest_first())
    }
    let root: Chooses = Over::new(Then::new(First::default(), faulty as Choice), Pipe::new(3));
    breaks(&OneLine::new(root, 4, 0).chooses(), 9, Broke::Order);
}

/// A function that makes the second machine of a [`Handover`].
type Follow = fn(Pipe, &Cx) -> Stack;
type Handover = Then<Pipe, Stack, Follow>;

fn follow(_first: Pipe, _cx: &Cx) -> Stack {
    stack()
}

/// The numbers the first machine of a [`Handover`] uses up.
const HEAD: u32 = 2;

#[test]
fn then_hands_over_after_the_first_machine_and_loses_nothing_after_it() {
    let then: Handover = Then::new(Pipe::head(HEAD), follow as Follow);
    let world = OneLine::new(then, 4, HEAD);
    holds(&world, 10);
}

#[test]
fn a_second_machine_that_gives_out_of_order_is_caught() {
    fn faulty(_first: Pipe, _cx: &Cx) -> Stack {
        Over::new(Pipe::new(2).newest_first(), Pipe::new(2))
    }
    let then: Handover = Then::new(Pipe::head(1), faulty as Follow);
    breaks(&OneLine::new(then, 4, 1), 10, Broke::Order);
}

fn pipe(_key: &u8, _cx: &Cx) -> Option<Pipe> {
    Some(Pipe::new(2))
}

fn stacked(_key: &u8, _cx: &Cx) -> Option<Stack> {
    Some(gated())
}

#[test]
fn each_keeps_every_keys_line_in_order() {
    holds(&TwoKeys::new(pipe as Make<Pipe>, 2), 10);
}

#[test]
fn each_steps_children_with_more_to_do_until_none_has() {
    holds(&TwoKeys::new(stacked as Make<Stack>, 2), 10);
}

#[test]
fn a_child_that_gives_out_of_order_is_caught() {
    fn faulty(_key: &u8, _cx: &Cx) -> Option<Stack> {
        Some(Over::new(Pipe::new(2).newest_first(), Pipe::new(2)))
    }
    breaks(&TwoKeys::new(faulty as Make<Stack>, 2), 10, Broke::Order);
}

#[test]
fn a_child_that_hides_what_it_holds_is_caught() {
    fn faulty(_key: &u8, _cx: &Cx) -> Option<Stack> {
        Some(Over::new(Pipe::new(2), Pipe::new(2).silent()))
    }
    breaks(&TwoKeys::new(faulty as Make<Stack>, 2), 10, Broke::Unsaid);
}
