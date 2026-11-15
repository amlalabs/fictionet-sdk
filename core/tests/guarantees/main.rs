//! What the four combinators guarantee, explored: every sequence of
//! choices the environment of a combinator may make, up to a depth, with
//! the property checked in every state.
//!
//! Each property has a case for each combinator it is about, and a
//! control. A case passes when no state breaks the property and the walk
//! reached states the property is about. A control is the same walk over
//! the same combinator with one fault, and it passes only when the walk
//! finds a state that breaks the property the control names.
//!
//! With `cargo kani -p fictionet-core --tests`, the bounded pieces are
//! proved for every input instead ([`bounded`]).

#![allow(unexpected_cfgs)]

mod kit;

mod blocked;
mod command;
mod either;
mod facts;
mod then;
mod time;
mod turns;

#[cfg(kani)]
mod bounded;

use fictionet_core::{Arm, Cx, Each, Either, Keys, Over, Then};

use kit::{Broke, Found, Note, Pipe, World, explore};

/// Two pipes, one over the other.
pub type Stack = Over<Pipe, Pipe>;

/// A function that makes the child of a key.
pub type Make<C> = fn(&u8, &mut Cx<'_, '_>) -> Option<C>;

/// A table of children on a keyed side.
pub type Table<C> = Each<u8, Keys<Make<C>>, C>;

/// One of a stack and a pipe, chosen by a fact.
pub type Fork2 = Either<Stack, Pipe, fn(&Note) -> Option<Arm>>;

/// A pipe that uses the first bytes, and then a stack.
pub type Handover = Then<Pipe, Stack>;

/// The bytes the first machine of a [`Handover`] uses.
pub const HEAD: u32 = 3;

pub fn table<C: fictionet_core::Machine>(make: Make<C>) -> Table<C> {
    Each::new(Keys(make))
}

/// The choice of a [`Fork2`]: a fact that reads 1 picks the stack, one
/// that reads 2 picks the pipe, and any other settles nothing.
pub fn by_kind(note: &Note) -> Option<Arm> {
    match note % 4 {
        1 => Some(Arm::A),
        2 => Some(Arm::B),
        _ => None,
    }
}

pub fn fork2(stack: Stack, pipe: Pipe) -> Fork2 {
    Either::open(stack, pipe, by_kind)
}

/// A case: the walk finds no state that breaks the property, and it
/// reaches states the property is about.
pub fn holds<W: World>(world: &W, depth: usize) {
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
pub fn breaks<W: World>(world: &W, depth: usize, property: Broke) {
    match explore(world, depth) {
        Ok(walked) => panic!(
            "the fault was not found in {} states: the check cannot see it",
            walked.states
        ),
        Err(found) => assert_eq!(found.broke, property, "after {:?}", found.path),
    }
}
