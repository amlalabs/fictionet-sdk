//! Facts reach the top in order.
//!
//! Facts are told below among the bytes. In every state what has come
//! out on top is the start of what went in below, each fact in its place
//! among the bytes, and at rest all of it has come out.
//!
//! Two things are not owed, and the checks say so: an `Either` shows the
//! facts before the one that chose to its choice function only, and the
//! first machine of a `Then` uses its bytes itself.

use fictionet_core::{Cx, Either, Keyed, Machine, Over, Then};

use crate::kit::{Broke, Lend, Limits, Look, Note, OneLine, Pipe, Seen, TwoLines, in_place, owed};
use crate::{Fork2, HEAD, Handover, Make, Stack, breaks, fork2, holds, table};

const LIMITS: Limits = Limits {
    bytes: 4,
    facts: 2,
    sips: true,
    ..Limits::NONE
};

const CHOSEN: Limits = Limits {
    bytes: 4,
    facts: 2,
    fact_kinds: 3,
    ..Limits::NONE
};

/// A stack whose upper pipe is small, so that its lower pipe holds bytes
/// when a fact arrives. When `fault`, the lower pipe has the fault of
/// the controls: it passes facts up ahead of the bytes that arrived
/// before them.
fn stack(fault: bool) -> Stack {
    let lower = if fault {
        Pipe::new().facts_first()
    } else {
        Pipe::new()
    };
    Over::new(Pipe::new().cap(2), lower)
}

fn good(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Stack> {
    Some(stack(false))
}

fn faulty(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Stack> {
    Some(stack(true))
}

/// What came out on top is the start of `owes(sent)`, and at rest it is
/// all of it.
fn ordered<R>(world: &OneLine<R>, owes: fn(&[Seen]) -> Vec<Seen>) -> Option<Broke>
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    if let Some(broke) = in_place(&owes(&world.line.sent), &world.line.seen, false) {
        return Some(broke);
    }
    let rest = world.at_rest();
    if rest.restless {
        return Some(Broke::Restless);
    }
    if rest.pipes().iter().any(|pipe| pipe.gap) {
        return Some(Broke::Lost);
    }
    in_place(&owes(&rest.line.sent), &rest.line.seen, true)
}

fn all(sent: &[Seen]) -> Vec<Seen> {
    owed(sent, 0, 0)
}

/// What an `Either` owes the top: everything from the fact that chose.
pub fn from_the_choice(sent: &[Seen]) -> Vec<Seen> {
    let before = sent
        .iter()
        .filter_map(|one| match one {
            Seen::Fact(note) => Some(note),
            Seen::Byte(_) => None,
        })
        .take_while(|&note| crate::by_kind(note).is_none())
        .count();
    owed(sent, 0, before)
}

/// What a `Then` owes the top: everything but the bytes its first
/// machine used.
pub fn after_the_head(sent: &[Seen]) -> Vec<Seen> {
    owed(sent, HEAD, 0)
}

fn ordered_over(world: &OneLine<Stack>) -> Option<Broke> {
    ordered(world, all)
}

fn ordered_either(world: &OneLine<Fork2>) -> Option<Broke> {
    ordered(world, from_the_choice)
}

fn ordered_then(world: &OneLine<Handover>) -> Option<Broke> {
    ordered(world, after_the_head)
}

/// A fact has come out on top with a byte before it.
fn fact_among<R: Machine>(world: &OneLine<R>) -> bool {
    among(&world.line.seen)
}

fn among(seen: &[Seen]) -> bool {
    seen.iter()
        .position(|one| matches!(one, Seen::Fact(_)))
        .is_some_and(|at| at > 0)
}

#[test]
fn facts_keep_their_place_through_over() {
    holds(
        &OneLine::new(stack(false), LIMITS, ordered_over, fact_among),
        8,
    );
}

#[test]
fn control_a_part_of_over_that_lets_facts_overtake_is_caught() {
    breaks(
        &OneLine::new(stack(true), LIMITS, ordered_over, fact_among),
        8,
        Broke::Disorder,
    );
}

/// The `Either` has chosen its stack, and a fact has come out on top of
/// it.
fn fact_after_choice(world: &OneLine<Fork2>) -> bool {
    matches!(world.root, Either::A(_))
        && world
            .line
            .seen
            .iter()
            .any(|one| matches!(one, Seen::Fact(_)))
}

#[test]
fn facts_keep_their_place_through_either() {
    let root = fork2(stack(false), Pipe::new());
    holds(
        &OneLine::new(root, CHOSEN, ordered_either, fact_after_choice),
        7,
    );
}

#[test]
fn control_a_part_of_either_that_lets_facts_overtake_is_caught() {
    let root = fork2(stack(true), Pipe::new());
    breaks(
        &OneLine::new(root, CHOSEN, ordered_either, fact_after_choice),
        7,
        Broke::Disorder,
    );
}

/// The second machine runs, and a fact has come out on top with a byte
/// before it.
fn fact_after_handover(world: &OneLine<Handover>) -> bool {
    world.root.handed() && among(&world.line.seen)
}

const HANDED: Limits = Limits {
    bytes: 6,
    facts: 2,
    ..Limits::NONE
};

#[test]
fn facts_keep_their_place_through_then() {
    let root = Then::new(Pipe::new().head(HEAD), stack(false));
    holds(
        &OneLine::new(root, HANDED, ordered_then, fact_after_handover),
        9,
    );
}

#[test]
fn control_a_part_of_then_that_lets_facts_overtake_is_caught() {
    let root = Then::new(Pipe::new().head(HEAD), stack(true));
    breaks(
        &OneLine::new(root, HANDED, ordered_then, fact_after_handover),
        9,
        Broke::Disorder,
    );
}

fn ordered_each<R>(world: &TwoLines<R>) -> Option<Broke>
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    for line in &world.lines {
        if let Some(broke) = in_place(&all(&line.sent), &line.seen, false) {
            return Some(broke);
        }
    }
    let rest = world.at_rest();
    if rest.restless {
        return Some(Broke::Restless);
    }
    rest.lines
        .iter()
        .find_map(|line| in_place(&all(&line.sent), &line.seen, true))
}

/// A fact of the second child has come out on top with a byte before it.
fn fact_among_each<R: Machine>(world: &TwoLines<R>) -> bool {
    let [_, second] = &world.lines;
    among(&second.seen)
}

const EACH_LIMITS: Limits = Limits {
    bytes: 4,
    facts: 1,
    ..Limits::NONE
};

#[test]
fn facts_keep_their_place_through_each() {
    let world = TwoLines::new(
        table(good as Make<Stack>),
        EACH_LIMITS,
        ordered_each,
        fact_among_each,
    );
    holds(&world, 8);
}

#[test]
fn control_a_child_of_each_that_lets_facts_overtake_is_caught() {
    let world = TwoLines::new(
        table(faulty as Make<Stack>),
        EACH_LIMITS,
        ordered_each,
        fact_among_each,
    );
    breaks(&world, 8, Broke::Disorder);
}
