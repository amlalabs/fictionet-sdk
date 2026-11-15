//! A control input reaches a child that is holding a blocked data input.
//!
//! The top never takes, so the pipes fill and the lowest one holds bytes
//! that cannot move. A command given from above is for that lowest pipe.
//! In every state every command given has reached it, and a command can
//! always be given.

use fictionet_core::{Cx, In, Keyed, Machine, Out, Over, Takes};

use crate::kit::{Bent, Broke, Lend, Limits, Look, Note, OneLine, Pipe, Twist, TwoLines};
use crate::{Make, Stack, breaks, holds, table};

const LIMITS: Limits = Limits {
    bytes: 6,
    commands: 3,
    takes: [false, true],
    ..Limits::NONE
};

/// A stack whose upper pipe passes commands down to its lower pipe.
fn stack() -> Stack {
    Over::new(Pipe::new().cap(2).passes(), Pipe::new().cap(2))
}

fn child(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Stack> {
    Some(stack())
}

fn reached<R>(world: &OneLine<R>) -> Option<Broke>
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    let kept = world.pipes().first().map_or(0, |lowest| lowest.commands);
    (world.next.above.takes == Takes::Nothing || kept != world.line.commanded)
        .then_some(Broke::Unreached)
}

/// A command has been given while the lowest pipe was full with more
/// waiting for it.
fn held<R>(world: &OneLine<R>) -> bool
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    world.line.waits()
        && world.line.commanded > 0
        && world.pipes().first().is_some_and(|pipe| pipe.room() == 0)
}

#[test]
fn a_command_reaches_the_lower_part_of_over_that_holds_blocked_data() {
    holds(&OneLine::new(stack(), LIMITS, reached, held), 9);
}

/// The fault: while it takes no data from below, it takes no command from
/// above.
#[derive(Clone)]
struct DataFirst;

impl<R: Machine> Twist<R> for DataFirst {
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let mut out = root.step(cx, input);
        if out.next.below.takes == Takes::Nothing {
            out.next.above.takes = Takes::Nothing;
        }
        out
    }
}

#[test]
fn control_an_over_that_stops_commands_behind_blocked_data_is_caught() {
    let root = Bent {
        root: stack(),
        twist: DataFirst,
    };
    breaks(
        &OneLine::new(root, LIMITS, reached, held),
        9,
        Broke::Unreached,
    );
}

fn reached_each<R>(world: &TwoLines<R>) -> Option<Broke>
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    world
        .lines
        .iter()
        .enumerate()
        .any(|(at, line)| {
            let kept = world.pipes(at).first().map_or(0, |lowest| lowest.commands);
            line.orders > 0 || kept != line.commanded
        })
        .then_some(Broke::Unreached)
}

/// A command has been given to the first child while its lowest pipe was
/// full with more waiting for it.
fn held_each<R>(world: &TwoLines<R>) -> bool
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let [first, _] = &world.lines;
    first.waits()
        && first.commanded > 0
        && world.pipes(0).first().is_some_and(|pipe| pipe.room() == 0)
}

const EACH_LIMITS: Limits = Limits {
    bytes: 6,
    commands: 2,
    takes: [false, true],
    ..Limits::NONE
};

#[test]
fn a_command_reaches_the_child_of_each_that_holds_blocked_data() {
    let world = TwoLines::new(
        table(child as Make<Stack>),
        EACH_LIMITS,
        reached_each,
        held_each,
    );
    holds(&world, 7);
}

/// The fault: a child whose lowest pipe is full is not asked for its
/// commands.
#[derive(Clone)]
struct DataFirstEach;

impl<R> Twist<R> for DataFirstEach
where
    R: Machine<Upper = Keyed<u8, Lend>> + Look,
{
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let mut out = root.step(cx, input);
        if let Takes::Key(key) = out.next.above.takes {
            let mut pipes = Vec::new();
            root.pipes(key, &mut pipes);
            if pipes.first().is_some_and(|pipe| pipe.room() == 0) {
                out.next.above.takes = Takes::Next;
            }
        }
        out
    }
}

#[test]
fn control_an_each_that_stops_commands_behind_blocked_data_is_caught() {
    let root = Bent {
        root: table(child as Make<Stack>),
        twist: DataFirstEach,
    };
    let world = TwoLines::new(root, EACH_LIMITS, reached_each, held_each);
    breaks(&world, 7, Broke::Unreached);
}
