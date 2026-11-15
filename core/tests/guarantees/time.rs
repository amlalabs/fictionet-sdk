//! The reported next time is the earliest of any child's.
//!
//! Every pipe asks for the time a while after it last took bytes, each
//! with its own delay. In every state the time the combinator reports is
//! the earliest time any pipe running inside it last asked for, and no
//! time when none asked.

use fictionet_core::{Cx, In, Keyed, Machine, Out, Over, Then, Time};

use crate::kit::{Bent, Broke, Lend, Limits, Look, Note, OneLine, Pipe, Twist, TwoLines};
use crate::{Fork2, HEAD, Handover, Make, Stack, breaks, fork2, holds, table};

const LIMITS: Limits = Limits {
    bytes: 6,
    ..Limits::NONE
};

const CHOSEN: Limits = Limits {
    bytes: 4,
    facts: 1,
    fact_kinds: 3,
    ..Limits::NONE
};

fn stack() -> Stack {
    Over::new(Pipe::new().delay(3), Pipe::new().delay(5))
}

fn either() -> Fork2 {
    fork2(stack(), Pipe::new().delay(7))
}

fn then() -> Handover {
    Then::new(Pipe::new().head(HEAD).delay(4), stack())
}

fn child(key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Pipe> {
    Some(Pipe::new().delay(if *key == 1 { 5 } else { 3 }))
}

fn earliest<R>(world: &OneLine<R>) -> Option<Broke>
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    let wanted = world.pipes().iter().filter_map(|pipe| pipe.said).min();
    (world.next.at != wanted).then_some(Broke::Late)
}

/// Two pipes want two different times.
fn two_times<R>(world: &OneLine<R>) -> bool
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    let mut times: Vec<Time> = world.pipes().iter().filter_map(|pipe| pipe.said).collect();
    times.dedup();
    times.len() > 1
}

/// The stack that runs after the choice, or after the handover, wants two
/// different times.
fn two_times_after<R>(world: &OneLine<R>) -> bool
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    world.pipes().len() == 2 && two_times(world)
}

#[test]
fn over_reports_the_earlier_of_its_two_parts() {
    holds(&OneLine::new(stack(), LIMITS, earliest, two_times), 9);
}

#[test]
fn either_reports_the_time_of_the_machine_it_chose() {
    holds(
        &OneLine::new(either(), CHOSEN, earliest, two_times_after),
        8,
    );
}

#[test]
fn then_reports_the_time_of_the_machine_that_runs() {
    holds(&OneLine::new(then(), LIMITS, earliest, two_times_after), 9);
}

fn earliest_each<R>(world: &TwoLines<R>) -> Option<Broke>
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let wanted = (0..world.lines.len())
        .flat_map(|at| world.pipes(at))
        .filter_map(|pipe| pipe.said)
        .min();
    (world.next.at != wanted).then_some(Broke::Late)
}

/// The two children want two different times.
fn two_children<R>(world: &TwoLines<R>) -> bool
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let said = |at| world.pipes(at).first().and_then(|pipe| pipe.said);
    matches!((said(0), said(1)), (Some(one), Some(other)) if one != other)
}

const EACH_LIMITS: Limits = Limits {
    bytes: 4,
    ..Limits::NONE
};

#[test]
fn each_reports_the_earliest_of_its_children() {
    let world = TwoLines::new(
        table(child as Make<Pipe>),
        EACH_LIMITS,
        earliest_each,
        two_children,
    );
    holds(&world, 8);
}

/// The fault: the time it reports is a nanosecond late.
#[derive(Clone)]
struct Late;

impl<R: Machine> Twist<R> for Late {
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let mut out = root.step(cx, input);
        out.next.at = out.next.at.map(|at| Time(at.0 + 1));
        out
    }
}

/// The fault: it reports the time of its upper part only.
#[derive(Clone)]
struct UpperOnly;

impl Twist<Stack> for UpperOnly {
    fn step(&mut self, root: &mut Stack, cx: &mut Cx<'_, '_>, input: In<Stack>) -> Out<Stack> {
        let mut out = root.step(cx, input);
        out.next.at = root.upper.said;
        out
    }
}

#[test]
fn control_an_over_that_reports_its_upper_part_only_is_caught() {
    let root = Bent {
        root: stack(),
        twist: UpperOnly,
    };
    breaks(
        &OneLine::new(root, LIMITS, earliest, two_times),
        9,
        Broke::Late,
    );
}

#[test]
fn control_an_either_that_reports_a_late_time_is_caught() {
    let root = Bent {
        root: either(),
        twist: Late,
    };
    breaks(
        &OneLine::new(root, CHOSEN, earliest, two_times_after),
        8,
        Broke::Late,
    );
}

#[test]
fn control_a_then_that_reports_a_late_time_is_caught() {
    let root = Bent {
        root: then(),
        twist: Late,
    };
    breaks(
        &OneLine::new(root, LIMITS, earliest, two_times_after),
        9,
        Broke::Late,
    );
}

#[test]
fn control_an_each_that_reports_a_late_time_is_caught() {
    let root = Bent {
        root: table(child as Make<Pipe>),
        twist: Late,
    };
    let world = TwoLines::new(root, EACH_LIMITS, earliest_each, two_children);
    breaks(&world, 8, Broke::Late);
}
