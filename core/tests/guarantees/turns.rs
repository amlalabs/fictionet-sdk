//! One call does at most 64 units of work for each child, and says
//! whether more waits.
//!
//! Each line has more bytes than one turn can carry, and every pipe uses
//! one byte of a lend, so one byte into one pipe is one unit. In every
//! state no child's pipes were given more than `TURN` inputs in the turn,
//! and where bytes wait for a pipe with room the `Each` has said it wants
//! another turn. The turns then come to an end.

use fictionet_core::{Cx, In, Keyed, Machine, Out, Over, TURN};

use crate::kit::{Bent, Broke, Lend, Limits, Look, Note, Pipe, Twist, TwoLines};
use crate::{Make, Stack, breaks, holds, table};

const LIMITS: Limits = Limits {
    write: 70,
    bytes: 140,
    takes: [false, false],
    ..Limits::NONE
};

fn slow() -> Pipe {
    Pipe::new().cap(1_000).sip(1)
}

fn pipe(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Pipe> {
    Some(slow())
}

fn stack(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Stack> {
    Some(Over::new(slow(), slow()))
}

fn fair<R>(world: &TwoLines<R>) -> Option<Broke>
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    for (at, line) in world.lines.iter().enumerate() {
        if line.units > TURN {
            return Some(Broke::Overrun);
        }
        let pipes = world.pipes(at);
        let below = line.waits() && pipes.first().is_some_and(|pipe| pipe.room() > 0);
        let inside = pipes
            .windows(2)
            .any(|pair| matches!(pair, [lower, upper] if lower.holds() && upper.room() > 0));
        if (below || inside) && !world.next.more {
            return Some(Broke::Unsaid);
        }
    }
    world.at_rest().restless.then_some(Broke::Restless)
}

/// A child was given a whole turn of work with more still waiting, and
/// its sibling was given work in the same turn.
fn spent<R>(world: &TwoLines<R>) -> bool
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let [one, other] = &world.lines;
    (one.units == TURN && one.waits() && other.units > 0)
        || (other.units == TURN && other.waits() && one.units > 0)
}

#[test]
fn each_gives_a_child_one_turn_of_work_and_says_more_waits() {
    holds(
        &TwoLines::new(table(pipe as Make<Pipe>), LIMITS, fair, spent),
        9,
    );
}

#[test]
fn each_counts_the_work_a_child_does_inside_itself() {
    holds(
        &TwoLines::new(table(stack as Make<Stack>), LIMITS, fair, spent),
        9,
    );
}

/// The fault: every step is taken for the first of a new turn, so no
/// child's turn is ever spent.
#[derive(Clone)]
struct NoTurns(u64);

impl<R: Machine> Twist<R> for NoTurns {
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let turn = cx.turn;
        self.0 += 1;
        cx.turn = u64::MAX - self.0;
        let out = root.step(cx, input);
        cx.turn = turn;
        out
    }
}

#[test]
fn control_an_each_that_never_ends_a_childs_turn_is_caught() {
    let root = Bent {
        root: table(pipe as Make<Pipe>),
        twist: NoTurns(0),
    };
    breaks(&TwoLines::new(root, LIMITS, fair, spent), 9, Broke::Overrun);
}

/// The fault: it never says that more waits.
#[derive(Clone)]
struct NoMore;

impl<R: Machine> Twist<R> for NoMore {
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let mut out = root.step(cx, input);
        out.next.more = false;
        out
    }
}

#[test]
fn control_an_each_that_does_not_say_more_waits_is_caught() {
    let root = Bent {
        root: table(stack as Make<Stack>),
        twist: NoMore,
    };
    breaks(&TwoLines::new(root, LIMITS, fair, spent), 9, Broke::Unsaid);
}
