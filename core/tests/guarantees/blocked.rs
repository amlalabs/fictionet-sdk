//! A blocked child does not stop its siblings.
//!
//! Two children of an `Each`. The top never takes what the first child
//! has, so that child fills and takes nothing more. In every state the
//! second child must still be served: bytes that wait for it are lent to
//! it while it has room, and at rest all of them have come out on top,
//! in order.

use fictionet_core::{Cx, In, Keyed, Machine, Out, Takes};

use crate::kit::{
    Bent, Broke, KEYS, Lend, Limits, Look, Note, Pipe, Twist, TwoLines, in_place, owed,
};
use crate::{Make, breaks, holds, table};

const LIMITS: Limits = Limits {
    bytes: 6,
    takes: [false, true],
    sips: true,
    ..Limits::NONE
};

fn small(_key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Pipe> {
    Some(Pipe::new().cap(2))
}

fn served<R>(world: &TwoLines<R>) -> Option<Broke>
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let [_, sibling] = &world.lines;
    let room = world.pipes(1).first().is_none_or(|pipe| pipe.room() > 0);
    if sibling.waits() && room && !world.next.more {
        return Some(Broke::Stalled);
    }
    let rest = world.at_rest();
    if rest.restless {
        return Some(Broke::Restless);
    }
    let [_, sibling] = &rest.lines;
    if sibling.given < sibling.wrote {
        return Some(Broke::Stalled);
    }
    in_place(&owed(&sibling.sent, 0, 0), &sibling.seen, true)
}

/// The first child is full with bytes still waiting for it, and the
/// second child's bytes have come out on top.
fn blocked<R>(world: &TwoLines<R>) -> bool
where
    R: Machine<Lower = Keyed<u8, Lend>, Upper = Keyed<u8, Lend>, Fact = Note>
        + fictionet_core::Fork
        + Look,
{
    let [first, sibling] = &world.lines;
    first.waits()
        && world.pipes(0).first().is_some_and(|pipe| pipe.room() == 0)
        && !sibling.seen.is_empty()
}

#[test]
fn a_blocked_child_of_each_does_not_stop_its_sibling() {
    let world = TwoLines::new(table(small as Make<Pipe>), LIMITS, served, blocked);
    holds(&world, 8);
}

/// The fault: while the first child takes nothing, no other line is asked
/// for.
#[derive(Clone)]
struct HeadOfLine;

impl<R> Twist<R> for HeadOfLine
where
    R: Machine<Lower = Keyed<u8, Lend>> + Look,
{
    fn step(&mut self, root: &mut R, cx: &mut Cx<'_, '_>, input: In<R>) -> Out<R> {
        let mut out = root.step(cx, input);
        let mut first = Vec::new();
        root.pipes(KEYS[0], &mut first);
        if first.first().is_some_and(|pipe| pipe.room() == 0)
            && out.next.below.takes != Takes::Key(KEYS[0])
        {
            out.next.below.takes = Takes::Next;
        }
        out
    }
}

#[test]
fn control_a_table_with_one_line_for_all_its_children_is_caught() {
    let root = Bent {
        root: table(small as Make<Pipe>),
        twist: HeadOfLine,
    };
    let world = TwoLines::new(root, LIMITS, served, blocked);
    breaks(&world, 8, Broke::Stalled);
}
