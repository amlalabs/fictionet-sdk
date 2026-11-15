//! A `Then` hands over without losing input.
//!
//! The first machine uses the first bytes and is finished. The bytes are
//! written two at a time, so the first machine finishes part-way through
//! a lend. In every state the bytes that came out on top are the bytes
//! after the ones the first machine used, from the very next one, in
//! order, and at rest all of them have come out.

use fictionet_core::{Cx, In, Input, Machine, Out, Rise, Then};

use crate::facts::after_the_head;
use crate::kit::{Bent, Broke, Lend, Limits, Look, Note, OneLine, Pipe, Seen, Twist, in_place};
use crate::{HEAD, Handover, Stack, breaks, holds};

const LIMITS: Limits = Limits {
    bytes: 8,
    facts: 1,
    sips: true,
    ..Limits::NONE
};

/// The first machine finishes part-way through a lend.
const _: () = assert!(!HEAD.is_multiple_of(LIMITS.write));

fn then() -> Handover {
    Then::new(Pipe::new().head(HEAD), Stack::new(Pipe::new(), Pipe::new()))
}

fn handed_whole<R>(world: &OneLine<R>) -> Option<Broke>
where
    R: Machine<Lower = Lend, Upper = Lend, Fact = Note> + fictionet_core::Fork + Look,
{
    if let Some(broke) = in_place(&after_the_head(&world.line.sent), &world.line.seen, false) {
        return Some(broke);
    }
    let rest = world.at_rest();
    if rest.restless {
        return Some(Broke::Restless);
    }
    if rest.pipes().iter().any(|pipe| pipe.gap) {
        return Some(Broke::Lost);
    }
    if rest.line.given < rest.line.wrote {
        return Some(Broke::Stalled);
    }
    in_place(&after_the_head(&rest.line.sent), &rest.line.seen, true)
}

/// The second machine runs, and the byte after the last one the first
/// machine used has come out on top.
fn handed(world: &OneLine<Handover>) -> bool {
    world.root.handed() && world.line.seen.contains(&Seen::Byte(HEAD))
}

#[test]
fn then_hands_over_at_the_byte_after_the_last_the_first_machine_used() {
    holds(&OneLine::new(then(), LIMITS, handed_whole, handed), 9);
}

/// The fault: in the step that hands over, it says the whole lend was
/// used, so the bytes the first machine left are never lent again.
#[derive(Clone)]
struct TakesTheRest;

impl Twist<Handover> for TakesTheRest {
    fn step(
        &mut self,
        root: &mut Handover,
        cx: &mut Cx<'_, '_>,
        input: In<Handover>,
    ) -> Out<Handover> {
        let lent = match &input {
            Input::Below(Rise::Item(span)) => Some(span.len as usize),
            _ => None,
        };
        let before = root.handed();
        let mut out = root.step(cx, input);
        if let Some(lent) = lent
            && !before
            && root.handed()
        {
            out.used = lent;
        }
        out
    }
}

#[test]
fn control_a_then_that_loses_the_rest_of_the_lend_is_caught() {
    let root = Bent {
        root: then(),
        twist: TakesTheRest,
    };
    breaks(
        &OneLine::new(root, LIMITS, handed_whole, |_| false),
        9,
        Broke::Lost,
    );
}
