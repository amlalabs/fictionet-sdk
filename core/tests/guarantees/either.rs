//! Nothing an `Either` held before choosing is lost or reordered.
//!
//! Bytes are written below before any fact has chosen. The `Either`
//! holds none of them: they wait below it. In every state the bytes that
//! came out on top are the bytes that went in, from the first, in order,
//! and at rest all of them have come out of the machine that was chosen.

use fictionet_core::{
    Backing, Cx, Either, Gives, In, Input, Machine, Mem, Next, Out, Output, Rise, Side, Takes,
};

use crate::facts::from_the_choice;
use crate::kit::{Bent, Broke, Lent, Limits, Look, OneLine, Pipe, Seen, Twist, in_place};
use crate::{Fork2, Stack, breaks, fork2, holds};

const LIMITS: Limits = Limits {
    bytes: 6,
    facts: 2,
    fact_kinds: 3,
    sips: true,
    ..Limits::NONE
};

fn either() -> Fork2 {
    fork2(Stack::new(Pipe::new(), Pipe::new()), Pipe::new())
}

fn kept<R>(world: &OneLine<R>) -> Option<Broke>
where
    R: Lent + fictionet_core::Fork + Look,
{
    if let Some(broke) = in_place(&from_the_choice(&world.line.sent), &world.line.seen, false) {
        return Some(broke);
    }
    let rest = world.at_rest();
    if rest.restless {
        return Some(Broke::Restless);
    }
    if rest.pipes().iter().any(|pipe| pipe.gap) {
        return Some(Broke::Lost);
    }
    let chosen = !rest.pipes().is_empty();
    if chosen && rest.line.given < rest.line.wrote {
        return Some(Broke::Stalled);
    }
    in_place(&from_the_choice(&rest.line.sent), &rest.line.seen, true)
}

/// Bytes wait below an `Either` that has not chosen.
fn waiting(world: &OneLine<Fork2>) -> bool {
    matches!(world.root, Either::Open(_)) && world.line.waits()
}

/// The `Either` has chosen and the first byte written has come out on
/// top.
fn arrived(world: &OneLine<Fork2>) -> bool {
    !matches!(world.root, Either::Open(_)) && world.line.seen.contains(&Seen::Byte(0))
}

#[test]
fn bytes_that_wait_for_an_either_to_choose_all_arrive_in_order() {
    holds(&OneLine::new(either(), LIMITS, kept, waiting), 8);
    holds(&OneLine::new(either(), LIMITS, kept, arrived), 8);
}

/// The fault: before it has chosen it takes the bytes it is lent, and it
/// has nowhere to keep them.
#[derive(Clone)]
struct Eager;

impl Twist<Fork2> for Eager {
    fn step<B: Backing>(
        &mut self,
        root: &mut Fork2,
        mem: &mut Mem<B>,
        cx: &mut Cx,
        input: In<Fork2>,
    ) -> Out<Fork2> {
        let taking = Next {
            below: Side {
                takes: Takes::Next,
                gives: Gives::Nothing,
            },
            ..Next::IDLE
        };
        if matches!(root, Either::Open(_))
            && let Input::Below(Rise::Item(span)) = &input
        {
            return Output::used(span.len as usize, taking);
        }
        let out = root.step(mem, cx, input);
        if matches!(root, Either::Open(_)) {
            return Output::of(taking);
        }
        out
    }
}

#[test]
fn control_an_either_that_takes_before_it_chooses_is_caught() {
    let root = Bent {
        root: either(),
        twist: Eager,
    };
    breaks(&OneLine::new(root, LIMITS, kept, |_| false), 8, Broke::Lost);
}
