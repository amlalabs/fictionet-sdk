//! One of two machines.

use fictionet_derive::Fork;

use crate::machine::{Cx, In, Machine, Out};
use crate::mem::Mem;

/// One of two machines with the same sides.
///
/// Construct the selected arm directly. For a choice that depends on incoming
/// facts, use [`crate::Then`]: its first machine collects the facts and finishes,
/// and its constructor moves that state into the selected arm.
#[derive(Debug, Fork)]
pub enum Either<A, B> {
    /// The first machine.
    A(#[fork] A),
    /// The second machine.
    B(#[fork] B),
}

impl<A, B> Machine for Either<A, B>
where
    A: Machine,
    B: Machine<
            FromBelow = A::FromBelow,
            ToBelow = A::ToBelow,
            FromAbove = A::FromAbove,
            ToAbove = A::ToAbove,
            LowerKey = A::LowerKey,
            UpperKey = A::UpperKey,
            Fact = A::Fact,
        >,
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type LowerKey = A::LowerKey;
    type UpperKey = A::UpperKey;
    type Fact = A::Fact;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match self {
            Either::A(a) => a.step(mem, cx, input),
            Either::B(b) => b.step(mem, cx, input),
        }
    }
}
