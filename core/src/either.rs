//! One of two machines.

use crate::machine::{Cx, In, Machine, Out};

/// One of two machines with the same sides.
///
/// Construct the selected arm directly. For a choice that depends on incoming
/// facts, use [`crate::Then`]: its first machine collects the facts and finishes,
/// and its constructor moves that state into the selected arm.
#[derive(Clone, Debug)]
pub enum Either<A, B> {
    /// The first machine.
    A(A),
    /// The second machine.
    B(B),
}

impl<A, B> Machine for Either<A, B>
where
    A: Machine,
    B: Machine<
            FromBelow = A::FromBelow,
            ToBelow = A::ToBelow,
            FromAbove = A::FromAbove,
            ToAbove = A::ToAbove,
            Fact = A::Fact,
        >,
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type Fact = A::Fact;

    fn step(&mut self, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match self {
            Either::A(a) => a.step(cx, input),
            Either::B(b) => b.step(cx, input),
        }
    }
}
