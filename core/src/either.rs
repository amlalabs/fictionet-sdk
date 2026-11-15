//! One of two machines.

use fictionet_derive::Fork;

use crate::machine::{Cx, In, Input, Machine, Next, Out, Output};
use crate::mem::Mem;

/// The choice function of an [`Either`] that was made already chosen. It
/// has no values, so such an `Either` is never open.
#[derive(Clone, Copy, Debug)]
pub enum Chosen {}

/// A choice function of what arrives from below. An `Either` that has
/// not chosen takes nothing, so what arrives is the facts, each as the
/// item it travels in. The function is shown each in order, may keep what
/// it likes of them, and builds the machine it settles on from what it
/// has seen, as the make function of an `Each` builds a child from its
/// key. `T` is what the machines are given from below.
pub trait Choose<T, A, B> {
    /// The machine this item settles on, or nothing yet. `cx` names the
    /// account and place the machine will run with.
    fn choose(&mut self, item: &T, cx: &Cx) -> Option<Either<A, B>>;
}

impl<T, A, B, C: FnMut(&T, &Cx) -> Option<Either<A, B>>> Choose<T, A, B> for C {
    fn choose(&mut self, item: &T, cx: &Cx) -> Option<Either<A, B>> {
        self(item, cx)
    }
}

impl<T, A, B> Choose<T, A, B> for Chosen {
    fn choose(&mut self, _item: &T, _cx: &Cx) -> Option<Either<A, B>> {
        match *self {}
    }
}

/// One of two machines with the same sides.
///
/// An author who knows which one when the machine is made writes
/// `Either::A(..)` or `Either::B(..)`. Otherwise [`Either::Open`] holds
/// only a choice function, and neither machine exists yet. Until the
/// function settles, the `Either` takes nothing, so it holds nothing to
/// replay: the bytes stay in the machine below, and a small machine there
/// that reads the first of them tells the fact.
///
/// A fact is given to the function and to nothing else. The function
/// builds the chosen machine from the facts it saw, so what that machine
/// needs of them it is made with. The machine is then started with
/// [`Input::Time`].
#[derive(Debug, Fork)]
pub enum Either<A, B, C = Chosen> {
    /// The first machine.
    A(#[fork] A),
    /// The second machine.
    B(#[fork] B),
    /// Not chosen yet: the choice function, which a fork gets a clone of.
    Open(C),
}

impl<A, B, C> Machine for Either<A, B, C>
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
    C: Choose<A::FromBelow, A, B>,
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type LowerKey = A::LowerKey;
    type UpperKey = A::UpperKey;
    type Fact = A::Fact;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let choose = match self {
            Either::A(a) => return a.step(mem, cx, input),
            Either::B(b) => return b.step(mem, cx, input),
            Either::Open(choose) => choose,
        };
        let chosen = match &input {
            Input::Below(item) => choose.choose(item, cx),
            _ => None,
        };
        match chosen {
            Some(Either::A(a)) => {
                *self = Either::A(a);
                self.step(mem, cx, Input::Time)
            }
            Some(Either::B(b)) => {
                *self = Either::B(b);
                self.step(mem, cx, Input::Time)
            }
            Some(Either::Open(never)) => match never {},
            None => Output::of(Next::IDLE),
        }
    }
}
