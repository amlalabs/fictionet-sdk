//! One of two machines.

use fictionet_buf::Fork;

use crate::kind::Tells;
use crate::machine::{Cx, In, Input, Machine, Next, Out, Output};
use crate::mem::Mem;

/// Which of the two.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    /// The first.
    A,
    /// The second.
    B,
}

/// A choice function of the facts seen so far. It is shown each fact in
/// order and may keep what it likes of them.
pub trait Choose<F> {
    /// The arm this fact settles on, or nothing yet.
    fn choose(&mut self, fact: &F) -> Option<Arm>;
}

impl<F, T: FnMut(&F) -> Option<Arm>> Choose<F> for T {
    fn choose(&mut self, fact: &F) -> Option<Arm> {
        self(fact)
    }
}

/// The choice function of an [`Either`] that was made already chosen.
#[derive(Clone, Copy, Debug)]
pub struct Chosen;

impl<F> Choose<F> for Chosen {
    fn choose(&mut self, _fact: &F) -> Option<Arm> {
        None
    }
}

/// One of two machines with the same sides.
///
/// An author who knows which one when the machine is made writes
/// `Either::A(..)` or `Either::B(..)`. Otherwise [`Either::open`] holds
/// both and a choice function, and the first fact from below that the
/// function settles on picks one. Until then it takes nothing, so it holds
/// nothing to replay: the bytes stay in the machine below, and a small
/// machine there that reads the first of them tells the fact. The chosen
/// machine is started, and then hears the fact that chose it.
#[derive(Debug, Fork)]
pub enum Either<A, B, C = Chosen> {
    /// The first machine.
    A(A),
    /// The second machine.
    B(B),
    /// Not chosen yet.
    Open(Open<A, B, C>),
}

/// Both machines of an [`Either`] that has not chosen, and its choice
/// function.
#[derive(Debug)]
pub struct Open<A, B, C> {
    a: Option<A>,
    b: Option<B>,
    choose: C,
}

/// The two machines fork. The choice function is code, and the fork gets
/// a clone of it.
impl<A: Fork, B: Fork, C: Clone> Fork for Open<A, B, C> {
    fn fork(&self) -> Self {
        Open {
            a: self.a.fork(),
            b: self.b.fork(),
            choose: self.choose.clone(),
        }
    }
}

impl<A, B, C> Either<A, B, C> {
    /// An `Either` that chooses by `choose`.
    pub fn open(a: A, b: B, choose: C) -> Self {
        Either::Open(Open {
            a: Some(a),
            b: Some(b),
            choose,
        })
    }
}

impl<A, B, C> Machine for Either<A, B, C>
where
    A: Machine,
    A::FromBelow: Tells<A::Fact>,
    B: Machine<
            FromBelow = A::FromBelow,
            ToBelow = A::ToBelow,
            FromAbove = A::FromAbove,
            ToAbove = A::ToAbove,
            LowerKey = A::LowerKey,
            UpperKey = A::UpperKey,
            Fact = A::Fact,
        >,
    C: Choose<A::Fact>,
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type LowerKey = A::LowerKey;
    type UpperKey = A::UpperKey;
    type Fact = A::Fact;

    fn step(&mut self, mem: &mut Mem<'_>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let open = match self {
            Either::A(a) => return a.step(mem, cx, input),
            Either::B(b) => return b.step(mem, cx, input),
            Either::Open(open) => open,
        };
        let arm = match &input {
            Input::Below(item) => match item.fact() {
                Some(fact) => open.choose.choose(fact),
                None => None,
            },
            _ => None,
        };
        let chosen = match arm {
            Some(Arm::A) => open.a.take().map(Either::A),
            Some(Arm::B) => open.b.take().map(Either::B),
            None => None,
        };
        let Some(chosen) = chosen else {
            return Output::of(Next::IDLE);
        };
        *self = chosen;
        match self {
            Either::A(a) => {
                a.step(mem, cx, Input::Time);
                a.step(mem, cx, input)
            }
            Either::B(b) => {
                b.step(mem, cx, Input::Time);
                b.step(mem, cx, input)
            }
            Either::Open(_) => Output::of(Next::IDLE),
        }
    }
}
