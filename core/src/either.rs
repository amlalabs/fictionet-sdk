//! One of two machines.

use fictionet_buf::Fork;

use crate::kind::Kind;
use crate::machine::{Cx, In, Input, Machine, Next, Out, Output};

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
    B: Machine<Lower = A::Lower, Upper = A::Upper, Fact = A::Fact>,
    C: Choose<A::Fact>,
{
    type Lower = A::Lower;
    type Upper = A::Upper;
    type Fact = A::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        let open = match self {
            Either::A(a) => return a.step(cx, input),
            Either::B(b) => return b.step(cx, input),
            Either::Open(open) => open,
        };
        let arm = match &input {
            Input::Below(up) => {
                <A::Lower as Kind>::fact(up).and_then(|fact| open.choose.choose(fact))
            }
            _ => None,
        };
        match arm {
            Some(Arm::A) => {
                if let Some(mut a) = open.a.take() {
                    a.step(cx, Input::Time);
                    *self = Either::A(a);
                    return self.step(cx, input);
                }
            }
            Some(Arm::B) => {
                if let Some(mut b) = open.b.take() {
                    b.step(cx, Input::Time);
                    *self = Either::B(b);
                    return self.step(cx, input);
                }
            }
            None => {}
        }
        Output::of(Next::IDLE)
    }
}
