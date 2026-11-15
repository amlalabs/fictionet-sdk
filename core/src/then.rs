//! One machine, then another on the same sides.

use fictionet_derive::Fork;

use crate::machine::{Cx, In, Input, Machine, Next, Out, Output};
use crate::mem::Mem;

/// The first machine until it says it is finished, then a second machine
/// on the same sides.
///
/// The second machine does not exist until the handover. A function
/// builds it from the finished first machine, which it is given whole. So
/// nothing is replayed, and what the first machine was handed and did not
/// use has one owner at every moment: the first machine until the
/// handover, and from then on whatever the function did with it. On a
/// stream, the function moves the unused rest of the first machine's
/// last buffer into the second machine, which reads it before anything
/// new from below.
///
/// The second machine is started with [`Input::Time`] in the step in
/// which the first finished.
#[derive(Debug, Fork)]
pub struct Then<A, B, F> {
    #[fork]
    first: Option<A>,
    #[fork]
    second: Option<B>,
    /// Code, which a fork gets a clone of.
    make: F,
}

impl<A, B, F> Then<A, B, F> {
    /// `first`, then the machine `make` builds from it once it finished.
    pub fn new(first: A, make: F) -> Self {
        Then {
            first: Some(first),
            second: None,
            make,
        }
    }

    /// The first machine, until it has finished.
    pub fn first(&self) -> Option<&A> {
        self.first.as_ref()
    }

    /// The second machine, once the first has finished.
    pub fn second(&self) -> Option<&B> {
        self.second.as_ref()
    }
}

impl<A, B, F> Machine for Then<A, B, F>
where
    A: Machine,
    B: Machine<
            FromBelow = A::FromBelow,
            ToBelow = A::ToBelow,
            FromAbove = A::FromAbove,
            ToAbove = A::ToAbove,
            LowerKey = A::LowerKey,
            UpperKey = A::UpperKey,
        >,
    F: FnMut(A, &Cx) -> B,
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type LowerKey = A::LowerKey;
    type UpperKey = A::UpperKey;
    type Fact = A::Fact;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Some(second) = self.second.as_mut() {
            return second.step(mem, cx, input);
        }
        let Some(first) = self.first.as_mut() else {
            return Output::of(Next::IDLE);
        };
        let last = first.step(mem, cx, input);
        if !last.next.done {
            return last;
        }
        let Some(first) = self.first.take() else {
            return last;
        };
        let second = self.second.insert((self.make)(first, cx));
        let start = second.step(mem, cx, Input::Time);
        Output {
            gave: last.gave,
            next: start.next,
        }
    }
}
