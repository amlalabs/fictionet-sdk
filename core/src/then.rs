//! One machine, then another on the same lower side.

use fictionet_derive::Fork;

use crate::machine::{Cx, In, Input, Machine, Out, Output};
use crate::mem::{Backing, Mem};

/// `first` until it says it is finished, then `second` on the same sides.
///
/// Nothing is replayed at the handover. On a stream, the bytes `first` did
/// not use were never taken from the machine below, so `second` is lent
/// exactly the byte after the last one `first` used.
#[derive(Debug, Fork)]
pub struct Then<A, B> {
    /// The machine that runs first.
    #[fork]
    pub first: A,
    /// The machine that runs after it.
    #[fork]
    pub second: B,
    handed: bool,
}

impl<A, B> Then<A, B> {
    /// `first`, then `second`.
    pub fn new(first: A, second: B) -> Self {
        Then {
            first,
            second,
            handed: false,
        }
    }

    /// True once `first` has finished and `second` runs.
    pub fn handed(&self) -> bool {
        self.handed
    }
}

impl<A, B> Machine for Then<A, B>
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
{
    type FromBelow = A::FromBelow;
    type ToBelow = A::ToBelow;
    type FromAbove = A::FromAbove;
    type ToAbove = A::ToAbove;
    type LowerKey = A::LowerKey;
    type UpperKey = A::UpperKey;
    type Fact = A::Fact;

    fn step<Bk: Backing>(&mut self, mem: &mut Mem<Bk>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if self.handed {
            return self.second.step(mem, cx, input);
        }
        let last = self.first.step(mem, cx, input);
        if !last.next.done {
            return last;
        }
        self.handed = true;
        let start = self.second.step(mem, cx, Input::Time);
        Output {
            gave: last.gave,
            used: last.used,
            next: start.next,
        }
    }
}
