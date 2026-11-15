//! One machine, then another on the same lower side.

use fictionet_buf::Fork;

use crate::machine::{Cx, In, Input, Machine, Out, Output};

/// `first` until it says it is finished, then `second` on the same sides.
///
/// Nothing is replayed at the handover. On a stream, the bytes `first` did
/// not use were never taken from the machine below, so `second` is lent
/// exactly the byte after the last one `first` used.
#[derive(Debug, Fork)]
pub struct Then<A, B> {
    /// The machine that runs first.
    pub first: A,
    /// The machine that runs after it.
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
    B: Machine<Lower = A::Lower, Upper = A::Upper, Fact = A::Fact>,
{
    type Lower = A::Lower;
    type Upper = A::Upper;
    type Fact = A::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        if self.handed {
            return self.second.step(cx, input);
        }
        let last = self.first.step(cx, input);
        if !last.next.done {
            return last;
        }
        self.handed = true;
        Output {
            gave: last.gave,
            used: last.used,
            next: self.second.step(cx, Input::Time).next,
        }
    }
}
