//! One machine on top of another.

use fictionet_buf::Fork;

use crate::kind::Kind;
use crate::machine::{Cx, Gave, In, Input, Machine, Next, NextOf, Out, Output, pull};

/// `upper` over `lower`. It is a machine only when the side `lower` gives
/// is the side `upper` needs.
///
/// It holds the two parts and what each last said, and nothing else. To
/// carry something it pulls it from one part and steps the other part with
/// it in the same breath, and it does that only when the part that takes
/// said it takes. So what cannot be taken stays in the part that made it.
#[derive(Debug, Fork)]
pub struct Over<U: Machine, L: Machine> {
    /// The part on top.
    pub upper: U,
    /// The part beneath.
    pub lower: L,
    upper_next: NextOf<U>,
    lower_next: NextOf<L>,
    /// True when a turn ran out of work with something still to carry.
    left: bool,
}

impl<U: Machine, L: Machine> Over<U, L> {
    /// Puts `upper` over `lower`.
    pub fn new(upper: U, lower: L) -> Self {
        Over {
            upper,
            lower,
            upper_next: Next::START,
            lower_next: Next::START,
            left: false,
        }
    }
}

impl<U, L> Over<U, L>
where
    L: Machine,
    U: Machine<Lower = L::Upper, Fact = L::Fact>,
{
    /// Carries what can be carried between the two parts, one thing down
    /// and one thing up in turn, until neither direction can move or the
    /// turn's work is spent.
    fn settle(&mut self, cx: &mut Cx<'_, '_>) {
        loop {
            let down = pull(self.lower_next.above.takes, self.upper_next.below.gives);
            if let Some(pick) = down {
                if cx.work == 0 {
                    self.left = true;
                    return;
                }
                cx.work -= 1;
                let gave = self.upper.step(cx, Input::PullDown(pick));
                self.upper_next = gave.next;
                if let Gave::Down(item) = gave.gave {
                    let took = self.lower.step(cx, Input::Above(item));
                    self.lower_next = took.next;
                    if <L::Upper as Kind>::LENT {
                        self.upper_next = self.upper.step(cx, Input::UsedBelow(took.used)).next;
                    }
                }
            }
            let up = pull(self.upper_next.below.takes, self.lower_next.above.gives);
            if let Some(pick) = up {
                if cx.work == 0 {
                    self.left = true;
                    return;
                }
                cx.work -= 1;
                let gave = self.lower.step(cx, Input::PullUp(pick));
                self.lower_next = gave.next;
                if let Gave::Up(item) = gave.gave {
                    let took = self.upper.step(cx, Input::Below(item));
                    self.upper_next = took.next;
                    if <L::Upper as Kind>::LENT {
                        self.lower_next = self.lower.step(cx, Input::UsedAbove(took.used)).next;
                    }
                }
            }
            if down.is_none() && up.is_none() {
                self.left = false;
                return;
            }
        }
    }
}

impl<U, L> Machine for Over<U, L>
where
    L: Machine,
    U: Machine<Lower = L::Upper, Fact = L::Fact>,
{
    type Lower = L::Lower;
    type Upper = U::Upper;
    type Fact = U::Fact;

    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(item) => {
                let out = self.lower.step(cx, Input::Below(item));
                self.lower_next = out.next;
                used = out.used;
            }
            Input::Above(item) => {
                let out = self.upper.step(cx, Input::Above(item));
                self.upper_next = out.next;
                used = out.used;
            }
            Input::Time => {
                if self.lower_next.due(cx.now) {
                    self.lower_next = self.lower.step(cx, Input::Time).next;
                }
                if self.upper_next.due(cx.now) {
                    self.upper_next = self.upper.step(cx, Input::Time).next;
                }
            }
            Input::Retry => {
                self.lower_next = self.lower.step(cx, Input::Retry).next;
                self.upper_next = self.upper.step(cx, Input::Retry).next;
            }
            Input::PullDown(pick) => {
                let out = self.lower.step(cx, Input::PullDown(pick));
                self.lower_next = out.next;
                if let Gave::Down(item) = out.gave {
                    gave = Gave::Down(item);
                }
            }
            Input::PullUp(pick) => {
                let out = self.upper.step(cx, Input::PullUp(pick));
                self.upper_next = out.next;
                if let Gave::Up(item) = out.gave {
                    gave = Gave::Up(item);
                }
            }
            Input::UsedBelow(count) => {
                self.lower_next = self.lower.step(cx, Input::UsedBelow(count)).next;
            }
            Input::UsedAbove(count) => {
                self.upper_next = self.upper.step(cx, Input::UsedAbove(count)).next;
            }
        }
        self.settle(cx);
        let (lower, upper) = (self.lower_next, self.upper_next);
        Output {
            gave,
            used,
            next: Next {
                at: match (lower.at, upper.at) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                },
                more: self.left || lower.more || upper.more,
                done: lower.done && upper.done,
                below: lower.below,
                above: upper.above,
            },
        }
    }
}
