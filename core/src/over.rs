//! One machine on top of another.

use fictionet_derive::Fork;

use crate::kind::Held;
use crate::machine::{Cx, Gave, In, Input, Machine, Next, NextOf, Out, Output, Time, pull};
use crate::mem::{Backing, Mem};

/// `upper` over `lower`. It is a machine only when what `lower` passes up
/// is what `upper` is given from below, and what `upper` sends down is
/// what `lower` is given from above.
///
/// It holds the two parts and what each last said, and nothing else. To
/// carry something it pulls it from one part and steps the other part with
/// it in the same breath, and it does that only when the part that takes
/// said it takes. So what cannot be taken stays in the part that made it.
#[derive(Debug, Fork)]
pub struct Over<U: Machine, L: Machine> {
    /// The part on top.
    #[fork]
    pub upper: U,
    /// The part beneath.
    #[fork]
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

/// The sooner of two times.
fn sooner(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    match (a, b) {
        (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
        (Some(at), None) | (None, Some(at)) => Some(at),
        (None, None) => None,
    }
}

impl<U, L> Over<U, L>
where
    L: Machine,
    U: Machine<FromBelow = L::ToAbove, ToBelow = L::FromAbove, LowerKey = L::UpperKey>,
{
    /// Pulls one thing from the upper part and steps the lower part with
    /// it. On a lent side the upper part then hears how much was used.
    fn carry_down<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, pick: Option<L::UpperKey>) {
        let gave = self.upper.step(mem, cx, Input::PullDown(pick));
        self.upper_next = gave.next;
        if let Gave::Down(item) = gave.gave {
            let took = self.lower.step(mem, cx, Input::Above(item));
            self.lower_next = took.next;
            if <L::FromAbove as Held>::LENT {
                self.upper_next = self.upper.step(mem, cx, Input::UsedBelow(took.used)).next;
            }
        }
    }

    /// Pulls one thing from the lower part and steps the upper part with
    /// it. On a lent side the lower part then hears how much was used.
    fn carry_up<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, pick: Option<L::UpperKey>) {
        let gave = self.lower.step(mem, cx, Input::PullUp(pick));
        self.lower_next = gave.next;
        if let Gave::Up(item) = gave.gave {
            let took = self.upper.step(mem, cx, Input::Below(item));
            self.upper_next = took.next;
            if <L::ToAbove as Held>::LENT {
                self.lower_next = self.lower.step(mem, cx, Input::UsedAbove(took.used)).next;
            }
        }
    }

    /// Carries what can be carried between the two parts, one thing down
    /// and one thing up in turn, until neither direction can move or the
    /// turn's work is spent. Each thing carried is one unit of work.
    fn settle<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        loop {
            let down = pull(self.lower_next.above.takes, self.upper_next.below.gives);
            if let Some(pick) = down {
                if cx.work == 0 {
                    self.left = true;
                    return;
                }
                cx.work -= 1;
                self.carry_down(mem, cx, pick);
            }
            let up = pull(self.upper_next.below.takes, self.lower_next.above.gives);
            if let Some(pick) = up {
                if cx.work == 0 {
                    self.left = true;
                    return;
                }
                cx.work -= 1;
                self.carry_up(mem, cx, pick);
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
    U: Machine<FromBelow = L::ToAbove, ToBelow = L::FromAbove, LowerKey = L::UpperKey>,
{
    type FromBelow = L::FromBelow;
    type ToBelow = L::ToBelow;
    type FromAbove = U::FromAbove;
    type ToAbove = U::ToAbove;
    type LowerKey = L::LowerKey;
    type UpperKey = U::UpperKey;
    type Fact = L::Fact;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(item) => {
                let out = self.lower.step(mem, cx, Input::Below(item));
                self.lower_next = out.next;
                used = out.used;
            }
            Input::Above(item) => {
                let out = self.upper.step(mem, cx, Input::Above(item));
                self.upper_next = out.next;
                used = out.used;
            }
            Input::Time => {
                if self.lower_next.due(cx.now) {
                    self.lower_next = self.lower.step(mem, cx, Input::Time).next;
                }
                if self.upper_next.due(cx.now) {
                    self.upper_next = self.upper.step(mem, cx, Input::Time).next;
                }
            }
            Input::Retry => {
                self.lower_next = self.lower.step(mem, cx, Input::Retry).next;
                self.upper_next = self.upper.step(mem, cx, Input::Retry).next;
            }
            Input::PullDown(pick) => {
                let out = self.lower.step(mem, cx, Input::PullDown(pick));
                self.lower_next = out.next;
                if let Gave::Down(item) = out.gave {
                    gave = Gave::Down(item);
                }
            }
            Input::PullUp(pick) => {
                let out = self.upper.step(mem, cx, Input::PullUp(pick));
                self.upper_next = out.next;
                if let Gave::Up(item) = out.gave {
                    gave = Gave::Up(item);
                }
            }
            Input::UsedBelow(count) => {
                self.lower_next = self.lower.step(mem, cx, Input::UsedBelow(count)).next;
            }
            Input::UsedAbove(count) => {
                self.upper_next = self.upper.step(mem, cx, Input::UsedAbove(count)).next;
            }
        }
        self.settle(mem, cx);
        Output {
            gave,
            used,
            next: Next {
                at: sooner(self.lower_next.at, self.upper_next.at),
                more: self.left || self.lower_next.more || self.upper_next.more,
                done: self.lower_next.done && self.upper_next.done,
                below: self.lower_next.below,
                above: self.upper_next.above,
            },
        }
    }
}
