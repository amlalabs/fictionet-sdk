//! One machine on top of another.
//!
//! The allocator is called `memory` in this file and not `mem`, as it is
//! elsewhere: Aeneas keeps a parameter's name, and in the Lean it writes a
//! parameter called `mem` hides the module of that name.

use fictionet_derive::Fork;

use crate::machine::{Cx, Gave, In, Input, Machine, Next, NextOf, Out, Output, Time};
use crate::mem::Mem;

/// `upper` over `lower`. It is a machine only when what `lower` passes up
/// is what `upper` is given from below, and what `upper` sends down is
/// what `lower` is given from above.
///
/// It holds the two parts and what each last said, and nothing else. To
/// carry something it pulls it from one part and steps the other part with
/// it in the same breath, and it does that only when the part that takes
/// said it takes. So what cannot be taken stays in the part that made it.
///
/// One step gives its input to the part it is for, then carries at most
/// one thing up and at most one thing down. When more could be carried it
/// says [`Next::more`] and is stepped again. So one step is a bounded
/// amount of work whatever the parts hold, and the machine that contains
/// this one can step another machine in between.
///
/// It comes to rest, saying no `more`, when neither part says `more` and
/// nothing can be carried. That happens after finitely many steps when
/// each part has finitely much to give at this time and, once it says it
/// gives, gives something when pulled. A part that always has more keeps
/// its `Over` stepping for as long as it is stepped.
#[derive(Fork)]
pub struct Over<U: Machine, L: Machine> {
    /// The part on top.
    #[fork]
    pub upper: U,
    /// The part beneath.
    #[fork]
    pub lower: L,
    upper_next: NextOf<U>,
    lower_next: NextOf<L>,
}

impl<U: Machine, L: Machine> Over<U, L> {
    /// Puts `upper` over `lower`.
    pub fn new(upper: U, lower: L) -> Self {
        Over {
            upper,
            lower,
            upper_next: Next::START,
            lower_next: Next::START,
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
    L::LowerKey: Copy,
    L::UpperKey: Copy,
    U::UpperKey: Copy,
{
    /// When the lower part takes and the upper part gives: pulls one thing
    /// from the upper part and steps the lower part with it.
    fn carry_down(&mut self, memory: &mut Mem, cx: &mut Cx) {
        let Some(pick) = self
            .lower_next
            .above
            .takes
            .pull(self.upper_next.below.gives)
        else {
            return;
        };
        let gave = self.upper.step(memory, cx, Input::PullDown(pick));
        self.upper_next = gave.next;
        if let Gave::Down(item) = gave.gave {
            self.lower_next = self.lower.step(memory, cx, Input::Above(item)).next;
        }
    }

    /// When the upper part takes and the lower part gives: pulls one thing
    /// from the lower part and steps the upper part with it.
    fn carry_up(&mut self, memory: &mut Mem, cx: &mut Cx) {
        let Some(pick) = self
            .upper_next
            .below
            .takes
            .pull(self.lower_next.above.gives)
        else {
            return;
        };
        let gave = self.lower.step(memory, cx, Input::PullUp(pick));
        self.lower_next = gave.next;
        if let Gave::Up(item) = gave.gave {
            self.upper_next = self.upper.step(memory, cx, Input::Below(item)).next;
        }
    }

    /// True when something can be carried between the two parts.
    fn moves(&self) -> bool {
        self.lower_next
            .above
            .takes
            .pull(self.upper_next.below.gives)
            .is_some()
            || self
                .upper_next
                .below
                .takes
                .pull(self.lower_next.above.gives)
                .is_some()
    }
}

impl<U, L> Machine for Over<U, L>
where
    L: Machine,
    U: Machine<FromBelow = L::ToAbove, ToBelow = L::FromAbove, LowerKey = L::UpperKey>,
    L::LowerKey: Copy,
    L::UpperKey: Copy,
    U::UpperKey: Copy,
{
    type FromBelow = L::FromBelow;
    type ToBelow = L::ToBelow;
    type FromAbove = U::FromAbove;
    type ToAbove = U::ToAbove;
    type LowerKey = L::LowerKey;
    type UpperKey = U::UpperKey;
    type Fact = L::Fact;

    fn step(&mut self, memory: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(item) => {
                self.lower_next = self.lower.step(memory, cx, Input::Below(item)).next;
            }
            Input::Above(item) => {
                self.upper_next = self.upper.step(memory, cx, Input::Above(item)).next;
            }
            Input::Time => {
                if self.lower_next.due(cx.now) {
                    self.lower_next = self.lower.step(memory, cx, Input::Time).next;
                }
                if self.upper_next.due(cx.now) {
                    self.upper_next = self.upper.step(memory, cx, Input::Time).next;
                }
            }
            Input::Retry => {
                if self.lower_next.wait && !self.lower_next.done {
                    self.lower_next = self.lower.step(memory, cx, Input::Retry).next;
                }
                if self.upper_next.wait && !self.upper_next.done {
                    self.upper_next = self.upper.step(memory, cx, Input::Retry).next;
                }
            }
            Input::PullDown(pick) => {
                let out = self.lower.step(memory, cx, Input::PullDown(pick));
                self.lower_next = out.next;
                if let Gave::Down(item) = out.gave {
                    gave = Gave::Down(item);
                }
            }
            Input::PullUp(pick) => {
                let out = self.upper.step(memory, cx, Input::PullUp(pick));
                self.upper_next = out.next;
                if let Gave::Up(item) = out.gave {
                    gave = Gave::Up(item);
                }
            }
        }
        self.carry_up(memory, cx);
        self.carry_down(memory, cx);
        Output {
            gave,
            next: Next {
                at: sooner(self.lower_next.at, self.upper_next.at),
                more: self.lower_next.more || self.upper_next.more || self.moves(),
                wait: (self.lower_next.wait && !self.lower_next.done)
                    || (self.upper_next.wait && !self.upper_next.done),
                done: self.lower_next.done && self.upper_next.done,
                below: self.lower_next.below,
                above: self.upper_next.above,
            },
        }
    }
}
