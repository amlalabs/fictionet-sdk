//! One step, its input, and what the machine says afterward.

/// A moment on the world's clock, in nanoseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Time(pub u64);

/// The context supplied to a step.
#[derive(Clone, Copy, Debug)]
pub struct Cx {
    /// The time now.
    pub now: Time,
}

/// What a receiver accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Takes {
    /// No data. Facts are still accepted.
    Nothing,
    /// The next item.
    Next,
}

/// What a giver has available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gives {
    /// Nothing.
    Nothing,
    /// Data available to a receiver taking the next item.
    Item,
    /// A fact, accepted regardless of the receiver's data readiness.
    Fact,
}

/// What one side accepts and has available after a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Side {
    /// What it accepts.
    pub takes: Takes,
    /// What it has available.
    pub gives: Gives,
}

impl Side {
    /// A side that accepts and gives nothing.
    pub const SHUT: Self = Self {
        takes: Takes::Nothing,
        gives: Gives::Nothing,
    };
}

/// When the machine should run again and the state of its sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Next {
    /// When to supply [`Input::Time`].
    pub at: Option<Time>,
    /// Whether another step at the current time can do more work.
    pub more: bool,
    /// Whether the machine has finished.
    pub done: bool,
    /// The lower side.
    pub below: Side,
    /// The upper side.
    pub above: Side,
}

impl Next {
    /// No input accepted, no output available, and no requested step.
    pub const IDLE: Self = Self {
        at: None,
        more: false,
        done: false,
        below: Side::SHUT,
        above: Side::SHUT,
    };

    /// A new machine must be stepped with the time before other input.
    pub const START: Self = Self {
        more: true,
        ..Self::IDLE
    };

    /// Whether to step with the time now.
    pub fn due(&self, now: Time) -> bool {
        !self.done && (self.more || self.at.is_some_and(|at| at <= now))
    }
}

impl Takes {
    /// The pull permitted by the receiver and giver. Facts always pass.
    pub fn pull(self, gives: Gives) -> Option<Self> {
        match (self, gives) {
            (_, Gives::Fact) | (Self::Next, Gives::Item) => Some(self),
            (_, Gives::Nothing) | (Self::Nothing, Gives::Item) => None,
        }
    }
}

/// One owned input. A receiver keeps any portion it has not consumed.
pub enum Input<B, A> {
    /// A value from below.
    Below(B),
    /// A value from above.
    Above(A),
    /// The time in [`Cx::now`], including the first step.
    Time,
    /// A request for one value going down.
    PullDown(Takes),
    /// A request for one value going up.
    PullUp(Takes),
}

/// The answer to a pull.
pub enum Gave<D, U> {
    /// Nothing was available.
    Nothing,
    /// A value going down.
    Down(D),
    /// A value going up.
    Up(U),
}

/// A step's answer and the state afterward.
pub struct Output<D, U> {
    /// The answer to a pull.
    pub gave: Gave<D, U>,
    /// When to run again and what each side accepts and gives.
    pub next: Next,
}

impl<D, U> Output<D, U> {
    /// A step that gave nothing.
    pub fn of(next: Next) -> Self {
        Self {
            gave: Gave::Nothing,
            next,
        }
    }
}

/// A state machine with concrete types on each side.
///
/// Values cross sides by moving. A machine receiving bytes is generic over
/// their owner and reads through `AsRef<[u8]>`. It chooses its own output
/// types. One step does bounded work; remaining work sets [`Next::more`].
pub trait Machine: Sized {
    /// What it receives from below.
    type FromBelow;
    /// What it sends down.
    type ToBelow;
    /// What it receives from above.
    type FromAbove;
    /// What it passes up.
    type ToAbove;
    /// The facts it receives from below.
    type Fact;

    /// Consumes one input and reports the resulting state.
    fn step(&mut self, cx: &mut Cx, input: In<Self>) -> Out<Self>;
}

/// The input of machine `M`.
pub type In<M> = Input<<M as Machine>::FromBelow, <M as Machine>::FromAbove>;
/// The output of machine `M`.
pub type Out<M> = Output<<M as Machine>::ToBelow, <M as Machine>::ToAbove>;
