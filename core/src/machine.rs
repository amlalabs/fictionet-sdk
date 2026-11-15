//! The machine trait: one step function, and what goes in and comes out.

use crate::mem::{AccountId, Buffer, Mem, Refused, Size};

/// A moment on the world's clock, in nanoseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Time(pub u64);

/// What a machine is stepped with besides the memory and its input: the
/// time and current account. It is plain data and borrows nothing.
#[derive(Clone, Copy, Debug)]
pub struct Cx {
    /// The time now.
    pub now: Time,
    /// The account this machine's memory is charged to.
    pub account: AccountId,
}

impl Cx {
    /// Takes a buffer charged to this machine's account. When there is no
    /// memory now ([`Refused::Wait`]), the machine reports [`Next::wait`]
    /// and asks again when stepped with [`Input::Retry`]. No request or
    /// buffer is kept by the allocator. The first request that fits gets
    /// memory. An impossible request returns [`Refused::Never`].
    #[inline]
    pub fn alloc(&self, mem: &mut Mem, size: Size) -> Result<Buffer, Refused> {
        mem.alloc(self.account, size)
    }

    /// The bytes this machine's account can still be charged.
    #[inline]
    pub fn room(&self, mem: &Mem) -> usize {
        mem.room(self.account)
    }
}

/// What a machine takes on one side. A pull carries it to the giver, so
/// the giver knows what the taker will accept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Takes {
    /// No data. A fact is still taken.
    Nothing,
    /// The next thing the giver has.
    Next,
}

/// What a machine would give on one side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gives {
    /// Nothing.
    Nothing,
    /// Data: a pull that takes the next thing would get something.
    Item,
    /// A fact, taken whatever the taker takes.
    Fact,
}

/// One side of a machine, as it stands after a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Side {
    /// What it takes from this side.
    pub takes: Takes,
    /// What it would give on this side.
    pub gives: Gives,
}

impl Side {
    /// A side that takes nothing and gives nothing.
    pub const SHUT: Self = Side {
        takes: Takes::Nothing,
        gives: Gives::Nothing,
    };
}

/// What a machine says after every step: when it next wants to run, and
/// what each side takes and gives from now until its next step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Next {
    /// When to step it with [`Input::Time`], if ever.
    pub at: Option<Time>,
    /// True when it has more to do at this same time: step it with
    /// [`Input::Time`] again.
    pub more: bool,
    /// True while this machine or one of its children waits for memory.
    /// A memory notification steps it with [`Input::Retry`] so it can ask again.
    pub wait: bool,
    /// True when it is finished: it will give nothing more and take
    /// nothing more.
    pub done: bool,
    /// The lower side.
    pub below: Side,
    /// The upper side.
    pub above: Side,
}

impl Next {
    /// Takes nothing, gives nothing, and never asks to run.
    pub const IDLE: Self = Next {
        at: None,
        more: false,
        wait: false,
        done: false,
        below: Side::SHUT,
        above: Side::SHUT,
    };

    /// What a container assumes of a part it has not stepped yet: step it
    /// once with [`Input::Time`] before anything else.
    pub const START: Self = Next {
        at: None,
        more: true,
        wait: false,
        done: false,
        below: Side::SHUT,
        above: Side::SHUT,
    };

    /// True when the machine should be stepped with [`Input::Time`].
    #[inline]
    pub fn due(&self, now: Time) -> bool {
        !self.done
            && (self.more
                || match self.at {
                    Some(at) => at <= now,
                    None => false,
                })
    }
}

impl Takes {
    /// The pull a container makes for one direction of one side, given what
    /// the taker takes and what the giver gives. Facts are always taken.
    /// Data is pulled only when the taker takes the next item.
    ///
    /// When this says `None`, the giver keeps what it has.
    #[inline]
    pub fn pull(self, gives: Gives) -> Option<Self> {
        match (self, gives) {
            (_, Gives::Fact) | (Takes::Next, Gives::Item) => Some(self),
            (_, Gives::Nothing) | (Takes::Nothing, Gives::Item) => None,
        }
    }
}

/// One input to a machine.
///
/// `B` is what the machine is given from below and `A` what it is given
/// from above.
///
/// What a machine is given is its own from then on. A machine that uses
/// only part of a buffer keeps the rest in its own state.
pub enum Input<B, A> {
    /// Something from below. Offered only when the machine said it takes
    /// from below, or when it is a fact.
    Below(B),
    /// Something from above. Offered only when the machine said it takes
    /// from above.
    Above(A),
    /// The time, in [`Cx::now`]. Also the first step of a new machine.
    Time,
    /// Try waiting allocations again. A parent steps only children whose
    /// last [`Next`] said they wait and are not done. Memory may still be
    /// unavailable to a child, which keeps saying it waits.
    Retry,
    /// Give one thing to send down, of what the taker below takes.
    PullDown(Takes),
    /// Give one thing to pass up, of what the taker above takes.
    PullUp(Takes),
}

/// What a pull gave. `D` is what the machine sends down and `U` what it
/// passes up.
pub enum Gave<D, U> {
    /// Nothing.
    Nothing,
    /// One thing to send down.
    Down(D),
    /// One thing to pass up.
    Up(U),
}

/// What a step returns.
///
/// `D` is what the machine sends down and `P` what it passes up.
pub struct Output<D, P> {
    /// The answer to a pull.
    pub gave: Gave<D, P>,
    /// When it next wants to run, and what its sides take and give.
    pub next: Next,
}

impl<D, P> Output<D, P> {
    /// A step that gave nothing.
    pub fn of(next: Next) -> Self {
        Output {
            gave: Gave::Nothing,
            next,
        }
    }
}

/// A state machine: a struct and one function.
///
/// A machine has a lower side and an upper side. The four types that cross
/// them are named here. Two machines compose when the types on the side
/// between them are the same, independently of the machines underneath.
///
/// A frame side uses `Buffer` downward and `Rise<Buffer, F>` upward;
/// delivered frames must be whole frames received, though frames may be lost.
/// An addressed packet side uses `Packet<Addr>` and `Rise<Packet<Addr>, F>`;
/// whole addressed packets may be lost, repeated, or reordered.
/// A stream side uses `Bytes` and `Rise<Bytes, F>`; delivered bytes are an
/// ordered prefix of the written bytes, equal at orderly end. No bytes follow
/// an end or reset, and the receiver owns every unconsumed remainder.
/// Typed requests and replies use their ordinary types, with `Rise<T, F>`
/// upward; delivery is an ordered prefix with no loss. Producers and their
/// behavioral proofs establish these contracts.
///
/// A machine reaches nothing outside itself. It never calls another
/// machine. The machine that contains two machines carries things between
/// them, by pulling an output from one and stepping the other with it.
///
/// One step does a bounded amount of work: it takes its one input, and a
/// machine made of machines carries at most one thing each way between
/// two parts. A machine with more to do at the same time says so with
/// [`Next::more`] and is stepped again. No step is counted and none is
/// cut short.
pub trait Machine: Sized {
    /// What it is given from below: the concrete item type it receives.
    type FromBelow;
    /// What it sends down: the concrete item type it sends.
    type ToBelow;
    /// What it is given from above: the concrete reply type.
    type FromAbove;
    /// What it passes up: the concrete request or event type.
    type ToAbove;
    /// The facts it hears from below, among what it is given from there.
    type Fact;

    /// Takes one input, changes the machine's fields, and says when it next
    /// wants to run and what each side takes and gives. `mem` is the one
    /// allocator, and `cx` the time and where the machine sits.
    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self>;
}

/// The input of machine `M`.
pub type In<M> = Input<<M as Machine>::FromBelow, <M as Machine>::FromAbove>;
/// The output of machine `M`.
pub type Out<M> = Output<<M as Machine>::ToBelow, <M as Machine>::ToAbove>;
