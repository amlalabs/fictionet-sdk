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
    /// memory now ([`Refused::Wait`]) the allocator queues the allocation
    /// for this account and size. The machine reports [`Next::wait`] and
    /// asks again when stepped with [`Input::Retry`]. If memory is held
    /// for its request, asking again gives the buffer. A request that can
    /// never be met ([`Refused::Never`]) leaves no one in the line.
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
pub enum Takes<K> {
    /// No data. A fact is still taken.
    Nothing,
    /// The next thing the giver has. On a keyed side, the next thing of
    /// any key.
    Next,
    /// The next thing of this key's line, and of no other.
    Key(K),
}

/// What a machine would give on one side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gives {
    /// Nothing.
    Nothing,
    /// Data: a pull that takes the next thing would get something.
    Item,
    /// Something that is taken whatever the taker takes: a fact, or on a
    /// keyed side the news that a key's line has something.
    Fact,
}

/// One side of a machine, as it stands after a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Side<K> {
    /// What it takes from this side.
    pub takes: Takes<K>,
    /// What it would give on this side.
    pub gives: Gives,
}

impl<K> Side<K> {
    /// A side that takes nothing and gives nothing.
    pub const SHUT: Self = Side {
        takes: Takes::Nothing,
        gives: Gives::Nothing,
    };
}

/// What a machine says after every step: when it next wants to run, and
/// what each side takes and gives from now until its next step.
///
/// `L` is the key of the lower side and `U` the key of the upper side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Next<L, U> {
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
    pub below: Side<L>,
    /// The upper side.
    pub above: Side<U>,
}

impl<L, U> Next<L, U> {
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

impl<K> Takes<K> {
    /// The pull a container makes for one direction of one side, given what
    /// the taker takes and what the giver gives. `None` pulls nothing.
    /// Otherwise the pull carries what the giver may answer with:
    /// [`Takes::Nothing`] asks only for what is always taken, [`Takes::Next`]
    /// for the next thing, and [`Takes::Key`] for the next thing of one key.
    ///
    /// This is the whole of backpressure: when it says `None` the giver keeps
    /// what it has.
    #[inline]
    pub fn pull(self, gives: Gives) -> Option<Self> {
        match gives {
            Gives::Fact => match self {
                Takes::Next => Some(Takes::Next),
                Takes::Nothing | Takes::Key(_) => Some(Takes::Nothing),
            },
            Gives::Item => match self {
                Takes::Nothing => None,
                Takes::Next => Some(Takes::Next),
                Takes::Key(key) => Some(Takes::Key(key)),
            },
            Gives::Nothing => match self {
                Takes::Nothing | Takes::Next => None,
                Takes::Key(key) => Some(Takes::Key(key)),
            },
        }
    }
}

/// One input to a machine.
///
/// `B` is what the machine is given from below and `A` what it is given
/// from above. `L` is the key of its lower side and `U` the key of its
/// upper side.
///
/// What a machine is given is its own from then on. A machine that uses
/// only part of a buffer keeps the rest in its own state.
pub enum Input<B, A, L, U> {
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
    PullDown(Takes<L>),
    /// Give one thing to pass up, of what the taker above takes.
    PullUp(Takes<U>),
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
/// `D` is what the machine sends down and `P` what it passes up. `L` is
/// the key of its lower side and `U` the key of its upper side.
pub struct Output<D, P, L, U> {
    /// The answer to a pull.
    pub gave: Gave<D, P>,
    /// When it next wants to run, and what its sides take and give.
    pub next: Next<L, U>,
}

impl<D, P, L, U> Output<D, P, L, U> {
    /// A step that gave nothing.
    pub fn of(next: Next<L, U>) -> Self {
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
/// behavioral proofs establish these contracts. `Told<K, T>` adds discovery
/// and selective pulling for each key, preserving the contract per key.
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
    /// What a pull on its lower side can name. A side with nothing to name
    /// uses [`core::convert::Infallible`].
    type LowerKey;
    /// What a pull on its upper side can name. A side with nothing to name
    /// uses [`core::convert::Infallible`].
    type UpperKey;
    /// The facts it hears from below, among what it is given from there.
    type Fact;

    /// Takes one input, changes the machine's fields, and says when it next
    /// wants to run and what each side takes and gives. `mem` is the one
    /// allocator, and `cx` the time and where the machine sits.
    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self>;
}

/// The input of machine `M`.
pub type In<M> = Input<
    <M as Machine>::FromBelow,
    <M as Machine>::FromAbove,
    <M as Machine>::LowerKey,
    <M as Machine>::UpperKey,
>;
/// The output of machine `M`.
pub type Out<M> = Output<
    <M as Machine>::ToBelow,
    <M as Machine>::ToAbove,
    <M as Machine>::LowerKey,
    <M as Machine>::UpperKey,
>;
/// The [`Next`] of machine `M`.
pub type NextOf<M> = Next<<M as Machine>::LowerKey, <M as Machine>::UpperKey>;
