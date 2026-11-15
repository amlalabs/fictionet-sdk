//! The machine trait: one step function, and what goes in and comes out.

use core::fmt::Debug;

use fictionet_buf::Fork;

use crate::kind::Held;
use crate::mem::{AccountId, Buffer, Mem, Path, Size};

/// The units of work one child of an `Each` gets in one turn. One transfer
/// between two parts is one unit.
pub const TURN: u32 = 64;

/// A moment on the world's clock, in nanoseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Time(pub u64);

/// The type with no values. It is the key of a side with no keys, and the
/// data of a side no data crosses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Never {}

impl Fork for Never {
    fn fork(&self) -> Self {
        match *self {}
    }
}

/// What a machine is stepped with besides the memory and its input: the
/// time, and where it sits. It is plain data and borrows nothing.
#[derive(Clone, Debug)]
pub struct Cx {
    /// The time now.
    pub now: Time,
    /// The account this machine's memory is charged to.
    pub account: AccountId,
    /// Where this machine sits: the place of each `Each` child on the way
    /// down to it. The allocator keeps a copy for a machine that waits.
    pub path: Path,
    /// On [`Input::Retry`], where the machine that waited sits. A machine
    /// on the way there sends the input on to the next place.
    pub to: Path,
    /// The units of work left in this turn.
    pub work: u32,
    /// The number of the turn. An `Each` gives each child [`TURN`] units in
    /// each turn.
    pub turn: u64,
}

impl Cx {
    /// Takes a buffer charged to this machine's account. When there is no
    /// memory the allocator puts this machine in the line for the size, and
    /// the machine is stepped with [`Input::Retry`] once the memory is held
    /// for it. Asking again then gives the buffer.
    #[inline]
    pub fn alloc(&self, mem: &mut Mem<'_>, size: Size) -> Option<Buffer> {
        mem.alloc(self.account, size, &self.path)
    }

    /// The bytes this machine's account can still be charged.
    #[inline]
    pub fn room(&self, mem: &Mem<'_>) -> usize {
        mem.room(self.account)
    }
}

/// Whether a machine takes an input on one side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Takes<K> {
    /// No data. A fact is still taken.
    Nothing,
    /// The next thing the giver has.
    Next,
    /// The next thing of this key's line, pulled by name. On a keyed side
    /// this also takes what is pulled without a name.
    Key(K),
}

/// What a machine would give on one side if pulled without a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Gives {
    /// Nothing.
    Nothing,
    /// Data.
    Item,
    /// A fact. Only on the upper side.
    Fact,
}

/// One side of a machine, as it stands after a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct Next<L, U> {
    /// When to step it with [`Input::Time`], if ever.
    pub at: Option<Time>,
    /// True when work was left over: step it with [`Input::Time`] again in
    /// the next turn, at the same time.
    pub more: bool,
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
        done: false,
        below: Side::SHUT,
        above: Side::SHUT,
    };

    /// What a container assumes of a part it has not stepped yet: step it
    /// once with [`Input::Time`] before anything else.
    pub const START: Self = Next {
        at: None,
        more: true,
        done: false,
        below: Side::SHUT,
        above: Side::SHUT,
    };

    /// True when the machine should be stepped with [`Input::Time`].
    #[inline]
    pub fn due(&self, now: Time) -> bool {
        self.more
            || match self.at {
                Some(at) => at <= now,
                None => false,
            }
    }
}

/// The pull a container makes for one direction of one side, given what
/// the taker takes and what the giver gives. `Some(None)` pulls without a
/// name, `Some(Some(key))` pulls a key, and `None` pulls nothing.
///
/// This is the whole of backpressure: when it says `None` the giver keeps
/// what it has.
#[inline]
pub fn pull<K: Copy>(takes: Takes<K>, gives: Gives) -> Option<Option<K>> {
    match gives {
        Gives::Fact => Some(None),
        Gives::Item => match takes {
            Takes::Nothing => None,
            Takes::Next | Takes::Key(_) => Some(None),
        },
        Gives::Nothing => match takes {
            Takes::Nothing | Takes::Next => None,
            Takes::Key(key) => Some(Some(key)),
        },
    }
}

/// One input to a machine.
///
/// `B` is what the machine is given from below and `A` what it is given
/// from above. `L` is the key of its lower side and `U` the key of its
/// upper side.
pub enum Input<B, A, L, U> {
    /// Something from below. Offered only when the machine said it takes
    /// from below, or when it is a fact.
    Below(B),
    /// Something from above. Offered only when the machine said it takes
    /// from above.
    Above(A),
    /// The time, in [`Cx::now`]. Also the first step of a new machine.
    Time,
    /// Try again: memory this machine, or a machine inside it, waited for
    /// is now held for it.
    Retry,
    /// Give one thing to send down. With a key on a keyed side.
    PullDown(Option<L>),
    /// Give one thing to pass up. With a key on a keyed side.
    PullUp(Option<U>),
    /// The machine below used this many bytes of what was last lent down.
    UsedBelow(usize),
    /// The machine above used this many bytes of what was last lent up.
    UsedAbove(usize),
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
    /// On a lent side, how many bytes of the input the machine used.
    pub used: usize,
    /// When it next wants to run, and what its sides take and give.
    pub next: Next<L, U>,
}

impl<D, P, L, U> Output<D, P, L, U> {
    /// A step that gave nothing.
    pub fn of(next: Next<L, U>) -> Self {
        Output {
            gave: Gave::Nothing,
            used: 0,
            next,
        }
    }

    /// A step that used `used` bytes of a lent input.
    pub fn used(used: usize, next: Next<L, U>) -> Self {
        Output {
            gave: Gave::Nothing,
            used,
            next,
        }
    }

    /// A step that gave `gave`.
    pub fn gave(gave: Gave<D, P>, next: Next<L, U>) -> Self {
        Output {
            gave,
            used: 0,
            next,
        }
    }
}

/// A state machine: a struct and one function.
///
/// A machine has a lower side and an upper side. The four types that cross
/// them are named here, and a machine names a kind by using the kind's two
/// types for a side (see [`stream`](crate::stream) and the kinds beside
/// it). Two machines compose when the
/// types on the side between them are the same.
///
/// A machine reaches nothing outside itself. It never calls another
/// machine. The machine that contains two machines carries things between
/// them, by pulling an output from one and stepping the other with it.
pub trait Machine: Sized {
    /// What it is given from below: the `Up` of the kind it needs.
    type FromBelow: Held;
    /// What it sends down: the `Down` of the kind it needs.
    type ToBelow: Held;
    /// What it is given from above: the `Down` of the kind it gives.
    type FromAbove: Held;
    /// What it passes up: the `Up` of the kind it gives.
    type ToAbove: Held;
    /// What a pull on its lower side can name. A side with nothing to name
    /// uses [`Never`].
    type LowerKey: Copy + Ord + Debug + Fork;
    /// What a pull on its upper side can name. A side with nothing to name
    /// uses [`Never`].
    type UpperKey: Copy + Ord + Debug + Fork;
    /// The facts it hears from below, among what it is given from there.
    type Fact;

    /// Takes one input, changes the machine's fields, and says when it next
    /// wants to run and what each side takes and gives. `mem` is the one
    /// allocator, and `cx` the time and where the machine sits.
    fn step(&mut self, mem: &mut Mem<'_>, cx: &mut Cx, input: In<Self>) -> Out<Self>;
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
