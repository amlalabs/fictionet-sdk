//! The machine trait: one step function, and what goes in and comes out.

use fictionet_buf::Fork;

use crate::kind::Kind;
use crate::mem::{AccountId, Buffer, Mem, Path, Size};

/// The units of work one child of an `Each` gets in one turn. One transfer
/// between two parts is one unit.
pub const TURN: u32 = 64;

/// A moment on the world's clock, in nanoseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Time(pub u64);

/// The type with no values. It is the key of a side with no keys, and the
/// message of a side nothing crosses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Never {}

impl Fork for Never {
    fn fork(&self) -> Self {
        match *self {}
    }
}

/// What a machine is stepped with besides its input: the time, the memory,
/// and where it sits.
pub struct Cx<'c, 'm> {
    /// The time now.
    pub now: Time,
    /// The one allocator.
    pub mem: &'c mut Mem<'m>,
    /// The account this machine's memory is charged to.
    pub account: AccountId,
    /// Where this machine sits: the place of each `Each` child on the way
    /// down to it. The allocator keeps a copy for a machine that waits.
    pub path: &'c mut Path,
    /// On [`Input::Retry`], the rest of the way to the machine that waited.
    pub to: &'c [u32],
    /// The units of work left in this turn.
    pub work: u32,
    /// The number of the turn. An `Each` gives each child [`TURN`] units in
    /// each turn.
    pub turn: u64,
}

impl Cx<'_, '_> {
    /// Takes a buffer charged to this machine's account. When there is no
    /// memory the allocator puts this machine in the line for the size, and
    /// the machine is stepped with [`Input::Retry`] once the memory is held
    /// for it. Asking again then gives the buffer.
    #[inline]
    pub fn alloc(&mut self, size: Size) -> Option<Buffer> {
        self.mem.alloc(self.account, size, self.path)
    }

    /// The bytes this machine's account can still be charged.
    #[inline]
    pub fn room(&self) -> usize {
        self.mem.room(self.account)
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
        self.more || self.at.is_some_and(|at| at <= now)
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
    match (takes, gives) {
        (_, Gives::Fact) | (Takes::Next | Takes::Key(_), Gives::Item) => Some(None),
        (Takes::Key(key), Gives::Nothing) => Some(Some(key)),
        (Takes::Nothing, Gives::Item | Gives::Nothing) | (Takes::Next, Gives::Nothing) => None,
    }
}

/// One input to a machine with lower side `L`, upper side `U` and facts
/// `F`.
pub enum Input<L: Kind, U: Kind, F> {
    /// Something from below. Offered only when the machine said it takes
    /// from below, or when it is a fact.
    Below(L::Up<F>),
    /// Something from above. Offered only when the machine said it takes
    /// from above.
    Above(U::Down),
    /// The time, in [`Cx::now`]. Also the first step of a new machine.
    Time,
    /// Try again: memory this machine, or a machine inside it, waited for
    /// is now held for it.
    Retry,
    /// Give one thing to send down. With a key on a keyed side.
    PullDown(Option<L::Key>),
    /// Give one thing to pass up. With a key on a keyed side.
    PullUp(Option<U::Key>),
    /// The machine below used this many bytes of what was last lent down.
    UsedBelow(usize),
    /// The machine above used this many bytes of what was last lent up.
    UsedAbove(usize),
}

/// What a pull gave.
pub enum Gave<L: Kind, U: Kind, F> {
    /// Nothing.
    Nothing,
    /// One thing to send down.
    Down(L::Down),
    /// One thing to pass up.
    Up(U::Up<F>),
}

/// What a step returns.
pub struct Output<L: Kind, U: Kind, F> {
    /// The answer to a pull.
    pub gave: Gave<L, U, F>,
    /// On a lent side, how many bytes of the input the machine used.
    pub used: usize,
    /// When it next wants to run, and what its sides take and give.
    pub next: Next<L::Key, U::Key>,
}

impl<L: Kind, U: Kind, F> Output<L, U, F> {
    /// A step that gave nothing.
    pub fn of(next: Next<L::Key, U::Key>) -> Self {
        Output {
            gave: Gave::Nothing,
            used: 0,
            next,
        }
    }

    /// A step that used `used` bytes of a lent input.
    pub fn used(used: usize, next: Next<L::Key, U::Key>) -> Self {
        Output {
            gave: Gave::Nothing,
            used,
            next,
        }
    }

    /// A step that gave `gave`.
    pub fn gave(gave: Gave<L, U, F>, next: Next<L::Key, U::Key>) -> Self {
        Output {
            gave,
            used: 0,
            next,
        }
    }
}

/// A state machine: a struct and one function.
///
/// A machine reaches nothing outside itself. It never calls another
/// machine. The machine that contains two machines carries things between
/// them, by pulling an output from one and stepping the other with it.
pub trait Machine: Sized {
    /// The kind of side it needs below.
    type Lower: Kind;
    /// The kind of side it gives above.
    type Upper: Kind;
    /// The facts that travel up through it. It hears facts of this type
    /// from below and tells facts of this type above.
    type Fact;

    /// Takes one input, changes the machine's fields, and says when it next
    /// wants to run and what each side takes and gives.
    fn step(&mut self, cx: &mut Cx<'_, '_>, input: In<Self>) -> Out<Self>;
}

/// The input of machine `M`.
pub type In<M> = Input<<M as Machine>::Lower, <M as Machine>::Upper, <M as Machine>::Fact>;
/// The output of machine `M`.
pub type Out<M> = Output<<M as Machine>::Lower, <M as Machine>::Upper, <M as Machine>::Fact>;
/// What machine `M` is given from below.
pub type FromBelow<M> = <<M as Machine>::Lower as Kind>::Up<<M as Machine>::Fact>;
/// What machine `M` is given from above.
pub type FromAbove<M> = <<M as Machine>::Upper as Kind>::Down;
/// What machine `M` sends down.
pub type Down<M> = <<M as Machine>::Lower as Kind>::Down;
/// What machine `M` passes up.
pub type Up<M> = <<M as Machine>::Upper as Kind>::Up<<M as Machine>::Fact>;
/// The key of the lower side of machine `M`.
pub type LowerKey<M> = <<M as Machine>::Lower as Kind>::Key;
/// The key of the upper side of machine `M`.
pub type UpperKey<M> = <<M as Machine>::Upper as Kind>::Key;
/// The [`Next`] of machine `M`.
pub type NextOf<M> = Next<LowerKey<M>, UpperKey<M>>;
