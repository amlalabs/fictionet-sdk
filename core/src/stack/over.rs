//! One upper machine over two lower machines, as the routes of a demux:
//! `Demux::new(Over::new(On::<6, _>(tcp), On::<17, _>(udp), sockets))`.
//!
//! The two lower machines are routes, so the demux below gives each the
//! items its number claims and takes down what each gives. The upper
//! machine stands on both: what each lower machine gives up, the upper
//! takes, and what the upper gives down for each, that one takes. Items
//! cross unchanged. How they cross between the upper machine and one lower
//! machine is a [`Crossing`]: one kind of item each way ([`Face`]), one
//! kind going down only ([`Downward`]), or two of these at once (a pair).
//!
//! A step, from below or from above, steps the machine it is for, then
//! settles: it steps a machine only when it has a reason to step (its
//! neighbor holds an item for it, or its own work is waiting) until none
//! has one. A machine stepped pulls only what it has room for.
//!
//! A settle runs only when a machine changed since the last one (it was
//! stepped and did something, or pulled from) or a kept wake has come. A
//! machine's wake is read once after it changed, not after every step.

use super::demux::{Ascend, Descend, Outgoing, Pass};
use super::{Down, Up, busy};
use crate::{Holds, Room, SM, Source, Time, Wake};
use core::marker::PhantomData;

/// What a look at a crossing did.
#[derive(Clone, Copy)]
pub enum Crossed {
    /// Nothing was stepped: the giver holds nothing and the taker's own
    /// work is not waiting.
    Empty,
    /// The taker was stepped and did nothing.
    Idle,
    /// The taker was stepped and did something.
    Moved,
}

impl Crossed {
    /// Two looks at the crossings between the same two machines, as one:
    /// moved if either moved, else idle if either stepped.
    #[must_use]
    pub const fn or(self, other: Self) -> Self {
        match self {
            Self::Moved => self,
            Self::Idle => match other {
                Self::Moved => other,
                Self::Idle | Self::Empty => self,
            },
            Self::Empty => other,
        }
    }
}

/// How items cross between an upper machine `U` and a lower machine `L`.
pub trait Crossing<U, L> {
    /// Whether an item can cross now, either way: a giver holds one its
    /// taker has room for.
    fn ready(upper: &U, lower: &L) -> bool;

    /// Steps `upper` on what `lower` gives up, when `upper` has a reason:
    /// its own work is waiting (its wake, `wake`, has come), or `lower`
    /// holds an item.
    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> Crossed;

    /// Steps `lower` on what `upper` gives down, when `lower` has a reason:
    /// its own work is waiting (its wake, `wake`, has come), or `upper`
    /// holds an item.
    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> Crossed;
}

/// Whether `giver` holds an item that `taker` has room for.
fn offers<T, G, M>(giver: &G, taker: &M) -> bool
where
    G: Holds<T> + Source<T>,
    M: Room<T>,
{
    if !giver.holds() {
        return false;
    }
    match giver.front() {
        Some(item) => taker.room_for(item),
        None => taker.room(),
    }
}

/// Steps `taker` on `giver`. Out of line, so the checks that decide
/// whether to step stay small where they are made.
#[inline(never)]
fn step<T, M: SM<T>, S: Source<T>>(taker: &mut M, now: Time, giver: &mut S) -> Option<Time> {
    taker.step(now, giver)
}

/// What a step that answered `answer` at `now` did.
const fn stepped(answer: Option<Time>, now: Time) -> Crossed {
    if busy(answer, now) {
        Crossed::Moved
    } else {
        Crossed::Idle
    }
}

/// Steps `taker`, whose wake is `wake`, on `giver` when it has a reason:
/// its own work is waiting, or `giver` holds an item. The taker pulls only
/// what it has room for, so an item it has no room for stays with the
/// giver.
fn cross<T, G, M>(now: Time, wake: Option<Time>, giver: &mut G, taker: &mut M) -> Crossed
where
    G: Holds<T> + Source<T>,
    M: SM<T>,
{
    if Time::due(wake, now) {
        return stepped(step::<T, M, G>(taker, now, giver), now);
    }
    if giver.holds() {
        stepped(step::<T, M, G>(taker, now, giver), now)
    } else {
        Crossed::Empty
    }
}

/// One kind of item each way: `X` going up, `Y` going down.
pub struct Face<X, Y>(PhantomData<(X, Y)>);

/// One kind of item going down only, `Y`.
pub struct Downward<Y>(PhantomData<Y>);

impl<X, Y, U, L> Crossing<U, L> for Face<X, Y>
where
    U: SM<Up<X>> + Room<Up<X>> + Source<Down<Y>> + Holds<Down<Y>>,
    L: SM<Down<Y>> + Room<Down<Y>> + Source<Up<X>> + Holds<Up<X>>,
{
    fn ready(upper: &U, lower: &L) -> bool {
        if offers::<Up<X>, L, U>(lower, upper) {
            return true;
        }
        offers::<Down<Y>, U, L>(upper, lower)
    }

    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> Crossed {
        cross::<Up<X>, L, U>(now, wake, lower, upper)
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> Crossed {
        cross::<Down<Y>, U, L>(now, wake, upper, lower)
    }
}

impl<Y, U, L> Crossing<U, L> for Downward<Y>
where
    U: Source<Down<Y>> + Holds<Down<Y>>,
    L: SM<Down<Y>> + Room<Down<Y>>,
{
    fn ready(upper: &U, lower: &L) -> bool {
        offers::<Down<Y>, U, L>(upper, lower)
    }

    /// Nothing goes up, and the upper machine's own work is the other
    /// crossings' to step.
    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> Crossed {
        let _ = (now, wake, lower, upper);
        Crossed::Empty
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> Crossed {
        cross::<Down<Y>, U, L>(now, wake, upper, lower)
    }
}

/// Two crossings between the same two machines, the first before the
/// second. After a step of the first that did something, the second waits
/// for the next pass.
impl<U, L, F: Crossing<U, L>, G: Crossing<U, L>> Crossing<U, L> for (F, G) {
    fn ready(upper: &U, lower: &L) -> bool {
        if F::ready(upper, lower) {
            return true;
        }
        G::ready(upper, lower)
    }

    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> Crossed {
        let first = F::rise(now, wake, lower, upper);
        if let Crossed::Moved = first {
            return first;
        }
        first.or(G::rise(now, wake, lower, upper))
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> Crossed {
        let first = F::fall(now, wake, upper, lower);
        if let Crossed::Moved = first {
            return first;
        }
        first.or(G::fall(now, wake, upper, lower))
    }
}

/// An upper machine `U` over a first lower machine `L` and a second `R`,
/// whose items cross as `F` and `G` say.
///
/// It keeps each machine's wake and which machines changed since the last
/// settle. With no machine changed and no kept wake come, nothing can
/// cross and no machine has work waiting, so a settle steps nothing.
pub struct Over<L, R, U, F, G> {
    left: L,
    right: R,
    upper: U,
    /// The three machines' wakes, each as read after its machine last
    /// changed; `None` for one still to be read.
    wakes: Wakes,
    /// The earliest of the kept wakes.
    earliest: Option<Time>,
    /// The machines that changed since the last settle: [`UPPER`],
    /// [`LEFT`] and [`RIGHT`], one bit each. Their wakes are to be read.
    changed: u8,
    crossings: PhantomData<(F, G)>,
}

/// The upper machine.
const UPPER: u8 = 1;
/// The first lower machine.
const LEFT: u8 = 2;
/// The second lower machine.
const RIGHT: u8 = 4;
/// Every machine.
const MACHINES: u8 = 7;

/// The three machines' wakes.
#[derive(Clone, Copy)]
struct Wakes {
    upper: Option<Time>,
    left: Option<Time>,
    right: Option<Time>,
}

impl<L, R, U, F, G> Over<L, R, U, F, G> {
    /// The upper machine over the two lower machines.
    pub const fn new(left: L, right: R, upper: U) -> Self {
        Self {
            left,
            right,
            upper,
            wakes: Wakes {
                upper: None,
                left: None,
                right: None,
            },
            earliest: None,
            changed: MACHINES,
            crossings: PhantomData,
        }
    }

    /// The first lower machine.
    pub const fn left(&self) -> &L {
        &self.left
    }

    /// The second lower machine.
    pub const fn right(&self) -> &R {
        &self.right
    }

    /// The upper machine.
    pub const fn upper(&self) -> &U {
        &self.upper
    }

    /// The first lower machine, to step or change on its own.
    pub const fn left_mut(&mut self) -> &mut L {
        self.change(LEFT);
        &mut self.left
    }

    /// The second lower machine, to step or change on its own.
    pub const fn right_mut(&mut self) -> &mut R {
        self.change(RIGHT);
        &mut self.right
    }

    /// The upper machine, to step or change on its own.
    pub const fn upper_mut(&mut self) -> &mut U {
        self.change(UPPER);
        &mut self.upper
    }

    /// The three machines at once, to change one while reading another:
    /// the first lower machine, the second, and the upper.
    pub const fn parts_mut(&mut self) -> (&mut L, &mut R, &mut U) {
        self.change(MACHINES);
        (&mut self.left, &mut self.right, &mut self.upper)
    }

    /// The machines `machine` changed: their wakes are to be read, and the
    /// next settle looks at the crossings.
    const fn change(&mut self, machine: u8) {
        self.changed |= machine;
        if machine & UPPER != 0 {
            self.wakes.upper = None;
        }
        if machine & LEFT != 0 {
            self.wakes.left = None;
        }
        if machine & RIGHT != 0 {
            self.wakes.right = None;
        }
    }

    /// Keeps what a look at a crossing from `giver` to `taker` did.
    /// Whether the taker did something.
    const fn crossed(&mut self, giver: u8, taker: u8, what: Crossed) -> bool {
        match what {
            Crossed::Empty => false,
            Crossed::Idle => {
                self.change(taker);
                false
            }
            Crossed::Moved => {
                self.change(giver | taker);
                true
            }
        }
    }

    /// Keeps the answer of a step of the upper machine on inputs from
    /// outside. Whether it did something.
    const fn answered(&mut self, answer: Option<Time>, now: Time) -> bool {
        if busy(answer, now) {
            self.change(UPPER);
            return true;
        }
        if self.changed & UPPER == 0 {
            self.wakes.upper = answer;
            self.earliest = Time::earliest(self.earliest, answer);
        }
        false
    }
}

impl<L, R, U, F, G> Over<L, R, U, F, G>
where
    L: Wake,
    R: Wake,
    U: Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    /// Steps the three machines, each only when it has a reason, until none
    /// has one. Whether any step did something. A step from above or below
    /// settles; this is for the changes made from outside a step (a pull of
    /// what the upper machine gives up, or of what the routes give down)
    /// and for the machines' own work when its moment comes.
    #[inline]
    pub fn settle(&mut self, now: Time) -> bool {
        let due = Time::due(self.earliest, now);
        if (self.changed == 0) & !due {
            return false;
        }
        self.settle_changed(now, due)
    }

    /// The rest of a settle: passes until one moves nothing, then the
    /// changed machines' wakes are read. A pass made while a kept wake has
    /// come also steps that machine for its own work; one that moves
    /// nothing ends the settle.
    #[allow(
        clippy::inline_always,
        reason = "inlined into each caller, a settle costs no call: fewer \
                  instructions per call on net/benches/against.rs"
    )]
    #[inline(always)]
    fn settle_changed(&mut self, now: Time, due: bool) -> bool {
        let mut any = false;
        let mut due = due;
        loop {
            let moved = if due {
                self.pass(now, self.wakes)
            } else {
                self.pass(now, NONE)
            };
            if moved {
                any = true;
                due = false;
            } else {
                let woke = self.read_wakes(now);
                if due | !woke {
                    return any;
                }
                due = true;
            }
        }
    }

    /// One pass: down to the first lower machine and up from it, then
    /// down to the second and up from it, each taker stepped when the giver
    /// holds an item or its wake in `wakes` has come. What a call gives down
    /// and what that gives back up cross in one pass. Whether any step did
    /// something.
    #[allow(
        clippy::inline_always,
        reason = "inlined, a pass made with no wakes asks none: the wake \
                  checks fold away"
    )]
    #[inline(always)]
    fn pass(&mut self, now: Time, wakes: Wakes) -> bool {
        let what = F::fall(now, wakes.left, &mut self.upper, &mut self.left);
        let down_left = self.crossed(UPPER, LEFT, what);
        let what = F::rise(now, wakes.upper, &mut self.left, &mut self.upper);
        let up_left = self.crossed(LEFT, UPPER, what);
        let what = G::fall(now, wakes.right, &mut self.upper, &mut self.right);
        let down_right = self.crossed(UPPER, RIGHT, what);
        let what = G::rise(now, wakes.upper, &mut self.right, &mut self.upper);
        let up_right = self.crossed(RIGHT, UPPER, what);
        down_left | up_left | down_right | up_right
    }

    /// Reads the wakes of the machines that changed. Whether the earliest
    /// kept wake has come.
    fn read_wakes(&mut self, now: Time) -> bool {
        let changed = self.changed;
        self.changed = 0;
        if changed & UPPER != 0 {
            self.wakes.upper = self.upper.wake();
        }
        if changed & LEFT != 0 {
            self.wakes.left = self.left.wake();
        }
        if changed & RIGHT != 0 {
            self.wakes.right = self.right.wake();
        }
        let lower = Time::earliest(self.wakes.left, self.wakes.right);
        self.earliest = Time::earliest(lower, self.wakes.upper);
        Time::due(self.earliest, now)
    }
}

/// No wakes: a pass that steps a taker only for an item.
const NONE: Wakes = Wakes {
    upper: None,
    left: None,
    right: None,
};

/// From above: the upper machine takes `inputs`, then the three settle.
impl<I, L, R, U, F, G> SM<Down<I>> for Over<L, R, U, F, G>
where
    L: Wake,
    R: Wake,
    U: SM<Down<I>> + Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let answer = SM::<Down<I>>::step(&mut self.upper, now, inputs);
        let took = self.answered(answer, now);
        let moved = self.settle(now);
        if took | moved {
            return Some(now);
        }
        // A settle leaves no machine changed: the wake is the kept one.
        self.earliest
    }
}

impl<I, L, R, U: Room<Down<I>>, F, G> Room<Down<I>> for Over<L, R, U, F, G> {
    fn room(&self) -> bool {
        self.upper.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.upper.room_for(item)
    }
}

/// Upward: what the upper machine gives up. A pull changes it, whether or
/// not it gives an item.
impl<O, L, R, U: Source<Up<O>>, F, G> Source<Up<O>> for Over<L, R, U, F, G> {
    fn next(&mut self) -> Option<Up<O>> {
        self.change(UPPER);
        self.upper.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.upper.ready()
    }

    fn skip(&mut self, n: usize) {
        self.upper.skip(n);
        self.change(UPPER);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.upper.front()
    }

    fn discard(&mut self) {
        self.upper.discard();
        self.change(UPPER);
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.upper.octets()
    }
}

impl<O, L, R, U: Holds<Up<O>>, F, G> Holds<Up<O>> for Over<L, R, U, F, G> {
    fn holds(&self) -> bool {
        self.upper.holds()
    }
}

/// With no machine changed since the last settle, the wake is the earliest
/// kept one: nothing can cross. Otherwise an item that can cross is work
/// that waits for no moment, so the wake is then the first moment there
/// is.
impl<L, R, U, F, G> Wake for Over<L, R, U, F, G>
where
    L: Wake,
    R: Wake,
    U: Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    fn wake(&self) -> Option<Time> {
        if self.changed == 0 {
            return self.earliest;
        }
        self.wake_changed()
    }
}

impl<L, R, U, F, G> Over<L, R, U, F, G>
where
    L: Wake,
    R: Wake,
    U: Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    /// The wake with a machine changed since the last settle, read from the
    /// machines.
    #[inline(never)]
    fn wake_changed(&self) -> Option<Time> {
        if F::ready(&self.upper, &self.left) {
            return Some(Time(0));
        }
        if G::ready(&self.upper, &self.right) {
            return Some(Time(0));
        }
        let lower = Time::earliest(self.left.wake(), self.right.wake());
        Time::earliest(lower, self.upper.wake())
    }
}

/// From below, as routes: the two lower machines are offered the item as
/// a pair of routes is, then the three settle. A route that did something
/// changed.
impl<P, L, R, U, F, G> Ascend<P> for Over<L, R, U, F, G>
where
    L: Ascend<P> + Wake,
    R: Ascend<P> + Wake,
    U: Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        let first = self.left.offer(now, protocol, inputs);
        if first.did {
            self.change(LEFT);
        }
        let after = if first.claimed { None } else { protocol };
        let second = self.right.offer(now, after, inputs);
        if second.did {
            self.change(RIGHT);
        }
        let both = first.or(second);
        let moved = self.settle(now);
        Pass {
            claimed: both.claimed,
            did: both.did | moved,
        }
    }

    fn room(&self) -> bool {
        self.left.room() & self.right.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        match self.left.room_for(number, item) {
            Some(room) => Some(room),
            None => self.right.room_for(number, item),
        }
    }
}

/// Down, as routes: what the two lower machines give, the first's before
/// the second's. A pull changes the machine pulled from, when it holds an
/// item.
impl<T, L: Descend<T>, R: Descend<T>, U, F, G> Descend<T> for Over<L, R, U, F, G> {
    fn count(&self) -> usize {
        self.left.count() + self.right.count()
    }

    fn holds(&self) -> bool {
        self.left.holds() | self.right.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        let first = self.left.count();
        if index < first {
            if self.left.holds() {
                self.change(LEFT);
            }
            self.left.pull(index)
        } else {
            if self.right.holds() {
                self.change(RIGHT);
            }
            self.right.pull(index - first)
        }
    }
}
