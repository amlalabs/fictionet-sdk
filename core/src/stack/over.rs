//! One upper machine over two lower machines, as the routes of a demux:
//! `Stack::new(ip, Demux::new(Over::new(On::<6, _>(tcp), On::<17, _>(udp),
//! sockets)))`.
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
//! neighbor holds an item it has room for, or its own work is waiting)
//! until none has one.

use super::demux::{Ascend, Descend, Outgoing, Pass};
use super::{Down, Up, busy, moves, offers};
use crate::{Holds, Room, SM, Source, Time, Wake};
use core::marker::PhantomData;

/// How items cross between an upper machine `U` and a lower machine `L`.
pub trait Crossing<U, L> {
    /// Whether an item can cross now, either way: a giver holds one its
    /// taker has room for.
    fn ready(upper: &U, lower: &L) -> bool;

    /// Steps `upper` on what `lower` gives up, when `upper` has a reason:
    /// its own work is waiting (its wake, `wake`, has come), or `lower`
    /// holds an item it has room for. Whether the step did something.
    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> bool;

    /// Steps `lower` on what `upper` gives down, when `lower` has a reason:
    /// its own work is waiting (its wake, `wake`, has come), or `upper`
    /// holds an item it has room for. Whether the step did something.
    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> bool;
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

    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> bool {
        if moves::<Up<X>, L, U>(now, wake, lower, upper) {
            busy(SM::<Up<X>>::step(upper, now, lower), now)
        } else {
            false
        }
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> bool {
        if moves::<Down<Y>, U, L>(now, wake, upper, lower) {
            busy(SM::<Down<Y>>::step(lower, now, upper), now)
        } else {
            false
        }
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

    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> bool {
        let _ = (now, wake, lower, upper);
        false
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> bool {
        if moves::<Down<Y>, U, L>(now, wake, upper, lower) {
            busy(SM::<Down<Y>>::step(lower, now, upper), now)
        } else {
            false
        }
    }
}

/// Two crossings between the same two machines, the first before the
/// second. After a step of the first that did something, the second waits
/// for the next pass, when the taker's wake has been read again.
impl<U, L, F: Crossing<U, L>, G: Crossing<U, L>> Crossing<U, L> for (F, G) {
    fn ready(upper: &U, lower: &L) -> bool {
        if F::ready(upper, lower) {
            return true;
        }
        G::ready(upper, lower)
    }

    fn rise(now: Time, wake: Option<Time>, lower: &mut L, upper: &mut U) -> bool {
        if F::rise(now, wake, lower, upper) {
            return true;
        }
        G::rise(now, wake, lower, upper)
    }

    fn fall(now: Time, wake: Option<Time>, upper: &mut U, lower: &mut L) -> bool {
        if F::fall(now, wake, upper, lower) {
            return true;
        }
        G::fall(now, wake, upper, lower)
    }
}

/// An upper machine `U` over a first lower machine `L` and a second `R`,
/// whose items cross as `F` and `G` say.
pub struct Over<L, R, U, F, G> {
    left: L,
    right: R,
    upper: U,
    crossings: PhantomData<(F, G)>,
}

/// The three machines' wakes during a settle, each read after its machine
/// last did something.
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
        &mut self.left
    }

    /// The second lower machine, to step or change on its own.
    pub const fn right_mut(&mut self) -> &mut R {
        &mut self.right
    }

    /// The upper machine, to step or change on its own.
    pub const fn upper_mut(&mut self) -> &mut U {
        &mut self.upper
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
    /// has one. Whether any step did something.
    fn settle(&mut self, now: Time) -> bool {
        let mut wakes = Wakes {
            upper: self.upper.wake(),
            left: self.left.wake(),
            right: self.right.wake(),
        };
        let mut any = false;
        while self.pass(now, &mut wakes) {
            any = true;
        }
        any
    }

    /// One pass: up from each lower machine, then down to each. The wakes
    /// are the machines' own on entry, and after a step that did something
    /// the wakes of the two machines it joined are read again. Whether any
    /// step did something.
    fn pass(&mut self, now: Time, wakes: &mut Wakes) -> bool {
        let up_left = F::rise(now, wakes.upper, &mut self.left, &mut self.upper);
        if up_left {
            wakes.upper = self.upper.wake();
            wakes.left = self.left.wake();
        }
        let up_right = G::rise(now, wakes.upper, &mut self.right, &mut self.upper);
        if up_right {
            wakes.upper = self.upper.wake();
            wakes.right = self.right.wake();
        }
        let down_left = F::fall(now, wakes.left, &mut self.upper, &mut self.left);
        if down_left {
            wakes.upper = self.upper.wake();
            wakes.left = self.left.wake();
        }
        let down_right = G::fall(now, wakes.right, &mut self.upper, &mut self.right);
        if down_right {
            wakes.upper = self.upper.wake();
            wakes.right = self.right.wake();
        }
        up_left | up_right | down_left | down_right
    }
}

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
        let took = busy(SM::<Down<I>>::step(&mut self.upper, now, inputs), now);
        let moved = self.settle(now);
        if took | moved {
            return Some(now);
        }
        self.wake()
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

/// Upward: what the upper machine gives up.
impl<O, L, R, U: Source<Up<O>>, F, G> Source<Up<O>> for Over<L, R, U, F, G> {
    fn next(&mut self) -> Option<Up<O>> {
        self.upper.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.upper.ready()
    }

    fn skip(&mut self, n: usize) {
        self.upper.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.upper.front()
    }

    fn discard(&mut self) {
        self.upper.discard();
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

/// An item that can cross is work that waits for no moment, so the wake is
/// then the first moment there is.
impl<L, R, U, F, G> Wake for Over<L, R, U, F, G>
where
    L: Wake,
    R: Wake,
    U: Wake,
    F: Crossing<U, L>,
    G: Crossing<U, R>,
{
    fn wake(&self) -> Option<Time> {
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
/// a pair of routes is, then the three settle.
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
        let after = if first.claimed { None } else { protocol };
        let second = self.right.offer(now, after, inputs);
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
/// the second's.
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
            self.left.pull(index)
        } else {
            self.right.pull(index - first)
        }
    }
}
