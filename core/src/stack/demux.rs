//! Many upper machines on one lower machine, each chosen by a number the
//! lower machine's items carry: `Demux::new((On::<6, _>(tcp), On::<17, _>(udp),
//! On::<1, _>(icmp)))`, stepped on IP as its source.
//!
//! The lower machine gives up one kind of item. It names no protocol; it
//! carries a number (`Routed`). A route (`On`) is an upper machine and the
//! number it claims. Going up, the demux reads the number of the item the
//! lower machine shows and asks only the route that claims it whether it has
//! room for that item. If it has, the demux moves the item out of the lower
//! machine and steps that route on a source that holds the item and nothing
//! else. Every other route with work of its own is stepped on a source that
//! holds nothing. So an item numbered `N` goes to the route that claims `N`
//! and to no other. When two routes claim the same number, the first one
//! does. An item no route claims is dropped, and its number is held as a
//! notice for the lower machine. Going down, the demux takes the routes'
//! items in turn and puts the route's number on each.
//!
//! A transport never refuses a datagram from IP. TCP, UDP and ICMP always
//! have room for the item they claim, and each one drops by its own RFC's
//! rule what it cannot keep: UDP when the port's queue is full, TCP a
//! segment it has no buffer for, which the sender then retransmits. So no
//! transport route is ever full from the demux's side, and one busy
//! transport never holds back the items for another. The demux still asks
//! the claiming route, and leaves an item for a route with no room where it
//! is, so a route that is not a transport can push back. A route that says
//! it has room for an item takes it; the demux does not keep an item a
//! route was given and left.

use super::{Down, Up, busy};
use crate::endpoints::One;
use crate::{Holds, Room, SM, Source, Time, Wake};
use core::marker::PhantomData;

/// An item that carries the number of the protocol it belongs to.
pub trait Routed {
    /// The number of the protocol this item belongs to.
    fn protocol(&self) -> u8;
}

/// What a demux gives down.
pub enum Outgoing<T> {
    /// An item a route gave, with the route's number.
    Stamped(u8, T),
    /// The number of an item no route claimed.
    Unclaimed(u8),
}

/// What one offer of an item did.
#[derive(Clone, Copy)]
pub struct Pass {
    /// Whether a route claims the item's number.
    pub claimed: bool,
    /// Whether a step of a route did something.
    pub did: bool,
}

impl Pass {
    /// Two offers as one.
    #[must_use]
    pub const fn or(self, other: Self) -> Self {
        Self {
            claimed: self.claimed | other.claimed,
            did: self.did | other.did,
        }
    }
}

/// The number the routes after an offer are offered: none once a route has
/// claimed it, so the first route that claims a number is the only one.
const fn after(pass: Pass, protocol: Option<u8>) -> Option<u8> {
    if pass.claimed { None } else { protocol }
}

/// The routes of a demux, going up. One route is routes; so are two or
/// three routes in a tuple.
pub trait Ascend<P> {
    /// Steps each route that has a reason to step: its own work is waiting,
    /// or it claims `protocol` and has room for the item `inputs` shows.
    /// `protocol` is the number of that item, if it shows one. The route
    /// that claims it and has room is given the item; every other route is
    /// stepped on no item.
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass;

    /// Whether every route has room for any item.
    fn room(&self) -> bool;

    /// Whether the first route that claims `number` has room for `item`.
    /// `None` when no route here claims it.
    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool>;
}

/// The routes of a demux, going down.
pub trait Descend<T> {
    /// How many routes these are.
    fn count(&self) -> usize;

    /// Whether any route holds an item.
    fn holds(&self) -> bool;

    /// Takes the next item of the route at `index`, with its number.
    fn pull(&mut self, index: usize) -> Option<Outgoing<T>>;
}

/// Routes both ways: they take `P` from below and give `T` down. One name
/// for the three bounds a demux needs of its routes.
pub trait Routes<P, T>: Ascend<P> + Descend<T> + Wake {}

impl<P, T, R: Ascend<P> + Descend<T> + Wake> Routes<P, T> for R {}

/// The number of the item `inputs` shows, if it shows one.
fn carried<P: Routed, S: Source<Up<P>>>(inputs: &S) -> Option<u8> {
    match inputs.front() {
        Some(item) => Some(item.0.protocol()),
        None => None,
    }
}

/// Whether `machine` has room for the item `inputs` shows.
fn fits<P, M: Room<Up<P>>, S: Source<Up<P>>>(machine: &M, inputs: &S) -> bool {
    match inputs.front() {
        Some(item) => machine.room_for(item),
        None => false,
    }
}

/// Offers the item `inputs` shows, whose number is `protocol`, to
/// `machine`, the route that claims `number`. If the route claims it and
/// has room for it, the item is moved out of `inputs` and the route is
/// stepped on it alone. Otherwise the route is stepped, on no item, only if
/// its own work is waiting.
fn offer<P, M, S>(
    number: u8,
    machine: &mut M,
    now: Time,
    protocol: Option<u8>,
    inputs: &mut S,
) -> Pass
where
    M: SM<Up<P>> + Room<Up<P>> + Wake,
    S: Source<Up<P>>,
{
    let claimed = match protocol {
        Some(carried) => carried == number,
        None => false,
    };
    let given = claimed & fits::<P, M, S>(machine, inputs);
    // A route given the item steps on it; only one given none reads its wake.
    let stepped = if given {
        true
    } else {
        Time::due(machine.wake(), now)
    };
    let did = if stepped {
        let mut item = One(if given { inputs.next() } else { None });
        busy(machine.step(now, &mut item), now)
    } else {
        false
    };
    Pass { claimed, did }
}

/// Takes the next item of `machine`, the route that claims `number`.
fn pull<T, M: Source<Down<T>>>(number: u8, machine: &mut M) -> Option<Outgoing<T>> {
    match machine.next() {
        Some(Down(item)) => Some(Outgoing::Stamped(number, item)),
        None => None,
    }
}

/// The machine `M` as the route that claims the items whose number is `N`.
pub struct On<const N: u8, M>(pub M);

impl<const N: u8, P, M> Ascend<P> for On<N, M>
where
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(N, &mut self.0, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.0.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == N {
            Some(self.0.room_for(item))
        } else {
            None
        }
    }
}

impl<const N: u8, T, M> Descend<T> for On<N, M>
where
    M: Source<Down<T>> + Holds<Down<T>>,
{
    fn count(&self) -> usize {
        1
    }

    fn holds(&self) -> bool {
        self.0.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        if index == 0 {
            pull::<T, M>(N, &mut self.0)
        } else {
            None
        }
    }
}

impl<const N: u8, M: Wake> Wake for On<N, M> {
    fn wake(&self) -> Option<Time> {
        self.0.wake()
    }
}

/// A route's other sides are its machine's: from above, the route takes
/// what its machine takes.
impl<const N: u8, I, M: SM<Down<I>>> SM<Down<I>> for On<N, M> {
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        self.0.step(now, inputs)
    }
}

impl<const N: u8, I, M: Room<Down<I>>> Room<Down<I>> for On<N, M> {
    fn room(&self) -> bool {
        self.0.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.0.room_for(item)
    }
}

/// Upward, the route gives what its machine gives up.
impl<const N: u8, O, M: Source<Up<O>>> Source<Up<O>> for On<N, M> {
    fn next(&mut self) -> Option<Up<O>> {
        self.0.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.0.ready()
    }

    fn skip(&mut self, n: usize) {
        self.0.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.0.front()
    }

    fn discard(&mut self) {
        self.0.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.0.octets()
    }
}

impl<const N: u8, O, M: Holds<Up<O>>> Holds<Up<O>> for On<N, M> {
    fn holds(&self) -> bool {
        self.0.holds()
    }
}

/// A type that names a protocol number. The second form of a route takes
/// its number from one.
pub trait Number {
    /// The number.
    const N: u8;
}

/// The machine `M` as the route that claims the items whose number is
/// `K::N`. The second form: the number is a constant of a trait.
pub struct Of<K, M>(pub PhantomData<K>, pub M);

impl<K, P, M> Ascend<P> for Of<K, M>
where
    K: Number,
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(K::N, &mut self.1, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.1.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == K::N {
            Some(self.1.room_for(item))
        } else {
            None
        }
    }
}

impl<K, T, M> Descend<T> for Of<K, M>
where
    K: Number,
    M: Source<Down<T>> + Holds<Down<T>>,
{
    fn count(&self) -> usize {
        1
    }

    fn holds(&self) -> bool {
        self.1.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        if index == 0 {
            pull::<T, M>(K::N, &mut self.1)
        } else {
            None
        }
    }
}

impl<K, M: Wake> Wake for Of<K, M> {
    fn wake(&self) -> Option<Time> {
        self.1.wake()
    }
}

/// The second form's other sides are its machine's, as the first form's.
impl<K, I, M: SM<Down<I>>> SM<Down<I>> for Of<K, M> {
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        self.1.step(now, inputs)
    }
}

impl<K, I, M: Room<Down<I>>> Room<Down<I>> for Of<K, M> {
    fn room(&self) -> bool {
        self.1.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.1.room_for(item)
    }
}

impl<K, O, M: Source<Up<O>>> Source<Up<O>> for Of<K, M> {
    fn next(&mut self) -> Option<Up<O>> {
        self.1.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.1.ready()
    }

    fn skip(&mut self, n: usize) {
        self.1.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.1.front()
    }

    fn discard(&mut self) {
        self.1.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.1.octets()
    }
}

impl<K, O, M: Holds<Up<O>>> Holds<Up<O>> for Of<K, M> {
    fn holds(&self) -> bool {
        self.1.holds()
    }
}

/// The machine `M` as the route that claims the items whose number is
/// `number`. The third form: the number is a field, set at construction.
pub struct At<M> {
    /// The number this route claims.
    pub number: u8,
    /// The upper machine.
    pub machine: M,
}

impl<P, M> Ascend<P> for At<M>
where
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(self.number, &mut self.machine, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.machine.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == self.number {
            Some(self.machine.room_for(item))
        } else {
            None
        }
    }
}

impl<T, M> Descend<T> for At<M>
where
    M: Source<Down<T>> + Holds<Down<T>>,
{
    fn count(&self) -> usize {
        1
    }

    fn holds(&self) -> bool {
        self.machine.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        if index == 0 {
            pull::<T, M>(self.number, &mut self.machine)
        } else {
            None
        }
    }
}

impl<M: Wake> Wake for At<M> {
    fn wake(&self) -> Option<Time> {
        self.machine.wake()
    }
}

/// The third form's other sides are its machine's, as the first form's.
impl<I, M: SM<Down<I>>> SM<Down<I>> for At<M> {
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        self.machine.step(now, inputs)
    }
}

impl<I, M: Room<Down<I>>> Room<Down<I>> for At<M> {
    fn room(&self) -> bool {
        self.machine.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.machine.room_for(item)
    }
}

impl<O, M: Source<Up<O>>> Source<Up<O>> for At<M> {
    fn next(&mut self) -> Option<Up<O>> {
        self.machine.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.machine.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.machine.front()
    }

    fn discard(&mut self) {
        self.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.machine.octets()
    }
}

impl<O, M: Holds<Up<O>>> Holds<Up<O>> for At<M> {
    fn holds(&self) -> bool {
        self.machine.holds()
    }
}

/// Two routes. Either may itself be routes, so `(a, (b, c))` is the nested
/// form of three. The first claims a number before the second.
impl<P, A: Ascend<P>, B: Ascend<P>> Ascend<P> for (A, B) {
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        let first = self.0.offer(now, protocol, inputs);
        let second = self.1.offer(now, after(first, protocol), inputs);
        first.or(second)
    }

    fn room(&self) -> bool {
        self.0.room() & self.1.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        match self.0.room_for(number, item) {
            Some(room) => Some(room),
            None => self.1.room_for(number, item),
        }
    }
}

impl<T, A: Descend<T>, B: Descend<T>> Descend<T> for (A, B) {
    fn count(&self) -> usize {
        self.0.count() + self.1.count()
    }

    fn holds(&self) -> bool {
        self.0.holds() | self.1.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        let first = self.0.count();
        if index < first {
            self.0.pull(index)
        } else {
            self.1.pull(index - first)
        }
    }
}

impl<A: Wake, B: Wake> Wake for (A, B) {
    fn wake(&self) -> Option<Time> {
        Time::earliest(self.0.wake(), self.1.wake())
    }
}

/// Three routes, which claim a number in their order.
impl<P, A: Ascend<P>, B: Ascend<P>, C: Ascend<P>> Ascend<P> for (A, B, C) {
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        let first = self.0.offer(now, protocol, inputs);
        let second = self.1.offer(now, after(first, protocol), inputs);
        let both = first.or(second);
        let third = self.2.offer(now, after(both, protocol), inputs);
        both.or(third)
    }

    fn room(&self) -> bool {
        self.0.room() & self.1.room() & self.2.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        match self.0.room_for(number, item) {
            Some(room) => Some(room),
            None => match self.1.room_for(number, item) {
                Some(room) => Some(room),
                None => self.2.room_for(number, item),
            },
        }
    }
}

impl<T, A: Descend<T>, B: Descend<T>, C: Descend<T>> Descend<T> for (A, B, C) {
    fn count(&self) -> usize {
        self.0.count() + self.1.count() + self.2.count()
    }

    fn holds(&self) -> bool {
        self.0.holds() | self.1.holds() | self.2.holds()
    }

    fn pull(&mut self, index: usize) -> Option<Outgoing<T>> {
        let first = self.0.count();
        if index < first {
            return self.0.pull(index);
        }
        let second = self.1.count();
        if index - first < second {
            self.1.pull(index - first)
        } else {
            self.2.pull(index - first - second)
        }
    }
}

impl<A: Wake, B: Wake, C: Wake> Wake for (A, B, C) {
    fn wake(&self) -> Option<Time> {
        Time::earliest(Time::earliest(self.0.wake(), self.1.wake()), self.2.wake())
    }
}

/// The routes `R` as one upper machine.
///
/// From below it takes the lower machine's items, any `P` that carries a
/// number. It gives down `Outgoing` items: the routes' own, each with its
/// route's number, and the numbers of the items no route claimed. It reads
/// an item's number where the item sits, so it takes items only from a
/// lower machine that shows them (`Source::front`).
pub struct Demux<R> {
    routes: R,
    /// The number of an item no route claimed, until the lower machine
    /// takes it.
    notice: Option<u8>,
    /// The index of the route whose turn it is to give down.
    turn: usize,
}

impl<R> Demux<R> {
    /// The routes as one upper machine.
    pub const fn new(routes: R) -> Self {
        Self {
            routes,
            notice: None,
            turn: 0,
        }
    }

    /// The routes.
    pub const fn routes(&self) -> &R {
        &self.routes
    }

    /// The routes, to step or change on their own: a route's other sides
    /// (its commands from above, what it gives up) are not the demux's.
    pub const fn routes_mut(&mut self) -> &mut R {
        &mut self.routes
    }
}

/// From below. An item whose number a route claims goes to that route, when
/// the route has room for it; with no room it stays where it is. An item no
/// route claims is dropped and its number held, when no number is held
/// already.
impl<P, R> SM<Up<P>> for Demux<R>
where
    P: Routed,
    R: Ascend<P> + Wake,
{
    fn step<S: Source<Up<P>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let protocol = carried::<P, S>(inputs);
        let pass = self.routes.offer(now, protocol, inputs);
        if protocol.is_some() & !pass.claimed & self.notice.is_none() {
            inputs.discard();
            self.notice = protocol;
            return Some(now);
        }
        if pass.did {
            return Some(now);
        }
        self.routes.wake()
    }
}

/// Which route an item goes to is known only from the item, so the room for
/// an item is the room of the route that claims it, or of the notice when
/// no route does. The room for any item is all of them.
impl<P: Routed, R: Ascend<P>> Room<Up<P>> for Demux<R> {
    fn room(&self) -> bool {
        self.routes.room() & self.notice.is_none()
    }

    fn room_for(&self, item: &Up<P>) -> bool {
        match self.routes.room_for(item.0.protocol(), item) {
            Some(room) => room,
            None => self.notice.is_none(),
        }
    }
}

/// Downward: the held number first, then the routes' items in turn.
impl<T, R: Descend<T>> Source<Down<Outgoing<T>>> for Demux<R> {
    fn next(&mut self) -> Option<Down<Outgoing<T>>> {
        if let Some(number) = self.notice {
            self.notice = None;
            return Some(Down(Outgoing::Unclaimed(number)));
        }
        let count = self.routes.count();
        let mut at = self.turn;
        let mut tried = 0;
        while tried < count {
            let after = if at + 1 < count { at + 1 } else { 0 };
            if let Some(item) = self.routes.pull(at) {
                self.turn = after;
                return Some(Down(item));
            }
            at = after;
            tried += 1;
        }
        None
    }
}

impl<T, R: Descend<T>> Holds<Down<Outgoing<T>>> for Demux<R> {
    fn holds(&self) -> bool {
        self.notice.is_some() | self.routes.holds()
    }
}

impl<R: Wake> Wake for Demux<R> {
    fn wake(&self) -> Option<Time> {
        self.routes.wake()
    }
}
