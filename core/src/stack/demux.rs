//! Many upper machines on one lower machine, each chosen by a number the
//! lower machine's items carry: `Stack::new(ip, Demux::new((On::<6, _>(tcp),
//! On::<17, _>(udp), On::<1, _>(icmp))))`.
//!
//! The lower machine gives up one kind of item. It names no protocol; it
//! carries a number (`Routed`). A route (`On`) is an upper machine and the
//! number it claims. Going up, the demux steps each route on a view of the
//! lower machine's items that shows only the items with the route's number
//! (`Gate`), so a route reads its items where they sit and no other route
//! sees them. An item no route claims is dropped, and its number is held as
//! a notice for the lower machine. Going down, the demux takes the routes'
//! items in turn and puts the route's number on each.

use super::{Down, Up, busy};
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

/// The routes of a demux, going up. One route is routes; so are two or
/// three routes in a tuple.
pub trait Ascend<P> {
    /// Steps each route that has a reason to step: its own work is waiting,
    /// or `protocol` is its number and it has room. `protocol` is the number
    /// of the item `inputs` shows, if it shows one.
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass;

    /// Whether any route has room.
    fn room(&self) -> bool;

    /// Whether the route that claims `number` has room for `item`. `None`
    /// when no route here claims it.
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

/// The item `inputs` shows, if it carries `number`, and nothing else. A
/// route reads the item where it sits. Its `discard` is kept in `taken`,
/// and the demux then drops the item from `inputs`. The gate moves nothing
/// out of `inputs`, so its `next` gives nothing: a route reads in place.
struct Gate<'a, S> {
    number: u8,
    inputs: &'a S,
    taken: bool,
}

/// The number of the item `inputs` shows, if it shows one.
fn carried<P: Routed, S: Source<Up<P>>>(inputs: &S) -> Option<u8> {
    match inputs.front() {
        Some(item) => Some(item.0.protocol()),
        None => None,
    }
}

/// Whether `inputs` shows an item that carries `number`.
fn shows<P: Routed, S: Source<Up<P>>>(number: u8, inputs: &S) -> bool {
    match carried::<P, S>(inputs) {
        Some(carried) => carried == number,
        None => false,
    }
}

impl<P: Routed, S: Source<Up<P>>> Source<Up<P>> for Gate<'_, S> {
    fn next(&mut self) -> Option<Up<P>> {
        None
    }

    fn front(&self) -> Option<&Up<P>> {
        if self.taken {
            return None;
        }
        match self.inputs.front() {
            Some(item) => {
                if item.0.protocol() == self.number {
                    Some(item)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    fn discard(&mut self) {
        if shows::<P, S>(self.number, self.inputs) {
            self.taken = true;
        }
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        if self.taken {
            return (&[], &[]);
        }
        if shows::<P, S>(self.number, self.inputs) {
            self.inputs.octets()
        } else {
            (&[], &[])
        }
    }
}

/// Steps `machine`, the route that claims `number`, if it has a reason to
/// step. It sees the item `inputs` shows only if the item carries `number`.
/// An item the route took is then dropped from `inputs`.
fn offer<P, M, S>(
    number: u8,
    machine: &mut M,
    now: Time,
    protocol: Option<u8>,
    inputs: &mut S,
) -> Pass
where
    P: Routed,
    M: SM<Up<P>> + Room<Up<P>> + Wake,
    S: Source<Up<P>>,
{
    let claimed = match protocol {
        Some(carried) => carried == number,
        None => false,
    };
    let mut did = false;
    if Time::due(machine.wake(), now) | (claimed & machine.room()) {
        let mut gate = Gate {
            number,
            inputs: &*inputs,
            taken: false,
        };
        did = busy(machine.step(now, &mut gate), now);
        if gate.taken {
            inputs.discard();
        }
    }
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
    P: Routed,
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(N, &mut self.0, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.0.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == N { Some(self.0.room_for(item)) } else { None }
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
    P: Routed,
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(K::N, &mut self.1, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.1.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == K::N { Some(self.1.room_for(item)) } else { None }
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
    P: Routed,
    M: SM<Up<P>> + Room<Up<P>> + Wake,
{
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        offer::<P, M, S>(self.number, &mut self.machine, now, protocol, inputs)
    }

    fn room(&self) -> bool {
        self.machine.room()
    }

    fn room_for(&self, number: u8, item: &Up<P>) -> Option<bool> {
        if number == self.number { Some(self.machine.room_for(item)) } else { None }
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

/// Two routes. Either may itself be routes, so `(a, (b, c))` is the nested
/// form of three.
impl<P, A: Ascend<P>, B: Ascend<P>> Ascend<P> for (A, B) {
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        let first = self.0.offer(now, protocol, inputs);
        let second = self.1.offer(now, protocol, inputs);
        first.or(second)
    }

    fn room(&self) -> bool {
        self.0.room() | self.1.room()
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

/// Three routes.
impl<P, A: Ascend<P>, B: Ascend<P>, C: Ascend<P>> Ascend<P> for (A, B, C) {
    fn offer<S: Source<Up<P>>>(&mut self, now: Time, protocol: Option<u8>, inputs: &mut S) -> Pass {
        let first = self.0.offer(now, protocol, inputs);
        let second = self.1.offer(now, protocol, inputs);
        let third = self.2.offer(now, protocol, inputs);
        first.or(second).or(third)
    }

    fn room(&self) -> bool {
        self.0.room() | self.1.room() | self.2.room()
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
/// route's number, and the numbers of the items no route claimed.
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
}

/// From below. An item whose number a route claims goes to that route, when
/// the route has room; with no room it stays where it is. An item no route
/// claims is dropped and its number held, when no number is held already.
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

/// Which route an item goes to is known only from the item, so this is
/// whether a step can take any item at all: a route has room, or no number
/// is held.
impl<P: Routed, R: Ascend<P>> Room<Up<P>> for Demux<R> {
    fn room(&self) -> bool {
        self.routes.room() | self.notice.is_none()
    }

    /// The room of the route that claims the item. An item no route claims
    /// needs the notice slot.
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
        let mut found = None;
        let mut at = self.turn;
        let mut tried = 0;
        while (tried < count) & found.is_none() {
            found = self.routes.pull(at);
            at = if at + 1 < count { at + 1 } else { 0 };
            tried += 1;
        }
        match found {
            Some(item) => {
                self.turn = at;
                Some(Down(item))
            }
            None => None,
        }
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
