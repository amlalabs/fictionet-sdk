//! A lower machine with two faces, and an upper machine on each. A fork
//! still shows its lower machine's other faces, so a third upper machine
//! stands on a third face as the upper machine of a `Stack`:
//! `Stack::new(Fork::new(lower, first, second), third)`.

use super::{Adapter, Convert, Down, Stack, Up, rest, settle};
use crate::{Holds, Room, SM, Source, Time, Wake};
use core::marker::PhantomData;

/// A lower machine and the upper machine on its first face, as one
/// machine that still shows the lower machine's other face.
///
/// From below it is the `Stack` of the two. Upward it gives what the lower
/// machine gives on any face. From above it takes what the lower machine
/// takes on any face, and then the two settle as a `Stack` does.
struct Trunk<L, P, A>(Stack<L, P, A>);

/// From below: the stack's own step.
impl<I, L, P, A> SM<Up<I>> for Trunk<L, P, A>
where
    A: Adapter,
    L: SM<Up<I>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
{
    fn step<S: Source<Up<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        SM::<Up<I>>::step(&mut self.0, now, inputs)
    }
}

/// From above the lower machine: it takes `inputs`, then the two settle.
impl<I, L, P, A> SM<Down<I>> for Trunk<L, P, A>
where
    A: Adapter,
    L: SM<Down<I>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
{
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle::<Down<I>, Up<A::UpperTakes>, Down<A::LowerTakes>, _, _, _, _>(
            now,
            inputs,
            &mut self.0.lower,
            &mut self.0.upper,
        )
    }
}

impl<I, L, P, A> Room<Up<I>> for Trunk<L, P, A>
where
    L: Room<Up<I>>,
{
    fn room(&self) -> bool {
        self.0.lower.machine.room()
    }

    fn room_for(&self, item: &Up<I>) -> bool {
        self.0.lower.machine.room_for(item)
    }
}

impl<I, L, P, A> Room<Down<I>> for Trunk<L, P, A>
where
    L: Room<Down<I>>,
{
    fn room(&self) -> bool {
        self.0.lower.machine.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.0.lower.machine.room_for(item)
    }
}

impl<O, L, P, A> Source<Up<O>> for Trunk<L, P, A>
where
    L: Source<Up<O>>,
{
    fn next(&mut self) -> Option<Up<O>> {
        self.0.lower.machine.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.0.lower.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.0.lower.machine.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.0.lower.machine.front()
    }

    fn discard(&mut self) {
        self.0.lower.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.0.lower.machine.octets()
    }
}

impl<O, L, P, A> Source<Down<O>> for Trunk<L, P, A>
where
    L: Source<Down<O>>,
{
    fn next(&mut self) -> Option<Down<O>> {
        self.0.lower.machine.next()
    }

    fn ready(&self) -> &[Down<O>] {
        self.0.lower.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.0.lower.machine.skip(n);
    }

    fn front(&self) -> Option<&Down<O>> {
        self.0.lower.machine.front()
    }

    fn discard(&mut self) {
        self.0.lower.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.0.lower.machine.octets()
    }
}

impl<O, L, P, A> Holds<Up<O>> for Trunk<L, P, A>
where
    L: Holds<Up<O>>,
{
    fn holds(&self) -> bool {
        self.0.lower.machine.holds()
    }
}

impl<O, L, P, A> Holds<Down<O>> for Trunk<L, P, A>
where
    L: Holds<Down<O>>,
{
    fn holds(&self) -> bool {
        self.0.lower.machine.holds()
    }
}

impl<L, P, A> Wake for Trunk<L, P, A>
where
    A: Adapter,
    L: Holds<Up<A::LowerGives>> + Source<Up<A::LowerGives>> + Room<Down<A::LowerTakes>> + Wake,
    P: Room<Up<A::UpperTakes>> + Holds<Down<A::UpperGives>> + Source<Down<A::UpperGives>> + Wake,
{
    fn wake(&self) -> Option<Time> {
        self.0.wake()
    }
}

/// One lower machine with two faces, joined to a first upper machine by `A`
/// and to a second by `C`, as one machine.
///
/// The lower machine gives and takes one kind of item on each face. The
/// first upper machine stands on the first face and the second on the
/// other, as the upper machine of a `Stack` stands on its lower. From
/// below, the fork takes what the lower machine takes and gives down what
/// it gives. Each upper machine keeps its own upper side: `step_first` and
/// `next_first` are the first's, `step_second` and `next_second` the
/// second's. Every step ends when no machine of the three has a reason to
/// step.
pub struct Fork<L, P, Q, A, C>(Stack<Trunk<L, P, A>, Q, C>);

impl<L, P, Q, LG, PT, PG, LT, MG, QT, QG, MT>
    Fork<L, P, Q, Convert<LG, PT, PG, LT>, Convert<MG, QT, QG, MT>>
{
    /// Joins three machines whose items convert with `From`.
    pub const fn new(lower: L, first: P, second: Q) -> Self {
        Self::with_adapters(
            lower,
            first,
            second,
            &Convert(PhantomData),
            &Convert(PhantomData),
        )
    }
}

impl<L, P, Q, A, C> Fork<L, P, Q, A, C> {
    /// Joins three machines with adapters of the caller's own.
    pub const fn with_adapters(lower: L, first: P, second: Q, to_first: &A, to_second: &C) -> Self {
        Self(Stack::with_adapter(
            Trunk(Stack::with_adapter(lower, first, to_first)),
            second,
            to_second,
        ))
    }

    /// The lower machine, the base both upper machines stand on.
    pub const fn base(&self) -> &L {
        &self.0.lower.machine.0.lower.machine
    }

    /// The first upper machine.
    pub const fn first(&self) -> &P {
        &self.0.lower.machine.0.upper.machine
    }

    /// The second upper machine.
    pub const fn second(&self) -> &Q {
        &self.0.upper.machine
    }
}

impl<L, P, Q, A, C> Fork<L, P, Q, A, C>
where
    A: Adapter,
    C: Adapter,
    L: Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Source<Up<C::LowerGives>>
        + Holds<Up<C::LowerGives>>
        + SM<Down<C::LowerTakes>>
        + Room<Down<C::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
    Q: SM<Up<C::UpperTakes>>
        + Room<Up<C::UpperTakes>>
        + Source<Down<C::UpperGives>>
        + Holds<Down<C::UpperGives>>
        + Wake,
{
    /// From above the first upper machine: it takes `inputs`.
    pub fn step_first<I, S>(&mut self, now: Time, inputs: &mut S) -> Option<Time>
    where
        S: Source<Down<I>>,
        P: SM<Down<I>>,
    {
        let ahead = SM::<Down<I>>::step(&mut self.0.lower.machine.0, now, inputs);
        rest::<Up<C::UpperTakes>, Down<C::LowerTakes>, _, _, _>(
            now,
            ahead,
            &mut self.0.lower,
            &mut self.0.upper,
        )
    }

    /// From above the second upper machine: it takes `inputs`.
    pub fn step_second<I, S>(&mut self, now: Time, inputs: &mut S) -> Option<Time>
    where
        S: Source<Down<I>>,
        Q: SM<Down<I>>,
    {
        SM::<Down<I>>::step(&mut self.0, now, inputs)
    }
}

impl<L, P, Q, A, C> Fork<L, P, Q, A, C> {
    /// Upward: what the first upper machine gives up.
    pub fn next_first<O>(&mut self) -> Option<Up<O>>
    where
        P: Source<Up<O>>,
    {
        self.0.lower.machine.0.upper.machine.next()
    }

    /// Upward: what the second upper machine gives up.
    pub fn next_second<O>(&mut self) -> Option<Up<O>>
    where
        Q: Source<Up<O>>,
    {
        self.0.upper.machine.next()
    }
}

/// From below: the lower machine takes `inputs`.
impl<I, L, P, Q, A, C> SM<Up<I>> for Fork<L, P, Q, A, C>
where
    A: Adapter,
    C: Adapter,
    L: SM<Up<I>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Source<Up<C::LowerGives>>
        + Holds<Up<C::LowerGives>>
        + SM<Down<C::LowerTakes>>
        + Room<Down<C::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
    Q: SM<Up<C::UpperTakes>>
        + Room<Up<C::UpperTakes>>
        + Source<Down<C::UpperGives>>
        + Holds<Down<C::UpperGives>>
        + Wake,
{
    fn step<S: Source<Up<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        SM::<Up<I>>::step(&mut self.0, now, inputs)
    }
}

/// From below: the lower machine's room.
impl<I, L, P, Q, A, C> Room<Up<I>> for Fork<L, P, Q, A, C>
where
    L: Room<Up<I>>,
{
    fn room(&self) -> bool {
        self.0.lower.machine.0.lower.machine.room()
    }

    fn room_for(&self, item: &Up<I>) -> bool {
        self.0.lower.machine.0.lower.machine.room_for(item)
    }
}

/// Downward: what the lower machine gives down.
impl<O, L, P, Q, A, C> Source<Down<O>> for Fork<L, P, Q, A, C>
where
    L: Source<Down<O>>,
{
    fn next(&mut self) -> Option<Down<O>> {
        self.0.lower.machine.0.lower.machine.next()
    }

    fn ready(&self) -> &[Down<O>] {
        self.0.lower.machine.0.lower.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.0.lower.machine.0.lower.machine.skip(n);
    }

    fn front(&self) -> Option<&Down<O>> {
        self.0.lower.machine.0.lower.machine.front()
    }

    fn discard(&mut self) {
        self.0.lower.machine.0.lower.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.0.lower.machine.0.lower.machine.octets()
    }
}

impl<O, L, P, Q, A, C> Holds<Down<O>> for Fork<L, P, Q, A, C>
where
    L: Holds<Down<O>>,
{
    fn holds(&self) -> bool {
        self.0.lower.machine.0.lower.machine.holds()
    }
}

/// An item that can cross between two of the three machines is work that
/// waits for no moment, as in a `Stack`.
impl<L, P, Q, A, C> Wake for Fork<L, P, Q, A, C>
where
    A: Adapter,
    C: Adapter,
    L: Holds<Up<A::LowerGives>>
        + Source<Up<A::LowerGives>>
        + Room<Down<A::LowerTakes>>
        + Holds<Up<C::LowerGives>>
        + Source<Up<C::LowerGives>>
        + Room<Down<C::LowerTakes>>
        + Wake,
    P: Room<Up<A::UpperTakes>> + Holds<Down<A::UpperGives>> + Source<Down<A::UpperGives>> + Wake,
    Q: Room<Up<C::UpperTakes>> + Holds<Down<C::UpperGives>> + Source<Down<C::UpperGives>> + Wake,
{
    fn wake(&self) -> Option<Time> {
        self.0.wake()
    }
}

/// From above the lower machine, on a face neither upper machine stands
/// on: the lower machine takes `inputs`, then the three settle. With the
/// three impls after it, a fork shows its lower machine's other faces as
/// `Trunk` does, so a third upper machine can stand on one of them.
impl<I, L, P, Q, A, C> SM<Down<I>> for Fork<L, P, Q, A, C>
where
    A: Adapter,
    C: Adapter,
    L: SM<Down<I>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Source<Up<C::LowerGives>>
        + Holds<Up<C::LowerGives>>
        + SM<Down<C::LowerTakes>>
        + Room<Down<C::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
    Q: SM<Up<C::UpperTakes>>
        + Room<Up<C::UpperTakes>>
        + Source<Down<C::UpperGives>>
        + Holds<Down<C::UpperGives>>
        + Wake,
{
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle::<Down<I>, Up<C::UpperTakes>, Down<C::LowerTakes>, _, _, _, _>(
            now,
            inputs,
            &mut self.0.lower,
            &mut self.0.upper,
        )
    }
}

/// From above the lower machine's other faces: its room.
impl<I, L, P, Q, A, C> Room<Down<I>> for Fork<L, P, Q, A, C>
where
    L: Room<Down<I>>,
{
    fn room(&self) -> bool {
        self.0.lower.machine.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.0.lower.machine.room_for(item)
    }
}

/// Upward: what the lower machine gives on its other faces.
impl<O, L, P, Q, A, C> Source<Up<O>> for Fork<L, P, Q, A, C>
where
    L: Source<Up<O>>,
{
    fn next(&mut self) -> Option<Up<O>> {
        self.0.lower.machine.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.0.lower.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.0.lower.machine.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.0.lower.machine.front()
    }

    fn discard(&mut self) {
        self.0.lower.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.0.lower.machine.octets()
    }
}

impl<O, L, P, Q, A, C> Holds<Up<O>> for Fork<L, P, Q, A, C>
where
    L: Holds<Up<O>>,
{
    fn holds(&self) -> bool {
        self.0.lower.machine.holds()
    }
}

/// A fork with a third upper machine on its lower machine's third face,
/// joined by `D`: `Stack::new(Fork::new(lower, first, second), third)`. The
/// third upper machine is the stack's own upper machine: its step from
/// above is the stack's, and what it gives up is the stack's. The first
/// two keep the fork's names.
impl<L, P, Q, R, A, C, D> Stack<Fork<L, P, Q, A, C>, R, D>
where
    A: Adapter,
    C: Adapter,
    D: Adapter,
    L: Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Source<Up<C::LowerGives>>
        + Holds<Up<C::LowerGives>>
        + SM<Down<C::LowerTakes>>
        + Room<Down<C::LowerTakes>>
        + Source<Up<D::LowerGives>>
        + Holds<Up<D::LowerGives>>
        + SM<Down<D::LowerTakes>>
        + Room<Down<D::LowerTakes>>
        + Wake,
    P: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
    Q: SM<Up<C::UpperTakes>>
        + Room<Up<C::UpperTakes>>
        + Source<Down<C::UpperGives>>
        + Holds<Down<C::UpperGives>>
        + Wake,
    R: SM<Up<D::UpperTakes>>
        + Room<Up<D::UpperTakes>>
        + Source<Down<D::UpperGives>>
        + Holds<Down<D::UpperGives>>
        + Wake,
{
    /// From above the first upper machine: it takes `inputs`.
    pub fn step_first<I, S>(&mut self, now: Time, inputs: &mut S) -> Option<Time>
    where
        S: Source<Down<I>>,
        P: SM<Down<I>>,
    {
        let ahead = self.lower.machine.step_first(now, inputs);
        rest::<Up<D::UpperTakes>, Down<D::LowerTakes>, _, _, _>(
            now,
            ahead,
            &mut self.lower,
            &mut self.upper,
        )
    }

    /// From above the second upper machine: it takes `inputs`.
    pub fn step_second<I, S>(&mut self, now: Time, inputs: &mut S) -> Option<Time>
    where
        S: Source<Down<I>>,
        Q: SM<Down<I>>,
    {
        let ahead = self.lower.machine.step_second(now, inputs);
        rest::<Up<D::UpperTakes>, Down<D::LowerTakes>, _, _, _>(
            now,
            ahead,
            &mut self.lower,
            &mut self.upper,
        )
    }
}

impl<L, P, Q, R, A, C, D> Stack<Fork<L, P, Q, A, C>, R, D> {
    /// Upward: what the first upper machine gives up.
    pub fn next_first<O>(&mut self) -> Option<Up<O>>
    where
        P: Source<Up<O>>,
    {
        self.lower.machine.next_first()
    }

    /// Upward: what the second upper machine gives up.
    pub fn next_second<O>(&mut self) -> Option<Up<O>>
    where
        Q: Source<Up<O>>,
    {
        self.lower.machine.next_second()
    }
}
