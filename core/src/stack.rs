use core::marker::PhantomData;

use crate::{Holds, Room, SM, Source, Time, Wake};

mod demux;
mod fork;
mod over;

pub use demux::{Ascend, At, Demux, Descend, Number, Of, On, Outgoing, Pass, Routed, Routes};
pub use fork::Fork;
pub use over::{Crossed, Crossing, Downward, Face, Over};

/// An item on its way up a stack.
pub struct Up<T>(pub T);

/// An item on its way down a stack.
pub struct Down<T>(pub T);

/// How two adjacent machines are joined.
///
/// What the lower gives up becomes what the upper takes, and what the upper
/// gives down becomes what the lower takes. Implemented by a type with no
/// data.
pub trait Adapter {
    /// What the lower machine gives up.
    type LowerGives;
    /// What the upper machine takes from below.
    type UpperTakes;
    /// What the upper machine gives down.
    type UpperGives;
    /// What the lower machine takes from above.
    type LowerTakes;

    /// Turns an item the lower gives into one the upper takes.
    fn up(item: Self::LowerGives) -> Self::UpperTakes;
    /// Turns an item the upper gives into one the lower takes.
    fn down(item: Self::UpperGives) -> Self::LowerTakes;

    /// The item the upper takes, read inside the item the lower gives,
    /// where that one sits. It is the item `up` would make.
    fn up_ref(item: &Up<Self::LowerGives>) -> &Up<Self::UpperTakes>;
    /// The item the lower takes, read inside the item the upper gives,
    /// where that one sits. It is the item `down` would make.
    fn down_ref(item: &Down<Self::UpperGives>) -> &Down<Self::LowerTakes>;
}

/// A `T` held inside a value, read where it sits. Every value holds
/// itself.
pub trait Part<T> {
    /// The `T` inside `self`.
    fn part(&self) -> &T;
}

impl<T> Part<T> for T {
    fn part(&self) -> &T {
        self
    }
}

/// The adapter `Stack::new` uses.
///
/// It converts with `From` when an item is moved out, and reads with `Part`
/// when an item is read in place. `LG` is what the lower gives, `UT` what
/// the upper takes, `UG` what the upper gives, and `LT` what the lower
/// takes.
pub struct Convert<LG, UT, UG, LT>(PhantomData<(LG, UT, UG, LT)>);

impl<LG, UT, UG, LT> Adapter for Convert<LG, UT, UG, LT>
where
    UT: From<LG>,
    LT: From<UG>,
    Up<LG>: Part<Up<UT>>,
    Down<UG>: Part<Down<LT>>,
{
    type LowerGives = LG;
    type UpperTakes = UT;
    type UpperGives = UG;
    type LowerTakes = LT;

    fn up(item: LG) -> UT {
        UT::from(item)
    }

    fn down(item: UG) -> LT {
        LT::from(item)
    }

    fn up_ref(item: &Up<LG>) -> &Up<UT> {
        item.part()
    }

    fn down_ref(item: &Down<UG>) -> &Down<LT> {
        item.part()
    }
}

/// One machine of a stack. Its neighbor pulls from it through `A`.
struct Side<M, A> {
    machine: M,
    adapter: PhantomData<A>,
}

impl<M, A> Source<Up<A::UpperTakes>> for Side<M, A>
where
    A: Adapter,
    M: Source<Up<A::LowerGives>>,
{
    fn next(&mut self) -> Option<Up<A::UpperTakes>> {
        self.machine.next().map(|Up(item)| Up(A::up(item)))
    }

    fn front(&self) -> Option<&Up<A::UpperTakes>> {
        // `Option::map` whose closure returns a borrow stops Aeneas.
        match self.machine.front() {
            Some(item) => Some(A::up_ref(item)),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.machine.octets()
    }
}

impl<M, A> Source<Down<A::LowerTakes>> for Side<M, A>
where
    A: Adapter,
    M: Source<Down<A::UpperGives>>,
{
    fn next(&mut self) -> Option<Down<A::LowerTakes>> {
        self.machine.next().map(|Down(item)| Down(A::down(item)))
    }

    fn front(&self) -> Option<&Down<A::LowerTakes>> {
        match self.machine.front() {
            Some(item) => Some(A::down_ref(item)),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.machine.octets()
    }
}

impl<M, A> Holds<Up<A::UpperTakes>> for Side<M, A>
where
    A: Adapter,
    M: Holds<Up<A::LowerGives>>,
{
    fn holds(&self) -> bool {
        self.machine.holds()
    }
}

impl<M, A> Holds<Down<A::LowerTakes>> for Side<M, A>
where
    A: Adapter,
    M: Holds<Down<A::UpperGives>>,
{
    fn holds(&self) -> bool {
        self.machine.holds()
    }
}

/// A lower and an upper machine, joined by `A`, as one machine.
///
/// It takes what the lower takes from below and what the upper takes from
/// above. It gives what the upper gives up and what the lower gives down.
/// A step from below steps the lower machine on the inputs; a step from
/// above steps the upper. After that it steps a machine only when that
/// machine has a reason to step: its neighbor holds an item it has room
/// for, or its own work is waiting. The step ends when neither has one. A
/// `Stack` is a machine of the same kind as its parts, so it can be the
/// lower or the upper machine of another.
pub struct Stack<L, U, A> {
    lower: Side<L, A>,
    upper: Side<U, A>,
}

impl<L, U, LG, UT, UG, LT> Stack<L, U, Convert<LG, UT, UG, LT>> {
    /// Joins two machines whose items convert with `From`.
    pub const fn new(lower: L, upper: U) -> Self {
        Self::with_adapter(lower, upper, &Convert(PhantomData))
    }
}

impl<L, U, A> Stack<L, U, A> {
    /// Joins two machines with an adapter of the caller's own.
    pub const fn with_adapter(lower: L, upper: U, _adapter: &A) -> Self {
        Self {
            lower: Side {
                machine: lower,
                adapter: PhantomData,
            },
            upper: Side {
                machine: upper,
                adapter: PhantomData,
            },
        }
    }

    /// The lower machine.
    pub const fn lower(&self) -> &L {
        &self.lower.machine
    }

    /// The upper machine.
    pub const fn upper(&self) -> &U {
        &self.upper.machine
    }

    /// The lower machine, to step or change on its own.
    pub const fn lower_mut(&mut self) -> &mut L {
        &mut self.lower.machine
    }

    /// The upper machine, to step or change on its own.
    pub const fn upper_mut(&mut self) -> &mut U {
        &mut self.upper.machine
    }
}

/// From below: the lower machine takes `inputs`.
impl<I, L, U, A> SM<Up<I>> for Stack<L, U, A>
where
    A: Adapter,
    L: SM<Up<I>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Wake,
    U: SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + Wake,
{
    fn step<S: Source<Up<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle(now, inputs, &mut self.lower, &mut self.upper)
    }
}

/// From above: the upper machine takes `inputs`.
impl<I, L, U, A> SM<Down<I>> for Stack<L, U, A>
where
    A: Adapter,
    U: SM<Down<I>>
        + Source<Down<A::UpperGives>>
        + Holds<Down<A::UpperGives>>
        + SM<Up<A::UpperTakes>>
        + Room<Up<A::UpperTakes>>
        + Wake,
    L: SM<Down<A::LowerTakes>>
        + Room<Down<A::LowerTakes>>
        + Source<Up<A::LowerGives>>
        + Holds<Up<A::LowerGives>>
        + Wake,
{
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle(now, inputs, &mut self.upper, &mut self.lower)
    }
}

/// From below: the lower machine's room.
impl<I, L, U, A> Room<Up<I>> for Stack<L, U, A>
where
    L: Room<Up<I>>,
{
    fn room(&self) -> bool {
        self.lower.machine.room()
    }

    fn room_for(&self, item: &Up<I>) -> bool {
        self.lower.machine.room_for(item)
    }
}

/// From above: the upper machine's room.
impl<I, L, U, A> Room<Down<I>> for Stack<L, U, A>
where
    U: Room<Down<I>>,
{
    fn room(&self) -> bool {
        self.upper.machine.room()
    }

    fn room_for(&self, item: &Down<I>) -> bool {
        self.upper.machine.room_for(item)
    }
}

/// Upward: what the upper machine gives up.
impl<O, L, U, A> Source<Up<O>> for Stack<L, U, A>
where
    U: Source<Up<O>>,
{
    fn next(&mut self) -> Option<Up<O>> {
        self.upper.machine.next()
    }

    fn ready(&self) -> &[Up<O>] {
        self.upper.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.upper.machine.skip(n);
    }

    fn front(&self) -> Option<&Up<O>> {
        self.upper.machine.front()
    }

    fn discard(&mut self) {
        self.upper.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.upper.machine.octets()
    }
}

/// Downward: what the lower machine gives down.
impl<O, L, U, A> Source<Down<O>> for Stack<L, U, A>
where
    L: Source<Down<O>>,
{
    fn next(&mut self) -> Option<Down<O>> {
        self.lower.machine.next()
    }

    fn ready(&self) -> &[Down<O>] {
        self.lower.machine.ready()
    }

    fn skip(&mut self, n: usize) {
        self.lower.machine.skip(n);
    }

    fn front(&self) -> Option<&Down<O>> {
        self.lower.machine.front()
    }

    fn discard(&mut self) {
        self.lower.machine.discard();
    }

    fn octets(&self) -> (&[u8], &[u8]) {
        self.lower.machine.octets()
    }
}

impl<O, L, U, A> Holds<Up<O>> for Stack<L, U, A>
where
    U: Holds<Up<O>>,
{
    fn holds(&self) -> bool {
        self.upper.machine.holds()
    }
}

impl<O, L, U, A> Holds<Down<O>> for Stack<L, U, A>
where
    L: Holds<Down<O>>,
{
    fn holds(&self) -> bool {
        self.lower.machine.holds()
    }
}

/// An item that can cross between the two machines is work that waits for
/// no moment, so the wake is then the first moment there is. This happens
/// between steps, when a pull of the stack's outputs makes room inside it.
impl<L, U, A> Wake for Stack<L, U, A>
where
    A: Adapter,
    L: Holds<Up<A::LowerGives>> + Source<Up<A::LowerGives>> + Room<Down<A::LowerTakes>> + Wake,
    U: Room<Up<A::UpperTakes>> + Holds<Down<A::UpperGives>> + Source<Down<A::UpperGives>> + Wake,
{
    fn wake(&self) -> Option<Time> {
        if offers::<Up<A::UpperTakes>, _, _>(&self.lower, &self.upper.machine) {
            return Some(Time(0));
        }
        if offers::<Down<A::LowerTakes>, _, _>(&self.upper, &self.lower.machine) {
            return Some(Time(0));
        }
        Time::earliest(self.lower.machine.wake(), self.upper.machine.wake())
    }
}

/// Steps `first` on `inputs` once. Then steps `second` on what `first`
/// gives it and `first` on what `second` gives back, each only when it has
/// a reason to step, until neither has one.
///
/// Returns `Some(now)` if any step did something, else the earlier of the
/// two wakes. Like a machine's own `step`, it ends only if the two machines
/// stop being busy at `now`. Inputs that `first` had no room for stay in
/// `inputs`; the answer `Some(now)` asks the caller to step again.
fn settle<I, T, B, S, F, G, A>(
    now: Time,
    inputs: &mut S,
    first: &mut Side<F, A>,
    second: &mut Side<G, A>,
) -> Option<Time>
where
    S: Source<I>,
    F: SM<I> + SM<B> + Room<B> + Wake,
    Side<F, A>: Source<T> + Holds<T>,
    G: SM<T> + Room<T> + Wake,
    Side<G, A>: Source<B> + Holds<B>,
{
    let ahead = SM::<I>::step(&mut first.machine, now, inputs);
    rest(now, ahead, first, second)
}

/// The rest of a `settle`, after `first` stepped on the inputs and answered
/// `ahead`: steps `second` on what `first` gives it and `first` on what
/// `second` gives back, each only when it has a reason to step, until
/// neither has one.
fn rest<T, B, F, G, A>(
    now: Time,
    ahead: Option<Time>,
    first: &mut Side<F, A>,
    second: &mut Side<G, A>,
) -> Option<Time>
where
    F: SM<B> + Room<B> + Wake,
    Side<F, A>: Source<T> + Holds<T>,
    G: SM<T> + Room<T> + Wake,
    Side<G, A>: Source<B> + Holds<B>,
{
    let mut did = busy(ahead, now);
    // A step that did nothing answered the machine's wake. So a stack with
    // nothing to do reads one wake, the second machine's, and steps nothing
    // but the machine it was stepped on.
    let mut first_wake = if did { first.machine.wake() } else { ahead };
    let mut second_wake = second.machine.wake();
    while pass(now, &mut first_wake, &mut second_wake, first, second) {
        did = true;
    }
    if did {
        return Some(now);
    }
    Time::earliest(first_wake, second_wake)
}

/// One pass over the seam, both ways. The two wakes are the machines' own
/// on entry, and are kept so. Returns whether either step did something.
fn pass<T, B, F, G, A>(
    now: Time,
    first_wake: &mut Option<Time>,
    second_wake: &mut Option<Time>,
    first: &mut Side<F, A>,
    second: &mut Side<G, A>,
) -> bool
where
    F: SM<B> + Room<B> + Wake,
    Side<F, A>: Source<T> + Holds<T>,
    G: SM<T> + Room<T> + Wake,
    Side<G, A>: Source<B> + Holds<B>,
{
    let mut did = false;
    if moves::<T, _, _>(now, *second_wake, first, &second.machine) {
        did = busy(SM::<T>::step(&mut second.machine, now, first), now);
        // The pull may have made room inside `first`.
        *first_wake = first.machine.wake();
        *second_wake = second.machine.wake();
    }
    if moves::<B, _, _>(now, *first_wake, second, &first.machine) {
        let back = busy(SM::<B>::step(&mut first.machine, now, second), now);
        *first_wake = first.machine.wake();
        *second_wake = second.machine.wake();
        if back {
            did = true;
        }
    }
    did
}

/// Whether `taker`, whose wake is `wake`, has a reason to step on `giver`:
/// its own work is waiting, or `giver` holds an item it has room for.
fn moves<T, G, M>(now: Time, wake: Option<Time>, giver: &G, taker: &M) -> bool
where
    G: Holds<T> + Source<T>,
    M: Room<T>,
{
    if Time::due(wake, now) {
        return true;
    }
    offers::<T, _, _>(giver, taker)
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

/// Whether a step's answer says it did something.
const fn busy(answer: Option<Time>, now: Time) -> bool {
    match answer {
        Some(at) => at.0 == now.0,
        None => false,
    }
}
