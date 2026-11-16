use core::marker::PhantomData;

use crate::{SM, Source, Time};

mod example;

/// An item on its way up a stack.
pub struct Up<T>(pub T);

/// An item on its way down a stack.
pub struct Down<T>(pub T);

/// How two adjacent machines are joined: what the lower gives up becomes
/// what the upper takes, and what the upper gives down becomes what the
/// lower takes. Implemented by a type with no data.
pub trait Adapter {
    type LowerGives;
    type UpperTakes;
    type UpperGives;
    type LowerTakes;

    fn up(item: Self::LowerGives) -> Self::UpperTakes;
    fn down(item: Self::UpperGives) -> Self::LowerTakes;
}

/// The adapter `Stack::new` uses: it converts with `From`. `LG` is what the
/// lower gives, `UT` what the upper takes, `UG` what the upper gives, and
/// `LT` what the lower takes.
pub struct Convert<LG, UT, UG, LT>(PhantomData<(LG, UT, UG, LT)>);

impl<LG, UT, UG, LT> Adapter for Convert<LG, UT, UG, LT>
where
    UT: From<LG>,
    LT: From<UG>,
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
        match self.machine.next() {
            Some(Up(item)) => Some(Up(A::up(item))),
            None => None,
        }
    }
}

impl<M, A> Source<Down<A::LowerTakes>> for Side<M, A>
where
    A: Adapter,
    M: Source<Down<A::UpperGives>>,
{
    fn next(&mut self) -> Option<Down<A::LowerTakes>> {
        match self.machine.next() {
            Some(Down(item)) => Some(Down(A::down(item))),
            None => None,
        }
    }
}

/// A lower and an upper machine, joined by `A`, as one machine.
///
/// It takes what the lower takes from below and what the upper takes from
/// above. It gives what the upper gives up and what the lower gives down.
/// Each step runs the two machines, passing items both ways between them,
/// until neither does anything more at `now`. A `Stack` is a machine of the
/// same kind as its parts, so it can be the lower or the upper machine of
/// another.
pub struct Stack<L, U, A> {
    lower: Side<L, A>,
    upper: Side<U, A>,
}

impl<L, U, LG, UT, UG, LT> Stack<L, U, Convert<LG, UT, UG, LT>> {
    /// Joins two machines whose items convert with `From`.
    pub fn new(lower: L, upper: U) -> Self {
        Self::with_adapter(lower, upper, Convert(PhantomData))
    }
}

impl<L, U, A> Stack<L, U, A> {
    /// Joins two machines with an adapter of the caller's own.
    pub fn with_adapter(lower: L, upper: U, adapter: A) -> Self {
        let _ = adapter;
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

    pub fn lower(&self) -> &L {
        &self.lower.machine
    }

    pub fn upper(&self) -> &U {
        &self.upper.machine
    }
}

/// From below: the lower machine takes `inputs`.
impl<I, L, U, A> SM<Up<I>> for Stack<L, U, A>
where
    A: Adapter,
    L: SM<Up<I>> + Source<Up<A::LowerGives>> + SM<Down<A::LowerTakes>>,
    U: SM<Up<A::UpperTakes>> + Source<Down<A::UpperGives>>,
{
    fn step<S: Source<Up<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle(now, inputs, &mut self.lower, &mut self.upper)
    }
}

/// From above: the upper machine takes `inputs`.
impl<I, L, U, A> SM<Down<I>> for Stack<L, U, A>
where
    A: Adapter,
    U: SM<Down<I>> + Source<Down<A::UpperGives>> + SM<Up<A::UpperTakes>>,
    L: SM<Down<A::LowerTakes>> + Source<Up<A::LowerGives>>,
{
    fn step<S: Source<Down<I>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        settle(now, inputs, &mut self.upper, &mut self.lower)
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
}

/// Steps `first` on `inputs`, `second` on what `first` gives it, and
/// `first` on what `second` gives back, and repeats until a round in which
/// none of the three did anything.
///
/// Returns `Some(now)` if any round did something. Otherwise returns the
/// earliest of the next wakes, or `None` if there is none. Like a machine's
/// own `step`, it ends only if the two machines stop being busy at `now`.
fn settle<I, T, B, S, F, G, A>(
    now: Time,
    inputs: &mut S,
    first: &mut Side<F, A>,
    second: &mut Side<G, A>,
) -> Option<Time>
where
    S: Source<I>,
    F: SM<I> + SM<B>,
    Side<F, A>: Source<T>,
    G: SM<T>,
    Side<G, A>: Source<B>,
{
    let wake = round(now, inputs, first, second);
    if !busy(wake, now) {
        return wake;
    }
    while busy(round(now, inputs, first, second), now) {}
    Some(now)
}

/// One round. Returns `Some(now)` if any step did something, else the
/// earliest wake.
fn round<I, T, B, S, F, G, A>(
    now: Time,
    inputs: &mut S,
    first: &mut Side<F, A>,
    second: &mut Side<G, A>,
) -> Option<Time>
where
    S: Source<I>,
    F: SM<I> + SM<B>,
    Side<F, A>: Source<T>,
    G: SM<T>,
    Side<G, A>: Source<B>,
{
    let ahead = SM::<I>::step(&mut first.machine, now, inputs);
    let across = SM::<T>::step(&mut second.machine, now, first);
    let back = SM::<B>::step(&mut first.machine, now, second);
    if busy(ahead, now) {
        return Some(now);
    }
    if busy(across, now) {
        return Some(now);
    }
    if busy(back, now) {
        return Some(now);
    }
    earliest(earliest(ahead, across), back)
}

/// Whether a step's answer says it did something.
fn busy(answer: Option<Time>, now: Time) -> bool {
    match answer {
        Some(at) => at.0 == now.0,
        None => false,
    }
}

/// The earlier of two wakes; `None` is never.
fn earliest(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    let Some(x) = a else {
        return b;
    };
    let Some(y) = b else {
        return a;
    };
    if x.0 <= y.0 { a } else { b }
}
