//! Combinators: steps made of other steps, and [`steps!`](crate::steps),
//! which writes the nested ones for a short script.
//!
//! Each combinator is a small struct over its parts, written once as a
//! [`Step`] for every world, and is [`Fork`] when its parts are:
//!
//! - [`done`] is a value, ready at once.
//! - [`then`] runs one step, then the step a function makes of its
//!   output.
//! - [`map`] runs one step and turns its output into another value.
//! - [`select`] runs two steps and ends with the first done, cancelling
//!   the other.
//! - [`join`] runs two steps and ends with both outputs.
//! - [`timeout`] runs a step until it is done or a duration has passed,
//!   cancelling it then.
//! - [`repeat`] runs a body made from a state, again and again, until
//!   the body says to stop.
//!
//! # Functions, and what they carry
//!
//! The functions [`then`], [`map`] and [`repeat`] take are plain `fn`
//! pointers, not closures. A closure's type has no name, so no closure
//! can be `Fork`, and one that captured a handle to shared state would
//! fork into a copy that shares it. A plain function captures nothing,
//! and is code, which a fork copies as it is. What the function needs
//! from before the wait it is given: [`then`] and [`map`] take a value to
//! carry, which must be `Fork` for the combinator to be, and hand it to
//! the function with the output; [`repeat`] hands its body the state. A
//! closure that captures nothing is a plain function, so one can be
//! written in place, and a closure that captures anything does not
//! compile there, which names the value it captured:
//!
//! ```
//! use std::task::Poll;
//! use fictionet::world::{Env, LinkEnd, Recv, SendPacket, Step, Then, World};
//! use fictionet::world::{recv, send, then};
//! use fictionet::Packet;
//! use fictionet_buf::Fork;
//!
//! /// Reads one packet from its end and sends it back, carrying the end
//! /// across the wait.
//! #[derive(Fork)]
//! struct Echo(Then<(), Echo, Recv, LinkEnd, SendPacket>);
//!
//! impl Step<(), Echo> for Echo {
//!     type Output = ();
//!     fn step(&mut self, env: &mut Env<'_, (), Echo>) -> Poll<()> {
//!         self.0.step(env)
//!     }
//! }
//!
//! let mut world: World<(), Echo> = World::new(());
//! let (end, _peer) = world.link(None);
//! let echo = world.spawn(
//!     None,
//!     Echo(then(recv(end), end, |end, packet| {
//!         send(end, packet.unwrap_or_else(|_| Packet::new([0])))
//!     })),
//! );
//! world.give(end, echo);
//! world.step(world.now()).unwrap();
//! assert_eq!(world.live(), 1, "it waits for a packet");
//! ```
//!
//! # Cancelling
//!
//! [`select`] and [`timeout`] cancel the step that lost as soon as the
//! other is done, and every combinator's own `cancel` cancels each part
//! still running. A value a combinator holds and has not handed on, such
//! as the output of a finished half of a [`join`], the value of a
//! [`done`], or a carried value, it gives back when it is cancelled,
//! through [`GiveBack`], so that a [`Charge`](super::Charge) in it goes
//! back to its node: every such value is `GiveBack`.
//!
//! # Times
//!
//! Every combinator is [`Rebase`] when its parts are, so a world of them
//! can be read relative to its clock.
//!
//! # Waits
//!
//! A combinator declares nothing itself: its parts do, through the same
//! [`Env`]. A part that finished or was cancelled in a step may have
//! declared a wait in it, which can step the combinator once more for
//! nothing; a step is ready for that, since it declares its waits afresh
//! each time.

use std::marker::PhantomData;
use std::ops::ControlFlow;
use std::task::Poll;
use std::time::Duration;

use fictionet_buf::Fork;

use super::{Env, GiveBack, Rebase, Sleep, Step, sleep};
use crate::time::Instant;

/// A step that is done at once with `value`.
pub fn done<T>(value: T) -> Done<T> {
    Done(Some(value))
}

/// The step [`done`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Done<T>(Option<T>);

impl<S, P, T: GiveBack> Step<S, P> for Done<T> {
    type Output = T;

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<T> {
        Poll::Ready(
            self.0
                .take()
                .expect("a done is not stepped after it is done"),
        )
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.0.give_back(env);
    }
}

impl<T: Rebase> Rebase for Done<T> {
    fn rebase(&mut self, now: Instant) {
        self.0.rebase(now);
    }
}

/// Runs `first`, then the step `next` makes of `carry` and `first`'s
/// output, and ends with that step's output. The second step is made and
/// stepped in the step in which `first` is done, so no wait comes between
/// them.
///
/// `S` and `P` are the world's, which the output of `first` may depend on;
/// they are part of the type so that the compiler knows that output when
/// it reads `next`.
pub fn then<S, P, A: Step<S, P>, C, B: Step<S, P>>(
    first: A,
    carry: C,
    next: fn(C, A::Output) -> B,
) -> Then<S, P, A, C, B> {
    Then {
        first: Some((first, carry)),
        next,
        second: None,
        world: PhantomData,
    }
}

/// The step [`then`] makes.
pub struct Then<S, P, A: Step<S, P>, C, B> {
    /// The first step, with the value to hand `next`, until it is done.
    first: Option<(A, C)>,
    next: fn(C, A::Output) -> B,
    /// The second step, once the first is done.
    second: Option<B>,
    world: PhantomData<fn(&mut S, &mut P)>,
}

impl<S, P, A: Step<S, P>, C: GiveBack, B: Step<S, P>> Step<S, P> for Then<S, P, A, C, B> {
    type Output = B::Output;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<B::Output> {
        if let Some((first, _)) = &mut self.first {
            let Poll::Ready(output) = first.step(env) else {
                return Poll::Pending;
            };
            let (_, carry) = self.first.take().expect("matched above");
            self.second = Some((self.next)(carry, output));
        }
        self.second
            .as_mut()
            .expect("a then is not stepped after it is done")
            .step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some((first, carry)) = self.first {
            first.cancel(env);
            carry.give_back(env);
        }
        if let Some(second) = self.second {
            second.cancel(env);
        }
    }
}

impl<S, P, A: Step<S, P> + Rebase, C: Rebase, B: Rebase> Rebase for Then<S, P, A, C, B> {
    fn rebase(&mut self, now: Instant) {
        self.first.rebase(now);
        self.second.rebase(now);
    }
}

/// A function is code, which a fork copies as it is.
impl<S, P, A: Step<S, P> + Fork, C: Fork, B: Fork> Fork for Then<S, P, A, C, B> {
    fn fork(&self) -> Self {
        Then {
            first: self.first.fork(),
            next: self.next,
            second: self.second.fork(),
            world: PhantomData,
        }
    }
}

/// Runs `step`, and ends with what `f` makes of `carry` and its output.
/// `S` and `P` are in the type for the reason [`then`] gives.
pub fn map<S, P, A: Step<S, P>, C, T>(
    step: A,
    carry: C,
    f: fn(C, A::Output) -> T,
) -> Map<S, P, A, C, T> {
    Map {
        step,
        carry: Some(carry),
        f,
        world: PhantomData,
    }
}

/// The step [`map`] makes.
pub struct Map<S, P, A: Step<S, P>, C, T> {
    step: A,
    /// The value to hand `f`, until the step is done.
    carry: Option<C>,
    f: fn(C, A::Output) -> T,
    world: PhantomData<fn(&mut S, &mut P)>,
}

impl<S, P, A: Step<S, P>, C: GiveBack, T> Step<S, P> for Map<S, P, A, C, T> {
    type Output = T;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T> {
        let Poll::Ready(output) = self.step.step(env) else {
            return Poll::Pending;
        };
        let carry = self
            .carry
            .take()
            .expect("a map is not stepped after it is done");
        Poll::Ready((self.f)(carry, output))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.step.cancel(env);
        self.carry.give_back(env);
    }
}

impl<S, P, A: Step<S, P> + Rebase, C: Rebase, T> Rebase for Map<S, P, A, C, T> {
    fn rebase(&mut self, now: Instant) {
        self.step.rebase(now);
        self.carry.rebase(now);
    }
}

/// A function is code, which a fork copies as it is.
impl<S, P, A: Step<S, P> + Fork, C: Fork, T> Fork for Map<S, P, A, C, T> {
    fn fork(&self) -> Self {
        Map {
            step: self.step.fork(),
            carry: self.carry.fork(),
            f: self.f,
            world: PhantomData,
        }
    }
}

/// Runs `first` and `second` and ends with the output of the first of
/// them to be done, cancelling the other. Each step steps `first` before
/// `second`, so when both could be done in one step, `first` wins.
pub fn select<A, B>(first: A, second: B) -> Select<A, B> {
    Select {
        first: Some(first),
        second: Some(second),
    }
}

/// The step [`select`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Select<A, B> {
    first: Option<A>,
    second: Option<B>,
}

/// Which side of a [`select`] was done first, with its output.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Selected<A, B> {
    /// The first step given to `select`.
    First(A),
    /// The second.
    Second(B),
}

impl<S, P, A: Step<S, P>, B: Step<S, P>> Step<S, P> for Select<A, B> {
    type Output = Selected<A::Output, B::Output>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let (Some(first), Some(second)) = (&mut self.first, &mut self.second) else {
            panic!("a select is not stepped after it is done");
        };
        if let Poll::Ready(output) = first.step(env) {
            self.first = None;
            if let Some(lost) = self.second.take() {
                lost.cancel(env);
            }
            return Poll::Ready(Selected::First(output));
        }
        if let Poll::Ready(output) = second.step(env) {
            self.second = None;
            if let Some(lost) = self.first.take() {
                lost.cancel(env);
            }
            return Poll::Ready(Selected::Second(output));
        }
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(first) = self.first {
            first.cancel(env);
        }
        if let Some(second) = self.second {
            second.cancel(env);
        }
    }
}

impl<A: Rebase, B: Rebase> Rebase for Select<A, B> {
    fn rebase(&mut self, now: Instant) {
        self.first.rebase(now);
        self.second.rebase(now);
    }
}

/// Runs `first` and `second` and ends with both outputs once both are
/// done. Each step steps whichever of them is not yet done, `first`
/// before `second`. `OA` and `OB` are their outputs.
pub fn join<A, B, OA, OB>(first: A, second: B) -> Join<A, B, OA, OB> {
    Join {
        first: Half::Running(first),
        second: Half::Running(second),
    }
}

/// The step [`join`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Join<A, B, OA, OB> {
    first: Half<A, OA>,
    second: Half<B, OB>,
}

/// One side of a [`Join`].
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Half<A, O> {
    Running(A),
    Done(O),
    /// The output was handed on.
    Taken,
}

impl<A, O> Half<A, O> {
    fn step<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        A: Step<S, P, Output = O>,
    {
        if let Half::Running(step) = self
            && let Poll::Ready(output) = step.step(env)
        {
            *self = Half::Done(output);
        }
    }

    fn take(&mut self) -> O {
        match std::mem::replace(self, Half::Taken) {
            Half::Done(output) => output,
            Half::Running(_) | Half::Taken => panic!("only a done half is taken"),
        }
    }

    fn cancel<S, P>(self, env: &mut Env<'_, S, P>)
    where
        A: Step<S, P, Output = O>,
        O: GiveBack,
    {
        match self {
            Half::Running(step) => step.cancel(env),
            Half::Done(output) => output.give_back(env),
            Half::Taken => {}
        }
    }
}

impl<A: Rebase, O: Rebase> Rebase for Half<A, O> {
    fn rebase(&mut self, now: Instant) {
        match self {
            Half::Running(step) => step.rebase(now),
            Half::Done(output) => output.rebase(now),
            Half::Taken => {}
        }
    }
}

impl<A: Rebase, B: Rebase, OA: Rebase, OB: Rebase> Rebase for Join<A, B, OA, OB> {
    fn rebase(&mut self, now: Instant) {
        self.first.rebase(now);
        self.second.rebase(now);
    }
}

impl<S, P, A, B, OA, OB> Step<S, P> for Join<A, B, OA, OB>
where
    A: Step<S, P, Output = OA>,
    B: Step<S, P, Output = OB>,
    OA: GiveBack,
    OB: GiveBack,
{
    type Output = (OA, OB);

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<(OA, OB)> {
        assert!(
            !matches!(self.first, Half::Taken),
            "a join is not stepped after it is done"
        );
        self.first.step(env);
        self.second.step(env);
        match (&self.first, &self.second) {
            (Half::Done(_), Half::Done(_)) => Poll::Ready((self.first.take(), self.second.take())),
            _ => Poll::Pending,
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.first.cancel(env);
        self.second.cancel(env);
    }
}

/// Runs `step` until it is done, or until `duration` has passed from the
/// time the timeout is first stepped, and then cancels it. Each step
/// steps `step` first, so a step that is done in the same step as the
/// time comes ends with its output.
pub fn timeout<A>(duration: Duration, step: A) -> Timeout<A> {
    Timeout {
        step: Some(step),
        timer: sleep(duration),
    }
}

/// The step [`timeout`] makes.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Timeout<A> {
    step: Option<A>,
    timer: Sleep,
}

/// A [`timeout`]'s time came before its step was done.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub struct Elapsed;

impl std::fmt::Display for Elapsed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the time ran out")
    }
}

impl std::error::Error for Elapsed {}

impl<S, P, A: Step<S, P>> Step<S, P> for Timeout<A> {
    type Output = Result<A::Output, Elapsed>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let step = self
            .step
            .as_mut()
            .expect("a timeout is not stepped after it is done");
        if let Poll::Ready(output) = step.step(env) {
            self.step = None;
            return Poll::Ready(Ok(output));
        }
        if Step::<S, P>::step(&mut self.timer, env).is_ready() {
            if let Some(lost) = self.step.take() {
                lost.cancel(env);
            }
            return Poll::Ready(Err(Elapsed));
        }
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(step) = self.step {
            step.cancel(env);
        }
    }
}

impl<A: Rebase> Rebase for Timeout<A> {
    fn rebase(&mut self, now: Instant) {
        self.step.rebase(now);
        self.timer.rebase(now);
    }
}

/// Runs the body `body` makes of `state`, again and again: a body that
/// ends with [`ControlFlow::Continue`] hands the next state to `body` for
/// the next turn, which is stepped at once, and one that ends with
/// [`ControlFlow::Break`] ends the repeat with its value. A loop that
/// waits is written with this.
///
/// A body that never waits, and never breaks, never lets its step end:
/// that is a loop that does not halt, as it would be in any program.
pub fn repeat<St, B>(state: St, body: fn(St) -> B) -> Repeat<St, B> {
    Repeat {
        current: body(state),
        body,
    }
}

/// The step [`repeat`] makes.
pub struct Repeat<St, B> {
    /// The body of this turn.
    current: B,
    body: fn(St) -> B,
}

impl<S, P, St, B, T> Step<S, P> for Repeat<St, B>
where
    B: Step<S, P, Output = ControlFlow<T, St>>,
{
    type Output = T;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T> {
        // Bounded by the body: it ends when a turn waits or breaks.
        loop {
            match self.current.step(env) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(ControlFlow::Break(value)) => return Poll::Ready(value),
                Poll::Ready(ControlFlow::Continue(state)) => self.current = (self.body)(state),
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.current.cancel(env);
    }
}

impl<St, B: Rebase> Rebase for Repeat<St, B> {
    fn rebase(&mut self, now: Instant) {
        self.current.rebase(now);
    }
}

/// A function is code, which a fork copies as it is.
impl<St, B: Fork> Fork for Repeat<St, B> {
    fn fork(&self) -> Self {
        Repeat {
            current: self.current.fork(),
            body: self.body,
        }
    }
}

/// Writes a short script of steps as nested [`then`]s: each wait is a
/// step written after `<-`, and the ordinary statements between waits
/// run in the step in which the wait before them ends.
///
/// ```text
/// steps! {
///     [names kept across every wait]
///     <- step;                   // waits for a step whose output is ()
///     let pattern = <- step;     // waits, and binds its output
///     let pattern = value;       // an ordinary statement
///     expression;                // another
///     [a new list of names]      // what is kept from here on
///     last_step                  // the script's last step, and its output
/// }
/// ```
///
/// The script is one step, a [`Then`] of [`Then`]s, which is
/// [`Fork`] when its steps and its kept values are.
///
/// # What crosses a wait
///
/// The code after a wait runs in a plain function, which captures
/// nothing (see the [module](self)): the names in the brackets at the
/// head are carried across every wait, and so is what a wait binds, up to
/// the next wait. A name used after a wait that is neither kept nor bound
/// by that wait does not compile, and the error names it. To keep a value
/// a later wait needs, list it in a new bracket before that wait. A step
/// written after `<-` may use what it keeps, so long as it does not take
/// a kept value that is not `Copy`.
///
/// # Its limits
///
/// - A loop that waits goes through [`repeat`], whose body is a script
///   of its own: an ordinary `for` or `while` cannot hold a wait.
/// - A `return` or a `?` cannot cross a wait: written after one, it
///   returns from the function that runs that part of the script, which
///   does not compile. End the script with [`done`] of a value instead.
/// - Nothing is borrowed across a wait: kept values are moved.
/// - A `let` takes a pattern and a value, with no type written after
///   the pattern.
///
/// A value used after a wait that does not keep it does not compile:
///
/// ```compile_fail,E0308
/// use std::time::Duration;
/// use fictionet::steps;
/// use fictionet::world::{Done, Sleep, Then, done, sleep};
///
/// let late = 5u32;
/// let _script: Then<(), (), Sleep, (), Done<u32>> = steps! {
///     <- sleep(Duration::from_millis(1));
///     done(late)
/// };
/// ```
///
/// And a script that keeps a value that is not [`Fork`] does not fork:
///
/// ```compile_fail,E0277
/// use std::rc::Rc;
/// use std::time::Duration;
/// use fictionet::steps;
/// use fictionet::world::{Done, Sleep, Then, done, sleep};
/// use fictionet_buf::Fork;
///
/// fn forks<T: Fork>(_: &T) {}
///
/// let shared = Rc::new(5u32);
/// let script: Then<(), (), Sleep, (Rc<u32>,), Done<u32>> = steps! {
///     [shared]
///     <- sleep(Duration::from_millis(1));
///     done(*shared)
/// };
/// forks(&script);
/// ```
///
/// ```
/// use std::task::Poll;
/// use fictionet::world::{Done, Env, LinkEnd, Recv, SendPacket, Step, Then, World};
/// use fictionet::world::{done, recv, send};
/// use fictionet::{Packet, steps};
///
/// /// Reads two packets, then sends their first bytes back as one.
/// struct Sum(
///     Then<(), Sum, Recv, (LinkEnd,), Then<(), Sum, Recv, (LinkEnd, u8), Then<(), Sum, SendPacket, (), Done<()>>>>,
/// );
///
/// impl Step<(), Sum> for Sum {
///     type Output = ();
///     fn step(&mut self, env: &mut Env<'_, (), Sum>) -> Poll<()> {
///         self.0.step(env)
///     }
/// }
///
/// fn sum(end: LinkEnd) -> Sum {
///     Sum(steps! {
///         [end]
///         let first = <- recv(end);
///         let a = first.map_or(0, |packet| packet[0]);
///         [end, a]
///         let second = <- recv(end);
///         let b = second.map_or(0, |packet| packet[0]);
///         []
///         <- send(end, Packet::new([a + b]));
///         done(())
///     })
/// }
/// # let mut world: World<(), Sum> = World::new(());
/// # let (end, _peer) = world.link(None);
/// # let id = world.spawn(None, sum(end));
/// # world.give(end, id);
/// world.step(world.now()).unwrap();
/// assert_eq!(world.live(), 1, "it waits for its first packet");
/// ```
#[macro_export]
macro_rules! steps {
    ([$($keep:ident),*] <- $step:expr; $($rest:tt)+) => {
        $crate::world::then(
            $step,
            ($($keep,)*),
            |($($keep,)*), ()| $crate::steps!([$($keep),*] $($rest)+),
        )
    };
    ([$($keep:ident),*] let $bound:pat = <- $step:expr; $($rest:tt)+) => {
        $crate::world::then(
            $step,
            ($($keep,)*),
            |($($keep,)*), $bound| $crate::steps!([$($keep),*] $($rest)+),
        )
    };
    ([$($keep:ident),*] [$($new:ident),*] $($rest:tt)+) => {
        $crate::steps!([$($new),*] $($rest)+)
    };
    ([$($keep:ident),*] let $bound:pat = $value:expr; $($rest:tt)+) => {{
        let $bound = $value;
        $crate::steps!([$($keep),*] $($rest)+)
    }};
    ([$($keep:ident),*] $statement:expr; $($rest:tt)+) => {{
        $statement;
        $crate::steps!([$($keep),*] $($rest)+)
    }};
    // The last part of a script need not use every kept value.
    ([$($keep:ident),*] $last:expr) => {{
        $(let _ = &$keep;)*
        $last
    }};
    ($($script:tt)+) => {
        $crate::steps!([] $($script)+)
    };
}

#[cfg(test)]
mod tests;
