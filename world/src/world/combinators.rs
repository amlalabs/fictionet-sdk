//! Combinators: steps made of other steps. [`steps!`](super::steps)
//! writes one from a script.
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
//! use fictionet_world::world::{Env, LinkEnd, Recv, SendPacket, Step, Then, World};
//! use fictionet_world::world::{recv, send, then};
//! use fictionet_world::Packet;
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
//! # Scripts
//!
//! For a step that waits for several things in turn,
//! [`steps!`](super::steps) writes the step from a script: one plain
//! enum, named by the script, with a variant for each wait that holds
//! the step waited on and the values kept across it. The macro works out
//! which values those are, from the names the script uses after each
//! wait. A wait is `<- step: Type;`, with the type of the step, which
//! the enum holds while it waits:
//!
//! ```
//! use fictionet_world::Packet;
//! use fictionet_world::world::{LinkEnd, Recv, SendPacket, World, recv, send, steps};
//! use fictionet_buf::Fork;
//!
//! steps! {
//!     /// Reads two packets, and sends back the sum of their first bytes.
//!     #[derive(Fork)]
//!     pub struct Sum: Step<(), Sum>(end: LinkEnd) -> () {
//!         let first = <- recv(end): Recv;
//!         let a: u8 = first.map_or(0, |packet| packet[0]);
//!         let second = <- recv(end): Recv;
//!         let b = second.map_or(0, |packet| packet[0]);
//!         <- send(end, Packet::new([a.wrapping_add(b)])): SendPacket;
//!     }
//! }
//!
//! // Across the first wait it keeps `end`, across the second `end` and
//! // `a`, and across the third nothing.
//! let mut world: World<(), Sum> = World::new(());
//! let (end, _peer) = world.link(None);
//! let sum = world.spawn(None, Sum::new(end));
//! world.give(end, sum);
//! world.step(world.now()).unwrap();
//! assert_eq!(world.live(), 1, "it waits for its first packet");
//! let _copy = world.fork();
//! ```
//!
//! A value kept across a wait needs a type the enum can name: one written
//! in its `let`, an input's, or, for what a wait binds, the step's
//! output. One that has none is refused, by name:
//!
//! ```compile_fail
//! use fictionet_world::world::{Sleep, sleep, steps};
//!
//! steps! {
//!     struct Late: Step<(), Late>() -> u32 {
//!         let late = 5u32;
//!         <- sleep(std::time::Duration::from_millis(1)): Sleep;
//!         late
//!     }
//! }
//! ```
//!
//! A wait is a statement of the script itself, not inside a branch or a
//! loop; a loop that waits goes through [`repeat`]:
//!
//! ```compile_fail
//! use fictionet_world::world::{Sleep, sleep, steps};
//!
//! steps! {
//!     struct Maybe: Step<(), Maybe>(nap: bool) -> () {
//!         if nap {
//!             <- sleep(std::time::Duration::from_millis(1)): Sleep;
//!         }
//!     }
//! }
//! ```
//!
//! And a script has no `return` and no `?`, since it runs inside a step:
//!
//! ```compile_fail
//! use fictionet_world::world::{LinkEnd, Recv, recv, steps};
//!
//! steps! {
//!     struct First: Step<(), First>(end: LinkEnd) -> u8 {
//!         let got = <- recv(end): Recv;
//!         got.ok()?[0]
//!     }
//! }
//! ```
//!
//! Generic scripts put their bounds after the output type. A completed
//! wait runs straight into the next one in the same call to `step`:
//!
//! ```
//! use fictionet_world::world::{Done, GiveBack, Step, done, steps};
//!
//! steps! {
//!     pub struct Twice<S, P, T>: Step<S, P>(value: T) -> T
//!     where T: GiveBack + std::ops::Add<Output = T> + Copy
//!     {
//!         let first = <- done(value): Done<T>;
//!         let second = <- done(first + first): Done<T>;
//!         second
//!     }
//! }
//! let _script = Twice::<(), (), u32>::new(3);
//! ```
//!
//! A kept value must be bound by itself. Destructuring is fine when its
//! bindings stay between waits:
//!
//! ```compile_fail
//! use fictionet_world::world::{Sleep, sleep, steps};
//! steps! {
//!     struct Pattern: Step<(), Pattern>() -> u32 {
//!         let (value, _): (u32, u32) = (1, 2);
//!         <- sleep(std::time::Duration::ZERO): Sleep;
//!         value
//!     }
//! }
//! ```
//!
//! Inputs and kept values are owned. Explicit reference types and
//! lifetime parameters are refused; Rust also checks types hidden in
//! aliases and outputs of steps:
//!
//! ```compile_fail
//! use fictionet_world::world::{Sleep, sleep, steps};
//! steps! {
//!     struct Borrow: Step<(), Borrow>() -> usize {
//!         let owned = String::from("hello");
//!         let borrowed: &str = &owned;
//!         <- sleep(std::time::Duration::ZERO): Sleep;
//!         borrowed.len()
//!     }
//! }
//! ```
//!
//! A script's last expression is its result. A `return` cannot leave
//! the generated step; closures and local functions can use their own
//! `return` and `?`:
//!
//! ```compile_fail
//! use fictionet_world::world::{Sleep, sleep, steps};
//! steps! {
//!     struct Early: Step<(), Early>() -> () {
//!         <- sleep(std::time::Duration::ZERO): Sleep;
//!         return;
//!     }
//! }
//! ```
//!
//! There are no `async` blocks in the script itself. A top-level `let`
//! needs an initializer and cannot have an `else`. `break` and `continue`
//! must target the script's own loops or labelled blocks. The macro does
//! not expand other macros: it conservatively treats their argument
//! names and format captures as uses. Bindings, control flow and uses
//! hidden inside another macro belong in a function or a separate step.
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

use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::ops::ControlFlow;
use std::task::Poll;
use std::time::Duration;

use fictionet_buf::{Audit, Fork, Held};

use super::{Basis, Env, GiveBack, Rebase, Sleep, Step, sleep};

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
    fn rebase(&mut self, basis: &mut Basis) {
        self.0.rebase(basis);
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
        let poll = self
            .second
            .as_mut()
            .expect("a then is not stepped after it is done")
            .step(env);
        if poll.is_ready() {
            // Done: a step after this finds no part to step, and panics.
            self.second = None;
        }
        poll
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
    fn rebase(&mut self, basis: &mut Basis) {
        self.first.rebase(basis);
        self.second.rebase(basis);
    }
}

/// Two thens are equal when their parts are and they call the same
/// function. A function is compared by its address, which may differ for
/// one function compiled into two places, so two equal thens may compare
/// unequal, and never the other way round.
impl<S, P, A, C, B> PartialEq for Then<S, P, A, C, B>
where
    A: Step<S, P> + PartialEq,
    C: PartialEq,
    B: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.first == other.first
            && std::ptr::fn_addr_eq(self.next, other.next)
            && self.second == other.second
    }
}

impl<S, P, A: Step<S, P> + Eq, C: Eq, B: Eq> Eq for Then<S, P, A, C, B> {}

impl<S, P, A: Step<S, P> + Hash, C: Hash, B: Hash> Hash for Then<S, P, A, C, B> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.first.hash(state);
        self.next.hash(state);
        self.second.hash(state);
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
        assert!(
            self.carry.is_some(),
            "a map is not stepped after it is done"
        );
        let Poll::Ready(output) = self.step.step(env) else {
            return Poll::Pending;
        };
        let carry = self.carry.take().expect("checked above");
        Poll::Ready((self.f)(carry, output))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.step.cancel(env);
        self.carry.give_back(env);
    }
}

impl<S, P, A: Step<S, P> + Rebase, C: Rebase, T> Rebase for Map<S, P, A, C, T> {
    fn rebase(&mut self, basis: &mut Basis) {
        self.step.rebase(basis);
        self.carry.rebase(basis);
    }
}

/// Compared as [`Then`] is: by its parts, and its function by address.
impl<S, P, A: Step<S, P> + PartialEq, C: PartialEq, T> PartialEq for Map<S, P, A, C, T> {
    fn eq(&self, other: &Self) -> bool {
        self.step == other.step
            && self.carry == other.carry
            && std::ptr::fn_addr_eq(self.f, other.f)
    }
}

impl<S, P, A: Step<S, P> + Eq, C: Eq, T> Eq for Map<S, P, A, C, T> {}

impl<S, P, A: Step<S, P> + Hash, C: Hash, T> Hash for Map<S, P, A, C, T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.step.hash(state);
        self.carry.hash(state);
        self.f.hash(state);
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
    fn rebase(&mut self, basis: &mut Basis) {
        self.first.rebase(basis);
        self.second.rebase(basis);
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
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Half::Running(step) => step.rebase(basis),
            Half::Done(output) => output.rebase(basis),
            Half::Taken => {}
        }
    }
}

impl<A: Rebase, B: Rebase, OA: Rebase, OB: Rebase> Rebase for Join<A, B, OA, OB> {
    fn rebase(&mut self, basis: &mut Basis) {
        self.first.rebase(basis);
        self.second.rebase(basis);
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
    fn rebase(&mut self, basis: &mut Basis) {
        self.step.rebase(basis);
        self.timer.rebase(basis);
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
    fn rebase(&mut self, basis: &mut Basis) {
        self.current.rebase(basis);
    }
}

/// Compared as [`Then`] is: by its body, and its function by address.
impl<St, B: PartialEq> PartialEq for Repeat<St, B> {
    fn eq(&self, other: &Self) -> bool {
        self.current == other.current && std::ptr::fn_addr_eq(self.body, other.body)
    }
}

impl<St, B: Eq> Eq for Repeat<St, B> {}

impl<St, B: Hash> Hash for Repeat<St, B> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.current.hash(state);
        self.body.hash(state);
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

// What each combinator holds of a budget is what its parts hold: the
// steps still running, the outputs kept for later, and the value carried
// across a wait. The functions they call are `fn` pointers, which capture
// nothing, so an audit sees all a combinator holds and marks nothing
// unseen.

impl<T: Audit> Audit for Done<T> {
    fn audit(&self, held: &mut Held) {
        self.0.audit(held);
    }
}

impl<S, P, A: Step<S, P> + Audit, C: Audit, B: Audit> Audit for Then<S, P, A, C, B> {
    fn audit(&self, held: &mut Held) {
        self.first.audit(held);
        self.second.audit(held);
    }
}

impl<S, P, A: Step<S, P> + Audit, C: Audit, T> Audit for Map<S, P, A, C, T> {
    fn audit(&self, held: &mut Held) {
        self.step.audit(held);
        self.carry.audit(held);
    }
}

impl<A: Audit, B: Audit> Audit for Select<A, B> {
    fn audit(&self, held: &mut Held) {
        self.first.audit(held);
        self.second.audit(held);
    }
}

impl<A: Audit, B: Audit> Audit for Selected<A, B> {
    fn audit(&self, held: &mut Held) {
        match self {
            Selected::First(output) => output.audit(held),
            Selected::Second(output) => output.audit(held),
        }
    }
}

impl<A: Audit, O: Audit> Audit for Half<A, O> {
    fn audit(&self, held: &mut Held) {
        match self {
            Half::Running(step) => step.audit(held),
            Half::Done(output) => output.audit(held),
            Half::Taken => {}
        }
    }
}

impl<A: Audit, B: Audit, OA: Audit, OB: Audit> Audit for Join<A, B, OA, OB> {
    fn audit(&self, held: &mut Held) {
        self.first.audit(held);
        self.second.audit(held);
    }
}

impl<A: Audit> Audit for Timeout<A> {
    fn audit(&self, held: &mut Held) {
        self.step.audit(held);
        self.timer.audit(held);
    }
}

impl Audit for Elapsed {
    fn audit(&self, _: &mut Held) {}
}

impl<St, B: Audit> Audit for Repeat<St, B> {
    fn audit(&self, held: &mut Held) {
        self.current.audit(held);
    }
}

#[cfg(test)]
mod tests;
