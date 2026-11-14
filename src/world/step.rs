//! The [`Step`] trait: code that waits, without a future.

use std::task::Poll;

use super::Env;

#[cfg(all(verus_keep_ghost, verus_world))]
use vstd::prelude::*;

/// A piece of a world's work that can wait: one move each time the world
/// steps it, with the world reached only through the [`Env`] it is
/// handed.
///
/// A step is a future with two differences. It takes `&mut self`, so
/// there is no `Pin`, and a step that holds no pointer into itself can be
/// copied mid-flight. And it is polled with an `Env` in place of a
/// `Context`, so it reaches the clock, the links, the budgets and the
/// world's state with no pointer of its own. A step that waits leaves the
/// world an id to wake it by; nothing stores a waker.
///
/// `S` is the state of the world the step runs in, and `P` the type of
/// that world's procs, which a step needs to spawn one. A step that works
/// in any world, as the primitives [`sleep`](super::sleep),
/// [`recv`](super::recv), [`send`](super::send) and
/// [`charge`](super::charge) do, implements `Step<S, P>` for every `S` and
/// `P`. A step that needs a part of the state names it as a bound on `S`.
///
/// # The contract
///
/// Every implementation keeps these rules, and the world checks what it
/// can of them:
///
/// - `step` returns `Ready` once, and is never called again after that.
/// - When `step` returns `Pending`, the step has left the `Env` at least
///   one thing to wait for: a wake time ([`Env::wake_at`]), a link
///   ([`Env::recv`] that found nothing, or [`Env::send`] that was
///   refused), room in a budget ([`Env::charge`] or [`Env::send`] that
///   was refused), the answer to an ask ([`Env::answered`] that found
///   none), or [`Env::again`]. A step that left nothing is stepped again
///   only if it is cancelled.
/// - A wake time is later than [`Env::now`]. [`Env::wake_at`] refuses
///   any other time with [`NotAfterNow`](super::NotAfterNow), and the step
///   passes that refusal up or takes it to mean the time has come.
/// - [`Env::again`] means "I did work and have more". A step that did
///   nothing does not call it. In debug builds the world checks this
///   after each step: a step that called `again` and in that same step
///   took no packet, queued none, made no proc, link, ask or budget node,
///   closed or handed on no end, and took or gave back no charge fails an
///   assertion that names its type. A call that changed nothing, such as
///   closing a closed end or sending into a closed link, is not work.
/// - What a step waits for is declared afresh each time it returns
///   `Pending`. Whatever it declared the time before is forgotten when it
///   is stepped.
/// - [`cancel`](Step::cancel) gives back every charge the step holds.
///   The world calls it on a proc whose parent retires, and combinators
///   call it on the side that lost.
#[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
pub trait Step<S, P> {
    /// What the step gives when it is done.
    type Output;

    /// Moves the step on as far as it can go now.
    ///
    /// For Verus this is a trusted contract, since Verus does not read the
    /// procs' steps: a step leaves the env holding the places it was made
    /// with, and its core keeping what every call on the core keeps.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(env).kept(),
        ensures final(env).kept(), final(env).landing() == old(env).landing(),
    ))]
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output>;

    /// Ends the step before it is done, giving back what it holds. A step
    /// that holds no charge has nothing to do here.
    ///
    /// For Verus it has the same trusted contract as [`step`](Step::step).
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(env).kept(),
        ensures final(env).kept(), final(env).landing() == old(env).landing(),
    ))]
    fn cancel(self, env: &mut Env<'_, S, P>)
    where
        Self: Sized,
    {
        let _ = env;
    }
}

/// A step that cannot exist, for a proc type with an arm a world leaves
/// out: no value of it is ever stepped.
impl<S, P> Step<S, P> for std::convert::Infallible {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        match *self {}
    }
}
