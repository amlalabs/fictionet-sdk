//! The [`Step`] trait: code that waits, without a future.

use std::task::Poll;

use super::{Env, Kind, Opaque};

/// A piece of a world's work that can wait: one move each time the world
/// steps it, with the world's state reached only through the [`Env`] it
/// is handed.
///
/// A step is a future with two differences. It takes `&mut self`, so
/// there is no `Pin`, and a step that holds no pointer into itself can be
/// copied mid-flight. And it is polled with an `Env` in place of a
/// `Context`, so it reaches the clock, the links, the budgets and the
/// entropy with no pointer of its own. A step that waits leaves the world
/// an id to wake it by; nothing stores a waker.
///
/// `K` is the [kind](Kind) of world the step runs in. A step that works
/// in any world, as the primitives [`sleep`](super::sleep),
/// [`recv`](super::recv) and [`send`](super::send) do, implements
/// `Step<K>` for every `K: Kind`. A step that spawns a part only an
/// opaque world can hold implements `Step<Opaque>` alone, and a forking
/// world then refuses it where it is added.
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
///   refused), room in its budget ([`Env::charge`] that was refused), a
///   reply from outside ([`Env::reply`] that found none), or
///   [`Env::again`]. A step that left nothing is stepped again only if
///   it is cancelled.
/// - A wake time is later than [`Env::now`]. [`Env::wake_at`] refuses
///   any other time with [`NotAfterNow`](super::NotAfterNow), and the step
///   passes that refusal up or takes it to mean the time has come.
/// - [`Env::again`] means "I did work and have more". A step that did
///   nothing does not call it. In debug builds the world checks this
///   after each step: a step that called `again` and in that same step
///   took no packet or reply, handed the world nothing (no packet sent,
///   no proc, event, ask, link, state or budget made, no link closed) and
///   took or gave back no charge fails an assertion that names its type.
/// - What a step waits for is declared afresh each time it returns
///   `Pending`. Whatever it declared the time before is forgotten when it
///   is stepped.
/// - [`cancel`](Step::cancel) gives back every charge the step holds.
///   The world calls it on a proc whose parent retires, and combinators
///   call it on the side that lost.
pub trait Step<K: Kind = Opaque> {
    /// What the step gives when it is done.
    type Output;

    /// Moves the step on as far as it can go now.
    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<Self::Output>;

    /// Ends the step before it is done, giving back what it holds. A step
    /// that holds no charge has nothing to do here.
    fn cancel(self, env: &mut Env<'_, K>)
    where
        Self: Sized,
    {
        let _ = env;
    }
}
