//! What a step holds: [`GiveBack`], for what a cancel must hand back, and
//! [`Rebase`], for the times in it, read relative to a clock.
//!
//! Plain data holds no charge and no time, so both do nothing for it.
//! One list below says which types are plain data, for both traits. A
//! compound value gives back, or rebases, each of its parts.

use std::ops::ControlFlow;
use std::time::Duration;

use super::{
    AskId, AttachId, BudgetId, Charge, Charging, Closed, Elapsed, Env, LinkEnd, NotAfterNow,
    ProcId, Recv, Selected, SendPacket,
};
use crate::Packet;
use crate::time::Instant;

/// A value a step may hold, which may hold a [`Charge`]: what a cancel
/// gives back with it.
///
/// A combinator that holds a value for later (the value of a
/// [`done`](super::done), a finished half of a [`join`](super::join), or
/// the value [`then`](super::then) and [`map`](super::map) carry across a
/// wait) gives it back with this when it is cancelled, so that it keeps
/// the rule that a cancel gives back every charge a step holds. A charge
/// gives itself back to its node; plain data has nothing to give back;
/// a compound value gives back each of its parts.
///
/// An author's own type that a combinator holds implements it: with
/// nothing to do if it holds no charge, and otherwise by giving back each
/// charge it holds.
pub trait GiveBack {
    /// Gives back every charge in the value.
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>);
}

/// A value whose times can be taken relative to a clock.
///
/// A checker that merges two states which differ only in when they are,
/// as the explorer does, reads each time in a state as the time since
/// now: [`World::rebased`](super::World::rebased) moves every time in a
/// world back by its clock, through this. A time already past is moved
/// to zero, since every time not after now means the same thing to a
/// step: it has come.
pub trait Rebase {
    /// Moves every time in the value back by `now`, to the time since
    /// `now`.
    fn rebase(&mut self, now: Instant);
}

impl GiveBack for Charge {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        env.release(self);
    }
}

impl Rebase for Charge {
    fn rebase(&mut self, _: Instant) {}
}

impl GiveBack for Instant {
    fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
}

impl Rebase for Instant {
    fn rebase(&mut self, now: Instant) {
        *self = Instant::from_since_start(self.since_start().saturating_sub(now.since_start()));
    }
}

/// Plain data: it holds no charge and no time.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {
        $(
            impl GiveBack for $ty {
                fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
            }

            impl Rebase for $ty {
                fn rebase(&mut self, _: Instant) {}
            }
        )*
    };
}

plain!(
    (),
    bool,
    char,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    String,
    Duration,
    Packet,
    LinkEnd,
    ProcId,
    BudgetId,
    AskId,
    AttachId,
    Closed,
    Elapsed,
    NotAfterNow,
);

/// The core's steps that hold no time and no charge.
macro_rules! timeless {
    ($($ty:ty),*) => {
        $(impl Rebase for $ty {
            fn rebase(&mut self, _: Instant) {}
        })*
    };
}

timeless!(Recv, SendPacket, Charging);

impl<T: GiveBack> GiveBack for Option<T> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        if let Some(value) = self {
            value.give_back(env);
        }
    }
}

impl<T: Rebase> Rebase for Option<T> {
    fn rebase(&mut self, now: Instant) {
        if let Some(value) = self {
            value.rebase(now);
        }
    }
}

impl<T: GiveBack, E: GiveBack> GiveBack for Result<T, E> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        match self {
            Ok(value) => value.give_back(env),
            Err(error) => error.give_back(env),
        }
    }
}

impl<T: Rebase, E: Rebase> Rebase for Result<T, E> {
    fn rebase(&mut self, now: Instant) {
        match self {
            Ok(value) => value.rebase(now),
            Err(error) => error.rebase(now),
        }
    }
}

impl<B: GiveBack, C: GiveBack> GiveBack for ControlFlow<B, C> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        match self {
            ControlFlow::Continue(value) => value.give_back(env),
            ControlFlow::Break(value) => value.give_back(env),
        }
    }
}

impl<B: Rebase, C: Rebase> Rebase for ControlFlow<B, C> {
    fn rebase(&mut self, now: Instant) {
        match self {
            ControlFlow::Continue(value) => value.rebase(now),
            ControlFlow::Break(value) => value.rebase(now),
        }
    }
}

impl<A: GiveBack, B: GiveBack> GiveBack for Selected<A, B> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        match self {
            Selected::First(value) => value.give_back(env),
            Selected::Second(value) => value.give_back(env),
        }
    }
}

impl<A: Rebase, B: Rebase> Rebase for Selected<A, B> {
    fn rebase(&mut self, now: Instant) {
        match self {
            Selected::First(value) => value.rebase(now),
            Selected::Second(value) => value.rebase(now),
        }
    }
}

impl<T: GiveBack> GiveBack for Vec<T> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        for value in self {
            value.give_back(env);
        }
    }
}

impl<T: Rebase> Rebase for Vec<T> {
    fn rebase(&mut self, now: Instant) {
        for value in self {
            value.rebase(now);
        }
    }
}

impl<T: GiveBack, const N: usize> GiveBack for [T; N] {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        for value in self {
            value.give_back(env);
        }
    }
}

impl<T: Rebase, const N: usize> Rebase for [T; N] {
    fn rebase(&mut self, now: Instant) {
        for value in self {
            value.rebase(now);
        }
    }
}

/// Tuples give back, and rebase, each of their parts.
macro_rules! tuples {
    ($(($($name:ident),+)),*) => {
        $(
            impl<$($name: GiveBack),+> GiveBack for ($($name,)+) {
                #[allow(non_snake_case, reason = "each part is named by its type")]
                fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
                    let ($($name,)+) = self;
                    $($name.give_back(env);)+
                }
            }

            impl<$($name: Rebase),+> Rebase for ($($name,)+) {
                #[allow(non_snake_case, reason = "each part is named by its type")]
                fn rebase(&mut self, now: Instant) {
                    let ($($name,)+) = self;
                    $($name.rebase(now);)+
                }
            }
        )*
    };
}

tuples!(
    (A),
    (A, B),
    (A, B, C),
    (A, B, C, D),
    (A, B, C, D, E),
    (A, B, C, D, E, F)
);
