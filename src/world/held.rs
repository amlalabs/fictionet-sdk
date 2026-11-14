//! What a step holds: [`GiveBack`], for what a cancel must hand back, and
//! [`Rebase`], for the times and ids in it, read by a [`Basis`].
//!
//! Plain data holds no charge, no time and no id, so both do nothing for
//! it.
//! One list below says which types are plain data, for both traits. A
//! compound value gives back, or rebases, each of its parts.

use std::ops::ControlFlow;
use std::time::Duration;

use super::{
    AskId, AttachId, Basis, BudgetId, Charge, Charging, Closed, Elapsed, Env, LinkEnd, Misstep,
    NotAfterNow, ProcId, Selected,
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

/// A value whose times and ids can be read by a [`Basis`]: relative to
/// the world's clock, and to the values the ids name.
///
/// A checker that merges two states which differ only in when they are,
/// or in how their ids came about, as the explorer does, reads each state
/// through this: [`World::rebased`](super::World::rebased) reads a whole
/// world, and each type says where its times and ids are by handing each
/// to the basis.
pub trait Rebase {
    /// Hands every time and id in the value to `basis`.
    fn rebase(&mut self, basis: &mut Basis);
}

impl GiveBack for Charge {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        env.release(self);
    }
}

impl GiveBack for Instant {
    fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
}

impl Rebase for Instant {
    fn rebase(&mut self, basis: &mut Basis) {
        basis.time(self);
    }
}

/// A refused wake names two times.
impl GiveBack for NotAfterNow {
    fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
}

impl Rebase for NotAfterNow {
    fn rebase(&mut self, basis: &mut Basis) {
        basis.time(&mut self.at);
        basis.time(&mut self.now);
    }
}

/// A misstep may name the end, node or proc it was about.
impl Rebase for Misstep {
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Misstep::ForeignEnd(end) | Misstep::PostEndTaken(end) => basis.end(end),
            Misstep::NodeOutsideTree(node) | Misstep::RetiredCharged(node) => basis.budget(node),
            Misstep::CancelOutsideTree(proc) => basis.proc(proc),
            Misstep::AgainWithoutWork
            | Misstep::SpawnWhileCancelling
            | Misstep::ForeignCharge
            | Misstep::ArmingMaximum
            | Misstep::ArenaFull(_) => {}
        }
    }
}

/// Ids hold no charge, and are renumbered by the basis.
macro_rules! ids {
    ($($ty:ty => $method:ident),* $(,)?) => {
        $(
            impl GiveBack for $ty {
                fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
            }

            impl Rebase for $ty {
                fn rebase(&mut self, basis: &mut Basis) {
                    basis.$method(self);
                }
            }
        )*
    };
}

ids!(
    LinkEnd => end,
    ProcId => proc,
    BudgetId => budget,
    AskId => ask,
    AttachId => attachment,
);

/// Plain data: it holds no charge, no time and no id.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {
        $(
            impl GiveBack for $ty {
                fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
            }

            impl Rebase for $ty {
                fn rebase(&mut self, _: &mut Basis) {}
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
    Closed,
    Elapsed,
);

/// The core's steps that hold no time and no charge.
macro_rules! timeless {
    ($($ty:ty),*) => {
        $(impl Rebase for $ty {
            fn rebase(&mut self, _: &mut Basis) {}
        })*
    };
}

timeless!(Charging);

impl<T: GiveBack> GiveBack for Option<T> {
    fn give_back<S, P>(self, env: &mut Env<'_, S, P>) {
        if let Some(value) = self {
            value.give_back(env);
        }
    }
}

impl<T: Rebase> Rebase for Option<T> {
    fn rebase(&mut self, basis: &mut Basis) {
        if let Some(value) = self {
            value.rebase(basis);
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
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Ok(value) => value.rebase(basis),
            Err(error) => error.rebase(basis),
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
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            ControlFlow::Continue(value) => value.rebase(basis),
            ControlFlow::Break(value) => value.rebase(basis),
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
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Selected::First(value) => value.rebase(basis),
            Selected::Second(value) => value.rebase(basis),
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
    fn rebase(&mut self, basis: &mut Basis) {
        for value in self {
            value.rebase(basis);
        }
    }
}

/// The work of a stack that asks for none is never made.
impl Rebase for std::convert::Infallible {
    fn rebase(&mut self, _: &mut Basis) {
        match *self {}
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
    fn rebase(&mut self, basis: &mut Basis) {
        for value in self {
            value.rebase(basis);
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
                fn rebase(&mut self, basis: &mut Basis) {
                    let ($($name,)+) = self;
                    $($name.rebase(basis);)+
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
