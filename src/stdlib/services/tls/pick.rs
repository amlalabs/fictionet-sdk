//! A choice had at once or after a step: what certificate selection gives.

use std::convert::Infallible;
use std::marker::PhantomData;
use std::task::Poll;

use fictionet::world::{Env, Step};

/// A value had at once, or a step that gives it, for a choice that may
/// take time: the certificate for a handshake that waits for a check of
/// the real host, say. Only the handshake that asked waits for a step, up
/// to its deadline, while the world goes on.
///
/// `W` is the step's type. A choice always made at once leaves it as
/// [`AtOnce`]. A choice that picks among steps of different types at run
/// time passes a [`BoxedStep`].
pub enum Pick<T, W = AtOnce<T>> {
    /// The value, now.
    Now(T),
    /// A step that gives it.
    Step(W),
}

impl<T, W> Pick<T, W> {
    /// The same choice, with `f` applied to the value once it is had.
    pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Pick<U, Mapped<W, F>> {
        match self {
            Pick::Now(value) => Pick::Now(f(value)),
            Pick::Step(step) => Pick::Step(Mapped { step, f: Some(f) }),
        }
    }

    /// The same choice, with its step behind one type.
    pub fn boxed<S, P>(self) -> Pick<T, BoxedStep<S, P, T>>
    where
        W: Step<S, P, Output = T> + Send + 'static,
    {
        match self {
            Pick::Now(value) => Pick::Now(value),
            Pick::Step(step) => Pick::Step(BoxedStep(Box::new(step))),
        }
    }
}

/// The step type of a choice that is always made at once: no value of it
/// exists.
pub struct AtOnce<T>(Infallible, PhantomData<fn() -> T>);

impl<S, P, T> Step<S, P> for AtOnce<T> {
    type Output = T;

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<T> {
        match self.0 {}
    }
}

/// A step whose value goes through `f`: what [`Pick::map`] makes.
pub struct Mapped<W, F> {
    step: W,
    f: Option<F>,
}

impl<S, P, W: Step<S, P>, U, F: FnOnce(W::Output) -> U> Step<S, P> for Mapped<W, F> {
    type Output = U;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<U> {
        self.step.step(env).map(|value| {
            let f = self
                .f
                .take()
                .expect("a mapped step is not stepped after its value");
            f(value)
        })
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.step.cancel(env)
    }
}

/// A step of the world of `S` and `P` that gives a `T`, behind one type,
/// for a choice whose steps differ in type: what [`Pick::boxed`] makes.
pub struct BoxedStep<S, P, T>(Box<dyn Erased<S, P, T>>);

/// What [`BoxedStep`] needs of the step in it.
trait Erased<S, P, T>: Send {
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T>;
    fn cancel(self: Box<Self>, env: &mut Env<'_, S, P>);
}

impl<S, P, T, A: Step<S, P, Output = T> + Send> Erased<S, P, T> for A {
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T> {
        Step::step(self, env)
    }

    fn cancel(self: Box<Self>, env: &mut Env<'_, S, P>) {
        Step::cancel(*self, env)
    }
}

impl<S, P, T> Step<S, P> for BoxedStep<S, P, T> {
    type Output = T;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<T> {
        self.0.step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.0.cancel(env)
    }
}
