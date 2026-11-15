use crate::{SM, Source, Time};

/// One of two machines, constructed directly in the selected arm.
#[derive(Clone, Debug)]
pub enum Either<A, B> {
    A(A),
    B(B),
}

impl<T, A: SM<T>, B: SM<T>> SM<T> for Either<A, B> {
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        match self {
            Either::A(a) => a.step(now, inputs),
            Either::B(b) => b.step(now, inputs),
        }
    }
}

impl<T, A: Source<T>, B: Source<T>> Source<T> for Either<A, B> {
    fn next(&mut self) -> Option<T> {
        match self {
            Either::A(a) => a.next(),
            Either::B(b) => b.next(),
        }
    }
}
