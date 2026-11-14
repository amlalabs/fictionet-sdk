//! [`ConnectionProc`]: one TCP connection as a proc of its own.

use std::convert::Infallible;
use std::marker::PhantomData;
use std::task::Poll;

use fictionet::world::{Env, Step};
use fictionet_buf::Fork;

/// One TCP connection as a proc of its own: its socket, and the stack `C`
/// above it, called in one chain, with its own budget node and timers.
/// It is the connection arm of the stdlib's [`Proc`](crate::stdlib::Proc).
///
/// What it holds is about a kilobyte, a socket alone being about 800
/// bytes, so it keeps it behind one `Box`, and the proc slot stays the
/// size of a pointer for this arm.
///
/// Today the TCP engine holds every connection of a machine, so no
/// connection is a proc yet and no value of this type is made: it holds
/// an [`Infallible`]. When each connection becomes its own proc, its
/// socket and stack go here in its place.
pub struct ConnectionProc<C> {
    unmade: Infallible,
    _stack: PhantomData<Box<C>>,
}

impl<C> Fork for ConnectionProc<C> {
    fn fork(&self) -> ConnectionProc<C> {
        match self.unmade {}
    }
}

impl<S, P, C> Step<S, P> for ConnectionProc<C> {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        match self.unmade {}
    }
}
