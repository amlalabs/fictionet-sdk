//! [`ConnectionWake`]: how a connection proc's layers get the proc stepped
//! again, for a layer whose other side is async code.

use std::sync::Arc;

use fictionet::stdlib::network::Accepted;
use fictionet::world::Env;
use fictionet_buf::StackWake;

/// How the layers a [`ConnectionProc`](super::tcp::ConnectionProc) runs
/// get it stepped again when they are woken: what a layer's
/// [`Env::waker`](fictionet::stdlib::layer::Env::waker) wakes there. A
/// layer whose other side is async code, such as a tunnel or a connection
/// a task accepted, wakes it when that code reads or writes.
///
/// A world with no async code, as every world that forks, uses `()`: its
/// connections hold nothing for it, and a layer's waker wakes nothing. The
/// run uses its own, which keeps an ask of the proc that a waker answers.
/// The [`StackWake`] it names holds an atomic. It is the run's bridge to
/// async code, and it goes with that bridge once programs are procs.
pub trait ConnectionWake<S, P> {
    /// Waits for the next wake, in the step of the proc that holds it.
    fn arm(&mut self, env: &mut Env<'_, S, P>);

    /// What the layers' environment wakes
    /// ([`waking`](fictionet::stdlib::layer::Env::waking)), if anything.
    fn stack(&self) -> Option<&Arc<StackWake>>;

    /// Stops waiting, as the proc ends or is cancelled.
    fn forget(&mut self, env: &mut Env<'_, S, P>);

    /// The connection's handshake is done, and the machine that accepted
    /// it has queued `accepted` for the program listening on its port. A
    /// wake that holds what the program takes the connection through hands
    /// it to the listener now, under `accepted`'s proc, so that nothing is
    /// held for the program while the handshake is under way: a proc that
    /// ends before this drops what it held with it.
    fn established(&mut self, env: &mut Env<'_, S, P>, accepted: &Accepted);
}

/// Nothing wakes the proc: a world with no async code.
impl<S, P> ConnectionWake<S, P> for () {
    fn arm(&mut self, _: &mut Env<'_, S, P>) {}

    fn stack(&self) -> Option<&Arc<StackWake>> {
        None
    }

    fn forget(&mut self, _: &mut Env<'_, S, P>) {}

    fn established(&mut self, _: &mut Env<'_, S, P>, _: &Accepted) {}
}
