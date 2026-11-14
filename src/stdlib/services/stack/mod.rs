//! Runs [layer](fictionet::stdlib::layer) stacks over live connections and
//! UDP sockets: the one place a stack meets the runtime.
//!
//! A stack does the protocol with no I/O; a runner moves bytes, time and
//! work between it and the world, and nothing else. There is one runner for
//! byte streams and one for datagrams:
//!
//! - [`stream`](crate::run::stream) reads a [`Connection`](fictionet::stdlib::network::Connection) into a stack's [`ByteStream`] and
//!   writes what the stack gives back, with the write completions, the ends
//!   and the resets between them, until the stack is done. [`Opened`] is
//!   the same runner for a stack with a byte stream above it, such as TLS:
//!   it is a [`Connection`](fictionet::stdlib::network::Connection) that carries the stack's bytes from above.
//! - [`datagrams`](crate::run::datagrams) runs a stack over [`Datagrams`] on a [`DatagramSocket`](fictionet::stdlib::network::DatagramSocket),
//!   one conversation for the socket's whole life.
//!
//! Each is a step, [`StreamRunner`] and [`DatagramRunner`], which the
//! functions run in a region of their own ([`InRegion`](crate::InRegion)). Both drive the
//! stack with a [`Driver`]: the world's time, the world's entropy, and
//! timers when the stack names them. Both step the stack's
//! [`Work`](Layer::Work) in a [`Works`] table with their own `Env` and give
//! back what finished, and both hand the stack's
//! [reports](Layer::Report) to a function the caller gives. A
//! [`TaskWorks`](fictionet::TaskWorks) does the same work for a
//! [`Harness`](fictionet::stdlib::layer::Harness) called in a run's task.
//!
//! Two pieces join stacks to code written against a [`Connection`](fictionet::stdlib::network::Connection):
//! [`Tunnel`] is a layer that hands the rest of a byte stream to such code,
//! as what runs after a CONNECT does, and [`Boxed`] is any server stack
//! behind one type, for whatever picks one at run time.
//!
//! [`Host::tcp_stack`](fictionet::stdlib::world::net::Host::tcp_stack) and
//! [`Host::udp_stack`](fictionet::stdlib::world::net::Host::udp_stack)
//! attach applications directly to transport children. [`Session`] applies
//! stream lifetime and timeout policy to those applications.

macro_rules! stream_mutation {
    ($value:expr, $variant:ident) => {{
        #[cfg(feature = "explore")]
        {
            $value == Some($crate::stdlib::services::stack::StreamMutation::$variant)
        }
        #[cfg(not(feature = "explore"))]
        {
            false
        }
    }};
}

macro_rules! datagram_mutation {
    ($value:expr, $variant:ident) => {{
        #[cfg(feature = "explore")]
        {
            $value == Some($crate::stdlib::services::stack::DatagramMutation::$variant)
        }
        #[cfg(not(feature = "explore"))]
        {
            false
        }
    }};
}

mod boxed;
mod lifetime;
mod session;

pub use boxed::{BoxError, BoxResults, Boxed, ErasedWork, Erases};
pub(crate) use boxed::{Erased, Kept};
#[cfg(feature = "explore")]
#[cfg(feature = "explore")]
pub use session::{Session, SessionTimer, SessionWork};

use std::net::SocketAddr;
use std::panic::AssertUnwindSafe;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::Poll;
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Driver,
    DriverError, Layer, LayerWork, NotAfterNow, Top, Works,
};
use fictionet::stdlib::network::{ConnError, ConnInfo};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::{Env, Step};

use fictionet_buf::Audit;
use lifetime::{Expiry, Lifetime, Outstanding};

/// The limits [`stream`](crate::run::stream) keeps on a connection.
#[derive(Audit, Clone, Copy, Debug)]
pub struct StreamLimits {
    /// End the input of a connection on which no byte moves either way
    /// for this long, with nothing to write, no work running and no wait
    /// for memory: a byte read or written starts the time again.
    /// The stack hears [`StreamEvent::Ended`], as if the peer had
    /// ended its direction. Default 10 seconds. `None` waits forever.
    ///
    /// [`StreamEvent::Ended`]: fictionet::stdlib::layer::StreamEvent::Ended
    pub idle: Option<Duration>,
    /// Give up on a connection whose writes take no bytes for this long: a
    /// peer that stopped reading. Default 10 seconds. `None` waits forever.
    pub write_timeout: Option<Duration>,
}

impl Default for StreamLimits {
    fn default() -> StreamLimits {
        StreamLimits {
            idle: Some(Duration::from_secs(10)),
            write_timeout: Some(Duration::from_secs(10)),
        }
    }
}

/// How a stream run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamEnd {
    /// The stack ended its direction, every byte of it was written, and no
    /// work is left, and input ended or the stack declared itself terminal.
    Finished,
    /// The same, after the runner ended the input of an idle connection
    /// ([`StreamLimits::idle`]).
    Idle,
    /// The stack reset the connection. Whoever owns the socket resets it.
    Reset,
    /// Reading or writing failed: the peer reset the connection, or it
    /// stopped reading ([`ConnError::TimedOut`]). The stack heard
    /// [`StreamEvent::Reset`](fictionet::stdlib::layer::StreamEvent::Reset).
    ///
    /// [`ConnError::TimedOut`]: fictionet::stdlib::network::ConnError::TimedOut
    Conn(fictionet::stdlib::network::ConnError),
}

/// Why a runner stopped early.
#[derive(Debug)]
pub enum StackError<E> {
    /// The stack gave up on its connection with this error.
    Layer(E),
    /// A layer of the stack armed a timer for a time not later than now
    /// ([`Env::arm`](fictionet::stdlib::layer::Env::arm)), and the driver
    /// ended the stack ([`DriverError::Timer`]).
    Timer {
        /// The type name of the layer that armed it.
        layer: &'static str,
        /// The time it asked for, and the time of its call.
        refused: NotAfterNow,
    },
    /// A layer reported a change with nothing moved, and the driver ended
    /// the stack ([`DriverError::Unmoved`]).
    Unmoved {
        /// The type name of the stack, for the report.
        layer: &'static str,
    },
    /// The stack panicked while it ran ([`Guarded`]): it ends its own
    /// connection, and the note says which stack, for which connection,
    /// with the original payload.
    Panicked(Box<PanicNote>),
    /// The run's [region](fictionet::Cx#regions) was cancelled.
    Cancelled,
}

impl Audit for DatagramEnd {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl Audit for StreamEnd {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl<E> Audit for StackError<E> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        match self {
            Self::Layer(_) => held.unseen::<E>(),
            Self::Panicked(note) => note.audit(held),
            Self::Timer { .. } | Self::Unmoved { .. } | Self::Cancelled => {}
        }
    }
}

impl Audit for PanicNote {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.conn.audit(held);
        held.unseen::<dyn std::any::Any + Send>();
    }
}

impl<E: core::fmt::Display> core::fmt::Display for StackError<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            StackError::Layer(e) => e.fmt(f),
            StackError::Timer { layer, refused } => write!(f, "{layer} armed {refused}"),
            StackError::Unmoved { layer } => {
                write!(f, "{layer} reported a change with nothing moved")
            }
            StackError::Panicked(note) => note.fmt(f),
            StackError::Cancelled => f.write_str("cancelled"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for StackError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            StackError::Layer(e) => Some(e),
            StackError::Timer { .. } | StackError::Unmoved { .. } | StackError::Panicked(_) => None,
            StackError::Cancelled => Some(&Cancelled),
        }
    }
}

impl<E> From<DriverError<E>> for StackError<E> {
    fn from(error: DriverError<E>) -> StackError<E> {
        match error {
            DriverError::Layer(e) => StackError::Layer(e),
            DriverError::Timer { layer, refused } => StackError::Timer { layer, refused },
            DriverError::Unmoved { layer } => StackError::Unmoved { layer },
        }
    }
}

/// A panic of a stack while its runner ran ([`Guarded`]), with what the
/// runner knows of it: the runner ends with it as
/// [`StackError::Panicked`].
pub struct PanicNote {
    /// The type of the stack that was running.
    pub service: &'static str,
    /// The connection or datagram socket served by the stack.
    pub conn: ConnInfo,
    /// The original panic payload. It is behind a lock so that the note,
    /// and the [`StackError`] that carries it, can be shared between
    /// threads as any error can: a payload is only `Send`.
    pub payload: Mutex<Box<dyn std::any::Any + Send>>,
}

impl std::fmt::Display for PanicNote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the panic came from {}", self.service)?;
        let c = &self.conn;
        if let Some(id) = c.id {
            write!(f, ", serving connection {id}")?;
        }
        if let Some(peer) = c.peer {
            write!(f, " from {peer}")?;
        }
        if let Some(local) = c.local {
            write!(f, " to {local} ({})", c.transport.as_str())?;
        }
        Ok(())
    }
}

impl std::fmt::Debug for PanicNote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "PanicNote({self})")
    }
}

/// A step that turns a panic of the step it guards into an error: a
/// [`PanicNote`] with the type of the stack that was running, the
/// connection or socket it served, and the original payload.
///
/// Once the guarded step has panicked it is not stepped again: it is
/// cancelled, so that it gives back what it holds, and a panic while it is
/// cancelled is dropped. A stack that panics then ends its own connection,
/// as one that gives up does, and the run goes on.
#[derive(Audit)]
pub struct Guarded<T> {
    step: Option<T>,
    service: &'static str,
    conn: ConnInfo,
}

impl<T> Guarded<T> {
    /// Guards `step`, which runs a stack of type `service` for `conn`.
    pub fn new(service: &'static str, conn: ConnInfo, step: T) -> Guarded<T> {
        Guarded {
            step: Some(step),
            service,
            conn,
        }
    }
}

impl<S, P, T: Step<S, P>> Step<S, P> for Guarded<T> {
    type Output = Result<T::Output, PanicNote>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let step = self
            .step
            .as_mut()
            .expect("a guarded step is not stepped after it is done");
        let payload = match std::panic::catch_unwind(AssertUnwindSafe(|| step.step(env))) {
            Ok(polled) => return polled.map(Ok),
            Err(payload) => payload,
        };
        if let Some(step) = self.step.take() {
            let _ = std::panic::catch_unwind(AssertUnwindSafe(|| step.cancel(env)));
        }
        Poll::Ready(Err(PanicNote {
            service: self.service,
            conn: self.conn.clone(),
            payload: Mutex::new(payload),
        }))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(step) = self.step {
            step.cancel(env);
        }
    }
}

/// A datagram stack's observation, or an input dropped by its runner.
#[derive(Debug, PartialEq, Eq)]
pub enum DatagramReport<R> {
    /// A report emitted by the application stack.
    Layer(R),
    /// The budget could not retain this datagram's backing allocation.
    Dropped {
        /// The sender whose datagram was dropped.
        from: SocketAddr,
        /// Payload bytes dropped, including zero for an empty datagram.
        bytes: usize,
    },
}

/// When a datagram run gives up on its socket. Every run has one: the
/// caller chooses it, as a stream's caller chooses its [`StreamLimits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DatagramLimits {
    /// End the run once nothing moves for this long: no datagram comes in
    /// or goes out, and nothing is under way but a wait for memory. A
    /// charge that never fits then ends with this limit, as an idle stream
    /// does. The run ends at once, with [`DatagramEnd::Idle`], whatever the
    /// stack still waits to send.
    pub idle: Duration,
}

/// How a datagram run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DatagramEnd {
    /// The stack ended the conversation, or the socket closed and the
    /// stack sent everything it still had.
    Finished,
    /// The idle limit ran out ([`DatagramLimits::idle`]).
    Idle,
}


#[cfg(kani)]
#[path = "../../../../verification/layer-runtime/kani/admission.rs"]
mod proofs;
