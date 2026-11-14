//! Runs [layer](fictionet::stdlib::layer) stacks over live connections and
//! UDP sockets: the one place a stack meets the runtime.
//!
//! A stack does the protocol with no I/O; a runner moves bytes, time and
//! work between it and the world, and nothing else. There is one runner for
//! byte streams and one for datagrams:
//!
//! - [`stream`] reads a [`Connection`](fictionet::stdlib::network::Connection) into a stack's [`ByteStream`] and
//!   writes what the stack gives back, with the write completions, the ends
//!   and the resets between them, until the stack is done. [`Opened`] is
//!   the same runner for a stack with a byte stream above it, such as TLS:
//!   it is a [`Connection`](fictionet::stdlib::network::Connection) that carries the stack's bytes from above.
//! - [`datagrams`] runs a stack over [`Datagrams`] on a [`DatagramSocket`](fictionet::stdlib::network::DatagramSocket),
//!   one conversation for the socket's whole life.
//!
//! Both drive the stack with a [`Driver`]: the world's time, the world's
//! entropy, and timers when the stack names them. Both poll the stack's
//! [`Work`](Layer::Work) as a [`Job`] and give back what finished, and both
//! hand the stack's [reports](Layer::Report) to a function the caller
//! gives. [`Polling`] does the same work for a
//! [`Harness`](fictionet::stdlib::layer::Harness), with or without a world.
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
mod job;
mod lifetime;
mod live;
mod open;
mod session;
mod tunnel;

pub use boxed::{BoxError, Boxed, BoxedWork, Erases};
pub use job::{Job, Polling};
#[cfg(feature = "explore")]
pub use live::{StreamProbe, StreamSnapshot};
pub use open::Opened;
#[cfg(feature = "explore")]
pub use open::{OpenedSnapshot, WriteMutation};
pub use session::{Session, SessionTimer, SessionWork};
pub use tunnel::{Takeover, Tunnel};

use std::future::{Future, poll_fn};
use std::net::SocketAddr;
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::Poll;
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Driver,
    DriverError, Layer, NotAfterNow, Top,
};
use fictionet::stdlib::network::{ConnError, ConnInfo, Transport};
use fictionet::sync::Mutex;
use fictionet::{Cancelled, Cx, RecvError, RunConnection, RunDatagramSocket};

#[cfg(feature = "explore")]
use fictionet::time::Instant;
use fictionet_buf::Audit;
pub(crate) use job::Jobs;
use lifetime::{Expiry, Lifetime, Outstanding};
pub(crate) use live::Halt;
use live::Live;

/// How many rounds a runner makes before it lets the rest of the world
/// run.
const FAIR: u32 = 64;

/// One deliberately broken stream rule, available only to explorations.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamMutation {
    /// Reads the connection again while the stack still holds input.
    ReadWhileHeld,
    /// Keeps flushed bytes after reporting them, so they are reported again.
    KeepReported,
    /// Drops the part of an input the stack did not take.
    DropPartial,
    /// Keeps the write limit counting after bytes went out.
    KeepWriteClock,
    /// Keeps the idle limit counting after the stack took input.
    KeepIdleOnRead,
    /// Keeps the idle limit counting after bytes went out.
    KeepIdleOnWrite,
    /// Keeps the idle limit counting while the stream has work under way.
    KeepIdleWhileBusy,
    /// Does not offer the stack a reset when the connection breaks.
    OmitReset,
}

/// One deliberately broken datagram rule, available only to explorations.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DatagramMutation {
    /// Returns, with no reason, when the budget refuses a datagram.
    EndOnRefusal,
    /// Sends what the stack hands down after its close.
    SendAfterEnd,
    /// Receives another datagram while the stack still holds one.
    ReceiveWhileHeld,
    /// Never ends the run once the socket closed.
    KeepClosed,
    /// Drops what the stack sends instead of sending it.
    DropSend,
    /// Ends on a closed socket while the stack still owes work.
    EndBeforeSettled,
    /// Waits without the stack's timer deadline.
    IgnoreDeadline,
    /// Keeps the idle limit counting after a datagram came in.
    KeepIdleOnReceive,
}

/// The limits [`stream`] keeps on a connection.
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
    /// The run's [region](fictionet::Cx#regions) was cancelled.
    Cancelled,
}

impl<E: core::fmt::Display> core::fmt::Display for StackError<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            StackError::Layer(e) => e.fmt(f),
            StackError::Timer { layer, refused } => write!(f, "{layer} armed {refused}"),
            StackError::Unmoved { layer } => {
                write!(f, "{layer} reported a change with nothing moved")
            }
            StackError::Cancelled => f.write_str("cancelled"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for StackError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            StackError::Layer(e) => Some(e),
            StackError::Timer { .. } | StackError::Unmoved { .. } => None,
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

impl<E> From<Cancelled> for StackError<E> {
    fn from(_: Cancelled) -> StackError<E> {
        StackError::Cancelled
    }
}

/// Context attached to a panic while a stack runner is polled.
/// The runner resumes unwinding with this value and the original payload.
/// An integrator that catches the panic can inspect or log it at the edge.
pub struct PanicNote {
    /// The type of the stack that was running.
    pub service: &'static str,
    /// The connection or datagram socket served by the stack.
    pub conn: ConnInfo,
    /// The original panic payload, preserved for the caller.
    pub payload: Box<dyn std::any::Any + Send>,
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

async fn note_panics<F: Future>(service: &'static str, conn: &ConnInfo, future: F) -> F::Output {
    let mut future = pin!(future);
    poll_fn(|cx| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| future.as_mut().poll(cx)))
            .unwrap_or_else(|payload| {
                std::panic::resume_unwind(Box::new(PanicNote {
                    service,
                    conn: conn.clone(),
                    payload,
                }))
            })
    })
    .await
}

/// Counts one open connection of a listener until dropped, so a listener
/// can refuse connections past its cap. A port server keeps it with the
/// accepted socket ([`TcpConnection::hold_until_gone`]), so a connection
/// counts until its socket is gone, not only while its stack runs.
///
/// [`TcpConnection::hold_until_gone`]: fictionet::stdlib::network::tcp::TcpConnection::hold_until_gone
pub struct Counted(Arc<AtomicUsize>);

impl Counted {
    /// Counts one more in `open`, unless it already counts `max`.
    pub fn enter(open: &Arc<AtomicUsize>, max: usize) -> Option<Counted> {
        open.try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
            (n < max).then_some(n + 1)
        })
        .ok()?;
        Some(Counted(open.clone()))
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Runs `stack` over `conn` until the stack is done with it, charging
/// what it holds to `budget` and handing its reports to `report`.
///
/// The runner reads only while the stack has taken everything it read
/// before, so a stack that stops taking input stops the peer, and it
/// writes only what the connection takes, reporting each byte once as
/// [`StreamEvent::Written`](fictionet::stdlib::layer::StreamEvent::Written)
/// when the connection has flushed it.
/// Due timers go off before more input is offered. The stack's work runs
/// with the world's context in a [region](fictionet::Cx#regions) of its
/// own: what it spawns is cancelled when the run ends. A task of the work
/// that fails ends that work and cancels the run, never the caller's
/// region. When `budget` refuses the stack a charge, the read buffer and
/// the table of work included, the stack tries again once memory frees:
/// the release wakes the run. A wait for memory with nothing else under
/// way is idle, so a charge that never fits ends with the idle limit.
///
/// It returns once the stack has ended its direction with every byte
/// written and no work left, and input has ended or the stack declares
/// itself terminal, or when the connection fails, the stack
/// resets it or gives up on it, or `limits` give up on it. A cancel of the
/// run's region wins over any of these but the stack giving up
/// ([`StackError::Cancelled`]). A panic while polling the runner resumes
/// unwinding with the stack type, `info` and its original payload in a
/// [`PanicNote`]. Dropping the run drops the stack and its work.
pub async fn stream<L, C>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: StreamLimits,
    report: impl FnMut(L::Report) + Send,
) -> Result<StreamEnd, StackError<L::Error>>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    C: RunConnection,
{
    run_stream(
        fcx,
        conn,
        info,
        stack,
        budget,
        limits,
        report,
        #[cfg(feature = "explore")]
        (None, None),
    )
    .await
}

/// Runs [`stream`] for an exploration: it leaves the runner's state in the
/// probe after each poll and, with a mutation, breaks that one rule.
#[cfg(feature = "explore")]
pub async fn stream_explored<L, C>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: (StreamLimits, Option<StreamMutation>, StreamProbe),
    report: impl FnMut(L::Report) + Send,
) -> Result<StreamEnd, StackError<L::Error>>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    C: RunConnection,
{
    run_stream(
        fcx,
        conn,
        info,
        stack,
        budget,
        limits.0,
        report,
        (limits.1, Some(limits.2)),
    )
    .await
}

#[allow(clippy::too_many_arguments)]
async fn run_stream<L, C>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: StreamLimits,
    mut report: impl FnMut(L::Report) + Send,
    #[cfg(feature = "explore")] explored: (Option<StreamMutation>, Option<StreamProbe>),
) -> Result<StreamEnd, StackError<L::Error>>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    C: RunConnection,
{
    let running = in_region(fcx, move |fcx| async move {
        let mut live = Live::new(&fcx, conn, stack, budget, limits);
        #[cfg(feature = "explore")]
        live.mutate(explored.0);
        let mut cancelled = pin!(fcx.cancelled());
        poll_fn(|cx| {
            if cancelled.as_mut().poll(cx).is_ready() {
                return Poll::Ready(Err(StackError::Cancelled));
            }
            let above = &mut |event| match event {};
            let polled = live.poll(&fcx, cx, above, &mut report);
            #[cfg(feature = "explore")]
            if let Some(probe) = &explored.1 {
                live.observe(probe);
            }
            // A cancel that landed while the stack ran, as a read or the
            // stack's work did something, wins over how the stack ended.
            if fcx.is_cancelled()
                && !matches!(
                    polled,
                    Poll::Ready(Err(StackError::Layer(_) | StackError::Timer { .. }))
                )
            {
                return Poll::Ready(Err(StackError::Cancelled));
            }
            let failed = match polled {
                Poll::Ready(Ok(Halt::End(end))) => return Poll::Ready(Ok(end)),
                Poll::Ready(Ok(Halt::Conn(e))) => e,
                Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                Poll::Pending => match live.finished() {
                    Some(end) => return Poll::Ready(Ok(end)),
                    // A peer that reset the connection while nothing was
                    // read or written.
                    None if fcx
                        .poll_with(cx, |env| live.conn().poll_gone(env))
                        .is_ready() =>
                    {
                        ConnError::Reset
                    }
                    None => return Poll::Pending,
                },
            };
            Poll::Ready(live.broken(failed, above, &mut report))
        })
        .await
    });
    note_panics(std::any::type_name::<L>(), info, running).await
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

/// The datagram runner's own state as it left it before its last wait,
/// read for explorations. Its instant is microseconds from the time the
/// snapshot is read, negative for one in the past. The rest of what the
/// runner holds follows from its socket and its stack, so this is only
/// the clock it keeps.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DatagramSnapshot {
    /// When the idle limit started counting.
    idle_from: Option<i64>,
}

/// Where the datagram runner leaves a [`DatagramSnapshot`] before each
/// wait.
#[cfg(feature = "explore")]
#[derive(Clone, Default)]
pub struct DatagramProbe(Arc<std::sync::Mutex<Option<DatagramSnapshot>>>);

#[cfg(feature = "explore")]
impl DatagramProbe {
    /// The last snapshot, with its instant taken from `now`; `None` before
    /// the runner first waits. An idle clock that started more than
    /// `horizon` ago reads as `horizon` ago. The runner only asks whether
    /// its limit has run out, so with a limit no longer than `horizon` the
    /// two behave the same.
    pub fn snapshot(&self, now: Instant, horizon: Duration) -> Option<DatagramSnapshot> {
        let mut snapshot = self.0.lock().expect("datagram snapshot lock").clone()?;
        let now = live::micros(now);
        let horizon = i64::try_from(horizon.as_micros()).expect("a short horizon");
        if let Some(at) = &mut snapshot.idle_from {
            *at = (*at - now).max(-horizon);
        }
        Some(snapshot)
    }

    /// Leaves the runner's clock, as `lifetime` holds it.
    fn leave(&self, lifetime: &Lifetime) {
        let (idle_from, _) = lifetime.clocks();
        *self.0.lock().expect("datagram snapshot lock") = Some(DatagramSnapshot {
            idle_from: idle_from.map(live::micros),
        });
    }
}

/// What an exploration changes in a datagram run: one rule broken, a fresh
/// stack for each datagram received, and where the runner leaves its state.
#[cfg(feature = "explore")]
struct DatagramExploration<L> {
    mutation: Option<DatagramMutation>,
    recreate: Option<fn(&L) -> L>,
    probe: Option<DatagramProbe>,
}

#[cfg(feature = "explore")]
impl<L> DatagramExploration<L> {
    /// Nothing changed and nothing left behind, as in production.
    fn none() -> DatagramExploration<L> {
        DatagramExploration {
            mutation: None,
            recreate: None,
            probe: None,
        }
    }
}

/// Runs `stack` over every datagram of `socket`, which is bound at
/// `local`, until the socket closes or the stack ends it, handing its
/// reports to `report`, charging retained input and layer state to `budget`.
/// The socket owns its receive allocation until it returns; that transport
/// storage is outside this budget. Before retaining a returned datagram the
/// runner charges its full capacity, or drops that datagram and emits
/// [`DatagramReport::Dropped`]. The conversation continues for every peer.
///
/// The stack is one conversation for the socket's whole life: it keeps
/// whatever state it likes between datagrams, and its timers run between
/// them. Each datagram comes up whole with its sender's address, and each
/// one the stack sends goes to the address it names, at once. A datagram
/// the stack has not taken holds up the next receive, so the socket queues
/// them. When the socket closes the stack hears [`DatagramEvent::Ended`]
/// and sends what it still has. The stack's work runs, and a refused
/// charge is tried again, as in [`stream`]. `limits` may end a run that
/// nothing moves, a wait for memory included. A panic while polling the runner resumes
/// unwinding with the stack type, socket identity and original payload
/// in a [`PanicNote`].
pub async fn datagrams<L, D>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    report: impl FnMut(DatagramReport<L::Report>) + Send,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    D: RunDatagramSocket,
{
    datagrams_inner(
        fcx,
        socket,
        local,
        stack,
        budget,
        limits,
        report,
        #[cfg(feature = "explore")]
        DatagramExploration::none(),
    )
    .await
}

/// Runs [`datagrams`] for an exploration: it leaves the runner's state in
/// the probe before each wait and, with a mutation, breaks that one rule.
#[cfg(feature = "explore")]
pub async fn datagrams_explored<L, D>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: (DatagramLimits, Option<DatagramMutation>, DatagramProbe),
    report: impl FnMut(DatagramReport<L::Report>) + Send,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    D: RunDatagramSocket,
{
    let (limits, mutation, probe) = limits;
    datagrams_inner(
        fcx,
        socket,
        local,
        stack,
        budget,
        limits,
        report,
        DatagramExploration {
            mutation,
            recreate: None,
            probe: Some(probe),
        },
    )
    .await
}

/// Deliberately starts a fresh conversation for each received datagram,
/// leaving the runner's state in the probe before each wait.
#[cfg(feature = "explore")]
pub async fn datagrams_recreated<L, D>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: (L, fn(&L) -> L),
    budget: Budget,
    limits: (DatagramLimits, DatagramProbe),
    report: impl FnMut(DatagramReport<L::Report>) + Send,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    D: RunDatagramSocket,
{
    let (stack, recreate) = stack;
    let (limits, probe) = limits;
    datagrams_inner(
        fcx,
        socket,
        local,
        stack,
        budget,
        limits,
        report,
        DatagramExploration {
            mutation: None,
            recreate: Some(recreate),
            probe: Some(probe),
        },
    )
    .await
}

#[allow(clippy::too_many_arguments)]
async fn datagrams_inner<L, D>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    mut report: impl FnMut(DatagramReport<L::Report>) + Send,
    #[cfg(feature = "explore")] explored: DatagramExploration<L>,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    D: RunDatagramSocket,
{
    let info = ConnInfo {
        local: Some(local),
        transport: Transport::Udp,
        ..ConnInfo::default()
    };
    let running = in_region(fcx, move |fcx| async move {
        run_datagrams(
            &fcx,
            socket,
            stack,
            budget,
            limits,
            &mut report,
            #[cfg(feature = "explore")]
            explored,
        )
        .await
    });
    note_panics(std::any::type_name::<L>(), &info, running).await
}

async fn run_datagrams<L, D>(
    fcx: &Cx,
    mut socket: D,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    report: &mut (impl FnMut(DatagramReport<L::Report>) + Send),
    #[cfg(feature = "explore")] explored: DatagramExploration<L>,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: Job<Done = L::Done>,
    D: RunDatagramSocket,
{
    #[cfg(feature = "explore")]
    let DatagramExploration {
        mutation,
        recreate,
        probe,
    } = explored;
    // The runner's state, left for an exploration before each wait: it
    // changes only while the runner runs, so the last one left is its state.
    #[cfg(feature = "explore")]
    let leave = |lifetime: &Lifetime| {
        if let Some(probe) = &probe {
            probe.leave(lifetime);
        }
    };
    let mut driver = Driver::new(stack, std::sync::Arc::new(fcx.clone()), budget, fcx.now());
    let mut jobs = Jobs::new(driver.budget());
    let mut input: Option<DatagramEvent<SocketAddr>> = None;
    let mut completion = None;
    let mut socket_closed = false;
    let mut rounds = 0u32;
    // The stream runner's clocks, with only the idle limit.
    let mut lifetime = Lifetime::new(StreamLimits {
        idle: Some(limits.idle),
        write_timeout: None,
    });
    loop {
        driver.set_now(fcx.now());
        if driver.layer().is_terminal() {
            jobs.close_completed();
        }
        // Poll work even while a productive layer keeps the runner busy.
        poll_fn(|cx| {
            Poll::Ready(jobs.poll(Some(fcx), cx, |done| {
                driver.complete(done).map_err(StackError::Layer)
            }))
        })
        .await?;
        let mut ended = false;
        let mut settled = false;
        let mut refusals = driver.refusals();
        // The stack handed the input back because a charge it made for it
        // was refused: the input waits for memory.
        let mut input_waits_for_memory = false;
        for _ in 0..FAIR {
            // As in the stream runner: a charge refused in the round that
            // settles is tried again when memory frees.
            refusals = driver.refusals();
            let mut moved = false;
            moved |= jobs.take(&mut driver);
            if let Some(event) = completion.take() {
                match driver.deliver(event).map_err(StackError::Layer)? {
                    Admit::Taken | Admit::Closed(_) => moved = true,
                    Admit::Partial(rest) | Admit::Blocked(rest) => completion = Some(rest),
                }
            }
            if let Some(event) = input.take() {
                let offered = driver.refusals();
                match driver.deliver(event).map_err(StackError::Layer)? {
                    Admit::Taken | Admit::Closed(_) => moved = true,
                    Admit::Partial(rest) | Admit::Blocked(rest) => {
                        input_waits_for_memory = driver.budget().refused_since(offered);
                        input = Some(rest);
                    }
                }
            }
            moved |= driver.run()?;
            let sent = driver.send_below(|command| match command {
                _ if ended && !datagram_mutation!(mutation, SendAfterEnd) => Admit::Closed(command),
                _ if completion.is_some() => Admit::Blocked(command),
                DatagramCommand::Send(datagram) => {
                    let tracked = datagram.wants_completion();
                    let (payload, to) = datagram.into_parts();
                    if !datagram_mutation!(mutation, DropSend) {
                        fcx.with_env(|env| socket.send_to(env, &payload, to));
                    }
                    if tracked {
                        completion = Some(DatagramEvent::Sent(1));
                    }
                    lifetime.wrote();
                    Admit::Taken
                }
                DatagramCommand::End => {
                    ended = true;
                    Admit::Taken
                }
            });
            driver
                .observations()
                .drain()
                .for_each(|event| report(DatagramReport::Layer(event)));
            moved |= sent;
            if !moved {
                settled = true;
                break;
            }
        }
        // A closed socket still gets what the stack has left, so only a
        // settled stack is done with it, and one that waits for memory to
        // send what it has is not settled.
        let waits_for_memory = driver.budget().refused_since(refusals);
        if ended
            || ((settled || datagram_mutation!(mutation, EndBeforeSettled))
                && !waits_for_memory
                && socket_closed
                && !datagram_mutation!(mutation, KeepClosed)
                && input.is_none()
                && completion.is_none()
                && jobs.is_empty())
        {
            jobs.close_completed();
            // As the stream runner does, a cancel that landed meanwhile wins.
            if fcx.is_cancelled() {
                return Err(StackError::Cancelled);
            }
            return Ok(DatagramEnd::Finished);
        }
        if !settled {
            rounds = 0;
            #[cfg(feature = "explore")]
            leave(&lifetime);
            fcx.yield_now().await?;
            continue;
        }
        // The idle limit, as of now. A wait for memory with nothing else
        // under way is idle, input the stack handed back for memory
        // included, so a charge that never fits ends with the limit.
        let now = fcx.now();
        lifetime.settle(
            now,
            Outstanding {
                output: false,
                input: (input.is_some() && !input_waits_for_memory) || completion.is_some(),
                work: !jobs.is_empty(),
            },
        );
        if lifetime.due(now) == Some(Expiry::Idle) {
            jobs.close_completed();
            return Ok(DatagramEnd::Idle);
        }
        // Memory freed after a refusal marks the stack woken, which ends
        // the wait below.
        driver.wake_when_freed(refusals);

        let deadline = if datagram_mutation!(mutation, IgnoreDeadline) {
            None
        } else {
            [driver.deadline(), lifetime.deadline().map(|(at, _)| at)]
                .into_iter()
                .flatten()
                .min()
        };
        #[cfg(feature = "explore")]
        leave(&lifetime);
        let got = {
            let receive = (input.is_none() || datagram_mutation!(mutation, ReceiveWhileHeld))
                && !socket_closed;
            let mut sleep = pin!(deadline.map(|t| fcx.sleep_until(t)));
            let mut cancelled = pin!(fcx.cancelled());
            poll_fn(|cx| {
                if cancelled.as_mut().poll(cx).is_ready() {
                    return Poll::Ready(Err(StackError::Cancelled));
                }
                if driver.layer().is_terminal() {
                    jobs.close_completed();
                }
                let done = jobs.poll(Some(fcx), cx, |done| {
                    driver.complete(done).map_err(StackError::Layer)
                })?;
                if receive && let Poll::Ready(r) = fcx.poll_with(cx, |env| socket.poll_recv(env)) {
                    return Poll::Ready(Ok(Some(r)));
                }
                let due = sleep
                    .as_mut()
                    .as_pin_mut()
                    .is_some_and(|s| s.poll(cx).is_ready());
                // A layer woken from outside its calls runs again: the
                // waker first, so a wake after the check wakes this task.
                driver.set_waker(cx.waker());
                if done || due || driver.woken() {
                    return Poll::Ready(Ok(None));
                }
                Poll::Pending
            })
            .await?
        };
        match got {
            Some(Ok((bytes, from))) => {
                if !datagram_mutation!(mutation, KeepIdleOnReceive) {
                    lifetime.took_input();
                }
                #[cfg(feature = "explore")]
                if let Some(recreate) = recreate {
                    let stack = recreate(driver.layer());
                    let budget = driver.budget().clone();
                    driver =
                        Driver::new(stack, std::sync::Arc::new(fcx.clone()), budget, fcx.now());
                    jobs = Jobs::new(driver.budget());
                }
                // What the socket received is paid for as it is taken in.
                let mut bytes = Chunk::unpaid(bytes);
                if bytes.repay(driver.budget()) {
                    input = Some(DatagramEvent::Datagram(Datagram::new(bytes, from)));
                } else {
                    if datagram_mutation!(mutation, EndOnRefusal) {
                        return Ok(DatagramEnd::Finished);
                    }
                    report(DatagramReport::Dropped {
                        from,
                        bytes: bytes.len(),
                    });
                }
            }
            Some(Err(RecvError::Closed)) => {
                socket_closed = true;
                input = Some(DatagramEvent::Ended);
            }
            Some(Err(RecvError::Cancelled)) => return Err(StackError::Cancelled),
            None => {}
        }
        rounds = (rounds + 1) % FAIR;
        if rounds == 0 {
            #[cfg(feature = "explore")]
            leave(&lifetime);
            fcx.yield_now().await?;
        }
    }
}

/// Runs `run` with a context for a [region](fictionet::Cx#regions) of its
/// own, and stops that region's work once `run` returns: work a stack
/// spawned does not outlive its run, and its failures stay its own.
async fn in_region<T, E, F, Fut>(fcx: &Cx, run: F) -> Result<T, StackError<E>>
where
    F: FnOnce(Cx) -> Fut,
    Fut: Future<Output = Result<T, StackError<E>>>,
{
    let mut result = None;
    {
        let slot = &mut result;
        let finished = Mutex::new(None);
        let finished_ref = &finished;
        let mut region = pin!(fcx.region(|child| async move {
            *slot = Some(run(child.clone()).await);
            *finished_ref.lock() = Some(child);
            Ok(())
        }));
        // The region's failures belong to the work that failed.
        let _ = poll_fn(|cx| {
            let polled = region.as_mut().poll(cx);
            if polled.is_pending() {
                // The run is over but work it spawned still runs: stop it.
                let child = finished.lock().take();
                if let Some(child) = child {
                    child.cancel();
                }
            }
            polled
        })
        .await;
    }
    result.unwrap_or(Err(StackError::Cancelled))
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../../../verification/layer-runtime/kani/admission.rs"]
mod proofs;
