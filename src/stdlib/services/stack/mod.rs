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
//! Each is a step, [`StreamRunner`] and [`DatagramRunner`], which the
//! functions run in a region of their own ([`InRegion`]). Both drive the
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
mod live;
mod open;
mod session;
mod tunnel;

pub use boxed::{BoxError, BoxResults, Boxed, ErasedWork, Erases};
#[cfg(feature = "explore")]
pub use live::{StreamProbe, StreamSnapshot};
pub use open::Opened;
#[cfg(feature = "explore")]
pub use open::{OpenedSnapshot, WriteMutation};
pub use session::{Session, SessionTimer, SessionWork};
pub use tunnel::{Takeover, Tunnel};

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
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, DatagramSocket, Transport};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::{Env, Step};
use fictionet::{
    Cancelled, Cx, Entropy, InRegion, RecvError, RunConnection, RunDatagramSocket, RunWork, Waking,
};

use fictionet_buf::Audit;
use lifetime::{Expiry, Lifetime, Outstanding};
pub(crate) use live::Halt;
use live::{Live, Wake};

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
    /// The stack panicked while it ran ([`Guarded`]): it ends its own
    /// connection, and the note says which stack, for which connection,
    /// with the original payload.
    Panicked(Box<PanicNote>),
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

impl<E> From<Cancelled> for StackError<E> {
    fn from(_: Cancelled) -> StackError<E> {
        StackError::Cancelled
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

/// What a guarded runner gives: how it ended, or the note of its panic.
type Guarding<T, E> = Result<Result<T, StackError<E>>, PanicNote>;

/// How a guarded runner run in a region of its own ended, as the runners'
/// functions give it.
fn settle<T, E>(ran: Result<Guarding<T, E>, Cancelled>) -> Result<T, StackError<E>> {
    match ran {
        Ok(Ok(ended)) => ended,
        Ok(Err(note)) => Err(StackError::Panicked(Box::new(note))),
        Err(Cancelled) => Err(StackError::Cancelled),
    }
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
/// ([`StackError::Cancelled`]). A panic of the stack ends the run
/// with [`StackError::Panicked`], whose note has the stack type, `info`
/// and the original payload. Dropping the run drops the stack and its work.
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
    L::Work: RunWork<Output = L::Done>,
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
    L::Work: RunWork<Output = L::Done>,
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
    report: impl FnMut(L::Report) + Send,
    #[cfg(feature = "explore")] explored: (Option<StreamMutation>, Option<StreamProbe>),
) -> Result<StreamEnd, StackError<L::Error>>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    C: RunConnection,
{
    let entropy = Arc::new(fcx.clone());
    let stream = StreamRunner::new(entropy, conn, stack, budget, limits, report);
    #[cfg(feature = "explore")]
    let stream = stream.explored(explored.0, explored.1);
    let guarded = Guarded::new(std::any::type_name::<L>(), info.clone(), stream);
    let child: InRegion<_, Guarding<StreamEnd, L::Error>> =
        InRegion::new(fcx.job_region(), guarded);
    settle(fcx.run(child).await)
}

/// A stack running over a connection, as a step: what [`stream`] runs.
///
/// Each step moves the stack and the connection on as far as they go
/// now, and waits, through the step's `Env`, for whatever can move them
/// next: the connection, the stack's timers and limits, its work, room in
/// its budget, or a layer that wakes it from outside its calls. It is
/// ready once the run ended, as [`stream`] says. When the proc that steps
/// it is stopped ([`Waking::stopping`]), it ends with
/// [`StackError::Cancelled`], unless the stack gave up first. Cancelled,
/// it cancels the stack's work, which gives back what it holds.
pub struct StreamRunner<L: Layer<Lower = ByteStream>, C, R>(Box<Running<L, C, R>>);

/// What a [`StreamRunner`] holds: the runner, the stack's reports' destination,
/// and, for explorations, where it leaves its state.
struct Running<L: Layer<Lower = ByteStream>, C, R> {
    live: Live<L, C>,
    report: R,
    #[cfg(feature = "explore")]
    probe: Option<StreamProbe>,
}

impl<L, C, R> StreamRunner<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    R: FnMut(L::Report),
{
    /// Runs `stack` over `conn`, drawing from `entropy`, charging what it
    /// holds to `budget`, keeping `limits` and handing its reports to
    /// `report`.
    pub fn new(
        entropy: Arc<dyn Entropy>,
        conn: C,
        stack: L,
        budget: Budget,
        limits: StreamLimits,
        report: R,
    ) -> StreamRunner<L, C, R> {
        StreamRunner(Box::new(Running {
            live: Live::new(entropy, conn, stack, budget, limits),
            report,
            #[cfg(feature = "explore")]
            probe: None,
        }))
    }

    /// The same, for an exploration: it leaves the runner's state in
    /// `probe` after each step and, with a mutation, breaks that one rule.
    #[cfg(feature = "explore")]
    pub fn explored(
        mut self,
        mutation: Option<StreamMutation>,
        probe: Option<StreamProbe>,
    ) -> StreamRunner<L, C, R> {
        self.0.live.mutate(mutation);
        self.0.probe = probe;
        self
    }
}

impl<L, C, R> Running<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    R: FnMut(L::Report),
{
    fn poll<S: Waking, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<StreamEnd, StackError<L::Error>>>
    where
        L::Work: LayerWork<S, P, Output = L::Done>,
        C: Connection<S, P>,
    {
        if env.state().stopping() {
            return Poll::Ready(Err(StackError::Cancelled));
        }
        let above = &mut |event| match event {};
        let polled = self.live.poll(env, above, &mut self.report);
        #[cfg(feature = "explore")]
        if let Some(probe) = &self.probe {
            self.live.observe(probe);
        }
        // A stop that landed while the stack ran, as a read or the stack's
        // work did something, wins over how the stack ended.
        if env.state().stopping()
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
            Poll::Pending => match self.live.finished() {
                Some(end) => return Poll::Ready(Ok(end)),
                // A peer that reset the connection while nothing was read
                // or written.
                None if self.live.conn().poll_gone(env).is_ready() => ConnError::Reset,
                None => return Poll::Pending,
            },
        };
        Poll::Ready(self.live.broken(failed, above, &mut self.report))
    }
}

impl<S, P, L, C, R> Step<S, P> for StreamRunner<L, C, R>
where
    S: Waking,
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: LayerWork<S, P, Output = L::Done>,
    C: Connection<S, P>,
    R: FnMut(L::Report),
{
    type Output = Result<StreamEnd, StackError<L::Error>>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let polled = self.0.poll(env);
        if polled.is_ready() {
            // The work of a stack that is done is of no use: it is
            // cancelled, and gives back what it holds.
            self.0.live.cancel(env);
        }
        polled
    }

    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        self.0.live.cancel(env);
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
/// nothing moves, a wait for memory included. A panic of the stack ends the
/// run with [`StackError::Panicked`], whose note has the stack type, the
/// socket's address and the original payload.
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
    L::Work: RunWork<Output = L::Done>,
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
/// the probe after each step and, with a mutation, breaks that one rule.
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
    L::Work: RunWork<Output = L::Done>,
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
/// leaving the runner's state in the probe after each step.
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
    L::Work: RunWork<Output = L::Done>,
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

/// How an exploration starts a fresh conversation for each datagram: a
/// stack made from the old one, drawing from this entropy.
#[cfg(feature = "explore")]
type Recreate<L> = (fn(&L) -> L, Arc<dyn Entropy>);

#[allow(clippy::too_many_arguments)]
async fn datagrams_inner<L, D>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    report: impl FnMut(DatagramReport<L::Report>) + Send,
    #[cfg(feature = "explore")] explored: DatagramExploration<L>,
) -> Result<DatagramEnd, StackError<L::Error>>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    D: RunDatagramSocket,
{
    let info = ConnInfo {
        local: Some(local),
        transport: Transport::Udp,
        ..ConnInfo::default()
    };
    let entropy: Arc<dyn Entropy> = Arc::new(fcx.clone());
    let runner = DatagramRunner::new(entropy.clone(), socket, stack, budget, limits, report);
    #[cfg(feature = "explore")]
    let runner = runner.explored(
        explored.mutation,
        explored.recreate.map(|fresh| (fresh, entropy)),
        explored.probe,
    );
    let guarded = Guarded::new(std::any::type_name::<L>(), info, runner);
    let child: InRegion<_, Guarding<DatagramEnd, L::Error>> =
        InRegion::new(fcx.job_region(), guarded);
    settle(fcx.run(child).await)
}

/// A stack running over a datagram socket, as a step: what [`datagrams`]
/// runs.
///
/// Each step moves the stack and the socket on as far as they go now, and
/// waits, through the step's `Env`, for whatever can move them next: a
/// datagram, the stack's timers, its idle limit, its work, room in its
/// budget, or a layer that wakes it from outside its calls. It is ready
/// once the run ended, as [`datagrams`] says. When the proc that steps it
/// is stopped ([`Waking::stopping`]), it ends with
/// [`StackError::Cancelled`]. Cancelled, it cancels the stack's work, which
/// gives back what it holds.
pub struct DatagramRunner<L: Layer<Lower = Datagrams<SocketAddr>>, D, R>(Box<Conversing<L, D, R>>);

/// What a [`DatagramRunner`] holds.
struct Conversing<L: Layer<Lower = Datagrams<SocketAddr>>, D, R> {
    socket: D,
    driver: Driver<L>,
    /// The stack's work, stepped with the runner's `Env`.
    works: Works<L::Work>,
    wake: Wake,
    /// Received and not yet taken by the stack.
    input: Option<DatagramEvent<SocketAddr>>,
    /// The completion of a tracked send, not yet taken by the stack.
    completion: Option<DatagramEvent<SocketAddr>>,
    socket_closed: bool,
    /// The stream runner's clocks, with only the idle limit.
    lifetime: Lifetime,
    report: R,
    #[cfg(feature = "explore")]
    mutation: Option<DatagramMutation>,
    /// Makes a fresh stack from the old one for each datagram received.
    #[cfg(feature = "explore")]
    recreate: Option<Recreate<L>>,
    /// Where the runner leaves its state after each step.
    #[cfg(feature = "explore")]
    probe: Option<DatagramProbe>,
}

impl<L, D, R> DatagramRunner<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    R: FnMut(DatagramReport<L::Report>),
{
    /// Runs `stack` over every datagram of `socket`, drawing from
    /// `entropy`, charging retained input and layer state to `budget`,
    /// keeping `limits` and handing its reports to `report`.
    pub fn new(
        entropy: Arc<dyn Entropy>,
        socket: D,
        stack: L,
        budget: Budget,
        limits: DatagramLimits,
        report: R,
    ) -> DatagramRunner<L, D, R> {
        DatagramRunner(Box::new(Conversing {
            socket,
            // Each step sets the driver's time before it calls the stack.
            driver: Driver::new(stack, entropy, budget, Instant::ZERO),
            works: Works::new(),
            wake: Wake::default(),
            input: None,
            completion: None,
            socket_closed: false,
            lifetime: Lifetime::new(StreamLimits {
                idle: Some(limits.idle),
                write_timeout: None,
            }),
            report,
            #[cfg(feature = "explore")]
            mutation: None,
            #[cfg(feature = "explore")]
            recreate: None,
            #[cfg(feature = "explore")]
            probe: None,
        }))
    }

    /// The same, for an exploration: with a mutation, it breaks that one
    /// rule, with `recreate` it starts a fresh conversation, drawing from
    /// `entropy`, for each datagram received, and it leaves its state in
    /// `probe` after each step.
    #[cfg(feature = "explore")]
    pub fn explored(
        mut self,
        mutation: Option<DatagramMutation>,
        recreate: Option<Recreate<L>>,
        probe: Option<DatagramProbe>,
    ) -> DatagramRunner<L, D, R> {
        self.0.mutation = mutation;
        self.0.recreate = recreate;
        self.0.probe = probe;
        self
    }
}

impl<L, D, R> Conversing<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    R: FnMut(DatagramReport<L::Report>),
{
    fn poll<S: Waking, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<DatagramEnd, StackError<L::Error>>>
    where
        L::Work: LayerWork<S, P, Output = L::Done>,
        D: DatagramSocket<S, P>,
    {
        #[cfg(feature = "explore")]
        let mutation = self.mutation;
        if env.state().stopping() {
            return Poll::Ready(Err(StackError::Cancelled));
        }
        self.wake.wait(env, &mut self.driver);
        for _ in 0..FAIR {
            let now = env.now();
            self.driver.set_now(now);
            // Step work even while a productive layer keeps the runner busy.
            let driver = &mut self.driver;
            self.works
                .step(env, |_, done| driver.complete(done))
                .map_err(StackError::Layer)?;
            let mut ended = false;
            let mut settled = false;
            let mut refusals = self.driver.refusals();
            // The stack handed the input back because a charge it made for
            // it was refused: the input waits for memory.
            let mut input_waits_for_memory = false;
            for _ in 0..FAIR {
                // As in the stream runner: a charge refused in the round
                // that settles is tried again when memory frees.
                refusals = self.driver.refusals();
                input_waits_for_memory = false;
                let mut moved = false;
                let driver = &mut self.driver;
                moved |= self.works.take(env, || driver.take_work());
                if let Some(event) = self.completion.take() {
                    match self.driver.deliver(event).map_err(StackError::Layer)? {
                        Admit::Taken | Admit::Closed(_) => moved = true,
                        Admit::Partial(rest) | Admit::Blocked(rest) => self.completion = Some(rest),
                    }
                }
                if let Some(event) = self.input.take() {
                    let offered = self.driver.refusals();
                    match self.driver.deliver(event).map_err(StackError::Layer)? {
                        Admit::Taken | Admit::Closed(_) => moved = true,
                        Admit::Partial(rest) | Admit::Blocked(rest) => {
                            input_waits_for_memory = self.driver.budget().refused_since(offered);
                            self.input = Some(rest);
                        }
                    }
                }
                moved |= self.driver.run()?;
                let (socket, completion, lifetime) =
                    (&mut self.socket, &mut self.completion, &mut self.lifetime);
                let sent = self.driver.send_below(|command| match command {
                    _ if ended && !datagram_mutation!(mutation, SendAfterEnd) => {
                        Admit::Closed(command)
                    }
                    _ if completion.is_some() => Admit::Blocked(command),
                    DatagramCommand::Send(datagram) => {
                        let tracked = datagram.wants_completion();
                        let (payload, to) = datagram.into_parts();
                        if !datagram_mutation!(mutation, DropSend) {
                            socket.send_to(env, &payload, to);
                        }
                        if tracked {
                            *completion = Some(DatagramEvent::Sent(1));
                        }
                        lifetime.wrote();
                        Admit::Taken
                    }
                    DatagramCommand::End => {
                        ended = true;
                        Admit::Taken
                    }
                });
                let report = &mut self.report;
                self.driver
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
            // settled stack is done with it, and one that waits for memory
            // to send what it has is not settled.
            let waits_for_memory = self.driver.budget().refused_since(refusals);
            if ended
                || ((settled || datagram_mutation!(mutation, EndBeforeSettled))
                    && !waits_for_memory
                    && self.socket_closed
                    && !datagram_mutation!(mutation, KeepClosed)
                    && self.input.is_none()
                    && self.completion.is_none()
                    && self.works.is_empty())
            {
                // As the stream runner does, a stop that landed meanwhile
                // wins.
                if env.state().stopping() {
                    return Poll::Ready(Err(StackError::Cancelled));
                }
                return Poll::Ready(Ok(DatagramEnd::Finished));
            }
            if !settled {
                break;
            }
            // The idle limit, as of now. A wait for memory with nothing
            // else under way is idle, input the stack handed back for
            // memory included, so a charge that never fits ends with the
            // limit.
            self.lifetime.settle(
                now,
                Outstanding {
                    output: false,
                    input: (self.input.is_some() && !input_waits_for_memory)
                        || self.completion.is_some(),
                    work: !self.works.is_empty(),
                },
            );
            if self.lifetime.due(now) == Some(Expiry::Idle) {
                return Poll::Ready(Ok(DatagramEnd::Idle));
            }
            // Memory freed after a refusal marks the stack woken, which
            // ends the wait below.
            self.driver.wake_when_freed(refusals);

            let deadline = if datagram_mutation!(mutation, IgnoreDeadline) {
                None
            } else {
                [
                    self.driver.deadline(),
                    self.lifetime.deadline().map(|(at, _)| at),
                ]
                .into_iter()
                .flatten()
                .min()
            };
            let driver = &mut self.driver;
            let done = self
                .works
                .step(env, |_, done| driver.complete(done))
                .map_err(StackError::Layer)?;
            let receive = (self.input.is_none() || datagram_mutation!(mutation, ReceiveWhileHeld))
                && !self.socket_closed;
            let got = match receive {
                true => match self.socket.poll_recv(env) {
                    Poll::Ready(got) => Some(got),
                    Poll::Pending => None,
                },
                false => None,
            };
            // A deadline that is not later than now is due.
            let due = deadline.is_some_and(|at| env.wake_at(at).is_err());
            match got {
                Some(Ok((bytes, from))) => {
                    if !datagram_mutation!(mutation, KeepIdleOnReceive) {
                        self.lifetime.took_input();
                    }
                    #[cfg(feature = "explore")]
                    if let Some((recreate, entropy)) = &self.recreate {
                        let stack = recreate(self.driver.layer());
                        let budget = self.driver.budget().clone();
                        self.works.cancel(env);
                        self.wake.forget(env);
                        self.driver = Driver::new(stack, entropy.clone(), budget, env.now());
                        self.wake.wait(env, &mut self.driver);
                    }
                    // What the socket received is paid for as it is taken in.
                    let mut bytes = Chunk::unpaid(bytes);
                    if bytes.repay(self.driver.budget()) {
                        self.input = Some(DatagramEvent::Datagram(Datagram::new(bytes, from)));
                    } else {
                        if datagram_mutation!(mutation, EndOnRefusal) {
                            return Poll::Ready(Ok(DatagramEnd::Finished));
                        }
                        (self.report)(DatagramReport::Dropped {
                            from,
                            bytes: bytes.len(),
                        });
                    }
                }
                Some(Err(RecvError::Closed)) => {
                    self.socket_closed = true;
                    self.input = Some(DatagramEvent::Ended);
                }
                Some(Err(RecvError::Cancelled)) => {
                    return Poll::Ready(Err(StackError::Cancelled));
                }
                // A layer woken from outside its calls runs again.
                None if done || due || self.driver.woken() => {}
                None => return Poll::Pending,
            }
        }
        // Busy for a while: let the rest of the world run, then go on.
        self.wake.again();
        Poll::Pending
    }
}

impl<S, P, L, D, R> Step<S, P> for DatagramRunner<L, D, R>
where
    S: Waking,
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top>,
    L::Work: LayerWork<S, P, Output = L::Done>,
    D: DatagramSocket<S, P>,
    R: FnMut(DatagramReport<L::Report>),
{
    type Output = Result<DatagramEnd, StackError<L::Error>>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let polled = self.0.poll(env);
        #[cfg(feature = "explore")]
        if let Some(probe) = &self.0.probe {
            probe.leave(&self.0.lifetime);
        }
        if polled.is_ready() {
            self.0.works.cancel(env);
            self.0.wake.forget(env);
        }
        polled
    }

    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        self.0.works.cancel(env);
        self.0.wake.forget(env);
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../../../verification/layer-runtime/kani/admission.rs"]
mod proofs;
