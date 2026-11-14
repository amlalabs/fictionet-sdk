//! Runtime regions and panic handling around generic stack runners.
use crate::stdlib::layer::{Audit, Budget, ByteStream, Datagrams, Layer, Top};
use crate::stdlib::network::{ConnInfo, Transport};
use crate::stdlib::services::stack::{
    DatagramEnd, DatagramLimits, DatagramReport, DatagramRunner, Guarded, PanicNote, StackError,
    StreamEnd, StreamLimits, StreamRunner,
};
#[cfg(feature = "explore")]
use crate::stdlib::services::stack::{
    DatagramMutation, DatagramProbe, StreamMutation, StreamProbe,
};
use crate::world::Step;
use crate::{Cancelled, Cx, InRegion, RunConnection, RunDatagramSocket, RunStep, RunWork};
use std::net::SocketAddr;
use std::task::Poll;

/// What a guarded runner gives: how it ended, or the note of its panic.
type Guarding<T, E> = Result<Result<T, StackError<E>>, PanicNote>;

/// How a guarded runner run in a region of its own ended, as the runners'
/// functions give it.
fn settle<T, E>((): (), ran: Result<Guarding<T, E>, Cancelled>) -> Result<T, StackError<E>> {
    match ran {
        Ok(Ok(ended)) => ended,
        Ok(Err(note)) => Err(StackError::Panicked(Box::new(note))),
        Err(Cancelled) => Err(StackError::Cancelled),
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
pub fn stream<L, C, R>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: StreamLimits,
    report: R,
) -> StreamRun<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(L::Report) + Send,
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
}

/// Runs [`stream`] for an exploration: it leaves the runner's state in the
/// probe after each poll and, with a mutation, breaks that one rule.
#[cfg(feature = "explore")]
pub fn stream_explored<L, C, R>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: (StreamLimits, Option<StreamMutation>, StreamProbe),
    report: R,
) -> StreamRun<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(L::Report) + Send,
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
}

#[allow(clippy::too_many_arguments)]
fn run_stream<L, C, R>(
    fcx: &Cx,
    conn: C,
    info: &ConnInfo,
    stack: L,
    budget: Budget,
    limits: StreamLimits,
    report: R,
    #[cfg(feature = "explore")] explored: (Option<StreamMutation>, Option<StreamProbe>),
) -> StreamRun<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(L::Report) + Send,
    C: RunConnection,
{
    let entropy = fcx.connection_stream(info);
    let stream = StreamRunner::new(entropy, conn, stack, budget, limits, report);
    #[cfg(feature = "explore")]
    let stream = stream.explored(explored.0, explored.1);
    let guarded = Guarded::new(std::any::type_name::<L>(), info.clone(), stream);
    let child: InRegion<_, Guarding<StreamEnd, L::Error>> =
        InRegion::new(fcx.job_region(), guarded);
    StreamRun { inner: child }
}

/// A stream runner guarded against panics and scoped to its own region.
pub struct StreamRun<L: Layer<Lower = ByteStream>, C, R> {
    inner: InRegion<Guarded<StreamRunner<L, C, R>>, Guarding<StreamEnd, L::Error>>,
}

impl<L: Layer<Lower = ByteStream>, C, R> fictionet_buf::Audit for StreamRun<L, C, R>
where
    InRegion<Guarded<StreamRunner<L, C, R>>, Guarding<StreamEnd, L::Error>>: fictionet_buf::Audit,
{
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.inner.audit(held);
    }
}

impl<L, C, R> Step<fictionet::AsyncState, fictionet::RunProc> for StreamRun<L, C, R>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(L::Report) + Send,
    C: RunConnection,
{
    type Output = Result<StreamEnd, StackError<L::Error>>;
    fn step(
        &mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> Poll<Self::Output> {
        self.inner.step(env).map(|ended| settle((), ended))
    }
    fn cancel(
        self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) {
        self.inner.cancel(env);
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
pub fn datagrams<L, D, R>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    report: R,
) -> impl RunStep<Output = Result<DatagramEnd, StackError<L::Error>>> + Audit + Unpin + use<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Audit,
    L::Report: Audit,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(DatagramReport<L::Report>) + Send,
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
}

/// Runs [`datagrams`] for an exploration: it leaves the runner's state in
/// the probe after each step and, with a mutation, breaks that one rule.
#[cfg(feature = "explore")]
pub fn datagrams_explored<L, D, R>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: (DatagramLimits, Option<DatagramMutation>, DatagramProbe),
    report: R,
) -> impl RunStep<Output = Result<DatagramEnd, StackError<L::Error>>> + Audit + Unpin + use<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Audit,
    L::Report: Audit,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(DatagramReport<L::Report>) + Send,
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
}

/// Deliberately starts a fresh conversation for each received datagram,
/// leaving the runner's state in the probe after each step.
#[cfg(feature = "explore")]
pub fn datagrams_recreated<L, D, R>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: (L, fn(&L) -> L),
    budget: Budget,
    limits: (DatagramLimits, DatagramProbe),
    report: R,
) -> impl RunStep<Output = Result<DatagramEnd, StackError<L::Error>>> + Audit + Unpin + use<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Audit,
    L::Report: Audit,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(DatagramReport<L::Report>) + Send,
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
}

#[allow(clippy::too_many_arguments)]
fn datagrams_inner<L, D, R>(
    fcx: &Cx,
    socket: D,
    local: SocketAddr,
    stack: L,
    budget: Budget,
    limits: DatagramLimits,
    report: R,
    #[cfg(feature = "explore")] explored: DatagramExploration<L>,
) -> impl RunStep<Output = Result<DatagramEnd, StackError<L::Error>>> + Audit + Unpin + use<L, D, R>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Audit,
    L::Report: Audit,
    L::Work: RunWork<Output = L::Done>,
    R: FnMut(DatagramReport<L::Report>) + Send,
    D: RunDatagramSocket,
{
    let info = ConnInfo {
        local: Some(local),
        transport: Transport::Udp,
        ..ConnInfo::default()
    };
    let entropy = fcx.stream(fictionet::Label::Udp(local));
    let runner = DatagramRunner::new(
        fictionet_buf::Fork::fork(&entropy),
        socket,
        stack,
        budget,
        limits,
        report,
    );
    #[cfg(feature = "explore")]
    let runner = runner.explored(
        explored.mutation,
        explored.recreate.map(|fresh| (fresh, entropy)),
        explored.probe,
    );
    let guarded = Guarded::new(std::any::type_name::<L>(), info, runner);
    let child: InRegion<_, Guarding<DatagramEnd, L::Error>> =
        InRegion::new(fcx.job_region(), guarded);
    fictionet::world::map(child, (), settle::<DatagramEnd, L::Error>)
}

/// A tunnel whose takeover runs in the async proc family.
pub type RunTunnel = crate::stdlib::services::stack::Tunnel<crate::RunPickStep<()>>;

/// Runs user async code over the rest of a negotiated byte stream.
pub fn tunnel<F, Fut>(takeover: F) -> RunTunnel
where
    F: FnOnce(Cx, crate::BoxedConnection) -> Fut + Send + 'static,
    Fut: std::future::Future<Output = ()> + Send + 'static,
{
    tunnel_step(move |conn| {
        crate::world::map(
            crate::Spawned::new(move |fcx| takeover(fcx, conn)),
            (),
            |(), _| (),
        )
    })
}

/// Runs a step over the rest of a negotiated byte stream.
pub fn tunnel_step<T: RunStep<Output = ()> + fictionet_buf::Audit + Send + 'static>(
    make: impl FnOnce(crate::BoxedConnection) -> T + Send + 'static,
) -> RunTunnel {
    crate::stdlib::services::stack::Tunnel::with_step(move |conn| {
        crate::RunPickStep::new(make(Box::new(conn)))
    })
}
