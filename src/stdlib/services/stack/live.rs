use std::convert::Infallible;
#[cfg(feature = "explore")]
use std::sync::Arc;
use std::task::{Poll, Waker};

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, ChargedBytes, Chunk, Driver, EventOf, Layer, LayerWork,
    StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::{ConnError, Connection, Read};
use fictionet::time::Instant;
use fictionet::world::Env;
use fictionet::{Keeping, KeptAsk, KeptWorks, Waking};

use super::lifetime::{Expiry, Lifetime, Outstanding};
use super::{StackError, StreamEnd, StreamLimits};

/// The ask a runner waits on for wakes from outside the core: a layer that
/// wakes its [`Env::waker`](fictionet::stdlib::layer::Env::waker), or
/// memory freed after a refused charge. Its waker is the driver's.
#[derive(Default)]
pub(super) struct Wake {
    ask: Option<KeptAsk>,
    waker: Option<Waker>,
}

impl Wake {
    /// Waits for the next wake from now on: takes a wake that came, and
    /// waits for the next. The first time, it makes the ask and hands
    /// `driver` its waker.
    pub(super) fn wait<S: Waking, P, L: Layer>(
        &mut self,
        env: &mut Env<'_, S, P>,
        driver: &mut Driver<L>,
    ) {
        if let Some(ask) = &self.ask
            && env.ask_again(ask.id()).is_some()
        {
            return;
        }
        // A moved runner may leave its old ask in another proc. Its
        // handle returns that ask through the run's release queue.
        self.ask = None;
        let ask = env.ask();
        let _ = env.ask_again(ask);
        let waker = env.state().answering(ask);
        driver.set_waker(&waker);
        self.ask = Some(env.state().keep_ask(ask));
        self.waker = Some(waker);
    }

    /// Has the runner stepped again at the world's next turn, as a wake
    /// from outside does: for a runner that used its rounds and lets the
    /// rest of the world run first.
    pub(super) fn again(&self) {
        if let Some(waker) = &self.waker {
            waker.wake_by_ref();
        }
    }

    /// Forgets the ask: the next [`wait`](Self::wait) makes another, in
    /// whatever proc steps the runner then.
    pub(super) fn forget<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        if let Some(ask) = self.ask.take() {
            env.forget(ask.id());
        }
        self.waker = None;
    }
}

/// Moves `call` on, unless the proc stepped now is being stopped: then
/// [`ConnError::Cancelled`].
fn unless_stopping<S: Waking, P, T>(
    env: &mut Env<'_, S, P>,
    call: impl FnOnce(&mut Env<'_, S, P>) -> Poll<Result<T, ConnError>>,
) -> Poll<Result<T, ConnError>> {
    if env.state().stopping() {
        return Poll::Ready(Err(ConnError::Cancelled));
    }
    call(env)
}

/// How big each read is. The buffer is charged to the connection's budget
/// before anything is read into it, and kept from read to read.
pub(super) const READ: usize = 16 * 1024;

/// The stream runner's own state as its last poll left it, read for
/// explorations. Every instant is microseconds from the time the snapshot
/// is read, negative for one in the past.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamSnapshot {
    /// Read and not yet taken by the stack.
    input: Option<HeldStream>,
    /// Handed down by the stack and not yet taken by the connection.
    output: Option<HeldStream>,
    /// The size of the read buffer the runner holds, paid for.
    buffer: Option<usize>,
    unflushed: u64,
    unreported: u64,
    /// When the idle limit started counting, and when output stalled.
    idle_from: Option<i64>,
    stalled_since: Option<i64>,
    input_over: bool,
    output_over: bool,
    idled: bool,
    stopped: Option<super::StreamEnd>,
    works: usize,
    exhausted: bool,
    /// The instant the runner's timer is registered to wake it at.
    wake: Option<i64>,
}

/// Hashes every field but how the run stopped, which only says whether it
/// has: equal snapshots still hash equally.
#[cfg(feature = "explore")]
impl std::hash::Hash for StreamSnapshot {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (
            &self.input,
            &self.output,
            self.buffer,
            self.unflushed,
            self.unreported,
        )
            .hash(state);
        (self.idle_from, self.stalled_since, self.wake).hash(state);
        (self.input_over, self.output_over, self.idled).hash(state);
        (self.stopped.is_some(), self.works, self.exhausted).hash(state);
    }
}

#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum HeldStream {
    Bytes(Vec<u8>),
    Written(u64),
    End,
    Reset,
}

/// Where the runner leaves a [`StreamSnapshot`] after each poll.
#[cfg(feature = "explore")]
#[derive(Clone, Default)]
pub struct StreamProbe(Arc<std::sync::Mutex<Option<StreamSnapshot>>>);

#[cfg(feature = "explore")]
impl StreamProbe {
    /// The last snapshot, with its instants taken from `now`; `None` before
    /// the runner's first poll. A limit's clock that started more than
    /// `horizon` ago reads as `horizon` ago. The runner only asks whether a
    /// limit has run out, so with no limit longer than `horizon` the two
    /// behave the same.
    pub fn snapshot(&self, now: Instant, horizon: std::time::Duration) -> Option<StreamSnapshot> {
        let mut snapshot = self.0.lock().expect("stream snapshot lock").clone()?;
        let now = micros(now);
        let horizon = i64::try_from(horizon.as_micros()).expect("a short horizon");
        for at in [&mut snapshot.idle_from, &mut snapshot.stalled_since]
            .into_iter()
            .flatten()
        {
            *at = (*at - now).max(-horizon);
        }
        if let Some(at) = &mut snapshot.wake {
            *at -= now;
        }
        Some(snapshot)
    }
}

/// `at` in microseconds from the start of the run.
#[cfg(feature = "explore")]
pub(super) fn micros(at: Instant) -> i64 {
    i64::try_from(at.since_start().as_micros()).expect("an explored run is short")
}

/// Why [`Live::poll`] stopped before it had to wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Halt {
    /// Reading or writing the connection failed with this. Nothing else
    /// changed: the stack has not heard, a write that failed is still held,
    /// and polling again tries again. A runner that gives up on the
    /// connection says so with [`Live::broken`].
    Conn(ConnError),
    /// The run ended, and keeps answering this.
    End(StreamEnd),
}

/// A stack running over a live connection: the one place a stream stack
/// meets the runtime.
///
/// Each [`poll`](Self::poll) reads the connection into the stack while the
/// stack takes what it read before, writes what the stack hands below as
/// far as the connection takes it, flushes the connection and reports each
/// byte flushed once as [`StreamEvent::Written`], polls the stack's work
/// and gives back what finished, fires the stack's due timers, and keeps
/// the limits. Then it waits for whichever of those can move next, or, if
/// the budget refused a charge in the last round, for memory to free. With
/// nothing else under way, that wait is idle.
/// Bytes read are paid for before the stack sees them; without room to
/// pay, the read buffer that already paid for them goes with them, and the
/// next read waits for memory to pay for a new buffer, leaving the bytes
/// in the connection meanwhile. The stack stays synchronous:
/// this only translates readiness, so it behaves the same here as in a
/// [`Harness`](fictionet::stdlib::layer::Harness).
///
/// [`stream`](super::stream) polls one until its stack is done;
/// [`Opened`](super::Opened) polls one whenever its connection is read,
/// written or flushed.
pub(super) struct Live<L: Layer<Lower = ByteStream>, C> {
    conn: C,
    driver: Driver<L>,
    /// The stack's work, stepped with the runner's `Env`.
    works: KeptWorks<L::Work>,
    /// What wakes the runner from outside the core.
    wake: Wake,
    /// The read buffer, [`READ`] bytes paid for: `None` before the first
    /// read and once it went to the stack with bytes there was no room to
    /// pay a copy of, until the budget has room for a new one.
    buf: Option<ChargedBytes>,
    /// Read and not yet taken by the stack.
    input: Option<StreamEvent>,
    /// Taken by the connection and not yet flushed.
    unflushed: u64,
    /// Flushed to the transport and not yet reported to the stack.
    unreported: u64,
    /// The idle and write limits, and the ends of both directions.
    lifetime: Lifetime,
    /// The time the runner last asked the world to step it at.
    wake_at: Option<Instant>,
    /// How the run ended, once it has.
    stopped: Option<StreamEnd>,
    #[cfg(feature = "explore")]
    mutation: Option<super::StreamMutation>,
}

impl<L: Layer<Lower = ByteStream>, C> fictionet_buf::Audit for Live<L, C>
where
    Driver<L>: fictionet_buf::Audit,
    L::Work: fictionet_buf::Audit,
{
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.driver.audit(held);
        self.works.audit(held);
        self.buf.audit(held);
        self.input.audit(held);
        held.unseen::<C>();
    }
}

impl<L: Layer<Lower = ByteStream>, C> Live<L, C> {
    /// Leaves a copy of the runner's state in `probe`.
    #[cfg(feature = "explore")]
    pub(super) fn observe(&self, probe: &StreamProbe) {
        let held = |event: &StreamEvent| match event {
            StreamEvent::Data(bytes) => HeldStream::Bytes(bytes.to_vec()),
            StreamEvent::Written(n) => HeldStream::Written(*n),
            StreamEvent::Ended => HeldStream::End,
            StreamEvent::Reset => HeldStream::Reset,
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
        };
        let output = self.driver.held_command().map(|command| match command {
            StreamCommand::Write(bytes) => HeldStream::Bytes(bytes.to_vec()),
            StreamCommand::End => HeldStream::End,
            StreamCommand::Reset => HeldStream::Reset,
            StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
        });
        let (idle_from, stalled_since) = self.lifetime.clocks();
        *probe.0.lock().expect("stream snapshot lock") = Some(StreamSnapshot {
            input: self.input.as_ref().map(held),
            output,
            buffer: self.buf.as_ref().map(ChargedBytes::capacity),
            unflushed: self.unflushed,
            unreported: self.unreported,
            idle_from: idle_from.map(micros),
            stalled_since: stalled_since.map(micros),
            input_over: self.lifetime.input_over(),
            output_over: self.lifetime.output_over(),
            idled: self.lifetime.idled(),
            stopped: self.stopped,
            works: self.works.len(),
            exhausted: self.driver.exhausted(),
            wake: self.wake_at.map(micros),
        });
    }

    /// Runs `stack` over `conn`, drawing from `entropy` and charging
    /// `budget`. Nothing is charged yet: the first step pays for the read
    /// buffer, or waits for memory to, as every later step does.
    pub(super) fn new(
        entropy: fictionet::Stream,
        conn: C,
        stack: L,
        budget: Budget,
        limits: StreamLimits,
    ) -> Live<L, C> {
        // The runner's own charges go through the stack's view, so the
        // refusals it reads after a round are all of the stack's. Each
        // step sets the driver's time before it calls the stack.
        let driver = Driver::new(stack, entropy, budget, Instant::ZERO);
        Live {
            conn,
            works: KeptWorks::default(),
            wake: Wake::default(),
            driver,
            stopped: None,
            buf: None,
            input: None,
            unflushed: 0,
            unreported: 0,
            lifetime: Lifetime::new(limits),
            wake_at: None,
            #[cfg(feature = "explore")]
            mutation: None,
        }
    }

    /// Ends the runner before it is done: cancels the stack's work, which
    /// gives back what it holds, and forgets the runner's wake.
    pub(super) fn cancel<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        L::Work: LayerWork<S, P>,
    {
        let (driver, wake) = (&mut self.driver, &mut self.wake);
        self.works.enter_existing(env, |env| {
            driver.cancel(env.room());
            wake.forget(env);
        });
        self.works.cancel(env);
    }

    /// Forgets the runner's wake, so the next step waits for wakes in
    /// whatever proc takes it: for a runner that moves between procs with
    /// the connection it is under.
    pub(super) fn rebind<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        let wake = &mut self.wake;
        self.works.enter_existing(env, |env| wake.forget(env));
    }

    pub(super) fn rest<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        L::Work: LayerWork<S, P>,
    {
        self.rebind(env);
    }

    #[cfg(feature = "explore")]
    pub(super) fn mutate(&mut self, mutation: Option<super::StreamMutation>) {
        self.mutation = mutation;
        self.lifetime.mutation = mutation;
    }

    pub(super) fn conn(&self) -> &C {
        &self.conn
    }

    pub(super) fn driver(&self) -> &Driver<L> {
        &self.driver
    }

    pub(super) fn owner<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Option<(crate::world::ProcId, Option<crate::run::JobRegion>)>
    where
        L::Work: LayerWork<S, P> + Send + 'static,
    {
        Some((self.works.owner(env)?, self.works.region()))
    }

    pub(super) fn with_driver<S: Keeping<P>, P, R>(
        &mut self,
        env: &mut Env<'_, S, P>,
        call: impl FnOnce(&mut Driver<L>, &mut Env<'_, S, P>) -> R,
    ) -> Option<R>
    where
        L::Work: LayerWork<S, P> + Send + 'static,
    {
        let owner = self.works.owner(env)?;
        let region = self.works.region();
        S::enter_works(env, owner, region.as_ref(), |env| {
            call(&mut self.driver, env)
        })
    }

    pub(super) fn stack(&self) -> &L {
        self.driver.layer()
    }

    /// Whether the stack's end of its direction went out.
    pub(super) fn shut(&self) -> bool {
        self.lifetime.output_over()
    }

    fn outstanding(&self) -> Outstanding {
        Outstanding {
            output: self.writing(),
            input: self.input.is_some(),
            work: !self.works.is_empty(),
        }
    }

    /// Whether output is still on its way down: the stack holds some, or
    /// the connection took some and has not flushed it.
    fn writing(&self) -> bool {
        self.driver.holds_output() || self.unflushed > 0
    }

    /// How the run finished, once the stack has ended its direction, every
    /// byte of it is written and reported, no work is left, and input has
    /// ended or the stack explicitly declares its whole lifetime terminal.
    pub(super) fn finished(&self) -> Option<StreamEnd> {
        (self.unreported == 0
            && self
                .lifetime
                .finished(|| self.driver.layer().is_terminal(), || self.outstanding()))
        .then_some(if self.lifetime.idled() {
            StreamEnd::Idle
        } else {
            StreamEnd::Finished
        })
    }

    /// Moves the stack and its connection on until nothing more can move
    /// now, in the step of `env`: `Pending` once it waits, having declared
    /// through `env` what moves it again. `Ready` when reading or writing
    /// the connection failed ([`Halt::Conn`]), or when the run ended: the
    /// stack reset the connection or gave up on it, or a write stalled.
    /// After it ended it keeps answering the same.
    ///
    /// `above` takes the stack's events for what is above it, and `report`
    /// its reports.
    pub(super) fn poll<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        above: &mut dyn FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
        report: &mut dyn FnMut(L::Report),
    ) -> Poll<Result<Halt, StackError<L::Error>>>
    where
        L::Work: LayerWork<S, P, Output = L::Done> + Send + 'static,
        L::Done: Send + 'static,
        C: Connection<S, P>,
    {
        if !self.works.is_live() {
            return Poll::Ready(Err(StackError::Cancelled));
        }
        if let Some(end) = self.stopped {
            return Poll::Ready(Ok(Halt::End(end)));
        }
        let Some(owner) = self.works.owner(env) else {
            return Poll::Ready(Err(StackError::Cancelled));
        };
        let region = self.works.region();
        S::enter_works(env, owner, region.as_ref(), |env| {
            self.wake.wait(env, &mut self.driver);
            let polled = self.step(env, above, report);
            if let Poll::Ready(Err(StackError::Layer(_) | StackError::Timer { .. })) = &polled {
                self.stopped = Some(StreamEnd::Conn(ConnError::Broken));
            }
            polled
        })
        .unwrap_or(Poll::Ready(Err(StackError::Cancelled)))
    }

    fn stop(&mut self, end: StreamEnd) -> StreamEnd {
        self.stopped = Some(end);
        end
    }

    fn step<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        above: &mut dyn FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
        report: &mut dyn FnMut(L::Report),
    ) -> Poll<Result<Halt, StackError<L::Error>>>
    where
        L::Work: LayerWork<S, P, Output = L::Done> + Send + 'static,
        L::Done: Send + 'static,
        C: Connection<S, P>,
    {
        // The step's time: a timer that comes due while it runs is seen in
        // the next.
        let now = env.now();
        self.driver.set_now(now);
        for _ in 0..fictionet::world::TURN {
            // A charge refused in a round that moved something is tried
            // again in the next; one refused in the round that waits is
            // tried again when memory frees.
            let refusals = self.driver.refusals();
            // Read first, so input that came with a failed write is not
            // left behind.
            let mut read_failed = None;
            let mut moved = false;
            // The stack handed the input back because a charge it made for
            // it was refused: the input waits for memory.
            let mut input_waits_for_memory = false;
            if (self.input.is_none() || stream_mutation!(self.mutation, ReadWhileHeld))
                && !self.lifetime.input_over()
            {
                // A read buffer that went to the stack is paid for again
                // before the next read. Without room, the bytes stay in
                // the connection, and the round's refusal gets the stack
                // woken when memory frees.
                if self.buf.is_none() {
                    self.buf = read_buffer(self.driver.budget());
                }
                if let Some(buf) = &mut self.buf {
                    let conn = &mut self.conn;
                    match unless_stopping(env, |env| conn.poll_read_owned(env, buf)) {
                        Poll::Ready(Ok(Read::Copied(0))) => {
                            self.input = Some(StreamEvent::Ended);
                        }
                        Poll::Ready(Ok(read)) => {
                            self.input = Some(StreamEvent::Data(self.pay(read)));
                            self.lifetime.took_input();
                        }
                        Poll::Ready(Err(ConnError::Cancelled)) => {
                            return Poll::Ready(Err(StackError::Cancelled));
                        }
                        Poll::Ready(Err(e)) => read_failed = Some(e),
                        Poll::Pending => {}
                    }
                }
                moved |= self.input.is_some() && !stream_mutation!(self.mutation, ReadWhileHeld);
            }
            let driver = &mut self.driver;
            moved |= self.works.take(env, |env| driver.take_work(env.room()));
            let driver = &mut self.driver;
            moved |= self
                .works
                .step(env, |env, done| driver.complete(env.room(), done))
                .map_err(StackError::Layer)?;
            if self.unreported > 0
                && !matches!(
                    self.driver
                        .deliver(env.room(), StreamEvent::Written(self.unreported))
                        .map_err(StackError::Layer)?,
                    Admit::Blocked(_)
                )
            {
                if !stream_mutation!(self.mutation, KeepReported) {
                    self.unreported = 0;
                }
                moved = true;
            }
            if let Some(event) = self.input.take() {
                let ended = matches!(event, StreamEvent::Ended);
                let offered = self.driver.refusals();
                match self
                    .driver
                    .deliver(env.room(), event)
                    .map_err(StackError::Layer)?
                {
                    Admit::Taken => {
                        if ended {
                            self.lifetime.end_input();
                        }
                        moved = true;
                    }
                    Admit::Partial(rest) => {
                        if !stream_mutation!(self.mutation, DropPartial) {
                            self.input = Some(rest);
                        }
                        moved = true;
                    }
                    Admit::Blocked(event) => {
                        input_waits_for_memory = self.driver.budget().refused_since(offered);
                        self.input = Some(event);
                    }
                    Admit::Closed(_) => {
                        self.lifetime.end_input();
                        moved = true;
                    }
                }
            }
            moved |= self.driver.run(env.room())?;
            moved |= self.driver.send_above(env.room(), &mut *above);

            let (mut wrote, mut failed, mut reset) = (0u64, None, false);
            let (conn, lifetime) = (&mut self.conn, &mut self.lifetime);
            let sent = self
                .driver
                .send_below_with(env, |env, command| match command {
                    command if lifetime.output_over() || reset || failed.is_some() => {
                        Admit::Closed(command)
                    }
                    StreamCommand::Write(mut chunk) => {
                        if chunk.is_empty() {
                            return Admit::Taken;
                        }
                        match unless_stopping(env, |env| conn.poll_write_chunk(env, &chunk)) {
                            // A connection that takes nothing of a write is closed.
                            Poll::Ready(Ok(0)) => {
                                failed = Some(ConnError::Closed);
                                Admit::Blocked(StreamCommand::Write(chunk))
                            }
                            Poll::Ready(Ok(n)) => {
                                let n = n.min(chunk.len());
                                chunk.advance(n);
                                wrote += n as u64;
                                if chunk.is_empty() {
                                    Admit::Taken
                                } else {
                                    Admit::Partial(StreamCommand::Write(chunk))
                                }
                            }
                            Poll::Ready(Err(e)) => {
                                failed = Some(e);
                                Admit::Blocked(StreamCommand::Write(chunk))
                            }
                            Poll::Pending => Admit::Blocked(StreamCommand::Write(chunk)),
                        }
                    }
                    StreamCommand::End => match conn.poll_shutdown(env) {
                        Poll::Ready(Ok(())) => {
                            lifetime.end_output();
                            Admit::Taken
                        }
                        Poll::Ready(Err(e)) => {
                            failed = Some(e);
                            Admit::Blocked(StreamCommand::End)
                        }
                        Poll::Pending => Admit::Blocked(StreamCommand::End),
                    },
                    StreamCommand::Reset => {
                        reset = true;
                        Admit::Taken
                    }
                });
            self.driver.observations().drain().for_each(&mut *report);
            moved |= sent;
            if reset {
                return Poll::Ready(Ok(Halt::End(self.stop(StreamEnd::Reset))));
            }
            self.unflushed += wrote;
            if let Some(e) = failed {
                // The write stays held, to try again.
                return Poll::Ready(Ok(Halt::Conn(e)));
            }
            if wrote > 0 {
                self.lifetime.wrote();
            }
            // Bytes count as written once the connection has handed them on.
            if self.unflushed > 0 {
                let conn = &mut self.conn;
                match conn.poll_flush(env) {
                    Poll::Ready(Ok(())) => {
                        self.unreported += std::mem::take(&mut self.unflushed);
                        moved = true;
                    }
                    Poll::Ready(Err(e)) => return Poll::Ready(Ok(Halt::Conn(e))),
                    Poll::Pending => {}
                }
            }
            if let Some(e) = read_failed {
                return Poll::Ready(Ok(Halt::Conn(e)));
            }
            if moved {
                continue;
            }

            // The limits, as of now. A charge refused in this round has the
            // stack wait for memory below, from the stack or from the
            // runner's own read buffer or table of work; with nothing else
            // outstanding that wait is idle, so a charge that never fits
            // ends with the idle limit. Input the stack handed back for want
            // of memory is part of that wait, not input it has yet to take.
            let mut outstanding = self.outstanding();
            outstanding.input &= !input_waits_for_memory;
            self.lifetime.settle(now, outstanding);
            match self.lifetime.due(now) {
                Some(Expiry::Stalled) => {
                    self.lifetime.expire(Expiry::Stalled);
                    let end = self.broken(env, ConnError::TimedOut, above, report)?;
                    return Poll::Ready(Ok(Halt::End(end)));
                }
                Some(Expiry::Idle) => {
                    self.lifetime.expire(Expiry::Idle);
                    self.input = Some(StreamEvent::Ended);
                    continue;
                }
                None => {}
            }
            let deadline = [
                self.driver.deadline(),
                self.lifetime.deadline().map(|(at, _)| at),
            ]
            .into_iter()
            .flatten()
            .min();
            let Some(at) = deadline else {
                self.wake_at = None;
                self.driver.wake_when_freed(refusals);
                return Poll::Pending;
            };
            // A deadline that is not later than now is due: the next round
            // keeps it.
            if env.wake_at(at).is_ok() {
                self.wake_at = Some(at);
                self.driver.wake_when_freed(refusals);
                return Poll::Pending;
            }
        }
        // Busy for a while: let the rest of the world run, then go on.
        // This pause is internal work, not time spent waiting for the peer.
        self.lifetime.interrupt();
        self.wake.again();
        Poll::Pending
    }

    /// The bytes `read` brought, paid for by the stack's budget before the
    /// stack sees them: a copy out of the read buffer charged first, or the
    /// chunk the connection handed over moved onto the budget. When the
    /// budget has no room for that, the read buffer, which paid for its
    /// bytes already, goes on with them, cut to their size, and the next
    /// read waits for a new one.
    fn pay(&mut self, read: Read) -> Chunk {
        let budget = self.driver.budget();
        let mut buf = match read {
            Read::Copied(n) => match ChargedBytes::copy_of(budget, &self.held()[..n]) {
                Some(copy) => return copy.into_chunk(),
                None => {
                    let mut buf = self.buf.take().expect("read into the buffer");
                    buf.truncate(n);
                    buf
                }
            },
            Read::Owned(mut chunk) => {
                if chunk.repay(budget) {
                    return chunk;
                }
                // Never longer than the buffer.
                let mut buf = self.buf.take().expect("read with the buffer");
                buf[..chunk.len()].copy_from_slice(&chunk);
                buf.truncate(chunk.len());
                buf
            }
        };
        buf.trim();
        buf.into_chunk()
    }

    /// The read buffer, while it is here.
    fn held(&self) -> &[u8] {
        self.buf.as_deref().expect("read into the buffer")
    }

    /// Gives up on the connection, which failed with `e`: the stack hears
    /// that it is gone and says what it still has to say above, and the run
    /// ends with [`StreamEnd::Conn`].
    pub(super) fn broken<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        e: ConnError,
        above: &mut dyn FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
        report: &mut dyn FnMut(L::Report),
    ) -> Result<StreamEnd, StackError<L::Error>>
    where
        L::Work: LayerWork<S, P> + Send + 'static,
    {
        let owner = self.works.owner(env).ok_or(StackError::Cancelled)?;
        let region = self.works.region();
        S::enter_works(env, owner, region.as_ref(), |env| {
            self.broken_owned(env, e, above, report)
        })
        .unwrap_or(Err(StackError::Cancelled))
    }

    fn broken_owned<S, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        e: ConnError,
        above: &mut dyn FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
        report: &mut dyn FnMut(L::Report),
    ) -> Result<StreamEnd, StackError<L::Error>> {
        if e == ConnError::Cancelled {
            return Err(StackError::Cancelled);
        }
        self.input = None;
        self.lifetime.end_input();
        let end = self.stop(StreamEnd::Conn(e));
        // A stack that refuses the reset has already closed.
        if !stream_mutation!(self.mutation, OmitReset) {
            let _ = self
                .driver
                .deliver(env.room(), StreamEvent::Reset)
                .map_err(StackError::Layer)?;
        }
        for _ in 0..fictionet::world::TURN {
            let moved = self.driver.run(env.room())?;
            self.driver.observations().drain().for_each(&mut *report);
            if !(self.driver.send_above(env.room(), &mut *above) || moved) {
                break;
            }
        }
        Ok(end)
    }
}

/// A read buffer of [`READ`] bytes, charged to `budget` before it is
/// allocated, or `None` if the budget has no room for it.
fn read_buffer(budget: &Budget) -> Option<ChargedBytes> {
    let mut buf = ChargedBytes::with_capacity(budget, READ)?;
    buf.fill(|bytes| {
        bytes.resize(bytes.capacity(), 0);
        Ok::<_, Infallible>(())
    })
    .expect("filling to the capacity never grows it");
    Some(buf)
}
