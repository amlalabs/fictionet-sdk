use std::convert::Infallible;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, Armed, ByteStream, Env, Layer, LayerWork, Nest, StreamCommand, StreamEvent, Top,
};
use fictionet::time::Instant;
use fictionet::world::{Env as WorldEnv, Step};

use super::StreamLimits;
use super::lifetime::{Expiry, Lifetime, Outstanding};
use fictionet_buf::Audit;

/// Stream lifetime and timeouts for an application on a transport child.
/// The transport remains responsible for closing and retiring its socket.
#[derive(Audit)]
pub struct Session<L> {
    layer: L,
    lifetime: Lifetime,
    now: Instant,
    /// Bytes handed below that the application has not heard were written.
    pending: u64,
    /// What the application did with the input it was last offered.
    offered: Offered,
    reset: bool,
    event: Option<StreamEvent>,
    command: Option<StreamCommand>,
    jobs: Arc<AtomicUsize>,
    /// The idle and write limits' timers.
    idle: Armed,
    write: Armed,
}

/// What the application did with the input it was last offered.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Offered {
    /// It took all of it.
    Taken,
    /// It handed some back for want of memory: a charge it made for the
    /// input was refused. The input waits for memory, which is idle.
    WaitsForMemory,
    /// It handed some back for any other reason: input it has yet to take.
    Refused,
}

impl<L: Layer> Session<L> {
    /// Applies the stream adapter's idle and stalled-write policy: one
    /// policy decides for both. When a write stalls past its limit the
    /// application hears a reset and the session asks the transport for
    /// one, where the adapter ends its run.
    pub fn new(layer: L, limits: StreamLimits, now: Instant) -> Self {
        Self {
            layer,
            lifetime: Lifetime::new(limits),
            now,
            pending: 0,
            offered: Offered::Taken,
            reset: false,
            event: None,
            command: None,
            jobs: Arc::new(AtomicUsize::new(0)),
            idle: Armed::default(),
            write: Armed::default(),
        }
    }
}

/// The session's environment: the application's reports, and its timers
/// beside the session's own.
type SessionEnv<'e, L> = Env<'e, <L as Layer>::Report, SessionTimer<<L as Layer>::Timer>>;

impl<L> Session<L>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
{
    /// What is under way. An application that waits for memory with
    /// nothing else under way is idle.
    fn outstanding(&self) -> Outstanding {
        Outstanding {
            output: self.pending > 0,
            input: self.offered == Offered::Refused || self.event.is_some(),
            work: self.jobs.load(Ordering::Relaxed) > 0,
        }
    }

    /// Calls the application, as a part of the session.
    fn part<T>(
        &mut self,
        env: &mut SessionEnv<'_, L>,
        call: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> T,
    ) -> T {
        env.scoped(&mut self.layer, |report| report, Application, call)
    }

    /// Starts or stops the limits' clocks for what is under way now, and
    /// arms the session's timer for the limit that counts, if one does. A
    /// limit that has run out already is acted on in the next
    /// [`advance`](Layer::advance), in the same run.
    fn settle(&mut self, env: &mut SessionEnv<'_, L>) {
        self.now = env.now();
        self.lifetime.settle(self.now, self.outstanding());
        // A limit that has run out by now is left to the next advance.
        let Some((at, expiry)) = self.lifetime.deadline().filter(|(at, _)| *at > self.now) else {
            return;
        };
        // Each limit has its timer, which has only to fire no later than
        // the limit ([`Armed`]): a limit that moved later, as the idle
        // limit does on each read and write, or stopped counting, keeps
        // its timer, which fires, finds nothing run out, and arms the later
        // time.
        let (armed, timer) = match expiry {
            Expiry::Idle => (&self.idle, SessionTimer::Idle),
            Expiry::Stalled => (&self.write, SessionTimer::Write),
        };
        if !armed.needs(at) {
            return;
        }
        // A terminal session needs no limit. Asking walks the application,
        // so it is asked only when a timer would be armed.
        if self.is_terminal() {
            self.disarm_limits(env);
            return;
        }
        let armed = match expiry {
            Expiry::Idle => &mut self.idle,
            Expiry::Stalled => &mut self.write,
        };
        // Later than now, so never refused.
        let _ = armed.by(env, timer, at);
    }

    /// Disarms both limits' timers.
    fn disarm_limits(&mut self, env: &mut SessionEnv<'_, L>) {
        self.idle.disarm(env, &SessionTimer::Idle);
        self.write.disarm(env, &SessionTimer::Write);
    }

    /// Acts on the limit that has run out by now, if one has: an idle
    /// stream hears its input end, and a stalled one is reset. Returns
    /// whether one had.
    fn expire(&mut self, env: &mut SessionEnv<'_, L>) -> Result<bool, L::Error> {
        let Some(expiry) = self.lifetime.due(env.now()) else {
            return Ok(false);
        };
        // A terminal session has no limit left to end.
        if self.is_terminal() {
            return Ok(false);
        }
        self.lifetime.expire(expiry);
        // The idle end goes to the application, or the reset down.
        env.made_output();
        match expiry {
            Expiry::Idle => self.event = Some(StreamEvent::Ended),
            Expiry::Stalled => {
                self.reset = true;
                self.command = Some(StreamCommand::Reset);
                let _ = self.part(env, |layer, env| layer.on_event(env, StreamEvent::Reset))?;
            }
        }
        Ok(true)
    }
}

/// A session timer or one belonging to the application.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SessionTimer<T> {
    /// The application's timer.
    Application(T),
    /// No input or work arrived during the idle interval.
    Idle,
    /// A write made no progress before its deadline.
    Write,
}

/// The application's timers among the session's.
struct Application;

impl<T> Nest<SessionTimer<T>, T> for Application {
    fn wrap(&self, timer: T) -> SessionTimer<T> {
        SessionTimer::Application(timer)
    }

    fn unwrap<'t>(&self, timer: &'t SessionTimer<T>) -> Option<&'t T> {
        match timer {
            SessionTimer::Application(timer) => Some(timer),
            SessionTimer::Idle | SessionTimer::Write => None,
        }
    }
}

/// Application work whose lifetime suspends the session's idle timer.
#[derive(Audit)]
pub struct SessionWork<W> {
    /// The work, until it is cancelled.
    work: Option<W>,
    active: Option<Arc<AtomicUsize>>,
}

impl<W> Drop for SessionWork<W> {
    fn drop(&mut self) {
        if let Some(active) = self.active.take() {
            active.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

impl<S, P, W: Step<S, P>> Step<S, P> for SessionWork<W> {
    type Output = W::Output;

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<W::Output> {
        let result = self
            .work
            .as_mut()
            .expect("cancelled work is not stepped again")
            .step(env);
        if result.is_ready()
            && let Some(active) = self.active.take()
        {
            active.fetch_sub(1, Ordering::Relaxed);
        }
        result
    }

    /// The session counts the work as gone when it is dropped.
    fn cancel(mut self, env: &mut WorldEnv<'_, S, P>) {
        if let Some(work) = self.work.take() {
            work.cancel(env);
        }
    }
}

impl<S, P, W: LayerWork<S, P>> LayerWork<S, P> for SessionWork<W> {
    fn ended(&self) -> bool {
        self.work.as_ref().is_none_or(LayerWork::ended)
    }
}

impl<L> Layer for Session<L>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
{
    type Lower = ByteStream;
    type Upper = Top;
    type Report = L::Report;
    type Timer = SessionTimer<L::Timer>;
    type Work = SessionWork<L::Work>;
    type Done = L::Done;
    type Error = L::Error;
    fn report_bytes(report: &Self::Report) -> Option<usize> {
        L::report_bytes(report)
    }
    fn depth(&self) -> usize {
        1 + self.layer.depth()
    }
    fn is_terminal(&self) -> bool {
        self.reset
            || (self.command.is_none()
                && self
                    .lifetime
                    .finished(|| self.layer.is_terminal(), || self.outstanding()))
    }
    fn on_event(
        &mut self,
        env: &mut SessionEnv<'_, L>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, L::Error> {
        if matches!(event, StreamEvent::Reset) {
            self.event = None;
        }
        // A refused idle EOF may be waiting for a final write to complete.
        // Completions and reset must pass it, just as they pass refused data.
        if self.event.is_some() && !matches!(event, StreamEvent::Written(_)) {
            return Ok(Admit::Blocked(event));
        }
        let (ended, reset, written, input) = match &event {
            StreamEvent::ReceiveReset(error) | StreamEvent::SendStopped(error) => match *error {},
            StreamEvent::Ended => (true, false, 0, true),
            StreamEvent::Reset => (true, true, 0, false),
            StreamEvent::Written(n) => (false, false, *n, false),
            StreamEvent::Data(_) => (false, false, 0, true),
        };
        let since = env.budget().refusals();
        let admitted = self.part(env, |layer, env| layer.on_event(env, event))?;
        let closed = matches!(&admitted, Admit::Closed(_));
        if input {
            self.offered = match &admitted {
                Admit::Blocked(_) | Admit::Partial(_) if env.budget().refused_since(since) => {
                    Offered::WaitsForMemory
                }
                Admit::Blocked(_) | Admit::Partial(_) => Offered::Refused,
                Admit::Taken | Admit::Closed(_) => Offered::Taken,
            };
        }
        if closed {
            self.lifetime.end_input();
        }
        if admitted.moved() || closed {
            if ended {
                self.lifetime.end_input();
            }
            self.reset |= reset;
            if input {
                self.lifetime.took_input();
            }
            if written > 0 {
                self.lifetime.wrote();
            }
            self.pending = self.pending.saturating_sub(written);
        }
        self.settle(env);
        Ok(admitted)
    }
    fn on_command(
        &mut self,
        _: &mut SessionEnv<'_, L>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, L::Error> {
        match command {}
    }
    /// An application timer goes to the application. The session's own
    /// timers act on the limit that has run out, if it still has: what is
    /// under way may have changed since the timer was armed.
    fn on_timer(
        &mut self,
        env: &mut SessionEnv<'_, L>,
        timer: Self::Timer,
    ) -> Result<(), L::Error> {
        match timer {
            SessionTimer::Application(timer) => {
                self.part(env, |layer, env| layer.on_timer(env, timer))?;
            }
            SessionTimer::Idle => {
                // The driver took the timer out to fire it.
                self.idle.fired();
                self.expire(env)?;
            }
            SessionTimer::Write => {
                self.write.fired();
                self.expire(env)?;
            }
        }
        self.settle(env);
        Ok(())
    }
    fn on_done(&mut self, env: &mut SessionEnv<'_, L>, done: L::Done) -> Result<(), L::Error> {
        // The application heard its work finish: that moved it.
        self.part(env, |layer, env| layer.on_done(env, done))?;
        self.settle(env);
        Ok(())
    }
    fn advance(&mut self, env: &mut SessionEnv<'_, L>) -> Result<bool, L::Error> {
        self.now = env.now();
        // A limit that ran out with no timer for it, as one found so by a
        // call that could not act on it, is acted on here.
        let mut moved = self.expire(env)?;
        if let Some(event) = self.event.take() {
            match self.part(env, |layer, env| layer.on_event(env, event))? {
                Admit::Blocked(event) | Admit::Partial(event) => self.event = Some(event),
                _ => {
                    // The idle EOF is in: the input is over.
                    env.took_input();
                    self.lifetime.end_input();
                    moved = true;
                }
            }
        }
        // The layer tries a refused charge again here (rule 9).
        moved |= self.part(env, |layer, env| layer.advance(env))?;
        self.settle(env);
        Ok(moved)
    }
    fn take_command(&mut self, env: &mut SessionEnv<'_, L>) -> Option<StreamCommand> {
        let taken = match self.command.take() {
            Some(command) => Some(command),
            None => self
                .part(env, |layer, env| {
                    Ok::<_, Infallible>(layer.take_command(env))
                })
                .unwrap_or_else(|never| match never {}),
        };
        let Some(command) = taken else {
            // A command the application could not pay for waits for memory.
            self.settle(env);
            return None;
        };
        match &command {
            StreamCommand::ResetSend(error) | StreamCommand::StopReceive(error) => match *error {},
            StreamCommand::Write(bytes) => {
                self.pending = self.pending.saturating_add(bytes.len() as u64);
                self.settle(env);
            }
            StreamCommand::End => self.lifetime.end_output(),
            StreamCommand::Reset => self.reset = true,
        }
        Some(command)
    }
    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
    /// Work under way stops the idle clock. The session's idle timer stays
    /// armed until its next call and does nothing when it fires while work runs.
    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        self.part(env, |layer, env| layer.cancel(env));
        self.event = None;
        self.command = None;
    }

    fn take_work(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        let work = self.part(_env, |layer, env| layer.take_work(env))?;
        self.jobs.fetch_add(1, Ordering::Relaxed);
        self.lifetime.settle(self.now, self.outstanding());
        Some(SessionWork {
            work: Some(work),
            active: Some(self.jobs.clone()),
        })
    }
}

