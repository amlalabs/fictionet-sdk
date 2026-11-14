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

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::layer::{Budget, Charge, Chunk, Harness};
    use std::time::Duration;

    #[derive(fictionet_buf::Audit, Default)]
    struct Flush {
        write: Option<StreamCommand>,
        started: bool,
        written: bool,
        ended: bool,
    }
    impl Layer for Flush {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Ended if !self.written => {
                    if !self.started {
                        self.write = Some(StreamCommand::Write(Chunk::unpaid(b"last".to_vec())));
                        self.started = true;
                    }
                    return Ok(Admit::Blocked(StreamEvent::Ended));
                }
                StreamEvent::Written(4) => self.written = true,
                StreamEvent::Ended => {
                    self.ended = true;
                    self.write = Some(StreamCommand::End);
                }
                StreamEvent::Reset => panic!("a writable stream must finish without reset"),
                _ => {}
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            self.write.take()
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
        fn is_terminal(&self) -> bool {
            self.ended
        }
    }

    #[test]
    fn write_completion_passes_an_idle_eof_waiting_for_a_flush() {
        let mut session = Harness::new(
            Seed::from_u64(1),
            Session::new(
                Flush::default(),
                StreamLimits {
                    idle: Some(Duration::from_millis(1)),
                    write_timeout: Some(Duration::from_millis(10)),
                },
                Instant::ZERO,
            ),
        );
        session.settle().unwrap();
        session.advance(Duration::from_millis(1)).unwrap();
        assert_eq!(session.take_output(), b"last");
        assert!(session.ended());
        assert!(session.layer().is_terminal());
    }

    /// Takes the first bytes, then refuses input until its own timer goes
    /// off `pause` later. Notes when its input ended.
    #[derive(fictionet_buf::Audit)]
    struct Refuses {
        pause: Duration,
        until: Option<Instant>,
        took_first: bool,
        input_ended: Option<Instant>,
    }
    impl Layer for Refuses {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(_) if self.until.is_some() => return Ok(Admit::Blocked(event)),
                StreamEvent::Data(_) if !self.took_first => {
                    self.took_first = true;
                    let until = env.now() + self.pause;
                    self.until = Some(until);
                    let _ = env.arm((), until);
                }
                StreamEvent::Ended => self.input_ended = Some(env.now()),
                _ => {}
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn on_timer(&mut self, _: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
            self.until = None;
            Ok(())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// The idle limit counts only time spent waiting for the peer. Bytes the
    /// application refuses are not waiting on the peer, so the idle clock
    /// starts only once the application takes them, as it does over a
    /// connection (`the_idle_clock_restarts_when_the_stack_takes_input_again`).
    #[test]
    fn the_idle_clock_waits_while_the_application_refuses_input() {
        let idle = Duration::from_millis(300);
        let pause = Duration::from_millis(1_000);
        let mut session = Harness::new(
            Seed::from_u64(1),
            Session::new(
                Refuses {
                    pause,
                    until: None,
                    took_first: false,
                    input_ended: None,
                },
                StreamLimits {
                    idle: Some(idle),
                    write_timeout: None,
                },
                Instant::ZERO,
            ),
        );
        session.push(b"a").unwrap();
        session.push(b"b").unwrap();
        assert_eq!(
            session.unread(),
            1,
            "the application refuses the second byte"
        );
        session.advance(Duration::from_secs(5)).unwrap();
        let ended = session.layer().layer.input_ended.expect("input ended");
        assert!(
            ended.since_start() >= pause + idle,
            "input ended at {:?}, within the idle limit of the application taking input again",
            ended.since_start()
        );
    }

    /// Asks the budget for `want` bytes on each advance until it gets them
    /// (rule 9). Notes when its input ended.
    #[derive(fictionet_buf::Audit)]
    struct Hungry {
        want: usize,
        held: Option<Charge>,
        input_ended: Option<Instant>,
    }
    impl Layer for Hungry {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if matches!(event, StreamEvent::Ended) {
                self.input_ended.get_or_insert(env.now());
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            if self.held.is_some() {
                return Ok(false);
            }
            // A charge alone takes no input and makes no output.
            self.held = env.budget().charge(self.want);
            Ok(false)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// An application that waits for memory with nothing else under way is
    /// idle: the idle limit counts while it waits, and ends its input no
    /// earlier than the whole limit after the session settled.
    #[test]
    fn the_idle_limit_ends_input_while_the_application_waits_for_memory() {
        let idle = Duration::from_millis(300);
        let budget = Budget::new(1024);
        let mut session = Harness::with_budget(
            Seed::from_u64(1),
            Session::new(
                Hungry {
                    want: 512,
                    held: None,
                    input_ended: None,
                },
                StreamLimits {
                    idle: Some(idle),
                    write_timeout: None,
                },
                Instant::ZERO,
            ),
            budget.clone(),
        );
        let _hog = session.hold(budget.charge(budget.limit() - 100).unwrap());
        session.settle().unwrap();
        session.advance(idle * 10).unwrap();
        assert!(session.layer().layer.held.is_none(), "no room yet");
        let ended = session
            .layer()
            .layer
            .input_ended
            .expect("the idle limit runs while the application waits for memory");
        assert!(
            ended.since_start() >= idle,
            "input ended at {:?}, within the idle limit",
            ended.since_start()
        );
    }

    /// Hands back every byte it is offered. With `pays`, it first charges
    /// more than the budget's whole limit for it, as a parser whose frame
    /// can never fit does, so each hand-back is a refusal for memory;
    /// without, it refuses with no charge. Notes when its input ended.
    #[derive(fictionet_buf::Audit)]
    struct HandsBack {
        pays: bool,
        input_ended: Option<Instant>,
    }
    impl Layer for HandsBack {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = Infallible;
        type Error = Infallible;
        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(bytes) => {
                    if self.pays {
                        let need = env.budget().limit() + 1;
                        assert!(env.budget().charge(need).is_none(), "it never fits");
                    }
                    Ok(Admit::Blocked(StreamEvent::Data(bytes)))
                }
                StreamEvent::Ended => {
                    self.input_ended.get_or_insert(env.now());
                    Ok(Admit::Taken)
                }
                StreamEvent::Reset | StreamEvent::Written(_) => Ok(Admit::Taken),
                StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => {
                    match never {}
                }
            }
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// A session over `HandsBack`, offered one byte, and when the idle
    /// limit ended its input after many idle limits, if it did.
    fn input_ended_while_handed_back(pays: bool) -> Option<Instant> {
        let idle = Duration::from_millis(300);
        let budget = Budget::new(1024);
        let mut session = Harness::with_budget(
            Seed::from_u64(3),
            Session::new(
                HandsBack {
                    pays,
                    input_ended: None,
                },
                StreamLimits {
                    idle: Some(idle),
                    write_timeout: None,
                },
                Instant::ZERO,
            ),
            budget,
        );
        session.push(b"x").unwrap();
        session.advance(idle * 10).unwrap();
        let ended = session.layer().layer.input_ended;
        if let Some(ended) = ended {
            assert!(
                ended.since_start() >= idle,
                "input ended at {:?}, within the idle limit",
                ended.since_start()
            );
        }
        ended
    }

    /// Input the application hands back because its charge for it can
    /// never fit waits for memory, which is idle: the idle limit ends the
    /// input.
    #[test]
    fn input_handed_back_for_memory_ends_at_the_idle_limit() {
        assert!(input_ended_while_handed_back(true).is_some());
    }

    /// Input the application hands back for any other reason is input it
    /// has yet to take: the idle limit does not end it.
    #[test]
    fn input_handed_back_without_a_refusal_is_not_idle() {
        assert_eq!(input_ended_while_handed_back(false), None);
    }

    /// Refuses input as closed and ends its own direction once input comes.
    #[derive(fictionet_buf::Audit, Default)]
    pub(in super::super) struct Closes {
        closed: bool,
        end_sent: bool,
    }
    impl Layer for Closes {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            self.closed = true;
            Ok(Admit::Closed(event))
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            (self.closed && !self.end_sent).then(|| {
                self.end_sent = true;
                StreamCommand::End
            })
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// Input refused as closed is over, as it is over a connection: an
    /// application that also ended its direction is done at once, without
    /// waiting for the idle limit.
    #[test]
    fn input_refused_as_closed_is_over() {
        let mut session = Harness::new(
            Seed::from_u64(1),
            Session::new(
                Closes::default(),
                StreamLimits {
                    idle: Some(Duration::from_millis(300)),
                    write_timeout: None,
                },
                Instant::ZERO,
            ),
        );
        session.push(b"x").unwrap();
        assert!(session.input_closed());
        assert!(session.ended());
        assert!(session.layer().is_terminal());
    }

    /// A write stalled past its limit gives up on the peer: the application
    /// hears the reset and the session is done, as the stream adapter ends
    /// its run. Bytes that go out start the limit again.
    #[test]
    fn a_write_stalled_past_its_limit_gives_up_and_progress_restarts_the_limit() {
        let limit = Duration::from_millis(300);
        let mut session = Harness::new(
            Seed::from_u64(1),
            Session::new(
                Says {
                    write: Some(StreamCommand::Write(Chunk::unpaid(b"four".to_vec()))),
                    reset_at: None,
                },
                StreamLimits {
                    idle: None,
                    write_timeout: Some(limit),
                },
                Instant::ZERO,
            ),
        );
        session.withhold();
        session.settle().unwrap();
        session.advance(Duration::from_millis(200)).unwrap();
        session.allow(1).unwrap();
        session.advance(Duration::from_millis(250)).unwrap();
        assert_eq!(
            session.layer().layer.reset_at,
            None,
            "a byte went out 250 ms ago, within the limit"
        );
        assert!(!session.layer().is_terminal());
        session.advance(Duration::from_millis(100)).unwrap();
        let reset_at = session
            .layer()
            .layer
            .reset_at
            .expect("the application heard the reset");
        assert!(reset_at.since_start() >= Duration::from_millis(200) + limit);
        assert!(session.layer().is_terminal());
        assert_eq!(session.output().len(), 1);
    }

    /// Input is no sign the peer reads: a peer that keeps sending while it
    /// takes none of the output still runs into the write limit.
    #[test]
    fn input_from_a_peer_that_reads_nothing_does_not_hold_off_the_write_limit() {
        let limit = Duration::from_millis(300);
        let mut session = Harness::new(
            Seed::from_u64(1),
            Session::new(
                Says {
                    write: Some(StreamCommand::Write(Chunk::unpaid(b"four".to_vec()))),
                    reset_at: None,
                },
                StreamLimits {
                    idle: None,
                    write_timeout: Some(limit),
                },
                Instant::ZERO,
            ),
        );
        session.withhold();
        session.settle().unwrap();
        for _ in 0..10 {
            session.advance(Duration::from_millis(200)).unwrap();
            session.push(b"x").unwrap();
        }
        let reset_at = session
            .layer()
            .layer
            .reset_at
            .expect("the write limit ran out while the peer kept sending");
        assert!(
            reset_at.since_start() <= limit + Duration::from_millis(200),
            "the reset came at {:?}, long after the limit",
            reset_at.since_start()
        );
        assert!(session.output().is_empty(), "the peer read nothing");
    }

    /// Writes once, takes everything, and notes when it heard a reset.
    #[derive(fictionet_buf::Audit)]
    struct Says {
        write: Option<StreamCommand>,
        reset_at: Option<Instant>,
    }
    impl Layer for Says {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if matches!(event, StreamEvent::Reset) {
                self.reset_at.get_or_insert(env.now());
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            self.write.take()
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    #[test]
    fn the_application_is_lent_one_level_less_and_the_stacks_waker() {
        use fictionet::stdlib::layer::probe::{Call, Probe, Task};
        use fictionet::stdlib::layer::{Budget, Driver, MAX_DEPTH};
        let (probe, notes) = Probe::<ByteStream, Top>::new();
        let session = Session::new(probe, StreamLimits::default(), Instant::ZERO);
        let mut driver = Driver::new(
            session,
            fictionet::Stream::new(Seed::from_u64(1)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let (task, waker) = Task::new();
        driver.set_waker(&waker);
        let _ = driver
            .deliver(StreamEvent::Data(Chunk::unpaid(b"in".to_vec())))
            .unwrap();
        driver.run().unwrap();
        // The probe's timer, armed in its first advance, fires once time reaches it.
        driver.set_now(driver.deadline().expect("the probe's timer"));
        driver.run().unwrap();
        assert!(driver.take_command().is_none());
        driver.complete(()).unwrap();
        // The application sits one level below the session, at the top.
        let room = MAX_DEPTH - (driver.layer().depth() - 1);
        notes.assert_lent(
            &[
                Call::Event,
                Call::Timer,
                Call::Advance,
                Call::TakeCommand,
                Call::Done,
            ],
            room,
            &task,
        );
    }

    /// What an application's timer does when it fires.
    #[derive(Clone, Copy)]
    enum Fire {
        /// Nothing: the timer's purpose has gone.
        Ignores,
        /// Asks for the timer again at the time that has come, which is
        /// refused: it would be due for ever.
        Stalls,
    }

    /// An application with one timer, armed in its first advance for `at`,
    /// that does what `fire` says when it fires, and notes whether its
    /// input ended.
    struct Timed {
        at: Option<Instant>,
        fire: Fire,
        ended: bool,
    }
    impl Timed {
        fn new(at: Instant, fire: Fire) -> Self {
            Self {
                at: Some(at),
                fire,
                ended: false,
            }
        }
    }
    impl Layer for Timed {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            self.ended |= matches!(event, StreamEvent::Ended);
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            if let Some(at) = self.at.take() {
                let _ = env.arm((), at);
            }
            Ok(false)
        }
        fn on_timer(&mut self, env: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
            if let Fire::Stalls = self.fire {
                let _ = env.arm((), env.now());
            }
            Ok(())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    fn ms(n: u64) -> Instant {
        Instant::ZERO + Duration::from_millis(n)
    }

    fn idle_after(idle: Duration) -> StreamLimits {
        StreamLimits {
            idle: Some(idle),
            write_timeout: None,
        }
    }

    fn timed(fire: Fire, idle_ms: u64) -> fictionet::stdlib::layer::Driver<Session<Timed>> {
        fictionet::stdlib::layer::Driver::new(
            Session::new(
                Timed::new(ms(1), fire),
                idle_after(Duration::from_millis(idle_ms)),
                Instant::ZERO,
            ),
            fictionet::Stream::new(Seed::from_u64(7)),
            Budget::unlimited(),
            Instant::ZERO,
        )
    }

    /// An application timer that does nothing holds up neither the
    /// session nor its idle limit: an idle limit due with it fires in the
    /// same run, and the application hears its input end; a later one
    /// stays armed for its time.
    #[test]
    fn an_application_timer_that_does_nothing_holds_up_the_idle_limit() {
        for (idle_ms, idle_due) in [(1, true), (9, false)] {
            let mut driver = timed(Fire::Ignores, idle_ms);
            driver.run().unwrap();
            assert_eq!(driver.deadline(), Some(ms(1)));
            driver.set_now(ms(1));
            driver.run().unwrap();
            assert_eq!(
                driver.layer().layer.ended,
                idle_due,
                "idle limit of {idle_ms} ms"
            );
            if !idle_due {
                assert_eq!(driver.deadline(), Some(ms(idle_ms)));
            }
        }
    }

    /// The session does not work around an application that asks for its
    /// timer at a time that has come: the driver ends the stack, naming the
    /// application, even while the session's own idle limit is due.
    #[test]
    fn an_application_whose_timer_stalls_is_named_by_the_driver() {
        use fictionet::stdlib::layer::DriverError;
        let mut driver = timed(Fire::Stalls, 1);
        driver.run().unwrap();
        driver.set_now(ms(1));
        match driver.run() {
            Err(DriverError::Timer { layer, refused }) => {
                assert_eq!(layer, core::any::type_name::<Timed>());
                assert_eq!(refused.at, ms(1));
            }
            other => panic!("a stalled application timer must end the stack: {other:?}"),
        }
        assert!(!driver.layer().layer.ended, "nothing worked around it");
    }
}
