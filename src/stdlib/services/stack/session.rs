use std::convert::Infallible;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::task::{Context, Poll};

use fictionet::Cx;
use fictionet::stdlib::layer::{
    Admit, ByteStream, Env, Layer, Nest, StreamCommand, StreamEvent, Top,
};
use fictionet::time::Instant;

use super::lifetime::{Expiry, Lifetime, Outstanding};
use super::{Job, StreamLimits};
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
    /// The application refused the input it was last offered.
    refused: bool,
    reset: bool,
    event: Option<StreamEvent>,
    command: Option<StreamCommand>,
    jobs: Arc<AtomicUsize>,
    /// The budget refused a charge the application made, and it has not
    /// moved since: it waits for memory, which is not waiting for the peer.
    memory: bool,
    /// When each limit's timer is armed for, as the session last armed it.
    /// Firing takes a timer out, and so clears its time here.
    #[audit(skip)]
    armed: Armed,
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
            refused: false,
            reset: false,
            event: None,
            command: None,
            jobs: Arc::new(AtomicUsize::new(0)),
            memory: false,
            armed: Armed::default(),
        }
    }
}

/// The session's environment: the application's reports, and its timers
/// beside the session's own.
type SessionEnv<'e, L> = Env<'e, <L as Layer>::Report, SessionTimer<<L as Layer>::Timer>>;

impl<L> Session<L>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: Job<Done = L::Done>,
{
    /// What is under way. The application waits for memory when a charge
    /// of its was refused, or when a part of it waits on a budget view of
    /// its own (a child of [`Children`](fictionet::stdlib::layer::Children)).
    fn outstanding(&self) -> Outstanding {
        Outstanding {
            output: self.pending > 0,
            input: self.refused || self.event.is_some(),
            work: self.jobs.load(Ordering::Relaxed) > 0,
            memory: self.memory || self.layer.waits_for_memory(),
        }
    }

    /// Calls the application, as a part of the session, and notes whether
    /// the budget refused a charge it made in the call. A refusal has the
    /// session wait for memory; a call that `moved` without one ends the
    /// wait. So does an [`advance`](Layer::advance) without one, since a
    /// layer tries a refused charge again there.
    fn part<T, E>(
        &mut self,
        env: &mut SessionEnv<'_, L>,
        call: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> Result<T, E>,
        moved: impl FnOnce(&T) -> bool,
    ) -> Result<T, E> {
        let since = env.budget().refusals();
        let result = env.scoped(&mut self.layer, |report| report, Application, call)?;
        if env.budget().refused_since(since) {
            self.memory = true;
        } else if moved(&result) {
            self.memory = false;
        }
        Ok(result)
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
        // Each limit has its timer, armed for a time no later than the
        // limit's. A limit that moved later, as the idle limit does on each
        // read and write, keeps its timer armed for the earlier time: when
        // it fires, nothing has run out, and the session arms the later
        // time then. A limit that stops counting keeps its timer too, which
        // fires and does nothing. So a timer is armed only when a limit
        // needs an earlier time than the one it has.
        let armed = match expiry {
            Expiry::Idle => self.armed.idle,
            Expiry::Stalled => self.armed.write,
        };
        if armed.is_some_and(|armed| armed <= at) {
            return;
        }
        // A terminal session needs no limit. Asking walks the application,
        // so it is asked only when a timer would be armed.
        if self.is_terminal() {
            self.disarm_limits(env);
            return;
        }
        // Later than now, so never refused.
        let _ = env.arm(Self::timer(expiry), at);
        match expiry {
            Expiry::Idle => self.armed.idle = Some(at),
            Expiry::Stalled => self.armed.write = Some(at),
        }
    }

    /// Disarms both limits' timers.
    fn disarm_limits(&mut self, env: &mut SessionEnv<'_, L>) {
        if self.armed.idle.take().is_some() {
            env.disarm(&SessionTimer::Idle);
        }
        if self.armed.write.take().is_some() {
            env.disarm(&SessionTimer::Write);
        }
    }

    /// The session's timer for a limit.
    fn timer(expiry: Expiry) -> SessionTimer<L::Timer> {
        match expiry {
            Expiry::Idle => SessionTimer::Idle,
            Expiry::Stalled => SessionTimer::Write,
        }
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
        match expiry {
            Expiry::Idle => self.event = Some(StreamEvent::Ended),
            Expiry::Stalled => {
                self.reset = true;
                self.command = Some(StreamCommand::Reset);
                let _ = self.part(
                    env,
                    |layer, env| layer.on_event(env, StreamEvent::Reset),
                    |_| true,
                )?;
            }
        }
        Ok(true)
    }
}

/// When a session'''s limit timers are armed for.
#[derive(Clone, Copy, Debug, Default)]
struct Armed {
    idle: Option<Instant>,
    write: Option<Instant>,
}

/// A session timer or one belonging to the application.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
    work: W,
    active: Option<Arc<AtomicUsize>>,
}

impl<W> Drop for SessionWork<W> {
    fn drop(&mut self) {
        if let Some(active) = self.active.take() {
            active.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

impl<W: Job> Job for SessionWork<W> {
    type Done = W::Done;
    fn cancelled(&self) -> bool {
        self.work.cancelled()
    }
    fn poll(&mut self, fcx: Option<&Cx>, cx: &mut Context<'_>) -> Poll<W::Done> {
        let result = self.work.poll(fcx, cx);
        if result.is_ready()
            && let Some(active) = self.active.take()
        {
            active.fetch_sub(1, Ordering::Relaxed);
        }
        result
    }
}

impl<L> Layer for Session<L>
where
    L: Layer<Lower = ByteStream, Upper = Top>,
    L::Work: Job<Done = L::Done>,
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
    fn waits_for_memory(&self) -> bool {
        self.layer.waits_for_memory()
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
        let admitted = self.part(
            env,
            |layer, env| layer.on_event(env, event),
            |admitted| admitted.moved() || matches!(admitted, Admit::Closed(_)),
        )?;
        let closed = matches!(&admitted, Admit::Closed(_));
        if input {
            self.refused = matches!(&admitted, Admit::Blocked(_) | Admit::Partial(_));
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
                self.part(env, |layer, env| layer.on_timer(env, timer), |_| true)?;
            }
            SessionTimer::Idle => {
                // The driver took the timer out to fire it.
                self.armed.idle = None;
                self.expire(env)?;
            }
            SessionTimer::Write => {
                self.armed.write = None;
                self.expire(env)?;
            }
        }
        self.settle(env);
        Ok(())
    }
    fn on_done(&mut self, env: &mut SessionEnv<'_, L>, done: L::Done) -> Result<(), L::Error> {
        // The application heard its work finish: that moved it.
        self.part(env, |layer, env| layer.on_done(env, done), |_| true)?;
        self.settle(env);
        Ok(())
    }
    fn advance(&mut self, env: &mut SessionEnv<'_, L>) -> Result<bool, L::Error> {
        self.now = env.now();
        // A limit that ran out with no timer for it, as one found so by a
        // call that could not act on it, is acted on here.
        let mut moved = self.expire(env)?;
        if let Some(event) = self.event.take() {
            match self.part(
                env,
                |layer, env| layer.on_event(env, event),
                |admitted| !matches!(admitted, Admit::Blocked(_)),
            )? {
                Admit::Blocked(event) | Admit::Partial(event) => self.event = Some(event),
                _ => {
                    // The idle EOF is in: the input is over.
                    self.lifetime.end_input();
                    moved = true;
                }
            }
        }
        // The layer tries a refused charge again here (rule 9): an advance
        // without a refusal ends the wait for memory.
        moved |= self.part(env, |layer, env| layer.advance(env), |_| true)?;
        self.settle(env);
        Ok(moved)
    }
    fn take_command(&mut self, env: &mut SessionEnv<'_, L>) -> Option<StreamCommand> {
        let taken = match self.command.take() {
            Some(command) => Some(command),
            None => self
                .part(
                    env,
                    |layer, env| Ok::<_, Infallible>(layer.take_command(env)),
                    Option::is_some,
                )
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
    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
    /// Work under way stops the idle clock. The session's idle timer stays
    /// armed until its next call, with no environment here, and does
    /// nothing when it fires while the work runs.
    fn take_work(&mut self) -> Option<Self::Work> {
        let work = self.layer.take_work()?;
        self.jobs.fetch_add(1, Ordering::Relaxed);
        self.lifetime.settle(self.now, self.outstanding());
        Some(SessionWork {
            work,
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
        type Done = Infallible;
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
        fn take_event(&mut self) -> Option<Infallible> {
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
        type Done = Infallible;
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
        fn take_event(&mut self) -> Option<Infallible> {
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
        type Done = Infallible;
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
            self.held = env.budget().charge(self.want);
            Ok(self.held.is_some())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
    }

    /// An application waiting for memory is not waiting for its peer: the
    /// idle limit does not count while it waits, however long, and counts
    /// from when it got its memory.
    #[test]
    fn the_idle_clock_waits_while_the_application_waits_for_memory() {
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
        let hog = session.hold(budget.charge(budget.limit() - 100).unwrap());
        session.settle().unwrap();
        session.advance(idle * 10).unwrap();
        assert!(session.layer().layer.held.is_none(), "no room yet");
        assert_eq!(
            session.layer().layer.input_ended,
            None,
            "the idle limit ran while the application waited for memory"
        );

        let freed = idle * 10;
        drop(hog);
        session.settle().unwrap();
        assert!(session.layer().layer.held.is_some(), "the retry fits");
        session.advance(idle * 10).unwrap();
        let ended = session
            .layer()
            .layer
            .input_ended
            .expect("the idle limit runs once the application has its memory");
        assert!(
            ended.since_start() >= freed + idle,
            "input ended at {:?}, within the idle limit of the memory coming",
            ended.since_start()
        );
    }

    /// Asks for `want` bytes on each advance through a view of the budget
    /// of its own, as a child of a router does, and says it waits for
    /// memory while that view is refused. Notes when its input ended.
    #[derive(fictionet_buf::Audit)]
    struct OwnView {
        want: usize,
        view: Option<Budget>,
        held: Option<Charge>,
        input_ended: Option<Instant>,
    }
    impl Layer for OwnView {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = Infallible;
        type Error = Infallible;
        fn waits_for_memory(&self) -> bool {
            self.view.is_some() && self.held.is_none()
        }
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
            let view = self.view.get_or_insert_with(|| env.budget().view());
            self.held = view.charge(self.want);
            Ok(self.held.is_some())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
    }

    /// A part of the application that waits for memory on a view of its
    /// own, which the session's budget never sees refused, is waiting all
    /// the same: the idle limit does not count while it waits, and counts
    /// from when it got its memory.
    #[test]
    fn the_idle_clock_waits_while_a_part_waits_on_its_own_view() {
        let idle = Duration::from_millis(300);
        let budget = Budget::new(1024);
        let mut session = Harness::with_budget(
            Seed::from_u64(2),
            Session::new(
                OwnView {
                    want: 512,
                    view: None,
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
        let hog = session.hold(budget.charge(budget.limit() - 100).unwrap());
        session.settle().unwrap();
        session.advance(idle * 10).unwrap();
        assert!(session.layer().layer.held.is_none(), "no room yet");
        assert!(session.layer().waits_for_memory(), "the part's wait shows");
        assert_eq!(
            session.layer().layer.input_ended,
            None,
            "the idle limit ran while a part waited for memory"
        );

        let freed = idle * 10;
        drop(hog);
        session.settle().unwrap();
        assert!(session.layer().layer.held.is_some(), "the retry fits");
        assert!(!session.layer().waits_for_memory());
        session.advance(idle * 10).unwrap();
        let ended = session
            .layer()
            .layer
            .input_ended
            .expect("the idle limit runs once the part has its memory");
        assert!(
            ended.since_start() >= freed + idle,
            "input ended at {:?}, within the idle limit of the memory coming",
            ended.since_start()
        );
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
        type Done = Infallible;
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
        fn take_event(&mut self) -> Option<Infallible> {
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
        type Done = Infallible;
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
        fn take_event(&mut self) -> Option<Infallible> {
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
            Arc::new(fictionet::SeededEntropy::new(Seed::from_u64(1))),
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
        type Done = Infallible;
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
        fn take_event(&mut self) -> Option<Infallible> {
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
            Arc::new(fictionet::SeededEntropy::new(Seed::from_u64(7))),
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
