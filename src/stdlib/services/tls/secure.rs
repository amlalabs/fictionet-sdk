use super::{Handshake, Negotiation, TlsLayer};
use fictionet::stdlib::layer::{
    Admit, ByteStream, Chain, CommandOf, Env, EventOf, Later, Layer, Lower, Side, StreamCommand,
    StreamEvent, Successor, Upper,
};
use fictionet_buf::Audit;

/// A TLS negotiation layer with the layer above it made once the handshake is done,
/// from what the handshake settled: the name in the client's hello and the
/// protocol both sides agreed on with ALPN.
///
/// The default is [`Chain`]`<TlsLayer, `[`Later`]`<U>>`: the plaintext the client sends
/// right after its handshake waits in order until `make` has made the layer
/// above, then reaches it first. A handshake that fails never makes it.
/// Once negotiation reports failure, no more plaintext reaches the application,
/// including plaintext it previously refused. Control events and final commands
/// still pass through, and TLS still drains its alerts.
///
/// It is also what STARTTLS switches to: a plaintext layer whose
/// [`Handoff`](fictionet::stdlib::layer::Handoff) names a `Secure` as what
/// comes next runs in a [`Switch`](fictionet::stdlib::layer::Switch), and
/// `make` carries the plaintext session's context into the layer above.
/// As the switch's [`Successor`] it reads none of the bytes that came
/// before it took over.
#[derive(Audit)]
pub struct Secure<U: Layer<Lower = ByteStream>, F, T: Negotiation = TlsLayer> {
    chain: Chain<Driven<T>, Later<U>>,
    #[audit(skip)]
    make: Option<F>,
    refused: bool,
    reset_sent: bool,
    /// For the exploration that keeps the factory after it is used: what
    /// takes its place once it is, since a factory runs only once.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    spare: Option<F>,
}

/// What a [`Secure`] holds apart from its layers, for explorations: the
/// events and the command between TLS and the layer above, whether the
/// factory is still held and the layer above made, and how it refused.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SecureSnapshot {
    up: Option<super::TlsHeld>,
    urgent: Option<super::TlsHeld>,
    down: Option<super::TlsHeld>,
    lower_worked_last: bool,
    driven: (Option<super::TlsHeld>, Option<super::TlsHeld>),
    factory: bool,
    upper: bool,
    refused: bool,
    reset_sent: bool,
    spare: bool,
}

impl<U, F, T> Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    /// `tls`, with what `make` makes from it above, once its handshake is
    /// done. Returning `None` refuses the connection and emits one reset.
    pub fn new(tls: T, make: F) -> Secure<U, F, T> {
        Secure {
            chain: Chain::new(
                Driven {
                    tls,
                    event: None,
                    urgent: None,
                },
                Later::new(),
            ),
            make: Some(make),
            refused: false,
            reset_sent: false,
            #[cfg(feature = "explore")]
            spare: None,
        }
    }

    /// Breaks the rule that the factory is used once, for explorations: once
    /// used, the factory slot holds `spare` instead of nothing, so the
    /// layer above is made again.
    #[cfg(feature = "explore")]
    pub fn keep_factory(mut self, spare: F) -> Self {
        self.spare = Some(spare);
        self
    }

    /// What it holds apart from its layers, for explorations.
    #[cfg(feature = "explore")]
    pub fn snapshot(&self) -> SecureSnapshot {
        let (up, urgent, down, lower_worked_last) = self.chain.held();
        let driven = self.chain.lower();
        SecureSnapshot {
            up: up.map(super::TlsHeld::event),
            urgent: urgent.map(super::TlsHeld::event),
            down: down.map(super::TlsHeld::command),
            lower_worked_last,
            driven: (
                driven.event.as_ref().map(super::TlsHeld::event),
                driven.urgent.as_ref().map(super::TlsHeld::event),
            ),
            factory: self.make.is_some(),
            upper: self.chain.upper().is_set(),
            refused: self.refused,
            reset_sent: self.reset_sent,
            spare: self.spare.is_some(),
        }
    }

    /// The TLS layer.
    pub fn tls(&self) -> &T {
        &self.chain.lower().tls
    }

    /// The layer above, once it is made.
    pub fn upper(&self) -> Option<&U> {
        self.chain.upper().get()
    }
}

impl<U, F, T> Layer for Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    type Lower = ByteStream;
    type Upper = U::Upper;
    type Report = Side<T::Report, U::Report>;
    type Timer = Side<T::Timer, U::Timer>;
    type Work = Side<T::Work, U::Work>;
    type Done = Side<T::Done, U::Done>;
    type Error = Side<T::Error, U::Error>;

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        match report {
            Side::Lower(report) => T::report_bytes(report),
            Side::Upper(report) => U::report_bytes(report),
        }
    }

    fn depth(&self) -> usize {
        self.chain.depth()
    }

    fn is_terminal(&self) -> bool {
        self.refused || self.chain.is_terminal()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        if self.refused {
            return Ok(Admit::Closed(event));
        }
        self.chain.on_event(env, event)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: CommandOf<U::Upper>,
    ) -> Result<Admit<CommandOf<U::Upper>>, Self::Error> {
        if self.refused {
            return Ok(Admit::Closed(command));
        }
        self.chain.on_command(env, command)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.chain.on_timer(env, timer)
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.chain.on_done(env, done)
    }

    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        if self.refused {
            return Ok(false);
        }
        let lower = env.scoped(self.chain.lower_mut(), Side::Lower, Lower, |driven, env| {
            driven.step(env)
        });
        let mut moved = lower.as_ref().copied().unwrap_or(false);
        match self.tls().handshake() {
            Handshake::Pending => return lower.map_err(Side::Lower),
            Handshake::Failed => {
                let mut dropped = self
                    .chain
                    .retain_events(|event| !matches!(event, StreamEvent::Data(_)));
                let driven = self.chain.lower_mut();
                for slot in [&mut driven.event, &mut driven.urgent] {
                    if matches!(slot, Some(StreamEvent::Data(_))) {
                        *slot = None;
                        dropped = true;
                    }
                }
                // Plaintext from a failed handshake is input dropped.
                if dropped {
                    env.took_input();
                    moved = true;
                }
            }
            Handshake::Established { .. } => {
                if let Some(make) = self.make.take() {
                    let Some(upper) = make(self.tls()) else {
                        self.refused = true;
                        // A refused connection has nothing left to time.
                        env.disarm_where(|_| true);
                        // Its reset is the output.
                        env.made_output();
                        return Ok(true);
                    };
                    // The chain calls the `Later` one level down, on its upper side.
                    let later = self.chain.upper_mut();
                    #[cfg(feature = "explore")]
                    let made_again = later.is_set();
                    #[cfg(not(feature = "explore"))]
                    let made_again = false;
                    // A layer made again with the kept factory has nowhere
                    // to go: the one above is set once.
                    if !made_again {
                        env.scoped(later, Side::Upper, Upper, |later, env| {
                            later.set(env, upper)
                        });
                    }
                    #[cfg(feature = "explore")]
                    {
                        self.make = self.spare.take();
                    }
                    // The handshake's result is taken: the layer above is made.
                    env.took_input();
                    moved = true;
                }
            }
        }
        let upper = self.chain.advance(env);
        // Deliver already-produced control before surfacing the lower error.
        // The connection still fails on this turn, with its original error.
        lower.map_err(Side::Lower)?;
        Ok(upper? || moved)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<CommandOf<ByteStream>> {
        if self.refused {
            return (!std::mem::replace(&mut self.reset_sent, true))
                .then_some(StreamCommand::Reset);
        }
        self.chain.take_command(env)
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.chain.take_event(_env)
    }

    fn take_urgent(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<U::Upper>> {
        self.chain.take_urgent(_env)
    }

    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        self.chain.cancel(env);
        self.make = None;
    }

    fn take_work(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        if self.refused {
            return None;
        }
        self.chain.take_work(_env)
    }
}

/// STARTTLS: a plaintext layer names a `Secure` as what comes next. TLS
/// starts on the carrier when it takes over and reads none of the bytes
/// that came before, so no plaintext the client pipelined after its request
/// reaches it, whatever the plaintext layer did with them.
impl<U, F, T> Successor<Secure<U, F, T>> for Secure<U, F, T>
where
    U: Layer<Lower = ByteStream>,
    T: Negotiation,
    F: FnOnce(&T) -> Option<U>,
{
    fn succeed(next: Secure<U, F, T>) -> Secure<U, F, T> {
        next
    }

    fn inherits(event: &StreamEvent) -> bool {
        !matches!(event, StreamEvent::Data(_))
    }
}

// Stage the lower step and its output before checking negotiation. Chain
// must not call into TLS between that check and application delivery.
#[derive(Audit)]
struct Driven<T> {
    tls: T,
    event: Option<StreamEvent>,
    urgent: Option<StreamEvent>,
}

impl<T: Negotiation> Driven<T> {
    fn step(&mut self, env: &mut Env<'_, T::Report, T::Timer>) -> Result<bool, T::Error> {
        let advanced = self.tls.advance(env);
        let mut moved = false;
        if self.urgent.is_none() {
            self.urgent = self.tls.take_urgent(env);
            moved |= self.urgent.is_some();
        }
        if self.event.is_none() {
            self.event = self.tls.take_event(env);
            moved |= self.event.is_some();
        }
        // An event taken from the TLS layer is input this one took.
        if moved {
            env.took_input();
        }
        advanced.map(|progress| progress || moved)
    }
}

impl<T: Negotiation> Layer for Driven<T> {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = T::Report;
    type Timer = T::Timer;
    type Work = T::Work;
    type Done = T::Done;
    type Error = T::Error;

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        T::report_bytes(report)
    }

    fn depth(&self) -> usize {
        self.tls.depth()
    }

    fn is_terminal(&self) -> bool {
        self.tls.is_terminal()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        self.tls.on_event(env, event)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Self::Error> {
        self.tls.on_command(env, command)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.tls.on_timer(env, timer)
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.tls.on_done(env, done)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamCommand> {
        self.tls.take_command(env)
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamEvent> {
        self.urgent.take().or_else(|| self.event.take())
    }

    fn take_urgent(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamEvent> {
        self.urgent.take()
    }

    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        self.tls.cancel(env);
        self.event = None;
        self.urgent = None;
    }

    fn take_work(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Self::Work> {
        self.tls.take_work(_env)
    }
}

#[cfg(test)]
mod tests {
    use std::convert::Infallible;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::time::Duration;

    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::layer::{Harness, StreamCommand, Top};
    use fictionet::time::Instant;

    #[derive(fictionet_buf::Audit, Debug)]
    struct Select;

    #[derive(fictionet_buf::Audit, Clone, Copy, Debug, PartialEq, Eq)]
    enum Selected {
        Accept,
        Refuse,
        FailWhenAdvanced,
        FailWhenTaken,
        FailWithError,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct Deadline;

    /// When the replacement's handshake times out.
    const DUE: Duration = Duration::from_secs(1);

    #[derive(Debug, PartialEq, Eq)]
    struct Expired;

    // A stream replacement whose asynchronous selection determines its
    // handshake. Early plaintext exercises the deferred application's edge.
    #[derive(fictionet_buf::Audit)]
    struct Replacement {
        state: Handshake<'static>,
        event: Option<StreamEvent>,
        urgent: Option<StreamEvent>,
        select: Option<Select>,
        fail_on_advance: bool,
        fail_on_take: bool,
        fail_with_error: bool,
    }

    impl Replacement {
        fn new() -> Self {
            Self {
                state: Handshake::Pending,
                event: None,
                urgent: None,
                select: Some(Select),
                fail_on_advance: false,
                fail_on_take: false,
                fail_with_error: false,
            }
        }
    }

    impl Replacement {
        /// Keeps the handshake's timer armed while the handshake is
        /// pending, and disarmed once it is not.
        fn keep_deadline(&self, env: &mut Env<'_, Selected, Deadline>) {
            if matches!(self.state, Handshake::Pending) {
                let _ = env.arm(Deadline, Instant::ZERO + DUE);
            } else {
                env.disarm(&Deadline);
            }
        }
    }

    impl Negotiation for Replacement {
        fn handshake(&self) -> Handshake<'_> {
            self.state
        }
    }

    impl Layer for Replacement {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = Selected;
        type Timer = Deadline;
        type Work = Select;
        type Done = Selected;
        type Error = Expired;

        fn report_bytes(_: &Self::Report) -> Option<usize> {
            Some(0)
        }

        fn on_event(
            &mut self,
            _: &mut Env<'_, Selected, Deadline>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Expired> {
            if self.event.is_some() {
                return Ok(Admit::Blocked(event));
            }
            self.event = Some(event);
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Selected, Deadline>,
            command: StreamCommand,
        ) -> Result<Admit<StreamCommand>, Expired> {
            Ok(Admit::Blocked(command))
        }

        fn on_done(
            &mut self,
            env: &mut Env<'_, Selected, Deadline>,
            selected: Selected,
        ) -> Result<(), Expired> {
            self.state = match selected {
                Selected::Accept => Handshake::Established {
                    server_name: Some("site.example"),
                    alpn: Some(b"example"),
                },
                Selected::Refuse => Handshake::Failed,
                Selected::FailWhenTaken => {
                    self.fail_on_take = true;
                    self.state
                }
                Selected::FailWithError => {
                    self.fail_on_advance = true;
                    self.fail_with_error = true;
                    self.state
                }
                Selected::FailWhenAdvanced => {
                    self.fail_on_advance = true;
                    self.state
                }
            };
            env.report(selected);
            self.keep_deadline(env);
            Ok(())
        }

        fn advance(&mut self, env: &mut Env<'_, Selected, Deadline>) -> Result<bool, Expired> {
            let failed = std::mem::take(&mut self.fail_on_advance);
            if failed {
                self.state = Handshake::Failed;
                // It stands for a handshake that read the hello and refused
                // it.
                env.took_input();
            }
            self.keep_deadline(env);
            if failed && std::mem::take(&mut self.fail_with_error) {
                return Err(Expired);
            }
            Ok(failed)
        }

        /// A handshake still pending when its timer goes off fails the
        /// connection.
        fn on_timer(
            &mut self,
            _: &mut Env<'_, Selected, Deadline>,
            _: Deadline,
        ) -> Result<(), Expired> {
            if !matches!(self.state, Handshake::Pending) {
                return Ok(());
            }
            self.state = Handshake::Failed;
            Err(Expired)
        }

        fn take_command(
            &mut self,
            _: &mut Env<'_, Self::Report, Self::Timer>,
        ) -> Option<StreamCommand> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<StreamEvent> {
            self.event.take()
        }

        fn take_urgent(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<StreamEvent> {
            if std::mem::take(&mut self.fail_on_take) {
                self.state = Handshake::Failed;
            }
            self.urgent.take()
        }

        fn take_work(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Select> {
            self.select.take()
        }
    }

    #[derive(fictionet_buf::Audit)]
    struct Application {
        ready: Arc<AtomicBool>,
        received: Vec<u8>,
        received_count: Arc<AtomicUsize>,
        ended: bool,
        reset: bool,
        written: u64,
    }

    impl Layer for Application {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = Infallible;
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if !self.ready.load(Ordering::Relaxed) {
                return Ok(Admit::Blocked(event));
            }
            match event {
                StreamEvent::Data(chunk) => {
                    self.received_count
                        .fetch_add(chunk.len(), Ordering::Relaxed);
                    self.received.extend_from_slice(&chunk);
                }
                StreamEvent::Ended => self.ended = true,
                StreamEvent::Written(n) => self.written += n,
                StreamEvent::Reset => self.reset = true,
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(
            &mut self,
            _: &mut Env<'_, Self::Report, Self::Timer>,
        ) -> Option<StreamCommand> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    fn application(
        builds: Arc<AtomicUsize>,
        ready: Arc<AtomicBool>,
    ) -> impl FnOnce(&Replacement) -> Option<Application> {
        move |tls| {
            assert_eq!(
                tls.handshake(),
                Handshake::Established {
                    server_name: Some("site.example"),
                    alpn: Some(b"example"),
                }
            );
            builds.fetch_add(1, Ordering::Relaxed);
            Some(Application {
                ready,
                received: Vec::new(),
                received_count: Arc::new(AtomicUsize::new(0)),
                ended: false,
                reset: false,
                written: 0,
            })
        }
    }

    #[test]
    fn replacement_defers_construction_and_preserves_plaintext_order() {
        let builds = Arc::new(AtomicUsize::new(0));
        let ready = Arc::new(AtomicBool::new(false));
        let secure = Secure::new(
            Replacement::new(),
            application(builds.clone(), ready.clone()),
        );
        let mut h = Harness::new(Seed::from_u64(42), secure);
        let chunks: &[&[u8]] = &[b"first", b"second", b"third"];
        h.push(chunks[0]).unwrap();
        h.push(chunks[1]).unwrap();
        assert_eq!(builds.load(Ordering::Relaxed), 0);
        assert!(h.layer().upper().is_none());
        assert!(matches!(h.work().unwrap(), Some(Side::Lower(Select))));
        assert!(h.work().unwrap().is_none());
        h.complete(Side::Lower(Selected::Accept)).unwrap();
        assert_eq!(builds.load(Ordering::Relaxed), 1);
        assert!(h.layer().upper().unwrap().received.is_empty());
        h.push(chunks[2]).unwrap();
        h.end().unwrap();
        ready.store(true, Ordering::Relaxed);
        h.settle().unwrap();
        assert_eq!(h.layer().upper().unwrap().received, chunks.concat());
        assert!(h.layer().upper().unwrap().ended);
        assert_eq!(builds.load(Ordering::Relaxed), 1);
        let reports: Vec<_> = h.driver(|driver, _| driver.observations().drain().collect()).unwrap();
        assert_eq!(reports, [Side::Lower(Selected::Accept)]);
        assert!(
            h.view().timers().is_empty(),
            "an established handshake has no deadline"
        );
    }

    #[test]
    fn failed_negotiation_delivers_control_to_the_established_application() {
        let ready = Arc::new(AtomicBool::new(true));
        let secure = Secure::new(
            Replacement::new(),
            application(Arc::new(AtomicUsize::new(0)), ready),
        );
        let mut h = fictionet::stdlib::layer::Driver::new(
            secure,
            fictionet::Stream::new(Seed::from_u64(46)),
            fictionet::stdlib::layer::Budget::unlimited(),
            Instant::ZERO,
        );
        let mut world = crate::stdlib::layer::LayerWorld::new(h.budget().limit());
        world
            .enter(h.now(), |room| {
                h.complete(room, Side::Lower(Selected::Accept))
            })
            .unwrap();
        world.enter(h.now(), |room| h.run(room)).unwrap();
        world
            .enter(h.now(), |room| {
                h.complete(room, Side::Lower(Selected::Refuse))
            })
            .unwrap();
        for event in [
            StreamEvent::Written(17),
            StreamEvent::Ended,
            StreamEvent::Reset,
        ] {
            assert!(matches!(
                world.enter(h.now(), |room| h.deliver(room, event)).unwrap(),
                Admit::Taken
            ));
            world.enter(h.now(), |room| h.run(room)).unwrap();
        }
        let app = h.layer().upper().unwrap();
        assert_eq!(app.written, 17);
        assert!(app.ended);
        assert!(app.reset);
    }

    #[test]
    fn a_lower_error_is_returned_after_delivering_its_last_controls() {
        let secure = Secure::new(
            Replacement::new(),
            application(
                Arc::new(AtomicUsize::new(0)),
                Arc::new(AtomicBool::new(true)),
            ),
        );
        let mut driver = fictionet::stdlib::layer::Driver::new(
            secure,
            fictionet::Stream::new(Seed::from_u64(48)),
            fictionet::stdlib::layer::Budget::unlimited(),
            Instant::ZERO,
        );
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        world
            .enter(driver.now(), |room| {
                driver.complete(room, Side::Lower(Selected::Accept))
            })
            .unwrap();
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        world.enter(driver.now(), |room| {
            driver.with_layer(room, |layer, _| {
                layer.chain.lower_mut().tls.urgent = Some(StreamEvent::Written(17));
            })
        });
        assert!(matches!(
            world
                .enter(driver.now(), |room| driver
                    .deliver(room, StreamEvent::Reset))
                .unwrap(),
            Admit::Taken
        ));
        world
            .enter(driver.now(), |room| {
                driver.complete(room, Side::Lower(Selected::FailWithError))
            })
            .unwrap();
        assert_eq!(
            world.enter(driver.now(), |room| driver.run(room)),
            Err(fictionet::stdlib::layer::DriverError::Layer(Side::Lower(
                Expired
            )))
        );
        let app = driver.layer().upper().unwrap();
        assert_eq!(app.written, 17);
        assert!(app.reset);
    }

    #[test]
    fn failure_stops_plaintext_waiting_for_the_application() {
        for failure in [
            Selected::Refuse,
            Selected::FailWhenAdvanced,
            Selected::FailWhenTaken,
        ] {
            let builds = Arc::new(AtomicUsize::new(0));
            let ready = Arc::new(AtomicBool::new(false));
            let secure = Secure::new(
                Replacement::new(),
                application(builds.clone(), ready.clone()),
            );
            let mut h = Harness::new(Seed::from_u64(45), secure);
            h.complete(Side::Lower(Selected::Accept)).unwrap();
            let received = h.layer().upper().unwrap().received_count.clone();
            h.push(b"authenticated but not yet delivered").unwrap();
            ready.store(true, Ordering::Relaxed);
            h.complete(Side::Lower(failure)).unwrap();
            h.settle().unwrap();
            assert_eq!(received.load(Ordering::Relaxed), 0);
            assert_eq!(builds.load(Ordering::Relaxed), 1);
            assert!(h.layer().upper().unwrap().received.is_empty());
        }
    }

    #[test]
    fn failed_replacement_never_constructs_an_application() {
        let builds = Arc::new(AtomicUsize::new(0));
        let secure = Secure::new(
            Replacement::new(),
            application(builds.clone(), Arc::new(AtomicBool::new(true))),
        );
        let mut h = Harness::new(Seed::from_u64(43), secure);
        h.push(b"plaintext waiting for negotiation").unwrap();
        h.complete(Side::Lower(Selected::Refuse)).unwrap();
        h.settle().unwrap();
        h.advance(Duration::from_secs(2)).unwrap();
        assert_eq!(builds.load(Ordering::Relaxed), 0);
        assert!(h.layer().upper().is_none());
        assert_eq!(h.layer().tls().handshake(), Handshake::Failed);
    }

    #[test]
    fn refusing_an_established_application_resets_once() {
        let secure = Secure::new(Replacement::new(), |_| None::<Application>);
        let mut h = Harness::new(Seed::from_u64(47), secure);
        h.complete(Side::Lower(Selected::Accept)).unwrap();
        assert!(h.layer().is_terminal());
        assert!(h.layer().upper().is_none());
        assert!(h.was_reset());
        h.settle().unwrap();
        assert!(h.driver(|driver, room| driver.take_command(room)).unwrap().is_none());
    }

    #[test]
    fn replacement_timer_and_error_types_reach_the_driver() {
        let builds = Arc::new(AtomicUsize::new(0));
        let secure = Secure::new(
            Replacement::new(),
            application(builds.clone(), Arc::new(AtomicBool::new(true))),
        );
        let mut h = Harness::new(Seed::from_u64(44), secure);
        h.settle().unwrap();
        assert_eq!(
            h.view().timers().get(&Side::Lower(Deadline)),
            Some(Instant::ZERO + DUE)
        );
        assert_eq!(h.advance(DUE), Err(Side::Lower(Expired)));
        assert_eq!(builds.load(Ordering::Relaxed), 0);
        assert!(h.layer().upper().is_none());
        assert_eq!(h.layer().tls().handshake(), Handshake::Failed);
    }
}
