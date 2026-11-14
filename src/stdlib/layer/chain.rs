use fictionet::stdlib::layer::{
    Admit, Audit, CommandOf, Env, EventOf, Layer, Lower, MAX_DEPTH, Side, Upper,
};

/// `B` stacked on `A`: `A`'s upper port is `B`'s lower port.
///
/// The chain is itself a layer, from `A`'s lower port to `B`'s upper port,
/// so chains nest. It keeps both parts' events, timers, work and errors
/// apart with [`Side`]. Between the parts it holds at most one item each
/// way: what one part handed over and the other has not taken yet. While
/// `B` refuses the event it holds, `A`'s urgent events
/// ([`take_urgent`](Layer::take_urgent)) go past it, one at a time.
/// [`advance`](Layer::advance) moves those items in a loop, never by one
/// part calling the other. Dispatch recurses through the composition, whose
/// depth is bounded by [`MAX_DEPTH`].
///
/// The chain is [terminal](Layer::is_terminal) only when both parts are. A
/// lower part is terminal once its own end has gone down below, so the
/// chain ends when the part above does and the part below has finished
/// closing. A lower part with no terminal state keeps the chain alive until
/// the peer ends its side.
///
/// Each part arms its own timers, which the chain names by [`Side`], and
/// a timer goes to the part that armed it when it fires. A part that does
/// nothing for a timer holds up neither the other part nor itself: the
/// timer is gone once it has fired. A part that arms a timer for a time
/// not later than now ends the stack with an error that names the part
/// ([`DriverError::Timer`](super::DriverError::Timer)).
#[derive(Audit)]
pub struct Chain<A: Layer, B: Layer<Lower = A::Upper>> {
    lower: A,
    upper: B,
    /// An event `A` handed up that `B` has not taken.
    up: Option<EventOf<A::Upper>>,
    /// An urgent event `A` handed up past a refused one, that `B` has not
    /// taken yet.
    urgent: Option<EventOf<A::Upper>>,
    /// A command `B` handed down that `A` has not taken.
    down: Option<CommandOf<A::Upper>>,
    lower_worked_last: bool,
}

/// Both layers and every item retained between them, including scheduling turns.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChainKey<A, B, E, C> {
    lower: A,
    upper: B,
    up: Option<E>,
    urgent: Option<E>,
    down: Option<C>,
    lower_worked_last: bool,
}

impl<A: Layer, B: Layer<Lower = A::Upper>> Chain<A, B> {
    /// Captures retained items in the same storage graph as both layers.
    #[cfg(feature = "explore")]
    pub fn exploration_key<AK, BK, E, C>(
        &self,
        storage: &mut fictionet_buf::Exploration,
        lower: impl FnOnce(&A, &mut fictionet_buf::Exploration) -> AK,
        upper: impl FnOnce(&B, &mut fictionet_buf::Exploration) -> BK,
        mut event: impl FnMut(&EventOf<A::Upper>, &mut fictionet_buf::Exploration) -> E,
        mut command: impl FnMut(&CommandOf<A::Upper>, &mut fictionet_buf::Exploration) -> C,
    ) -> ChainKey<AK, BK, E, C> {
        ChainKey {
            lower: lower(&self.lower, storage),
            upper: upper(&self.upper, storage),
            up: self.up.as_ref().map(|value| event(value, storage)),
            urgent: self.urgent.as_ref().map(|value| event(value, storage)),
            down: self.down.as_ref().map(|value| command(value, storage)),
            lower_worked_last: self.lower_worked_last,
        }
    }

    /// `upper` on top of `lower`.
    pub fn new(lower: A, upper: B) -> Chain<A, B> {
        assert!(
            lower.depth().max(upper.depth()) < MAX_DEPTH,
            "composition depth exceeded"
        );
        Chain {
            lower,
            upper,
            up: None,
            urgent: None,
            down: None,
            lower_worked_last: false,
        }
    }

    /// Discards buffered events that no longer belong to the upper protocol.
    /// The lower layer must separately discard any events it still owns.
    /// Returns whether an event was discarded.
    pub fn retain_events(&mut self, mut keep: impl FnMut(&EventOf<A::Upper>) -> bool) -> bool {
        let mut discarded = false;
        for slot in [&mut self.up, &mut self.urgent] {
            if slot.as_ref().is_some_and(|event| !keep(event)) {
                *slot = None;
                discarded = true;
            }
        }
        discarded
    }

    /// What the chain holds between its parts, for explorations: the event
    /// handed up and the urgent one past it that the upper part has not
    /// taken, the command handed down that the lower part has not taken,
    /// and which part worked last.
    #[cfg(feature = "explore")]
    #[allow(clippy::type_complexity)]
    pub fn held(
        &self,
    ) -> (
        Option<&EventOf<A::Upper>>,
        Option<&EventOf<A::Upper>>,
        Option<&CommandOf<A::Upper>>,
        bool,
    ) {
        (
            self.up.as_ref(),
            self.urgent.as_ref(),
            self.down.as_ref(),
            self.lower_worked_last,
        )
    }

    /// The lower part.
    pub fn lower(&self) -> &A {
        &self.lower
    }

    /// The upper part.
    pub fn upper(&self) -> &B {
        &self.upper
    }

    /// The lower part.
    pub fn lower_mut(&mut self) -> &mut A {
        &mut self.lower
    }

    /// The upper part.
    pub fn upper_mut(&mut self) -> &mut B {
        &mut self.upper
    }
}

/// Offers `item` to a part and keeps what it hands back. Returns whether
/// anything moved. What a closed input refuses is dropped: it will never be
/// taken.
fn offer<T>(slot: &mut Option<T>, admit: Admit<T>) -> bool {
    match admit {
        Admit::Taken | Admit::Closed(_) => true,
        Admit::Partial(rest) => {
            *slot = Some(rest);
            true
        }
        Admit::Blocked(item) => {
            *slot = Some(item);
            false
        }
    }
}

/// The chain's environment: its reports and timers by [`Side`].
type ChainEnv<'e, A, B> = Env<
    'e,
    Side<<A as Layer>::Report, <B as Layer>::Report>,
    Side<<A as Layer>::Timer, <B as Layer>::Timer>,
>;

impl<A: Layer, B: Layer<Lower = A::Upper>> Chain<A, B> {
    /// Calls the lower part, one level down, with its reports, timers and
    /// errors on the lower side.
    fn below<R, E>(
        lower: &mut A,
        env: &mut ChainEnv<'_, A, B>,
        call: impl FnOnce(&mut A, &mut Env<'_, A::Report, A::Timer>) -> Result<R, E>,
    ) -> Result<R, Side<E, B::Error>> {
        env.scoped(lower, Side::Lower, Lower, call)
            .map_err(Side::Lower)
    }

    /// Calls the upper part, as [`below`](Self::below) calls the lower.
    fn above<R, E>(
        upper: &mut B,
        env: &mut ChainEnv<'_, A, B>,
        call: impl FnOnce(&mut B, &mut Env<'_, B::Report, B::Timer>) -> Result<R, E>,
    ) -> Result<R, Side<A::Error, E>> {
        env.scoped(upper, Side::Upper, Upper, call)
            .map_err(Side::Upper)
    }
}

impl<A: Layer, B: Layer<Lower = A::Upper>> Layer for Chain<A, B> {
    type Lower = A::Lower;
    type Upper = B::Upper;
    type Report = Side<A::Report, B::Report>;
    type Timer = Side<A::Timer, B::Timer>;
    type Work = Side<A::Work, B::Work>;
    type Done = Side<A::Done, B::Done>;
    type Error = Side<A::Error, B::Error>;

    fn on_event(
        &mut self,
        env: &mut ChainEnv<'_, A, B>,
        event: EventOf<A::Lower>,
    ) -> Result<Admit<EventOf<A::Lower>>, Self::Error> {
        Self::below(&mut self.lower, env, |a, env| a.on_event(env, event))
    }

    fn on_command(
        &mut self,
        env: &mut ChainEnv<'_, A, B>,
        command: CommandOf<B::Upper>,
    ) -> Result<Admit<CommandOf<B::Upper>>, Self::Error> {
        Self::above(&mut self.upper, env, |b, env| b.on_command(env, command))
    }

    /// The timer goes to the part that armed it.
    fn on_timer(
        &mut self,
        env: &mut ChainEnv<'_, A, B>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        match timer {
            Side::Lower(t) => Self::below(&mut self.lower, env, |a, env| a.on_timer(env, t)),
            Side::Upper(t) => Self::above(&mut self.upper, env, |b, env| b.on_timer(env, t)),
        }
    }

    fn on_done(
        &mut self,
        env: &mut ChainEnv<'_, A, B>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        match done {
            Side::Lower(d) => Self::below(&mut self.lower, env, |a, env| a.on_done(env, d)),
            Side::Upper(d) => Self::above(&mut self.upper, env, |b, env| b.on_done(env, d)),
        }
    }

    fn advance(&mut self, env: &mut ChainEnv<'_, A, B>) -> Result<bool, Self::Error> {
        let mut moved = Self::below(&mut self.lower, env, |a, env| a.advance(env))?;
        moved |= Self::above(&mut self.upper, env, |b, env| b.advance(env))?;
        let mut shifted = false;
        // An urgent event goes first, then whatever `A` has.
        if self.urgent.is_none() {
            self.urgent = env.scoped(&mut self.lower, Side::Lower, Lower, |layer, env| layer.take_urgent(env));
        }
        if let Some(event) = self.urgent.take() {
            let admit = Self::above(&mut self.upper, env, |b, env| b.on_event(env, event))?;
            shifted |= offer(&mut self.urgent, admit);
        }
        if self.up.is_none() {
            self.up = env.scoped(&mut self.lower, Side::Lower, Lower, |layer, env| layer.take_event(env));
            shifted |= self.up.is_some();
        }
        if let Some(event) = self.up.take() {
            let admit = Self::above(&mut self.upper, env, |b, env| b.on_event(env, event))?;
            shifted |= offer(&mut self.up, admit);
        }
        if self.down.is_none() {
            self.down = env.scoped(&mut self.upper, Side::Upper, Upper, |b, env| {
                b.take_command(env)
            });
            shifted |= self.down.is_some();
        }
        if let Some(command) = self.down.take() {
            let admit = Self::below(&mut self.lower, env, |a, env| a.on_command(env, command))?;
            shifted |= offer(&mut self.down, admit);
        }
        // An item taken from one part, or admitted by the other, is input
        // the chain took.
        if shifted {
            env.took_input();
        }
        Ok(moved || shifted)
    }

    fn take_command(&mut self, env: &mut ChainEnv<'_, A, B>) -> Option<CommandOf<A::Lower>> {
        env.scoped(&mut self.lower, Side::Lower, Lower, |a, env| {
            a.take_command(env)
        })
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<B::Upper>> {
        _env.scoped(&mut self.upper, Side::Upper, Upper, |layer, env| layer.take_event(env))
    }

    fn take_urgent(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<B::Upper>> {
        _env.scoped(&mut self.upper, Side::Upper, Upper, |layer, env| layer.take_urgent(env))
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        let first = if self.lower_worked_last {
            _env.scoped(&mut self.upper, Side::Upper, Upper, |layer, env| layer.take_work(env)).map(Side::Upper)
        } else {
            _env.scoped(&mut self.lower, Side::Lower, Lower, |layer, env| layer.take_work(env)).map(Side::Lower)
        };
        let work = first.or_else(|| if self.lower_worked_last {
            _env.scoped(&mut self.lower, Side::Lower, Lower, |layer, env| layer.take_work(env)).map(Side::Lower)
        } else {
            _env.scoped(&mut self.upper, Side::Upper, Upper, |layer, env| layer.take_work(env)).map(Side::Upper)
        });
        if let Some(ref work) = work {
            self.lower_worked_last = matches!(work, Side::Lower(_));
        }
        work
    }

    fn cancel(&mut self, env: &mut ChainEnv<'_, A, B>) {
        env.scoped(&mut self.lower, Side::Lower, Lower, |layer, env| layer.cancel(env));
        env.scoped(&mut self.upper, Side::Upper, Upper, |layer, env| layer.cancel(env));
        self.up = None;
        self.down = None;
        self.urgent = None;
    }

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        match report {
            Side::Lower(report) => A::report_bytes(report),
            Side::Upper(report) => B::report_bytes(report),
        }
    }

    fn depth(&self) -> usize {
        1 + self.lower.depth().max(self.upper.depth())
    }

    /// Terminal once both parts are: a lower part that is still closing,
    /// as a QUIC connection drains, keeps the chain and its timers alive.
    fn is_terminal(&self) -> bool {
        self.lower.is_terminal() && self.upper.is_terminal()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::{
        Budget, ByteStream, Driver, DriverError, StreamCommand, StreamEvent,
    };
    use crate::{Seed};
    use fictionet::time::Instant;
    use std::convert::Infallible;

    fn ms(n: u64) -> Instant {
        Instant::ZERO + std::time::Duration::from_millis(n)
    }

    /// What a [`Tick`] does when its timer fires.
    #[derive(Clone, Copy)]
    enum Fire {
        /// Notes the time and arms the next millisecond.
        Acts,
        /// Asks for its timer again at the same time, which is refused:
        /// the part would be due for ever.
        Stalls,
        /// Does nothing: the timer's purpose has gone.
        Ignores,
    }

    /// A byte-stream layer with one timer, armed in its first advance for
    /// `first`, that does what `fire` says when it fires, noting when it
    /// acted.
    struct Tick {
        first: Option<Instant>,
        fire: Fire,
        fired: Vec<Instant>,
        ended: bool,
    }
    impl Tick {
        fn new(first_ms: u64, fire: Fire) -> Tick {
            Tick {
                first: Some(ms(first_ms)),
                fire,
                fired: Vec::new(),
                ended: false,
            }
        }
    }
    impl Layer for Tick {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            Ok(Admit::Blocked(event))
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            command: StreamCommand,
        ) -> Result<Admit<StreamCommand>, Infallible> {
            Ok(Admit::Blocked(command))
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if let Some(at) = self.first.take() {
                let _ = env.arm((), at);
            }
            Ok(false)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
            None
        }
        fn is_terminal(&self) -> bool {
            self.ended
        }
        fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
            match self.fire {
                Fire::Acts => {
                    self.fired.push(env.now());
                    let _ = env.arm((), env.now() + std::time::Duration::from_millis(1));
                }
                Fire::Stalls => {
                    let _ = env.arm((), env.now());
                }
                Fire::Ignores => {}
            }
            Ok(())
        }
    }

    fn driver<L: Layer>(chain: L) -> Driver<L> {
        Driver::new(
            chain,
            fictionet::Stream::new(Seed::from_u64(96)),
            Budget::new(1000),
            Instant::ZERO,
        )
    }

    /// Runs `driver` from deadline to deadline until 100 ms, or until it
    /// ends the stack. Every timer is armed for a later time, so time
    /// moves on each round.
    fn run_to_100ms<L: Layer>(driver: &mut Driver<L>) -> Result<(), DriverError<L::Error>> {
        loop {
            driver.run()?;
            match driver.deadline() {
                Some(at) if at <= ms(100) => {
                    assert!(at > driver.now(), "time moves");
                    driver.set_now(at);
                }
                _ => return Ok(()),
            }
        }
    }

    /// A part that asks for its timer at a time that has come ends the
    /// stack with an error that names the part, at the time it was due,
    /// whichever side it is on. Until then the other part's timers fire
    /// at their times.
    #[test]
    fn a_part_stuck_on_its_timer_ends_the_stack_with_its_name() {
        for stuck_below in [true, false] {
            let (stuck, live) = (Tick::new(3, Fire::Stalls), Tick::new(1, Fire::Acts));
            let chain = if stuck_below {
                Chain::new(stuck, live)
            } else {
                Chain::new(live, stuck)
            };
            let mut driver = driver(chain);
            let error = run_to_100ms(&mut driver).unwrap_err();
            let DriverError::Timer { layer, refused } = error else {
                panic!("the stack ended for another reason: {error:?}");
            };
            assert!(layer.ends_with("::Tick"), "the part is named: {layer}");
            assert_eq!((refused.at, refused.now), (ms(3), ms(3)));
            assert_eq!(driver.now(), ms(3));
            let live = if stuck_below {
                &driver.layer().upper().fired
            } else {
                &driver.layer().lower().fired
            };
            assert_eq!(live[..2], [ms(1), ms(2)]);
            assert!(live.iter().all(|at| *at <= ms(3)), "{live:?}");
        }
    }

    /// A part stuck two chains deep, on either side of the outer chain,
    /// ends the stack with an error that names it, at the time it was due.
    /// Until then the other parts' timers fire at their times.
    #[test]
    fn a_part_stuck_two_chains_deep_ends_the_stack_with_its_name() {
        let inner = || Chain::new(Tick::new(3, Fire::Stalls), Tick::new(1, Fire::Acts));
        // A live part fired at each millisecond before the fault, and none
        // after it.
        let live_until_3ms = |fired: &Vec<Instant>| {
            assert_eq!(fired[..2], [ms(1), ms(2)]);
            assert!(fired.iter().all(|at| *at <= ms(3)), "{fired:?}");
        };
        /// Runs `chain` until it ends, which must be for a stuck `Tick`
        /// at 3 ms.
        fn ends_stuck_at_3ms<L: Layer>(chain: L) -> Driver<L> {
            let mut driver = driver(chain);
            match run_to_100ms(&mut driver) {
                Err(DriverError::Timer { layer, refused }) => {
                    assert!(layer.ends_with("::Tick"), "the part is named: {layer}");
                    assert_eq!(refused.at, ms(3));
                }
                Err(DriverError::Layer(_)) => panic!("a layer failed"),
                Err(DriverError::Unmoved { layer }) => {
                    panic!("{layer} reported a change with nothing moved")
                }
                Ok(()) => panic!("the stuck part did not end the stack"),
            }
            assert_eq!(driver.now(), ms(3));
            driver
        }

        let above = ends_stuck_at_3ms(Chain::new(Tick::new(1, Fire::Acts), inner()));
        let chain = above.layer();
        live_until_3ms(&chain.lower().fired);
        live_until_3ms(&chain.upper().upper().fired);

        let below = ends_stuck_at_3ms(Chain::new(inner(), Tick::new(1, Fire::Acts)));
        let chain = below.layer();
        live_until_3ms(&chain.upper().fired);
        live_until_3ms(&chain.lower().upper().fired);
    }

    /// Both parts' timers fire at their times.
    #[test]
    fn both_parts_timers_fire_at_their_times() {
        let mut driver = driver(Chain::new(
            Tick::new(1, Fire::Acts),
            Tick::new(5, Fire::Acts),
        ));
        run_to_100ms(&mut driver).unwrap();
        assert_eq!(driver.layer().lower().fired.len(), 100);
        assert_eq!(driver.layer().upper().fired.len(), 96);
    }

    /// Timers of both parts due at one time both fire in the run at that
    /// time, in the order they were armed: neither part holds up the
    /// other.
    #[test]
    fn timers_of_both_parts_due_together_fire_in_one_run() {
        let mut driver = driver(Chain::new(
            Tick::new(2, Fire::Acts),
            Tick::new(2, Fire::Acts),
        ));
        driver.run().unwrap();
        driver.set_now(ms(2));
        driver.run().unwrap();
        assert_eq!(driver.layer().lower().fired, [ms(2)]);
        assert_eq!(driver.layer().upper().fired, [ms(2)]);
        assert_eq!(driver.deadline(), Some(ms(3)));
    }

    /// A layer that has ended and does nothing for its timer, under or over
    /// a live one, holds up neither: its timer is gone once it fired, the
    /// live part's timers still fire at their times, and the chain stays
    /// alive while the live part is.
    #[test]
    fn an_ended_part_that_ignores_its_timer_holds_up_the_live_one() {
        for ended_below in [true, false] {
            let mut ended = Tick::new(2, Fire::Ignores);
            ended.ended = true;
            let live = Tick::new(1, Fire::Acts);
            let chain = if ended_below {
                Chain::new(ended, live)
            } else {
                Chain::new(live, ended)
            };
            let mut driver = driver(chain);
            run_to_100ms(&mut driver).unwrap();
            let chain = driver.layer();
            assert!(!chain.is_terminal());
            let (live, ended) = if ended_below {
                (chain.upper(), chain.lower())
            } else {
                (chain.lower(), chain.upper())
            };
            assert_eq!(live.fired.len(), 100);
            assert_eq!(live.fired[..3], [ms(1), ms(2), ms(3)]);
            assert!(ended.fired.is_empty());
        }
    }
}
