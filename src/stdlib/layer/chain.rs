use fictionet::stdlib::layer::{Admit, Audit, CommandOf, Env, EventOf, Layer, MAX_DEPTH, Side};
use fictionet::time::Instant;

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
/// The chain reports the earlier of its parts' deadlines. A part that does
/// nothing for its due timer, or is terminal and reports a deadline, ends
/// the stack with an error that names the part
/// ([`DriverError::Timer`](super::DriverError::Timer)). When a part's timer
/// no longer applies while the other part's is due, the chain's
/// [`on_timer`](Layer::on_timer) answers `true`, since its own deadline is
/// still due.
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
    lower_fired_last: bool,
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
    lower_fired_last: bool,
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
            lower_fired_last: self.lower_fired_last,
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
            lower_fired_last: false,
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
        env: &mut Env<'_, Self::Report>,
        event: EventOf<A::Lower>,
    ) -> Result<Admit<EventOf<A::Lower>>, Self::Error> {
        env.scoped(Side::Lower, |env| self.lower.on_event(env, event))
            .map_err(Side::Lower)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report>,
        command: CommandOf<B::Upper>,
    ) -> Result<Admit<CommandOf<B::Upper>>, Self::Error> {
        env.scoped(Side::Upper, |env| self.upper.on_command(env, command))
            .map_err(Side::Upper)
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report>,
        timer: Self::Timer,
    ) -> Result<bool, Self::Error> {
        self.lower_fired_last = matches!(timer, Side::Lower(_));
        // A part that breaks the deadline rule is noted with its own name,
        // and the driver ends the stack for it.
        let fired = match timer {
            Side::Lower(t) => {
                let fired = env
                    .scoped(Side::Lower, |env| self.lower.on_timer(env, t))
                    .map_err(Side::Lower)?;
                env.check_timer(&self.lower, fired);
                fired
            }
            Side::Upper(t) => {
                let fired = env
                    .scoped(Side::Upper, |env| self.upper.on_timer(env, t))
                    .map_err(Side::Upper)?;
                env.check_timer(&self.upper, fired);
                fired
            }
        };
        // The chain answers for itself: a part whose timer no longer
        // applies leaves the chain's deadline due when the other part's is.
        Ok(fired || env.is_due(self))
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        match done {
            Side::Lower(d) => env
                .scoped(Side::Lower, |env| self.lower.on_done(env, d))
                .map_err(Side::Lower),
            Side::Upper(d) => env
                .scoped(Side::Upper, |env| self.upper.on_done(env, d))
                .map_err(Side::Upper),
        }
    }

    fn advance(&mut self, env: &mut Env<'_, Self::Report>) -> Result<bool, Self::Error> {
        let mut moved = env
            .scoped(Side::Lower, |env| self.lower.advance(env))
            .map_err(Side::Lower)?;
        moved |= env
            .scoped(Side::Upper, |env| self.upper.advance(env))
            .map_err(Side::Upper)?;
        // An urgent event goes first, then whatever `A` has.
        if self.urgent.is_none() {
            self.urgent = self.lower.take_urgent();
        }
        if let Some(event) = self.urgent.take() {
            let admit = env
                .scoped(Side::Upper, |env| self.upper.on_event(env, event))
                .map_err(Side::Upper)?;
            moved |= offer(&mut self.urgent, admit);
        }
        if self.up.is_none() {
            self.up = self.lower.take_event();
            moved |= self.up.is_some();
        }
        if let Some(event) = self.up.take() {
            let admit = env
                .scoped(Side::Upper, |env| self.upper.on_event(env, event))
                .map_err(Side::Upper)?;
            moved |= offer(&mut self.up, admit);
        }
        if self.down.is_none() {
            self.down = env.scoped(Side::Upper, |env| self.upper.take_command(env));
            moved |= self.down.is_some();
        }
        if let Some(command) = self.down.take() {
            let admit = env
                .scoped(Side::Lower, |env| self.lower.on_command(env, command))
                .map_err(Side::Lower)?;
            moved |= offer(&mut self.down, admit);
        }
        Ok(moved)
    }

    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<CommandOf<A::Lower>> {
        env.scoped(Side::Lower, |env| self.lower.take_command(env))
    }

    fn take_event(&mut self) -> Option<EventOf<B::Upper>> {
        self.upper.take_event()
    }

    fn take_urgent(&mut self) -> Option<EventOf<B::Upper>> {
        self.upper.take_urgent()
    }

    fn take_work(&mut self) -> Option<Self::Work> {
        let work = if self.lower_worked_last {
            self.upper
                .take_work()
                .map(Side::Upper)
                .or_else(|| self.lower.take_work().map(Side::Lower))
        } else {
            self.lower
                .take_work()
                .map(Side::Lower)
                .or_else(|| self.upper.take_work().map(Side::Upper))
        };
        if let Some(ref work) = work {
            self.lower_worked_last = matches!(work, Side::Lower(_));
        }
        work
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

    fn waits_for_memory(&self) -> bool {
        self.lower.waits_for_memory() || self.upper.waits_for_memory()
    }

    fn deadline(&self) -> Option<(Instant, Self::Timer)> {
        let lower = self.lower.deadline();
        let upper = self.upper.deadline();
        match (lower, upper) {
            (Some((a, t)), Some((b, _))) if a < b || (a == b && !self.lower_fired_last) => {
                Some((a, Side::Lower(t)))
            }
            (_, Some((b, t))) => Some((b, Side::Upper(t))),
            (Some((a, t)), None) => Some((a, Side::Lower(t))),
            (None, None) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::{
        Budget, ByteStream, Driver, DriverError, StreamCommand, StreamEvent, TimerFault,
    };
    use crate::{Seed, SeededEntropy};
    use std::convert::Infallible;
    use std::sync::Arc;

    struct Clock(usize);
    impl Layer for Clock {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = Infallible;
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
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self) -> Option<StreamEvent> {
            None
        }
        fn deadline(&self) -> Option<(Instant, ())> {
            Some((Instant::ZERO, ()))
        }
        fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<bool, Infallible> {
            self.0 += 1;
            Ok(true)
        }
    }

    /// What a [`Tick`] does when its timer fires.
    #[derive(Clone, Copy)]
    enum Fire {
        /// Notes the time and arms the next millisecond.
        Acts,
        /// Breaks the deadline rule: does nothing and keeps the timer due.
        Stalls,
        /// The timer no longer applies: it disarms it and answers `false`.
        Lapses,
    }

    /// A byte-stream layer with one timer, first due at `next`, that does
    /// what `fire` says when it fires, noting when it acted.
    struct Tick {
        next: Option<Instant>,
        fire: Fire,
        fired: Vec<Instant>,
    }
    impl Tick {
        fn new(first_ms: u64, fire: Fire) -> Tick {
            Tick {
                next: Some(Instant::ZERO + std::time::Duration::from_millis(first_ms)),
                fire,
                fired: Vec::new(),
            }
        }
    }
    impl Layer for Tick {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = Infallible;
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
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self) -> Option<StreamEvent> {
            None
        }
        fn deadline(&self) -> Option<(Instant, ())> {
            self.next.map(|at| (at, ()))
        }
        fn on_timer(&mut self, env: &mut Env<'_, ()>, _: ()) -> Result<bool, Infallible> {
            match self.fire {
                Fire::Acts => {
                    self.fired.push(env.now());
                    self.next = Some(env.now() + std::time::Duration::from_millis(1));
                    Ok(true)
                }
                Fire::Stalls => Ok(false),
                Fire::Lapses => {
                    self.next = None;
                    Ok(false)
                }
            }
        }
    }

    /// Runs `driver` from deadline to deadline until 100 ms, or until it
    /// ends the stack.
    fn run_to_100ms<L: Layer>(driver: &mut Driver<L>) -> Result<(), DriverError<L::Error>> {
        let until = Instant::ZERO + std::time::Duration::from_millis(100);
        for _ in 0..1000 {
            driver.run()?;
            match driver.deadline() {
                Some(at) if at <= until => driver.set_now(at),
                _ => return Ok(()),
            }
        }
        panic!("time did not move");
    }

    /// A part stuck on its timer ends the stack with an error that names
    /// the part, at the time it was due, whichever side it is on. Until
    /// then the other part's timers fire at their times.
    #[test]
    fn a_part_stuck_on_its_timer_ends_the_stack_with_its_name() {
        let ms = |n: u64| Instant::ZERO + std::time::Duration::from_millis(n);
        for stuck_below in [true, false] {
            let (stuck, live) = (Tick::new(3, Fire::Stalls), Tick::new(1, Fire::Acts));
            let chain = if stuck_below {
                Chain::new(stuck, live)
            } else {
                Chain::new(live, stuck)
            };
            let mut driver = Driver::new(
                chain,
                Arc::new(SeededEntropy::new(Seed::from_u64(96))),
                Budget::new(1000),
                Instant::ZERO,
            );
            let error = run_to_100ms(&mut driver).unwrap_err();
            let DriverError::Timer { layer, fault } = error;
            assert!(layer.ends_with("::Tick"), "the part is named: {layer}");
            assert_eq!(fault, TimerFault::DueAndIdle);
            assert_eq!(driver.now(), ms(3));
            let live = if stuck_below {
                &driver.layer().upper().fired
            } else {
                &driver.layer().lower().fired
            };
            assert_eq!(*live, [ms(1), ms(2)]);
        }
    }

    /// A part stuck two chains deep, on either side of the outer chain,
    /// ends the stack with an error that names it, at the time it was due:
    /// the note made in the inner chain's call reaches the driver through
    /// the outer chain's. Until then the other parts' timers fire at their
    /// times.
    #[test]
    fn a_part_stuck_two_chains_deep_ends_the_stack_with_its_name() {
        let ms = |n: u64| Instant::ZERO + std::time::Duration::from_millis(n);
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
            let mut driver = Driver::new(
                chain,
                Arc::new(SeededEntropy::new(Seed::from_u64(95))),
                Budget::new(1000),
                Instant::ZERO,
            );
            match run_to_100ms(&mut driver) {
                Err(DriverError::Timer { layer, fault }) => {
                    assert!(layer.ends_with("::Tick"), "the part is named: {layer}");
                    assert_eq!(fault, TimerFault::DueAndIdle);
                }
                Err(DriverError::Layer(_)) => panic!("a layer failed"),
                Ok(()) => panic!("the stuck part did not end the stack"),
            }
            assert_eq!(
                driver.now(),
                Instant::ZERO + std::time::Duration::from_millis(3)
            );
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

    /// Without a stuck part, both parts' timers fire at their times.
    #[test]
    fn both_parts_timers_fire_at_their_times() {
        let mut driver = Driver::new(
            Chain::new(Tick::new(1, Fire::Acts), Tick::new(5, Fire::Acts)),
            Arc::new(SeededEntropy::new(Seed::from_u64(96))),
            Budget::new(1000),
            Instant::ZERO,
        );
        run_to_100ms(&mut driver).unwrap();
        assert_eq!(driver.layer().lower().fired.len(), 100);
        assert_eq!(driver.layer().upper().fired.len(), 96);
    }

    /// The chain answers a timer for itself. On either side, a part whose
    /// timer no longer applies answers `false`; the chain answers `true`
    /// while the other part's timer is due, and `false` once it is not. A
    /// driver then fires the other part's timer at the same time and ends
    /// the run with no fault.
    #[test]
    fn a_part_whose_timer_lapses_leaves_the_chain_answering_for_itself() {
        let ms = |n: u64| Instant::ZERO + std::time::Duration::from_millis(n);
        let entropy = SeededEntropy::new(Seed::from_u64(98));
        let budget = Budget::new(1000);
        for lapses_below in [true, false] {
            // The part that lapses is due first, so it is fired first.
            let chain = |other_ms| {
                let (lapses, acts) = (Tick::new(1, Fire::Lapses), Tick::new(other_ms, Fire::Acts));
                if lapses_below {
                    Chain::new(lapses, acts)
                } else {
                    Chain::new(acts, lapses)
                }
            };
            for (other_ms, other_due) in [(2, true), (9, false)] {
                let mut chain = chain(other_ms);
                let (_, timer) = chain.deadline().unwrap();
                assert_eq!(matches!(timer, Side::Lower(())), lapses_below);
                let mut observer = crate::stdlib::layer::Discard;
                let mut env = Env::new(ms(5), &entropy, &budget, &mut observer);
                let (answer, stuck) = env.noted(|env| chain.on_timer(env, timer));
                assert!(stuck.is_none());
                let answer = answer.unwrap();
                assert_eq!(answer, other_due, "other part due at {other_ms} ms");
                assert_eq!(
                    chain.deadline().is_some_and(|(at, _)| at <= ms(5)),
                    other_due
                );
            }
            let mut driver = Driver::new(
                chain(2),
                Arc::new(SeededEntropy::new(Seed::from_u64(98))),
                Budget::new(1000),
                ms(5),
            );
            driver.run().expect("a timer that lapses is not a fault");
            let acts = if lapses_below {
                &driver.layer().upper().fired
            } else {
                &driver.layer().lower().fired
            };
            assert_eq!(*acts, [ms(5)]);
            assert_eq!(driver.deadline(), Some(ms(6)));
        }
    }

    #[test]
    fn equally_due_timers_rotate_between_permanently_ready_layers() {
        let mut driver = Driver::new(
            Chain::new(Clock(0), Clock(0)),
            Arc::new(SeededEntropy::new(Seed::from_u64(95))),
            Budget::new(1000),
            Instant::ZERO,
        );
        driver.run().unwrap();
        let a = driver.layer().lower().0;
        let b = driver.layer().upper().0;
        assert!(a > 0 && b > 0);
        assert!(a.abs_diff(b) <= 1);
        assert!(driver.exhausted());
    }
}
