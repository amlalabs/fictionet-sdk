use std::collections::VecDeque;

use fictionet::stdlib::layer::{
    Admit, Audit, CommandOf, Env, EventOf, Layer, Lower, OwnedWork, Port, Side, Upper, WorkOwner,
};

/// A layer that can reach a protocol boundary after which something else
/// runs on its carrier: a successful CONNECT, a WebSocket upgrade,
/// STARTTLS.
///
/// At the boundary the layer stops taking input it would decode under the
/// wrong protocol. It keeps the input it already took past the boundary,
/// and the commands it took but did not use. Once its last output (the
/// CONNECT response, the STARTTLS go-ahead) has been handed below,
/// [`handover`](Self::handover) gives all of that up, with the typed choice
/// of what comes next.
pub trait Handoff: Layer {
    /// What may come next: the successors this protocol can negotiate,
    /// with what was negotiated for them.
    type Next;

    /// The handover, once the boundary is reached and every output before
    /// it has been handed over; until then `None`. After it returns `Some`
    /// the layer is finished and is dropped.
    ///
    /// What the successor reads of it is the successor's choice
    /// ([`Successor::inherits`]): the successor of STARTTLS reads none of
    /// the plaintext a client pipelined after its request, however the
    /// old layer hands it over.
    fn handover(&mut self) -> Option<Handover<Self::Next, Self::Lower, Self::Upper>>;
}

/// A layer that can run after a [`Handoff`] layer whose
/// [`Next`](Handoff::Next) is `N`, in a [`Switch`].
pub trait Successor<N>: Layer + Sized {
    /// The successor made from what the old protocol negotiated.
    fn succeed(next: N) -> Self;

    /// Whether the successor reads `event`, which came from below before
    /// it took over, under the old protocol. The switch drops each event it
    /// does not read: what the old layer handed over, and what the old
    /// layer refused and the layer below still holds. By default it reads
    /// every one, as a tunnel after CONNECT reads the bytes the client sent
    /// behind its request.
    ///
    /// TLS after STARTTLS reads no data that came before it. Events it
    /// declines must come from below in one order, as data on a byte
    /// stream does. Write completions are counted apart from the data, so
    /// a successor reads them; the old layer hands over only once its
    /// writes are complete, so none of its own are left.
    fn inherits(event: &EventOf<Self::Lower>) -> bool {
        let _ = event;
        true
    }
}

/// What a finished layer hands its successor.
#[derive(Audit)]
pub struct Handover<N, L: Port, U: Port> {
    /// What comes next, as the old protocol negotiated it.
    pub next: N,
    /// Events from below that the old layer took and did not use, in
    /// order: the successor's first input.
    pub below: Vec<EventOf<L>>,
    /// Commands from above that the old layer took and did not use, in
    /// order.
    pub above: Vec<CommandOf<U>>,
}

#[derive(Audit)]
enum Phase<A, B> {
    First(A),
    Then(B),
}

/// `A` until it hands over, then the `B` made from what it negotiated: the
/// typed choice at a protocol boundary.
///
/// `B` is often an enum of the successors `A` may negotiate, such as a
/// tunnel or a WebSocket. Both have the same ports, so what is above and
/// below the switch does not change: a CONNECT inside TLS replaces the HTTP
/// layer, not TLS.
///
/// The switch moves the handover's leftovers to `B` once each, before
/// anything newer, and drops `A` with its timers and work. A write
/// completion or a reset ([`Port::urgent`]) passes the leftovers: it is
/// counted apart from the data, and `B` may be waiting for it before it
/// reads them. `A`'s timers are disarmed at the switch, and a result of `A`'s that arrives after it
/// is ignored. Events from below that came before the switch and that `B`
/// does not [inherit](Successor::inherits) never reach it, whether `A`
/// handed them over or refused them.
#[derive(Audit)]
pub struct Switch<A, B>
where
    A: Handoff,
    B: Successor<A::Next, Lower = A::Lower, Upper = A::Upper>,
{
    phase: Phase<A, B>,
    owner: WorkOwner,
    below: VecDeque<EventOf<A::Lower>>,
    above: VecDeque<CommandOf<A::Upper>>,
    /// The layer below holds an event from before the switch that `A`
    /// refused and `B` does not inherit. It offers that event again before
    /// any newer one.
    owed: bool,
    /// The rule an exploration broke, if any.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    control: SwitchControl,
}

/// One rule of [`Switch`] broken, or none. Only builds with the `explore`
/// feature have it; every other build runs the rules as they are.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SwitchControl {
    /// Every rule as it is.
    #[default]
    Correct,
    /// Newer input from below passes the leftovers the first layer handed
    /// over.
    NewerFirst,
}

/// The active phase, retained queues, ownership and refused-input marker.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SwitchKey<A, B, E, C> {
    phase: SwitchPhaseKey<A, B>,
    owner: bool,
    below: Vec<E>,
    below_capacity: usize,
    above: Vec<C>,
    above_capacity: usize,
    owed: bool,
    control: SwitchControl,
}

#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SwitchPhaseKey<A, B> {
    First(A),
    Then(B),
}

impl<A, B> Switch<A, B>
where
    A: Handoff,
    B: Successor<A::Next, Lower = A::Lower, Upper = A::Upper>,
{
    /// Captures the composition using complete keys supplied for each layer
    /// and port item. Outstanding work leases require a runner key and are
    /// rejected here. All storage projections share the caller's context.
    #[cfg(feature = "explore")]
    pub fn exploration_key<AK, BK, EK, CK>(
        &self,
        storage: &mut fictionet_buf::Exploration,
        first: impl FnOnce(&A, &mut fictionet_buf::Exploration) -> AK,
        then: impl FnOnce(&B, &mut fictionet_buf::Exploration) -> BK,
        mut event: impl FnMut(&EventOf<A::Lower>, &mut fictionet_buf::Exploration) -> EK,
        mut command: impl FnMut(&CommandOf<A::Upper>, &mut fictionet_buf::Exploration) -> CK,
    ) -> SwitchKey<AK, BK, EK, CK> {
        SwitchKey {
            phase: match &self.phase {
                Phase::First(layer) => SwitchPhaseKey::First(first(layer, storage)),
                Phase::Then(layer) => SwitchPhaseKey::Then(then(layer, storage)),
            },
            owner: self.owner.exploration_key(),
            below: self.below.iter().map(|item| event(item, storage)).collect(),
            below_capacity: self.below.capacity(),
            above: self
                .above
                .iter()
                .map(|item| command(item, storage))
                .collect(),
            above_capacity: self.above.capacity(),
            owed: self.owed,
            control: self.control,
        }
    }

    /// Starts with `first`.
    pub fn new(first: A) -> Switch<A, B> {
        assert!(first.depth() < super::MAX_DEPTH, "composition is too deep");
        Switch {
            owner: WorkOwner::new(),
            phase: Phase::First(first),
            below: VecDeque::new(),
            above: VecDeque::new(),
            owed: false,
            #[cfg(feature = "explore")]
            control: SwitchControl::Correct,
        }
    }

    /// Breaks one rule of the switch, for an exploration that must then
    /// find the property it keeps broken.
    #[cfg(feature = "explore")]
    pub fn exploration_control(&mut self, control: SwitchControl) {
        self.control = control;
    }

    /// The first layer, while it runs.
    pub fn first(&self) -> Option<&A> {
        match &self.phase {
            Phase::First(a) => Some(a),
            Phase::Then(_) => None,
        }
    }

    /// What the switch holds besides its layers, for explorations: whether
    /// it owes the drop of a refused event from before the switch, and the
    /// events and commands it holds for the successor.
    #[cfg(feature = "explore")]
    #[allow(clippy::type_complexity)]
    pub fn held(
        &self,
    ) -> (
        bool,
        &VecDeque<EventOf<A::Lower>>,
        &VecDeque<CommandOf<A::Upper>>,
    ) {
        (self.owed, &self.below, &self.above)
    }

    /// The successor, once it runs.
    pub fn then(&self) -> Option<&B> {
        match &self.phase {
            Phase::First(_) => None,
            Phase::Then(b) => Some(b),
        }
    }
}

/// Offers the first of `queue` to the successor. Returns whether anything
/// moved.
fn feed<T>(queue: &mut VecDeque<T>, admit: Admit<T>) -> bool {
    match admit {
        Admit::Taken | Admit::Closed(_) => true,
        Admit::Partial(rest) => {
            queue.push_front(rest);
            true
        }
        Admit::Blocked(item) => {
            queue.push_front(item);
            false
        }
    }
}

impl<A, B> Layer for Switch<A, B>
where
    A: Handoff,
    B: Successor<A::Next, Lower = A::Lower, Upper = A::Upper>,
{
    type Lower = A::Lower;
    type Upper = A::Upper;
    type Report = Side<A::Report, B::Report>;
    type Timer = Side<A::Timer, B::Timer>;
    type Work = OwnedWork<Side<A::Work, B::Work>>;
    type Done = Side<A::Done, B::Done>;
    type Error = Side<A::Error, B::Error>;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: EventOf<A::Lower>,
    ) -> Result<Admit<EventOf<A::Lower>>, Self::Error> {
        let leftovers_first = true;
        #[cfg(feature = "explore")]
        let leftovers_first = leftovers_first && self.control != SwitchControl::NewerFirst;
        match &mut self.phase {
            Phase::First(a) => {
                let declined = !B::inherits(&event);
                let admit = env
                    .scoped(a, Side::Lower, Lower, |a, env| a.on_event(env, event))
                    .map_err(Side::Lower)?;
                if declined {
                    self.owed = matches!(admit, Admit::Blocked(_) | Admit::Partial(_));
                }
                Ok(admit)
            }
            // What `A` refused before the switch comes again first, and
            // `B` does not read it.
            Phase::Then(_) if self.owed && !B::inherits(&event) => {
                self.owed = false;
                Ok(Admit::Taken)
            }
            // The old layer's leftovers go first; a completion or a reset
            // passes them, as it passes refused input anywhere.
            Phase::Then(_)
                if !self.below.is_empty() && !A::Lower::urgent(&event) && leftovers_first =>
            {
                Ok(Admit::Blocked(event))
            }
            Phase::Then(b) => env
                .scoped(b, Side::Upper, Upper, |b, env| b.on_event(env, event))
                .map_err(Side::Upper),
        }
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: CommandOf<A::Upper>,
    ) -> Result<Admit<CommandOf<A::Upper>>, Self::Error> {
        match &mut self.phase {
            Phase::First(a) => env
                .scoped(a, Side::Lower, Lower, |a, env| a.on_command(env, command))
                .map_err(Side::Lower),
            Phase::Then(_) if !self.above.is_empty() => Ok(Admit::Blocked(command)),
            Phase::Then(b) => env
                .scoped(b, Side::Upper, Upper, |b, env| b.on_command(env, command))
                .map_err(Side::Upper),
        }
    }

    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        match (&mut self.phase, timer) {
            (Phase::First(a), Side::Lower(t)) => env
                .scoped(a, Side::Lower, Lower, |a, env| a.on_timer(env, t))
                .map_err(Side::Lower),
            (Phase::Then(b), Side::Upper(t)) => env
                .scoped(b, Side::Upper, Upper, |b, env| b.on_timer(env, t))
                .map_err(Side::Upper),
            _ => Ok(()),
        }
    }

    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        match (&mut self.phase, done) {
            (Phase::First(a), Side::Lower(d)) => env
                .scoped(a, Side::Lower, Lower, |a, env| a.on_done(env, d))
                .map_err(Side::Lower),
            (Phase::Then(b), Side::Upper(d)) => env
                .scoped(b, Side::Upper, Upper, |b, env| b.on_done(env, d))
                .map_err(Side::Upper),
            _ => Ok(()),
        }
    }

    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        match &mut self.phase {
            Phase::First(a) => {
                let moved = env
                    .scoped(a, Side::Lower, Lower, |a, env| a.advance(env))
                    .map_err(Side::Lower)?;
                let Some(handover) = a.handover() else {
                    return Ok(moved);
                };
                self.below.extend(
                    handover
                        .below
                        .into_iter()
                        .filter(|event| B::inherits(event)),
                );
                self.above.extend(handover.above);
                let next = B::succeed(handover.next);
                assert!(env.fits_below(&next), "composition is too deep");
                self.owner = WorkOwner::new();
                env.scoped(a, Side::Lower, Lower, |layer, env| layer.cancel(env));
                self.phase = Phase::Then(next);
                // What `A` handed over is input the switch took.
                env.took_input();
                // `A` goes with its timers.
                env.disarm_where(|timer| matches!(timer, Side::Lower(_)));
                Ok(true)
            }
            Phase::Then(b) => {
                let mut moved = env
                    .scoped(b, Side::Upper, Upper, |b, env| b.advance(env))
                    .map_err(Side::Upper)?;
                if let Some(event) = self.below.pop_front() {
                    let admit = env
                        .scoped(b, Side::Upper, Upper, |b, env| b.on_event(env, event))
                        .map_err(Side::Upper)?;
                    let fed = feed(&mut self.below, admit);
                    if fed {
                        env.took_input();
                    }
                    moved |= fed;
                }
                if let Some(command) = self.above.pop_front() {
                    let admit = env
                        .scoped(b, Side::Upper, Upper, |b, env| b.on_command(env, command))
                        .map_err(Side::Upper)?;
                    let fed = feed(&mut self.above, admit);
                    if fed {
                        env.took_input();
                    }
                    moved |= fed;
                }
                Ok(moved)
            }
        }
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<CommandOf<A::Lower>> {
        match &mut self.phase {
            Phase::First(a) => env.scoped(a, Side::Lower, Lower, |a, env| a.take_command(env)),
            Phase::Then(b) => env.scoped(b, Side::Upper, Upper, |b, env| b.take_command(env)),
        }
    }

    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        match &mut self.phase {
            Phase::First(layer) => env.scoped(layer, Side::Lower, Lower, |layer, env| layer.cancel(env)),
            Phase::Then(layer) => env.scoped(layer, Side::Upper, Upper, |layer, env| layer.cancel(env)),
        }
        self.below.clear();
        self.above.clear();
        self.owner = WorkOwner::new();
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<A::Upper>> {
        match &mut self.phase {
            Phase::First(a) => _env.scoped(a, Side::Lower, Lower, |layer, env| layer.take_event(env)),
            Phase::Then(b) => _env.scoped(b, Side::Upper, Upper, |layer, env| layer.take_event(env)),
        }
    }

    fn take_urgent(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<A::Upper>> {
        match &mut self.phase {
            Phase::First(a) => _env.scoped(a, Side::Lower, Lower, |layer, env| layer.take_urgent(env)),
            Phase::Then(b) => _env.scoped(b, Side::Upper, Upper, |layer, env| layer.take_urgent(env)),
        }
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        let work = match &mut self.phase {
            Phase::First(a) => _env.scoped(a, Side::Lower, Lower, |layer, env| layer.take_work(env)).map(Side::Lower),
            Phase::Then(b) => _env.scoped(b, Side::Upper, Upper, |layer, env| layer.take_work(env)).map(Side::Upper),
        }?;
        Some(self.owner.own(work))
    }

    fn report_bytes(report: &Self::Report) -> Option<usize> {
        match report {
            Side::Lower(a) => A::report_bytes(a),
            Side::Upper(b) => B::report_bytes(b),
        }
    }

    fn depth(&self) -> usize {
        1 + match &self.phase {
            Phase::First(a) => a.depth(),
            Phase::Then(b) => b.depth(),
        }
    }

    fn is_terminal(&self) -> bool {
        match &self.phase {
            Phase::First(a) => a.is_terminal(),
            Phase::Then(b) => b.is_terminal(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::{Budget, ByteStream, Chunk, Driver, StreamCommand, StreamEvent};
    use crate::{Seed};
    use fictionet::time::Instant;
    use std::convert::Infallible;

    /// A layer past its boundary from the start, with two chunks of input
    /// it read past it to hand over.
    struct Finished {
        leftovers: Option<Vec<StreamEvent>>,
    }

    impl Layer for Finished {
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
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
            None
        }
        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
            None
        }
    }

    impl Handoff for Finished {
        type Next = ();
        fn handover(&mut self) -> Option<Handover<(), ByteStream, ByteStream>> {
            Some(Handover {
                next: (),
                below: self.leftovers.take()?,
                above: Vec::new(),
            })
        }
    }

    /// A successor that reads nothing until the transport has taken what
    /// it wrote, as HTTP/2 does at its output bound.
    struct Waiting {
        written: bool,
        read: Vec<u8>,
    }

    impl Successor<()> for Waiting {
        fn succeed((): ()) -> Waiting {
            Waiting {
                written: false,
                read: Vec::new(),
            }
        }
    }

    impl Layer for Waiting {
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
            Ok(match event {
                StreamEvent::Written(_) => {
                    self.written = true;
                    Admit::Taken
                }
                StreamEvent::Data(chunk) if self.written => {
                    self.read.extend_from_slice(&chunk);
                    Admit::Taken
                }
                event => Admit::Blocked(event),
            })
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
        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
            None
        }
    }

    #[test]
    fn a_write_completion_passes_the_leftovers_the_successor_waits_to_read() {
        let first = Finished {
            leftovers: Some(vec![
                StreamEvent::Data(Chunk::unpaid(b"first".to_vec())),
                StreamEvent::Data(Chunk::unpaid(b"second".to_vec())),
            ]),
        };
        let mut driver: Driver<Switch<Finished, Waiting>> = Driver::new(
            Switch::new(first),
            fictionet::Stream::new(Seed::from_u64(7)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        driver.run().unwrap();
        assert!(driver.layer().then().is_some(), "the switch handed over");
        // The successor refuses the leftovers until its writes complete;
        // the completion must not wait behind them.
        let admit = driver.deliver(StreamEvent::Written(3)).unwrap();
        assert!(
            matches!(admit, Admit::Taken),
            "the completion was held: {admit:?}"
        );
        driver.run().unwrap();
        assert_eq!(driver.layer().then().unwrap().read, b"firstsecond");
    }
}
