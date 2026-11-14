use std::sync::Arc;
use std::task::Waker;

use fictionet::Stream;
use fictionet::stdlib::layer::{
    Admit, Audit, Budget, Charge, ChargedDeque, CommandOf, Env, EventOf, Held, Layer, NotAfterNow,
    Observe, Refusals, Refused, Timetable, Waiter, WakeTarget,
};
use fictionet::time::Instant;
use fictionet::world::{Room, TURN};
use fictionet_buf::{StackWake, TaskHold};

/// How many reports a driver keeps before it counts instead.
const KEPT: usize = 1024;

/// A layer's reports, as many as there is room for, and a count of the
/// ones there was no room for. Reports never hold up the protocol.
///
/// The store has a byte budget of its own, apart from the connection's:
/// each report kept is charged what it holds, and the queue its places.
#[derive(Debug)]
pub struct Observations<E> {
    kept: ChargedDeque<(E, Charge)>,
    budget: Budget,
    heap_bytes: fn(&E) -> Option<usize>,
    omitted: u64,
}

impl<E> Observations<E> {
    /// An empty store with an item limit. Unmeasured reports are omitted;
    /// use [`bounded`](Self::bounded) to supply their allocation bound.
    pub fn new(limit: usize) -> Observations<E> {
        Observations::bounded(limit, 256 * 1024, |_| None)
    }

    /// Bound report retention with a separate byte budget and an allocation
    /// size function. The function must include all retained backing storage.
    pub fn bounded(limit: usize, bytes: usize, heap_bytes: fn(&E) -> Option<usize>) -> Self {
        let budget = Budget::new(bytes);
        Self {
            kept: ChargedDeque::new(&budget, limit),
            budget,
            heap_bytes,
            omitted: 0,
        }
    }

    /// Bytes reserved for report slots and retained payloads.
    pub fn used(&self) -> usize {
        self.budget.used()
    }

    /// Takes the kept reports, oldest first, making room for more.
    pub fn drain(&mut self) -> impl Iterator<Item = E> + '_ {
        self.kept.drain(..).map(|(event, _charge)| event)
    }

    /// The kept reports, oldest first.
    pub fn iter(&self) -> impl Iterator<Item = &E> + '_ {
        self.kept.iter().map(|(event, _)| event)
    }

    /// How many reports came while there was no room.
    pub fn omitted(&self) -> u64 {
        self.omitted
    }
}

/// The store holds the charges of its own budget, each kept report's and
/// its places', and what its reports hold: a report may keep bytes another
/// budget pays for, such as the head of a request it describes.
impl<E: Audit> Audit for Observations<E> {
    fn audit(&self, held: &mut Held) {
        self.kept.audit(held);
    }
}

impl<E> Observe<E> for Observations<E> {
    /// Charges what the report holds first, then its place, so the
    /// queue's growth never takes the room the report needs.
    fn observe(&mut self, event: E) {
        if self.kept.len() < self.kept.most()
            && let Some(bytes) = (self.heap_bytes)(&event)
            && let Some(charge) = self.budget.charge(bytes)
            && let Some(place) = self.kept.place()
        {
            place.push_back((event, charge));
            return;
        }
        self.omitted = self.omitted.saturating_add(1);
    }

    /// A store that keeps no reports wants none made, so none is counted
    /// in [`omitted`](Self::omitted) either.
    fn interested(&self) -> bool {
        self.kept.most() > 0
    }
}

/// Why [`Driver::run`] ended a stack.
#[derive(Debug, PartialEq, Eq)]
pub enum DriverError<E> {
    /// A layer gave up on the connection with this error.
    Layer(E),
    /// A layer armed a timer for a time not later than now
    /// ([`Env::arm`]): it would be due again as soon as it fired, and
    /// nothing would move time on.
    Timer {
        /// The type name of the layer that armed it: the part that did,
        /// within a layer made of parts, or else the stack.
        layer: &'static str,
        /// The time it asked for, and the time of its call.
        refused: NotAfterNow,
    },
    /// A layer reported a change from [`Layer::advance`] with no input
    /// taken, no output made and no timer fired: it would be advanced
    /// again at the same time for ever, and nothing would move time on.
    Unmoved {
        /// The type name of the stack, for the report.
        layer: &'static str,
    },
}

impl<E: core::fmt::Display> core::fmt::Display for DriverError<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DriverError::Layer(e) => e.fmt(f),
            DriverError::Timer { layer, refused } => write!(f, "{layer} armed {refused}"),
            DriverError::Unmoved { layer } => {
                write!(f, "{layer} reported a change with nothing moved")
            }
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for DriverError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            DriverError::Layer(e) => Some(e),
            DriverError::Timer { .. } | DriverError::Unmoved { .. } => None,
        }
    }
}

impl<E> From<Refused> for DriverError<E> {
    fn from(Refused { layer, refused }: Refused) -> Self {
        DriverError::Timer { layer, refused }
    }
}

/// Runs one stack, with no I/O: whatever owns the carrier offers it input
/// and takes its output, and the driver does the rest.
///
/// [`run`](Self::run) fires due timers before anything else, then advances
/// the stack, a bounded number of steps at a time. The driver holds at most
/// one item of output each way that the carrier has not taken, with its
/// cursor if the carrier took part of it; the layer keeps the rest. Input
/// the stack refuses goes back to the caller, who still owns it.
///
/// The driver keeps the stack's timers ([`Timetable`]): its layers arm
/// them through their [`Env`], and [`deadline`](Self::deadline) is the
/// earliest, which whatever runs the stack waits for. Firing a timer takes
/// it out, and every timer is armed for a time later than the call that
/// armed it, so once a run has fired what was due, the deadline is later
/// than now or there is none. A stack that is terminal has no timers.
///
/// The live runtime and [`Harness`](super::Harness) both drive stacks with
/// this.
pub struct Driver<L: Layer> {
    layer: L,
    entropy: Stream,
    budget: Budget,
    now: Instant,
    observed: Observations<L::Report>,
    /// The stack's armed timers.
    timers: Timetable<L::Timer>,
    below: Option<CommandOf<L::Lower>>,
    above: Option<EventOf<L::Upper>>,
    /// An urgent event that went past the refused one above, refused too.
    urgent: Option<EventOf<L::Upper>>,
    steps: usize,
    exhausted: bool,
    /// What a layer's [`Env::waker`] wakes in the end, and what the budget
    /// wakes when memory frees after a refused charge: it notes that the
    /// stack should run ([`woken`](Self::woken)), and wakes the task that
    /// runs it. Cleared when a [`run`](Self::run) begins.
    wake: Arc<StackWake>,
    /// The budget's waiter for `wake`.
    waiter: Waiter,
    /// The waker of the task that `wake` wakes, as last set. The driver
    /// owns it here, and `wake`, which the budget's list may keep after
    /// the driver is gone, only reaches it.
    task: TaskHold,
}

/// A driver holds its stack, the output each way the carrier has not
/// taken, and its store of reports.
impl<L: Layer + Audit> Audit for Driver<L>
where
    CommandOf<L::Lower>: Audit,
    EventOf<L::Upper>: Audit,
    L::Report: Audit,
{
    fn audit(&self, held: &mut Held) {
        self.layer.audit(held);
        self.below.audit(held);
        self.above.audit(held);
        self.urgent.audit(held);
        self.observed.audit(held);
    }
}

/// An environment for one call to the driver's stack under its owner.
macro_rules! env {
    ($driver:ident, $room:expr) => {{
        Env::in_stack(
            $driver.now,
            &mut $driver.entropy,
            &$driver.budget,
            &mut $driver.observed,
            &$driver.wake,
            &mut $driver.timers,
            core::any::type_name::<L>(),
            $room,
        )
    }};
}

impl<L: Layer> Driver<L> {
    /// Drives `layer` at time `now`, drawing from `entropy` and charging
    /// `budget` through a [view](Budget::view) of its own: the stack's
    /// refusals are its own record, which its runner reads, and another
    /// stack's refusals on the same count never show in it.
    ///
    /// The composition's depth is checked here and wherever it grows: when
    /// a stack is boxed, and, against the depth left where the new part
    /// sits ([`Env::fits_below`]), when a later layer is set, when a switch
    /// hands over and when a child is made. No call walks the stack for it.
    pub fn new(layer: L, entropy: Stream, budget: Budget, now: Instant) -> Driver<L> {
        assert!(layer.depth() <= super::MAX_DEPTH, "composition is too deep");
        let task = TaskHold::new();
        let wake = Arc::new(StackWake::new(&task));
        Driver {
            layer,
            entropy,
            budget: budget.view(),
            now,
            observed: Observations {
                heap_bytes: L::report_bytes,
                ..Observations::new(KEPT)
            },
            timers: Timetable::new(),
            below: None,
            above: None,
            urgent: None,
            steps: TURN,
            exhausted: false,
            waiter: Waiter::new(WakeTarget::Stack(wake.clone())),
            wake,
            task,
        }
    }

    /// Where the count of charges the stack's budget refused stands. A
    /// runner takes this at the start of each round, to hand to
    /// [`wake_when_freed`](Self::wake_when_freed) after it.
    pub fn refusals(&self) -> Refusals {
        self.budget.refusals()
    }

    /// Gets the stack run again once memory frees, if its budget refused a
    /// charge since `since`: the runner's last round, which ended with
    /// nothing moving. A layer whose charge was refused tries again when it
    /// is next advanced (rule 9), so the runner calls this before it waits,
    /// and the release that leaves room for the refused charge marks the
    /// stack [`woken`](Self::woken) and wakes the task
    /// ([`set_waker`](Self::set_waker)). When nothing was refused it does
    /// nothing; when memory was freed after the refusal already, the stack
    /// is woken at once. Children of [`Children`](super::Children) with
    /// budgets of their own wait on those themselves.
    pub fn wake_when_freed(&self, since: Refusals) {
        self.budget.wake_when_freed(&self.waiter, since);
    }

    /// `task` runs the stack from now on: a layer that wakes its
    /// [`Env::waker`] wakes it. A runner that waits says so each time it
    /// is polled. Until a runner says, a wake is only noted
    /// ([`woken`](Self::woken)).
    pub fn set_waker(&mut self, task: &Waker) {
        self.task.set(task);
    }

    /// Whether a layer woke its [`Env::waker`] since the last
    /// [`run`](Self::run) began: the stack has something to do although
    /// no input, output or timer says so.
    pub fn woken(&self) -> bool {
        self.wake.woken()
    }

    /// Draws from `entropy` and reads `now` from here on, as a harness that
    /// joins a world does before anything runs.
    pub(super) fn rebind(&mut self, entropy: Stream, now: Instant) {
        self.entropy = entropy;
        self.now = now;
    }

    /// Keeps at most `limit` reports from now on. With none kept, the stack
    /// makes none ([`Env::observing`]).
    pub fn keep_observations(&mut self, limit: usize) {
        self.observed.kept.set_most(limit);
    }

    /// The stack.
    pub fn layer(&self) -> &L {
        &self.layer
    }

    /// Calls `body` on the stack with an environment for it, as the
    /// driver's own entry points do: for a test, or a runner, that calls a
    /// layer's own methods that take one. A timer the call refuses ends
    /// the stack at the next [`run`](Self::run).

    pub fn with_layer<R>(
        &mut self,
        room: Room<'_>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R {
        let mut env = env!(self, room);
        body(&mut self.layer, &mut env)
    }

    /// The time the driver last read.
    pub fn now(&self) -> Instant {
        self.now
    }

    /// Moves the time forward to `now`. Time never goes back.
    pub fn set_now(&mut self, now: Instant) {
        self.now = self.now.max(now);
    }

    /// The budget the stack is charged to.
    pub fn budget(&self) -> &Budget {
        &self.budget
    }

    /// The stack's reports.
    pub fn observations(&mut self) -> &mut Observations<L::Report> {
        &mut self.observed
    }

    /// The stack's armed timers.
    pub fn timers(&self) -> &Timetable<L::Timer> {
        &self.timers
    }

    /// Offers the stack an event from the carrier below.

    pub fn deliver(
        &mut self,
        room: Room<'_>,
        event: EventOf<L::Lower>,
    ) -> Result<Admit<EventOf<L::Lower>>, L::Error> {
        let mut env = env!(self, room);
        self.layer.on_event(&mut env, event)
    }

    /// Offers the stack a command from above.

    pub fn command(
        &mut self,
        room: Room<'_>,
        command: CommandOf<L::Upper>,
    ) -> Result<Admit<CommandOf<L::Upper>>, L::Error> {
        let mut env = env!(self, room);
        self.layer.on_command(&mut env, command)
    }

    /// Gives the stack the result of work it asked for.

    pub fn complete(&mut self, room: Room<'_>, done: L::Done) -> Result<(), L::Error> {
        let mut env = env!(self, room);
        self.layer.on_done(&mut env, done)
    }

    /// Fires due timers and advances the stack until nothing moves or the
    /// step limit is reached. Returns whether anything moved; call it again
    /// after input or output has moved, or whenever
    /// [`exhausted`](Self::exhausted) is true.
    ///
    /// A stack in which a layer armed a timer for a time not later than
    /// now, in this run or in a call since the last, is ended with
    /// [`DriverError::Timer`], naming the layer. A stack that is terminal
    /// at the end of the run has its timers disarmed.
    ///
    /// A stack whose [`advance`](Layer::advance) reports a change with no
    /// input taken, no output made and no timer fired in its step is ended
    /// with [`DriverError::Unmoved`], naming the stack. Each step then
    /// moves a byte or an item or fires a timer, so at one time the steps,
    /// and the runs after an exhausted one, are bounded by what the stack
    /// holds and is offered and the timers due.

    pub fn run(&mut self, room: Room<'_>) -> Result<bool, DriverError<L::Error>> {
        if let Some(refused) = self.timers.take_refused() {
            return Err(refused.into());
        }
        // This run serves every wake before it, and sees what each woke
        // for; one during it is noted again.
        self.wake.clear();
        self.exhausted = true;
        let mut moved = false;
        // One environment for every step: the time stands still in a run,
        // so a timer armed during it is not due in it.
        let mut env = env!(self, room);
        for _ in 0..self.steps {
            // What moves in a step is noted afresh: a timer that fires in
            // it ([`Env::take_due`] notes it), and what its advance takes
            // and makes.
            env.take_moved();
            let due = env.take_due();
            let step = due.is_some();
            if let Some(timer) = due {
                self.layer
                    .on_timer(&mut env, timer)
                    .map_err(DriverError::Layer)?;
            }
            // The stack ends at a refusal: nothing runs after it.
            if env.refused() {
                break;
            }
            let advanced = self.layer.advance(&mut env).map_err(DriverError::Layer)?;
            // A change with nothing moved would be reported again in the
            // next step, and in the next run after an exhausted one, for
            // ever at the same time.
            if advanced && !env.take_moved() {
                return Err(DriverError::Unmoved {
                    layer: core::any::type_name::<L>(),
                });
            }
            let step = advanced || step;
            if env.refused() {
                break;
            }
            if !step {
                self.exhausted = false;
                break;
            }
            moved = true;
        }
        if let Some(refused) = self.timers.take_refused() {
            return Err(refused.into());
        }
        settle(&self.layer, &mut self.timers);
        Ok(moved)
    }

    /// Whether the last run used its whole allowance and needs another visit.
    pub fn exhausted(&self) -> bool {
        self.exhausted
    }

    /// Offers the stack's output for the carrier below to `sink`, which
    /// takes what it can. Returns whether anything moved.

    pub fn send_below(
        &mut self,
        room: Room<'_>,
        sink: impl FnMut(CommandOf<L::Lower>) -> Admit<CommandOf<L::Lower>>,
    ) -> bool {
        let mut env = env!(self, room);
        let mut sink = sink;
        send(
            &mut self.below,
            &mut (),
            |_| self.layer.take_command(&mut env),
            |_, item| Ok::<_, core::convert::Infallible>(sink(item)),
        )
        .unwrap_or_else(|never| match never {})
    }

    /// Moves output while both the layer and its carrier reach the same
    /// world step. Their calls borrow the environment in turn.
    pub fn send_below_with<S, P>(
        &mut self,
        world: &mut crate::world::Env<'_, S, P>,
        sink: impl FnMut(
            &mut crate::world::Env<'_, S, P>,
            CommandOf<L::Lower>,
        ) -> Admit<CommandOf<L::Lower>>,
    ) -> bool {
        let mut held = self.below.take();
        let mut sink = sink;
        let moved = send(
            &mut held,
            world,
            |world| self.take_command(world.room()),
            |context, item| Ok::<_, core::convert::Infallible>(sink(context, item)),
        )
        .unwrap_or_else(|never| match never {});
        self.below = held;
        moved
    }

    /// Takes the next command, transferring its ownership and reservation to
    /// the caller. A previously refused command is returned first.

    pub fn take_command(&mut self, room: Room<'_>) -> Option<CommandOf<L::Lower>> {
        self.below.take().or_else(|| {
            let mut env = env!(self, room);
            self.layer.take_command(&mut env)
        })
    }

    /// Offers the stack's output for what is above it to `sink`. While the
    /// sink refuses an event, the stack's urgent events
    /// ([`Layer::take_urgent`]) still go to it. Returns whether anything
    /// moved.
    pub fn send_above(
        &mut self,
        room: Room<'_>,
        mut sink: impl FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
    ) -> bool {
        let env = env!(self, room);
        send_events(
            &mut self.above,
            &mut self.urgent,
            &mut (&mut self.layer, env),
            |(layer, env)| layer.take_event(env),
            |(layer, env)| layer.take_urgent(env),
            |_, item| Ok::<_, core::convert::Infallible>(sink(item)),
        )
        .unwrap_or_else(|never| match never {})
    }

    /// Whether the driver holds output the carrier below has not taken.
    pub fn holds_output(&self) -> bool {
        self.below.is_some()
    }

    /// The command held for the carrier, without taking it.
    #[cfg(feature = "explore")]
    pub fn held_command(&self) -> Option<&CommandOf<L::Lower>> {
        self.below.as_ref()
    }

    /// The next piece of work the stack asks for.
    pub fn take_work(&mut self, room: Room<'_>) -> Option<L::Work> {
        let mut env = env!(self, room);
        self.layer.take_work(&mut env)
    }

    /// Cancels retained layer work before its owner retires or replaces it.
    pub fn cancel(&mut self, room: Room<'_>) {
        let mut env = env!(self, room);
        self.layer.cancel(&mut env);
        self.timers.clear();
    }

    /// When the stack next needs time: its earliest armed timer.
    pub fn deadline(&self) -> Option<Instant> {
        self.timers.next()
    }
}

/// The end of a run: a stack that is terminal has no timers (T4).
pub(super) fn settle<L: Layer, const N: usize>(layer: &L, timers: &mut Timetable<L::Timer, N>) {
    if layer.is_terminal() {
        timers.clear();
    }
}

/// Moves output from `next` through `held` into `sink` until the sink
/// stops taking or there is no more. What the sink hands back stays held.
fn send<T, C, E>(
    held: &mut Option<T>,
    context: &mut C,
    mut next: impl FnMut(&mut C) -> Option<T>,
    mut sink: impl FnMut(&mut C, T) -> Result<Admit<T>, E>,
) -> Result<bool, E> {
    let mut moved = false;
    for _ in 0..TURN {
        let item = match held.take() {
            Some(item) => item,
            None => match next(context) {
                Some(item) => {
                    moved = true;
                    item
                }
                None => return Ok(moved),
            },
        };
        match sink(context, item)? {
            // A closed carrier will never take it.
            Admit::Taken | Admit::Closed(_) => moved = true,
            Admit::Partial(rest) => {
                *held = Some(rest);
                return Ok(true);
            }
            Admit::Blocked(item) => {
                *held = Some(item);
                return Ok(moved);
            }
        }
    }
    Ok(moved)
}

/// Moves ordered events while allowing urgent events past refused input.
/// Each held slot is retried before taking another event of its kind.
pub(crate) fn send_events<T, C, E>(
    held: &mut Option<T>,
    urgent: &mut Option<T>,
    context: &mut C,
    next: impl FnMut(&mut C) -> Option<T>,
    mut next_urgent: impl FnMut(&mut C) -> Option<T>,
    mut sink: impl FnMut(&mut C, T) -> Result<Admit<T>, E>,
) -> Result<bool, E> {
    let mut moved = false;
    if let Some(event) = urgent.take() {
        match sink(context, event)? {
            Admit::Taken | Admit::Closed(_) => moved = true,
            Admit::Partial(event) => {
                *urgent = Some(event);
                return Ok(true);
            }
            Admit::Blocked(event) => {
                *urgent = Some(event);
                return Ok(false);
            }
        }
    }
    moved |= send(held, context, next, &mut sink)?;
    for _ in 0..TURN {
        if held.is_none() {
            break;
        }
        let Some(event) = next_urgent(context) else {
            break;
        };
        moved = true;
        if let Admit::Partial(event) | Admit::Blocked(event) = sink(context, event)? {
            *urgent = Some(event);
            break;
        }
    }
    Ok(moved)
}

#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use super::*;
    use crate::Seed;
    use crate::stdlib::layer::{Port, Top};
    use std::convert::Infallible;
    use std::sync::atomic::Ordering;
    use std::task::{Poll, Wake};

    struct Units;
    impl Port for Units {
        type Event = ();
        type Command = ();
    }

    fn ms(n: u64) -> Instant {
        Instant::ZERO + std::time::Duration::from_millis(n)
    }

    /// Always has something to do and something to send, and keeps one
    /// timer armed a millisecond on.
    #[derive(fictionet_buf::Audit)]
    struct Productive {
        timers: usize,
        advances: usize,
        armed: bool,
    }
    impl Layer for Productive {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<(), Infallible> {
            self.timers += 1;
            self.armed = false;
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            self.advances += 1;
            if !self.armed {
                self.armed = env
                    .arm((), env.now() + std::time::Duration::from_millis(1))
                    .is_ok();
            }
            // There is always another unit to send.
            env.made_output();
            Ok(true)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            Some(())
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// A layer with two timers, which arms each, on its first advance, for
    /// the time it was given, and then arms what each firing says: a later
    /// time, a time not later than now, or nothing. It ends when told.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Which {
        First,
        Second,
    }
    struct Timed {
        start: [(Which, Instant); 2],
        started: bool,
        /// What a firing arms next: how long after now, if anything.
        then: Option<std::time::Duration>,
        fired: Vec<(Which, Instant)>,
        terminal: bool,
    }
    impl Timed {
        fn new(first: Instant, second: Instant) -> Timed {
            Timed {
                start: [(Which::First, first), (Which::Second, second)],
                started: false,
                then: None,
                fired: Vec::new(),
                terminal: false,
            }
        }
    }
    impl Layer for Timed {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = Which;
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            env: &mut Env<'_, (), Which>,
            _: (),
        ) -> Result<Admit<()>, Infallible> {
            // An input asks for the first timer now: a time not later
            // than the call's.
            let _ = env.arm(Which::First, env.now());
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, (), Which>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn on_timer(
            &mut self,
            env: &mut Env<'_, (), Which>,
            timer: Which,
        ) -> Result<(), Infallible> {
            self.fired.push((timer, env.now()));
            if let Some(after) = self.then {
                let _ = env.arm(timer, env.now() + after);
            }
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, (), Which>) -> Result<bool, Infallible> {
            if !std::mem::replace(&mut self.started, true) {
                for (timer, at) in self.start {
                    let _ = env.arm(timer, at);
                }
            }
            Ok(false)
        }
        fn is_terminal(&self) -> bool {
            self.terminal
        }
        fn take_command(&mut self, _: &mut Env<'_, (), Which>) -> Option<()> {
            None
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// Asks its budget for `want` bytes on each advance until it gets
    /// them, as a layer does whose charge was refused (rule 9).
    struct Hungry {
        want: usize,
        held: Option<Charge>,
        tries: usize,
    }
    impl Layer for Hungry {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if self.held.is_some() {
                return Ok(false);
            }
            self.tries += 1;
            self.held = env.budget().charge(self.want);
            // A charge alone is no change.
            Ok(false)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// The task that runs a stack, counting its wakes.
    #[derive(Default)]
    struct Task(std::sync::atomic::AtomicUsize);
    impl Wake for Task {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn a_round_that_was_refused_wakes_the_stack_when_memory_frees() {
        let budget = Budget::new(64);
        let hog = budget.charge(48).unwrap();
        let mut driver = Driver::new(
            Hungry {
                want: budget.limit() - hog.bytes() + 1,
                held: None,
                tries: 0,
            },
            fictionet::Stream::new(Seed::from_u64(0)),
            budget.clone(),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let woken = || task.0.load(Ordering::Relaxed);

        // A round with no refusal waits for nothing.
        let quiet = driver.refusals();
        driver.wake_when_freed(quiet);
        let mark = driver.refusals();
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        assert!(
            !world.enter(driver.now(), |room| driver.run(room)).unwrap(),
            "the charge is refused"
        );
        driver.wake_when_freed(mark);
        assert!(!driver.woken());
        assert_eq!(woken(), 0, "no memory freed yet");
        let tries = driver.layer().tries;

        drop(hog);
        assert!(driver.woken(), "the release marks the stack");
        assert_eq!(woken(), 1, "and wakes its task once");
        // The layer tries again and fits: a charge alone is no change.
        assert!(!world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert!(driver.layer().tries > tries);
        assert!(driver.layer().held.is_some());
        assert!(!driver.woken(), "the run served the wake");
    }

    /// Two stacks on one budget, as two connections of one sandbox: a
    /// refusal of one shows in its own record only, a need past the limit
    /// included, so a runner never acts on another stack's refusal. Given the same handle, each still charges
    /// the shared count.
    #[test]
    fn each_stack_reads_only_its_own_refusals() {
        let budget = Budget::new(64);
        let stack = |want| {
            Driver::new(
                Hungry {
                    want,
                    held: None,
                    tries: 0,
                },
                fictionet::Stream::new(Seed::from_u64(0)),
                budget.clone(),
                Instant::ZERO,
            )
        };
        let (mut fits, mut waits, mut past) = (stack(48), stack(32), stack(budget.limit() + 1));
        let marks = [fits.refusals(), waits.refusals(), past.refusals()];
        // A charge alone is no change.
        let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
        assert!(!world.enter(fits.now(), |room| fits.run(room)).unwrap());
        assert_eq!(budget.used(), 48, "a stack charges the shared count");
        assert!(
            !world.enter(waits.now(), |room| waits.run(room)).unwrap(),
            "no room is left for the second"
        );
        assert!(
            !world.enter(past.now(), |room| past.run(room)).unwrap(),
            "nothing is ever room for the third"
        );

        assert!(!fits.budget().refused_since(marks[0]));
        assert!(waits.budget().refused_since(marks[1]));
        assert!(past.budget().refused_since(marks[2]));
    }

    /// Gives back a small charge and takes it again on each advance, as
    /// memory that comes and goes, then asks for `want` bytes until it
    /// gets them.
    struct Churns {
        small: Option<Charge>,
        size: usize,
        want: usize,
        held: Option<Charge>,
    }
    impl Layer for Churns {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            self.small = None;
            self.small = env.budget().charge(self.size);
            if self.held.is_some() {
                return Ok(false);
            }
            self.held = env.budget().charge(self.want);
            // A charge alone is no change.
            Ok(false)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// A stack whose charge was refused, and which frees and takes back a
    /// little memory in every round, is not woken by that memory: it is
    /// too little for the refused charge, so the runner waits instead of
    /// running round after round. Room for the charge wakes it once.
    #[test]
    fn memory_that_churns_below_the_refused_charge_wakes_nothing() {
        let budget = Budget::new(64);
        let hog = budget.charge(40).unwrap();
        let mut driver = Driver::new(
            Churns {
                small: None,
                size: 8,
                want: 32,
                held: None,
            },
            fictionet::Stream::new(Seed::from_u64(0)),
            budget.clone(),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let woken = || task.0.load(Ordering::Relaxed);
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        for _ in 0..16 {
            let since = driver.refusals();
            assert!(
                !world.enter(driver.now(), |room| driver.run(room)).unwrap(),
                "the charge is refused"
            );
            driver.wake_when_freed(since);
        }
        assert!(driver.layer().held.is_none());
        assert_eq!(woken(), 0, "the memory that came and went was too little");

        drop(hog);
        assert_eq!(woken(), 1);
        // The layer tries again and fits: a charge alone is no change.
        assert!(!world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert!(driver.layer().held.is_some());
    }

    fn timed(layer: Timed) -> Driver<Timed> {
        Driver::new(
            layer,
            fictionet::Stream::new(Seed::from_u64(0)),
            Budget::unlimited(),
            Instant::ZERO,
        )
    }

    /// Each timer goes off once, at its time and in time order, and the
    /// deadline is the earliest one left. A timer the layer does nothing
    /// for is gone once it has fired.
    #[test]
    fn each_timer_fires_once_at_its_time() {
        let mut driver = timed(Timed::new(ms(3), ms(1)));
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        assert!(
            !world.enter(driver.now(), |room| driver.run(room)).unwrap(),
            "arming is not a step"
        );
        assert_eq!(driver.deadline(), Some(ms(1)));
        driver.set_now(ms(1));
        assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert_eq!(driver.layer().fired, [(Which::Second, ms(1))]);
        assert!(
            !world.enter(driver.now(), |room| driver.run(room)).unwrap(),
            "nothing is due again at this time"
        );
        assert_eq!(driver.deadline(), Some(ms(3)));
        driver.set_now(ms(5));
        assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert_eq!(
            driver.layer().fired,
            [(Which::Second, ms(1)), (Which::First, ms(5))]
        );
        assert_eq!(driver.deadline(), None);
        assert!(driver.timers().is_empty());
    }

    /// Two timers due at the same time go off in the order they were
    /// armed, in one run.
    #[test]
    fn timers_due_together_fire_in_arming_order() {
        let mut driver = timed(Timed::new(ms(2), ms(2)));
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        driver.set_now(ms(2));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(
            driver.layer().fired,
            [(Which::First, ms(2)), (Which::Second, ms(2))]
        );
    }

    /// A timer armed again from its own firing waits for its next time:
    /// the run that fired it ends, and time moves to the next.
    #[test]
    fn a_timer_armed_again_waits_for_its_next_time() {
        let mut layer = Timed::new(ms(1), ms(50));
        layer.then = Some(std::time::Duration::from_millis(1));
        let mut driver = timed(layer);
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        for now in 1..=3 {
            driver.set_now(ms(now));
            assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
            assert!(!driver.exhausted(), "the run ends once nothing is due");
            assert_eq!(driver.deadline(), Some(ms(now + 1)));
        }
        let first: Vec<_> = driver
            .layer()
            .fired
            .iter()
            .filter(|(which, _)| *which == Which::First)
            .map(|(_, at)| *at)
            .collect();
        assert_eq!(first, [ms(1), ms(2), ms(3)]);
    }

    /// A layer that arms a timer for a time not later than now ends the
    /// stack with an error that names it and says the time it asked for,
    /// whichever call it armed in, and the timer is not armed.
    #[test]
    fn a_timer_armed_for_now_ends_the_stack() {
        // From a timer's own firing, arming it again at the same time.
        let mut layer = Timed::new(ms(1), ms(50));
        layer.then = Some(std::time::Duration::ZERO);
        let mut driver = timed(layer);
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        driver.set_now(ms(1));
        let error = world
            .enter(driver.now(), |room| driver.run(room))
            .unwrap_err();
        let DriverError::Timer { layer, refused } = error else {
            panic!("the stack ended for another reason: {error:?}");
        };
        assert!(layer.ends_with("::Timed"), "{layer}");
        assert_eq!((refused.at, refused.now), (ms(1), ms(1)));
        assert_eq!(driver.timers().get(&Which::First), None);

        // From an input, before any run: the next run ends the stack.
        let mut driver = timed(Timed::new(ms(1), ms(2)));
        driver.set_now(ms(1));
        assert!(matches!(
            world.enter(driver.now(), |room| driver.deliver(room, ())),
            Ok(Admit::Taken)
        ));
        let error = world
            .enter(driver.now(), |room| driver.run(room))
            .unwrap_err();
        let DriverError::Timer { refused, .. } = error else {
            panic!("the stack ended for another reason: {error:?}");
        };
        assert_eq!(refused.at, ms(1));
    }

    /// A stack that is terminal has no timers, whatever it armed.
    #[test]
    fn a_terminal_stack_has_no_timers() {
        let mut driver = timed(Timed::new(ms(1), ms(2)));
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.timers().len(), 2);
        driver.layer_mut().terminal = true;
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert_eq!(driver.deadline(), None);
        assert!(driver.timers().is_empty());
    }

    #[test]
    fn retention_leaves_room_for_the_event_before_growing() {
        let slot = std::mem::size_of::<(Vec<u8>, Charge)>();
        let mut reports = Observations::bounded(16, slot * 2, |v: &Vec<u8>| Some(v.capacity()));
        reports.observe(vec![0; slot]);
        assert_eq!(reports.iter().count(), 1);
        assert_eq!(reports.omitted(), 0);
        let used = reports.used();
        reports.observe(vec![0; slot * 2]);
        assert_eq!(reports.used(), used);
        assert_eq!(reports.omitted(), 1);
        drop(reports.drain().collect::<Vec<_>>());
        reports.observe(vec![0; slot]);
        assert_eq!(reports.iter().count(), 1);
    }

    #[test]
    fn reports_for_a_store_that_keeps_none_are_never_wrapped() {
        /// A part that reports in bytes.
        struct Part;
        impl Layer for Part {
            type Lower = Units;
            type Upper = Top;
            type Report = u8;
            type Timer = ();
            type Work = ();
            type Done = ();
            type Error = Infallible;
            fn on_event(&mut self, _: &mut Env<'_, u8>, _: ()) -> Result<Admit<()>, Infallible> {
                Ok(Admit::Taken)
            }
            fn on_command(
                &mut self,
                _: &mut Env<'_, u8>,
                c: Infallible,
            ) -> Result<Admit<Infallible>, Infallible> {
                match c {}
            }
            fn take_command(&mut self, _: &mut Env<'_, u8>) -> Option<()> {
                None
            }
            fn take_event(
                &mut self,
                _: &mut Env<'_, Self::Report, Self::Timer>,
            ) -> Option<Infallible> {
                None
            }
        }
        let mut entropy = fictionet::Stream::new(Seed::from_u64(0));
        let budget = Budget::unlimited();
        let mut timers = Timetable::<()>::new();
        let mut wrapped = 0;
        let mut none = Observations::bounded(0, 1024, |_: &u32| Some(0));
        let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
        world.enter(Instant::ZERO, |room| {
            Env::new(
                Instant::ZERO,
                &mut entropy,
                &budget,
                &mut none,
                &mut timers,
                room,
            )
            .scoped(
                &mut Part,
                |report: u8| {
                    wrapped += 1;
                    u32::from(report)
                },
                crate::stdlib::layer::Same,
                |_, env| env.report(1),
            )
        });
        assert_eq!(wrapped, 0);
        assert_eq!((none.iter().count(), none.omitted()), (0, 0));
        let mut one = Observations::bounded(1, 1024, |_: &u32| Some(0));
        world.enter(Instant::ZERO, |room| {
            Env::new(
                Instant::ZERO,
                &mut entropy,
                &budget,
                &mut one,
                &mut timers,
                room,
            )
            .scoped(
                &mut Part,
                |report: u8| {
                    wrapped += 1;
                    u32::from(report)
                },
                crate::stdlib::layer::Same,
                |_, env| env.report(7),
            )
        });
        assert_eq!(wrapped, 1);
        assert_eq!(one.iter().copied().collect::<Vec<_>>(), [7]);
    }

    #[test]
    fn report_retention_counts_backing_capacity_and_omits_unknown_sizes() {
        let mut reports = Observations::bounded(2, 512, |bytes: &Vec<u8>| Some(bytes.capacity()));
        let mut oversized = Vec::with_capacity(4096);
        oversized.push(1);
        reports.observe(oversized);
        assert_eq!(reports.iter().count(), 0);
        assert_eq!(reports.omitted(), 1);
        reports.observe(vec![1, 2]);
        assert_eq!(reports.iter().count(), 1);
        assert!(reports.used() <= 512);
        let held = reports.used();
        drop(reports.drain().collect::<Vec<_>>());
        assert!(reports.used() < held);
        let mut unknown = Observations::new(2);
        unknown.observe(vec![1]);
        assert_eq!(unknown.iter().count(), 0);
        assert_eq!(unknown.omitted(), 1);
    }

    #[test]
    fn erased_composition_cannot_hide_unbounded_depth() {
        use crate::stdlib::services::stack::Boxed;
        let mut stack: Boxed<_, _> = Boxed::new(Productive {
            timers: 0,
            advances: 0,
            armed: false,
        });
        while stack.depth() < crate::stdlib::layer::MAX_DEPTH {
            stack = Boxed::new(stack);
        }
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Boxed<_, _> {
                Boxed::new(stack)
            }))
            .is_err()
        );
    }

    /// A stack that always has work yields after its allowance of steps,
    /// and a timer that comes due meanwhile still goes off in its run.
    #[test]
    fn continuous_output_and_timers_yield_without_starving_advance() {
        let mut driver = Driver::new(
            Productive {
                timers: 0,
                advances: 0,
                armed: false,
            },
            fictionet::Stream::new(Seed::from_u64(0)),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert!(driver.exhausted());
        assert_eq!(driver.layer().advances, TURN);
        assert_eq!(driver.deadline(), Some(ms(1)));
        driver.set_now(ms(1));
        assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert!(driver.exhausted());
        assert_eq!(driver.layer().timers, 1);
        assert_eq!(driver.layer().advances, 2 * TURN);
        let mut accepted = 0;
        assert!(
            world.enter(driver.now(), |room| driver.send_below(room, |()| {
                accepted += 1;
                Admit::Taken
            }))
        );
        assert!(accepted > 0 && accepted <= TURN);
        assert!(world.enter(driver.now(), |room| driver.run(room)).unwrap());
        assert!(driver.layer().advances > 2 * TURN);
    }

    /// Charges eight bytes to the world's node of its proc as soon as it
    /// fits, and gives them back at `give_back_at`.
    struct Holder {
        held: Option<crate::world::Charge>,
        charged_at: Option<Instant>,
        give_back_at: Instant,
    }

    impl fictionet_buf::Audit for Holder {
        fn audit(&self, _: &mut crate::stdlib::layer::Held) {}
    }

    impl Layer for Holder {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<(), Infallible> {
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            let now = env.now();
            let mut room = env.world();
            match self.held.take() {
                None if self.charged_at.is_none() => {
                    if let Some(charge) = room.charge(8) {
                        self.held = Some(charge);
                        self.charged_at = Some(now);
                    }
                }
                Some(charge) if now >= self.give_back_at => room.release(charge),
                held => self.held = held,
            }
            // Taking or giving back a charge alone is no change.
            Ok(false)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// The procs of a world whose stacks charge its core.
    enum Part {
        /// Makes a node of ten bytes and spawns two stacks into it.
        Parent,
        /// A stack, driven in its own proc.
        Stack { id: u8, driver: Box<Driver<Holder>> },
    }

    impl Part {
        fn stack(id: u8, give_back_at: Instant) -> Part {
            let driver = Driver::new(
                Holder {
                    held: None,
                    charged_at: None,
                    give_back_at,
                },
                fictionet::Stream::new(Seed::from_u64(0)),
                Budget::new(64),
                Instant::ZERO,
            );
            Part::Stack {
                id,
                driver: Box::new(driver),
            }
        }
    }

    /// When each stack's charge went through.
    type Charged = Vec<(u8, Instant)>;

    impl crate::world::Step<Charged, Part> for Part {
        type Output = ();

        fn step(&mut self, env: &mut crate::world::Env<'_, Charged, Part>) -> Poll<()> {
            match self {
                Part::Parent => {
                    let node = env.child_budget(10);
                    env.spawn_in(node, Part::stack(0, ms(5)));
                    env.spawn_in(node, Part::stack(1, ms(10)));
                    Poll::Pending
                }
                Part::Stack { id, driver } => {
                    driver.set_now(env.now());
                    let charged_before = driver.layer().charged_at.is_some();
                    driver.run(env.room()).expect("no timer is refused");
                    let layer = driver.layer();
                    if let (false, Some(at)) = (charged_before, layer.charged_at) {
                        env.state().push((*id, at));
                    }
                    if layer.held.is_some() {
                        env.wake_at(layer.give_back_at)
                            .expect("the charge is given back later");
                        return Poll::Pending;
                    }
                    if layer.charged_at.is_some() {
                        return Poll::Ready(());
                    }
                    // Refused: the charge declared a wait for room.
                    Poll::Pending
                }
            }
        }
    }

    #[test]
    fn a_stack_in_a_proc_charges_its_node_and_parks_until_room_frees() {
        let mut world: crate::world::World<Charged, Part> = crate::world::World::new(Vec::new());
        world.spawn(None, Part::Parent);
        assert_eq!(world.step(ms(0)), Ok(Turn::Settled));
        assert_eq!(world.state(), &[(0, ms(0))], "the second does not fit");
        assert_eq!(world.step(ms(5)), Ok(Turn::Settled));
        assert_eq!(
            world.state(),
            &[(0, ms(0)), (1, ms(5))],
            "the first's release readies the second"
        );
        assert_eq!(world.step(ms(10)), Ok(Turn::Settled));
        assert_eq!(world.live(), 1, "both stacks gave back and ended");
    }

    #[test]
    fn a_standalone_stack_uses_its_world_owner() {
        let mut world = crate::stdlib::layer::LayerWorld::new(64);
        let mut driver = Driver::new(
            Holder {
                held: None,
                charged_at: None,
                give_back_at: ms(5),
            },
            fictionet::Stream::new(Seed::from_u64(0)),
            Budget::new(64),
            Instant::ZERO,
        );
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().held.is_some());
        driver.set_now(ms(5));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.layer().held.is_none());
    }

    #[test]
    fn a_stack_driven_in_a_task_of_a_run_charges_the_task_node() {
        crate::block_on(crate::lab(Seed::from_u64(0), |fcx| async move {
            let mut driver = Driver::new(
                Holder {
                    held: None,
                    charged_at: None,
                    give_back_at: ms(5),
                },
                fictionet::Stream::new(Seed::from_u64(0)),
                Budget::new(64),
                fcx.now(),
            );
            fcx.room(|room| driver.run(room)).unwrap();
            assert_eq!(driver.layer().charged_at, Some(ms(0)));
            fcx.sleep(std::time::Duration::from_millis(5)).await?;
            driver.set_now(fcx.now());
            fcx.room(|room| driver.run(room)).unwrap();
            assert!(driver.layer().held.is_none(), "it gave the charge back");
            Ok(())
        }))
        .unwrap();
    }

    /// Reports a change from every advance. It notes output made only when
    /// `notes` says so, and otherwise moves nothing at all.
    struct Claims {
        notes: bool,
    }
    impl Layer for Claims {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, e: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Blocked(e))
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if self.notes {
                env.made_output();
            }
            Ok(true)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            self.notes.then_some(())
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    fn run_claims(notes: bool) -> Result<bool, DriverError<Infallible>> {
        crate::stdlib::layer::LayerWorld::new(64).enter(Instant::ZERO, |room| {
            Driver::new(
                Claims { notes },
                fictionet::Stream::new(Seed::from_u64(0)),
                Budget::new(64),
                Instant::ZERO,
            )
            .run(room)
        })
    }

    /// The control: a layer whose advance reports a change with no input
    /// taken, no output made and no timer fired would be run again at the
    /// same time for ever. The driver ends the stack at its first advance.
    /// The same layer noting the output it makes runs, and uses
    /// its allowance.
    #[test]
    fn a_change_with_nothing_moved_ends_the_stack() {
        assert!(matches!(
            run_claims(false),
            Err(DriverError::Unmoved { .. })
        ));
        assert!(matches!(run_claims(true), Ok(true)));
    }

    /// Arms a timer in its first advance, and reports a change from the
    /// advance in the step its timer fires, moving nothing else.
    struct Rings {
        armed: bool,
        rang: bool,
    }
    impl Layer for Rings {
        type Lower = Units;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = ();
        type Done = ();
        type Error = Infallible;
        fn on_event(&mut self, _: &mut Env<'_, ()>, e: ()) -> Result<Admit<()>, Infallible> {
            Ok(Admit::Blocked(e))
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            c: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match c {}
        }
        fn on_timer(&mut self, _: &mut Env<'_, ()>, (): ()) -> Result<(), Infallible> {
            self.rang = true;
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            if !std::mem::replace(&mut self.armed, true) {
                let _ = env.arm((), ms(1));
            }
            Ok(std::mem::take(&mut self.rang))
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// A timer that fires is a change: an advance that reports one in the
    /// step its timer fired runs on.
    #[test]
    fn a_timer_fired_is_a_change() {
        let mut driver = Driver::new(
            Rings {
                armed: false,
                rang: false,
            },
            fictionet::Stream::new(Seed::from_u64(0)),
            Budget::new(64),
            Instant::ZERO,
        );
        let mut world = crate::stdlib::layer::LayerWorld::new(driver.budget().limit());
        assert!(matches!(
            world.enter(driver.now(), |room| driver.run(room)),
            Ok(false)
        ));
        driver.set_now(ms(1));
        assert!(matches!(
            world.enter(driver.now(), |room| driver.run(room)),
            Ok(true)
        ));
    }
}
