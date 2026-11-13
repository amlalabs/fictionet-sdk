use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Wake, Waker};

use fictionet::Entropy;
use fictionet::stdlib::layer::{
    Admit, Audit, Budget, Charge, ChargedDeque, CommandOf, Env, EventOf, Held, Layer, Observe,
    Refusals, Waiter,
};
use fictionet::sync::Mutex;
use fictionet::time::Instant;

/// How many timers and internal steps one [`Driver::run`] takes at most.
const STEPS: usize = 1024;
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

/// How a layer broke the deadline rule ([`Layer::deadline`]).
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimerFault {
    /// Its deadline was due, and the run that offered it did nothing for
    /// it, so nothing would ever move time forward.
    DueAndIdle,
    /// It was terminal and still reported a deadline.
    TerminalWithDeadline,
}

impl core::fmt::Display for TimerFault {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            TimerFault::DueAndIdle => "reports a due deadline and did nothing for it",
            TimerFault::TerminalWithDeadline => "is terminal and still reports a deadline",
        })
    }
}

/// Why [`Driver::run`] ended a stack.
#[derive(Debug, PartialEq, Eq)]
pub enum DriverError<E> {
    /// A layer gave up on the connection with this error.
    Layer(E),
    /// A layer broke the deadline rule ([`Layer::deadline`]). `layer` is
    /// its type name: the part that broke it, when a [`Chain`](super::Chain)
    /// or a [`Children`](super::Children) found it, or else the stack.
    Timer {
        /// The type name of the layer that broke the rule.
        layer: &'static str,
        /// How it broke it.
        fault: TimerFault,
    },
}

impl<E: core::fmt::Display> core::fmt::Display for DriverError<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DriverError::Layer(e) => e.fmt(f),
            DriverError::Timer { layer, fault } => write!(f, "{layer} {fault}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for DriverError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            DriverError::Layer(e) => Some(e),
            DriverError::Timer { .. } => None,
        }
    }
}

/// A layer that broke the deadline rule, and how.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Stuck {
    pub(super) layer: &'static str,
    pub(super) fault: TimerFault,
}

impl Stuck {
    /// Whether `layer` breaks the deadline rule at `now`: it is terminal
    /// and reports a deadline, or, after a call that did nothing (`idle`),
    /// it reports one that is due.
    ///
    /// The deadline is asked for only when it can decide: a layer that is
    /// not terminal and did something keeps the rule whatever its deadline
    /// is. A layer made of parts walks them for its deadline, and a timer
    /// that acted is checked at every level of a stack.
    pub(super) fn check<L: Layer>(layer: &L, now: Instant, idle: bool) -> Option<Stuck> {
        let fault = if layer.is_terminal() {
            layer.deadline()?;
            TimerFault::TerminalWithDeadline
        } else if idle && layer.deadline()?.0 <= now {
            TimerFault::DueAndIdle
        } else {
            return None;
        };
        Some(Stuck {
            layer: core::any::type_name::<L>(),
            fault,
        })
    }

    pub(super) fn into_error<E>(self) -> DriverError<E> {
        DriverError::Timer {
            layer: self.layer,
            fault: self.fault,
        }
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
/// The live runtime and [`Harness`](super::Harness) both drive stacks with
/// this.
pub struct Driver<L: Layer> {
    layer: L,
    entropy: Arc<dyn Entropy>,
    budget: Budget,
    now: Instant,
    observed: Observations<L::Report>,
    below: Option<CommandOf<L::Lower>>,
    above: Option<EventOf<L::Upper>>,
    /// An urgent event that went past the refused one above, refused too.
    urgent: Option<EventOf<L::Upper>>,
    steps: usize,
    exhausted: bool,
    wake: Arc<StackWake>,
    /// `wake` as a waker: what the stack's layers get as their
    /// [`Env::waker`], and what the budget wakes when memory frees.
    waiter: Waiter,
    /// The task `wake` wakes, as last set: the same as `wake.task`.
    task: Option<Waker>,
}

/// What a layer's [`Env::waker`] wakes in the end, and what the budget
/// wakes when memory frees after a refused charge: it notes that the stack
/// should run, and wakes the task that runs it.
struct StackWake {
    /// Woken since the last [`Driver::run`] began.
    woken: AtomicBool,
    /// The task that runs the stack, as its runner last said.
    task: Mutex<Option<Waker>>,
}

impl Wake for StackWake {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.woken.store(true, Ordering::Release);
        let task = self.task.lock().clone();
        if let Some(task) = task {
            task.wake();
        }
    }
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
    pub fn new(layer: L, entropy: Arc<dyn Entropy>, budget: Budget, now: Instant) -> Driver<L> {
        assert!(layer.depth() <= super::MAX_DEPTH, "composition is too deep");
        let wake = Arc::new(StackWake {
            woken: AtomicBool::new(false),
            task: Mutex::new(None),
        });
        Driver {
            layer,
            entropy,
            budget: budget.view(),
            now,
            observed: Observations {
                heap_bytes: L::report_bytes,
                ..Observations::new(KEPT)
            },
            below: None,
            above: None,
            urgent: None,
            steps: STEPS,
            exhausted: false,
            waiter: Waiter::new(Waker::from(wake.clone())),
            wake,
            task: None,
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
        // Runners say so on every poll, nearly always with the same task:
        // compare with the driver's own copy, and lock only to change it.
        if self.task.as_ref().is_some_and(|w| w.will_wake(task)) {
            return;
        }
        self.task = Some(task.clone());
        *self.wake.task.lock() = Some(task.clone());
    }

    /// Whether a layer woke its [`Env::waker`] since the last
    /// [`run`](Self::run) began: the stack has something to do although
    /// no input, output or timer says so.
    pub fn woken(&self) -> bool {
        self.wake.woken.load(Ordering::Acquire)
    }

    /// Draws from `entropy` and reads `now` from here on, as a harness that
    /// joins a world does before anything runs.
    pub(super) fn rebind(&mut self, entropy: Arc<dyn Entropy>, now: Instant) {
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

    /// The stack, to change from outside, as a test does.
    pub fn layer_mut(&mut self) -> &mut L {
        &mut self.layer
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

    /// Offers the stack an event from the carrier below.
    pub fn deliver(
        &mut self,
        event: EventOf<L::Lower>,
    ) -> Result<Admit<EventOf<L::Lower>>, L::Error> {
        let mut env = Env::in_stack(
            self.now,
            &*self.entropy,
            &self.budget,
            &mut self.observed,
            self.waiter.waker(),
        );
        self.layer.on_event(&mut env, event)
    }

    /// Offers the stack a command from above.
    pub fn command(
        &mut self,
        command: CommandOf<L::Upper>,
    ) -> Result<Admit<CommandOf<L::Upper>>, L::Error> {
        let mut env = Env::in_stack(
            self.now,
            &*self.entropy,
            &self.budget,
            &mut self.observed,
            self.waiter.waker(),
        );
        self.layer.on_command(&mut env, command)
    }

    /// Gives the stack the result of work it asked for.
    pub fn complete(&mut self, done: L::Done) -> Result<(), L::Error> {
        let mut env = Env::in_stack(
            self.now,
            &*self.entropy,
            &self.budget,
            &mut self.observed,
            self.waiter.waker(),
        );
        self.layer.on_done(&mut env, done)
    }

    /// Fires due timers and advances the stack until nothing moves or the
    /// step limit is reached. Returns whether anything moved; call it again
    /// after input or output has moved, or whenever [`exhausted`](Self::exhausted) is true.
    ///
    /// A stack that breaks the deadline rule ([`Layer::deadline`]) is ended
    /// with [`DriverError::Timer`], in every build: a run that ends with
    /// nothing moving while the stack's deadline is due, or a terminal
    /// stack that reports a deadline. A run that used all its steps has
    /// steps still to take, so its deadline may still be due.
    pub fn run(&mut self) -> Result<bool, DriverError<L::Error>> {
        // This run serves every wake before it, and sees what each woke
        // for; one during it is noted again. Most runs follow no wake, and
        // reading the flag is cheaper than clearing it; a wake that the
        // read misses leaves the flag set, and the runner runs again.
        if self.wake.woken.load(Ordering::Relaxed) {
            self.wake.woken.swap(false, Ordering::AcqRel);
        }
        self.exhausted = true;
        let mut moved = false;
        // One environment for every step: the time stands still in a run.
        let mut env = Env::in_stack(
            self.now,
            &*self.entropy,
            &self.budget,
            &mut self.observed,
            self.waiter.waker(),
        );
        for _ in 0..self.steps {
            let due = self.layer.deadline().filter(|(at, _)| *at <= self.now);
            let mut step = false;
            if let Some((_, timer)) = due {
                let (fired, stuck) = env.noted(|env| self.layer.on_timer(env, timer));
                step = fired.map_err(DriverError::Layer)?;
                if let Some(stuck) = stuck {
                    return Err(stuck.into_error());
                }
            }
            step |= self.layer.advance(&mut env).map_err(DriverError::Layer)?;
            if !step {
                self.exhausted = false;
                break;
            }
            moved = true;
        }
        match Stuck::check(&self.layer, self.now, !self.exhausted) {
            Some(stuck) => Err(stuck.into_error()),
            None => Ok(moved),
        }
    }

    /// Whether the last run used its whole allowance and needs another visit.
    pub fn exhausted(&self) -> bool {
        self.exhausted
    }

    /// Offers the stack's output for the carrier below to `sink`, which
    /// takes what it can. Returns whether anything moved.
    pub fn send_below(
        &mut self,
        sink: impl FnMut(CommandOf<L::Lower>) -> Admit<CommandOf<L::Lower>>,
    ) -> bool {
        let mut env = Env::in_stack(
            self.now,
            &*self.entropy,
            &self.budget,
            &mut self.observed,
            self.waiter.waker(),
        );
        send(&mut self.below, || self.layer.take_command(&mut env), sink)
    }

    /// Takes the next command, transferring its ownership and reservation to
    /// the caller. A previously refused command is returned first.
    pub fn take_command(&mut self) -> Option<CommandOf<L::Lower>> {
        self.below.take().or_else(|| {
            let mut env = Env::in_stack(
                self.now,
                &*self.entropy,
                &self.budget,
                &mut self.observed,
                self.waiter.waker(),
            );
            self.layer.take_command(&mut env)
        })
    }

    /// Offers the stack's output for what is above it to `sink`. While the
    /// sink refuses an event, the stack's urgent events
    /// ([`Layer::take_urgent`]) still go to it. Returns whether anything
    /// moved.
    pub fn send_above(
        &mut self,
        mut sink: impl FnMut(EventOf<L::Upper>) -> Admit<EventOf<L::Upper>>,
    ) -> bool {
        let mut moved = false;
        if let Some(event) = self.urgent.take() {
            match sink(event) {
                Admit::Taken | Admit::Closed(_) => moved = true,
                Admit::Partial(event) | Admit::Blocked(event) => {
                    self.urgent = Some(event);
                    return false;
                }
            }
        }
        moved |= send(&mut self.above, || self.layer.take_event(), &mut sink);
        for _ in 0..STEPS {
            if self.above.is_none() {
                break;
            }
            let Some(event) = self.layer.take_urgent() else {
                break;
            };
            moved = true;
            if let Admit::Partial(event) | Admit::Blocked(event) = sink(event) {
                self.urgent = Some(event);
                break;
            }
        }
        moved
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
    pub fn take_work(&mut self) -> Option<L::Work> {
        self.layer.take_work()
    }

    /// When the stack next needs time.
    pub fn deadline(&self) -> Option<Instant> {
        self.layer.deadline().map(|(at, _)| at)
    }
}

/// Moves output from `next` through `held` into `sink` until the sink
/// stops taking or there is no more. What the sink hands back stays held.
fn send<T>(
    held: &mut Option<T>,
    mut next: impl FnMut() -> Option<T>,
    mut sink: impl FnMut(T) -> Admit<T>,
) -> bool {
    let mut moved = false;
    for _ in 0..STEPS {
        let item = match held.take() {
            Some(item) => item,
            None => match next() {
                Some(item) => {
                    moved = true;
                    item
                }
                None => return moved,
            },
        };
        match sink(item) {
            // A closed carrier will never take it.
            Admit::Taken | Admit::Closed(_) => moved = true,
            Admit::Partial(rest) => {
                *held = Some(rest);
                return true;
            }
            Admit::Blocked(item) => {
                *held = Some(item);
                return moved;
            }
        }
    }
    moved
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::{Port, Top};
    use crate::{Seed, SeededEntropy};
    use std::convert::Infallible;

    struct Units;
    impl Port for Units {
        type Event = ();
        type Command = ();
    }
    #[derive(fictionet_buf::Audit)]
    struct Productive {
        timers: usize,
        advances: usize,
    }
    impl Layer for Productive {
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
        fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<bool, Infallible> {
            self.timers += 1;
            Ok(true)
        }
        fn advance(&mut self, _: &mut Env<'_, ()>) -> Result<bool, Infallible> {
            self.advances += 1;
            Ok(true)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            Some(())
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
        fn deadline(&self) -> Option<(Instant, ())> {
            Some((Instant::ZERO, ()))
        }
    }

    /// A layer that works once at each time: after working, its deadline is
    /// 1 ms later.
    struct OncePerTime {
        worked: Option<Instant>,
        works: usize,
        offered: usize,
    }
    impl Layer for OncePerTime {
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
        fn on_timer(&mut self, env: &mut Env<'_, ()>, _: ()) -> Result<bool, Infallible> {
            self.offered += 1;
            self.worked = Some(env.now());
            self.works += 1;
            Ok(true)
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
        fn deadline(&self) -> Option<(Instant, ())> {
            let at = self
                .worked
                .map_or(Instant::ZERO, |at| at + std::time::Duration::from_millis(1));
            Some((at, ()))
        }
    }

    /// A layer that breaks the deadline rule: its timer is always due, and
    /// it does nothing for it. With `terminal`, it has ended and still
    /// reports the timer, and does something each time it fires.
    struct Stalled {
        terminal: bool,
        offered: usize,
    }
    impl Layer for Stalled {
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
        fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<bool, Infallible> {
            self.offered += 1;
            Ok(self.terminal)
        }
        fn is_terminal(&self) -> bool {
            self.terminal
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
        fn deadline(&self) -> Option<(Instant, ())> {
            Some((Instant::ZERO, ()))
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
            Ok(self.held.is_some())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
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
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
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
        assert!(!driver.run().unwrap(), "the charge is refused");
        driver.wake_when_freed(mark);
        assert!(!driver.woken());
        assert_eq!(woken(), 0, "no memory freed yet");
        let tries = driver.layer().tries;

        drop(hog);
        assert!(driver.woken(), "the release marks the stack");
        assert_eq!(woken(), 1, "and wakes its task once");
        assert!(driver.run().unwrap(), "the layer tries again and fits");
        assert!(driver.layer().tries > tries);
        assert!(driver.layer().held.is_some());
        assert!(!driver.woken(), "the run served the wake");
    }

    /// Two stacks on one budget, as two connections of one sandbox: a
    /// refusal of one shows in its own record only, and a need past the
    /// limit starves only the stack that asked, so a runner never acts on
    /// another stack's refusal. Given the same handle, each still charges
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
                Arc::new(SeededEntropy::new(Seed::from_u64(0))),
                budget.clone(),
                Instant::ZERO,
            )
        };
        let (mut fits, mut waits, mut starves) = (stack(48), stack(32), stack(budget.limit() + 1));
        let marks = [fits.refusals(), waits.refusals(), starves.refusals()];
        assert!(fits.run().unwrap());
        assert_eq!(budget.used(), 48, "a stack charges the shared count");
        assert!(!waits.run().unwrap(), "no room is left for the second");
        assert!(
            !starves.run().unwrap(),
            "nothing is ever room for the third"
        );

        assert!(!fits.budget().refused_since(marks[0]));
        assert_eq!(fits.budget().starved_since(marks[0]), None);
        assert!(waits.budget().refused_since(marks[1]));
        assert_eq!(waits.budget().starved_since(marks[1]), None);
        assert!(starves.budget().refused_since(marks[2]));
        let starved = starves.budget().starved_since(marks[2]).expect("starved");
        assert!(starved.need > starved.limit);
        assert_eq!(starved.limit, budget.limit());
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
            Ok(self.held.is_some())
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<()> {
            None
        }
        fn take_event(&mut self) -> Option<Infallible> {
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
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
            budget.clone(),
            Instant::ZERO,
        );
        let task = Arc::new(Task::default());
        driver.set_waker(&Waker::from(task.clone()));
        let woken = || task.0.load(Ordering::Relaxed);
        for _ in 0..16 {
            let since = driver.refusals();
            assert!(!driver.run().unwrap(), "the charge is refused");
            driver.wake_when_freed(since);
        }
        assert!(driver.layer().held.is_none());
        assert_eq!(woken(), 0, "the memory that came and went was too little");

        drop(hog);
        assert_eq!(woken(), 1);
        assert!(driver.run().unwrap(), "the layer tries again and fits");
        assert!(driver.layer().held.is_some());
    }

    #[test]
    fn a_timer_that_worked_waits_for_its_next_time() {
        let mut driver = Driver::new(
            OncePerTime {
                worked: None,
                works: 0,
                offered: 0,
            },
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        assert!(driver.run().unwrap(), "the first timer worked");
        assert_eq!(driver.layer().works, 1);
        assert!(
            !driver.exhausted(),
            "the run ends once the timer is not due"
        );
        let offered = driver.layer().offered;
        assert!(!driver.run().unwrap(), "nothing is due again at this time");
        assert!(!driver.exhausted());
        assert_eq!(driver.layer().offered, offered);

        driver.set_now(Instant::ZERO + std::time::Duration::from_millis(1));
        assert!(driver.run().unwrap(), "the timer works once time moves");
        assert_eq!(driver.layer().works, 2);
        assert!(!driver.exhausted());
    }

    /// A stack that does nothing for a due timer ends with an error that
    /// names it, in the run that found it, and never spends its steps.
    #[test]
    fn a_due_timer_the_stack_does_nothing_for_ends_the_stack() {
        let mut driver = Driver::new(
            Stalled {
                terminal: false,
                offered: 0,
            },
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let error = driver.run().unwrap_err();
        let DriverError::Timer { layer, fault } = error;
        assert!(layer.ends_with("::Stalled"), "{layer}");
        assert_eq!(fault, TimerFault::DueAndIdle);
        assert_eq!(driver.layer().offered, 1);
        assert!(!driver.exhausted());
    }

    /// A terminal stack that reports a deadline ends with an error that
    /// names it, even when it does something each time the timer fires and
    /// so uses all its steps.
    #[test]
    fn a_terminal_stack_with_a_deadline_ends_the_stack() {
        let mut driver = Driver::new(
            Stalled {
                terminal: true,
                offered: 0,
            },
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let error = driver.run().unwrap_err();
        let DriverError::Timer { layer, fault } = error;
        assert!(layer.ends_with("::Stalled"), "{layer}");
        assert_eq!(fault, TimerFault::TerminalWithDeadline);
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
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let budget = Budget::unlimited();
        let mut wrapped = 0;
        let mut none = Observations::bounded(0, 1024, |_: &u32| Some(0));
        Env::new(Instant::ZERO, &entropy, &budget, &mut none).scoped(
            |report: u8| {
                wrapped += 1;
                u32::from(report)
            },
            |env| env.report(1),
        );
        assert_eq!(wrapped, 0);
        assert_eq!((none.iter().count(), none.omitted()), (0, 0));
        let mut one = Observations::bounded(1, 1024, |_: &u32| Some(0));
        Env::new(Instant::ZERO, &entropy, &budget, &mut one).scoped(
            |report: u8| {
                wrapped += 1;
                u32::from(report)
            },
            |env| env.report(7),
        );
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
        let mut stack = Boxed::new(Productive {
            timers: 0,
            advances: 0,
        });
        while stack.depth() < crate::stdlib::layer::MAX_DEPTH {
            stack = Boxed::new(stack);
        }
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Boxed::new(stack))).is_err()
        );
    }

    #[test]
    fn continuous_output_and_timers_yield_without_starving_advance() {
        let mut driver = Driver::new(
            Productive {
                timers: 0,
                advances: 0,
            },
            Arc::new(SeededEntropy::new(Seed::from_u64(0))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        assert!(driver.run().unwrap());
        assert!(driver.exhausted());
        assert!(driver.layer().timers > 0);
        assert!(driver.layer().advances > 0);
        assert!(driver.layer().timers + driver.layer().advances <= STEPS * 2);
        let mut accepted = 0;
        assert!(driver.send_below(|()| {
            accepted += 1;
            Admit::Taken
        }));
        assert!(accepted > 0 && accepted <= STEPS);
        assert!(driver.run().unwrap());
        assert!(driver.layer().advances > STEPS);
    }
}
