use std::sync::Arc;
use std::task::Waker;

use fictionet::Entropy;
use fictionet::stdlib::layer::{Budget, Layer, MAX_DEPTH, Waiter, WakeTarget};
use fictionet::time::Instant;
use fictionet::world::{NotAfterNow, Room};
use fictionet_buf::StackWake;

use super::children::ChildWaker;
use super::timers::{Nest, Nested, Refused, Sink, Timetable};

/// Somewhere a layer's reports go. The driver keeps a bounded number of
/// them and counts the ones it had no room for ([`Observations`]).
///
/// [`Observations`]: super::Observations
pub trait Observe<E> {
    /// Takes one report. Never refuses: a full store drops it and counts.
    fn observe(&mut self, event: E);

    /// Whether this store keeps reports at all. One that keeps none says
    /// so, and its reports are then never made: [`Env::report`] drops them
    /// before any wrapping, and a layer can ask [`Env::observing`] before
    /// building one.
    fn interested(&self) -> bool {
        true
    }
}

impl<E, F: FnMut(E)> Observe<E> for F {
    fn observe(&mut self, event: E) {
        self(event);
    }
}

/// Explicitly discards reports and tells layers not to build them.
#[derive(Clone, Copy, Debug, Default)]
pub struct Discard;

impl<E> Observe<E> for Discard {
    fn observe(&mut self, _: E) {}

    fn interested(&self) -> bool {
        false
    }
}

/// The name a refused timer is noted with when the layer that armed it
/// was called outside a driver, with [`Env::new`].
const OUTSIDE: &str = "a layer called outside a driver";

/// What a layer may use during one call: the time, the entropy source, the
/// connection's budget, somewhere to report, its timers, and a way to be
/// called again. And, when its stack runs in a proc of a world, that
/// proc's budget node in the world's core ([`world`](Self::world)).
///
/// Each value comes from the driver. A layer never reads a clock or the
/// operating system's randomness itself, so the same inputs in the same
/// order give the same run.
///
/// A layer's timers are its stack's, kept by the driver
/// ([`Timetable`]). A layer [arms](Self::arm) a timer for a time later than
/// now and [disarms](Self::disarm) it when it no longer needs it; when it
/// comes due the driver takes it out and hands it to
/// [`on_timer`](Layer::on_timer), once. `T` is the layer's
/// [`Timer`](Layer::Timer), and a layer with no timers has `()`.
///
/// An environment also knows how deep the layer it is for may be, so a
/// composition that grows while it runs, as a switch that hands over or a
/// router that makes a child, can check the new part against what is left
/// of [`MAX_DEPTH`] where it sits ([`fits_below`](Self::fits_below)).
pub struct Env<'a, E, T: Ord + Copy = ()> {
    now: Instant,
    entropy: &'a dyn Entropy,
    budget: &'a Budget,
    observer: &'a mut dyn Observe<E>,
    /// The observer's interest, asked once: parts of the layer report
    /// through wrappers that only pass reports on.
    observing: bool,
    /// The most nested layer calls the layer called with this environment
    /// may make, its own included.
    room: usize,
    /// What gets the layer called again.
    wakes: Wakes<'a>,
    /// Where the layer's timers go: the stack's table, through each
    /// layer above it.
    alarms: Sink<'a, T>,
    /// Where the first timer refused in the stack's call is noted: the
    /// stack's, shared by every part.
    refused: &'a mut Option<Refused>,
    /// The type name of the layer this environment is for, which a timer
    /// it arms for a time not later than now is noted with.
    layer: &'static str,
    /// The budget node of the proc the stack runs in, when it runs in one.
    world: Option<Room<'a>>,
    /// Whether the layer, or a part of it, took input, made output or had a
    /// timer fire in
    /// this call ([`took_input`](Self::took_input),
    /// [`made_output`](Self::made_output), [`timer_fired`](Self::timer_fired)).
    /// A part's call hands it up to
    /// the layer that made the part's environment.
    moved: bool,
}

/// What gets a layer called again ([`Env::waker`]). Each target is made
/// once by its owner, so every call gets the same one.
#[derive(Clone, Copy)]
pub(super) enum Wakes<'a> {
    /// The driver's wake for the top of a stack, or nothing outside a
    /// driver.
    Stack(Option<&'a Arc<StackWake>>),
    /// A child of [`Children`](super::Children)'s own, which queues it for
    /// a visit and then wakes what it runs in, the second. It is made the
    /// first time it is asked for.
    Child(&'a ChildWaker, &'a Wakes<'a>),
}

impl Wakes<'_> {
    /// What waking the layer wakes, made now if it is a child's that has
    /// none yet, or `None` outside a driver.
    pub(super) fn target(&self) -> Option<WakeTarget> {
        match *self {
            Wakes::Stack(stack) => stack.cloned().map(WakeTarget::Stack),
            Wakes::Child(child, around) => Some(WakeTarget::Child(child.wake(around).clone())),
        }
    }

    /// The target as a std waker, for the task system: one that wakes
    /// nothing outside a driver.
    pub(super) fn waker(&self) -> Waker {
        match self.target() {
            Some(target) => target.waker(),
            None => Waker::noop().clone(),
        }
    }
}

impl<'a, E, T: Ord + Copy> Env<'a, E, T> {
    /// An environment for one call to the top of a stack, which may be
    /// [`MAX_DEPTH`] deep, outside any driver: its [`waker`](Self::waker)
    /// wakes nothing, and its timers go into `timers`.
    pub fn new(
        now: Instant,
        entropy: &'a dyn Entropy,
        budget: &'a Budget,
        observer: &'a mut dyn Observe<E>,
        timers: &'a mut Timetable<T>,
    ) -> Env<'a, E, T> {
        let (alarms, refused) = timers.split();
        Env {
            now,
            entropy,
            budget,
            observing: observer.interested(),
            observer,
            room: MAX_DEPTH,
            wakes: Wakes::Stack(None),
            alarms,
            refused,
            layer: OUTSIDE,
            world: None,
            moved: false,
        }
    }

    /// This environment, for a stack that runs in a proc of a world whose
    /// budget node is `room`.
    pub fn reaching(self, room: Room<'a>) -> Env<'a, E, T> {
        Env {
            world: Some(room),
            ..self
        }
    }

    /// This environment, for a stack whose proc is readied by `stack`: a
    /// layer's [`waker`](Self::waker) wakes it, and so does a child's.
    pub fn waking(self, stack: &'a Arc<StackWake>) -> Env<'a, E, T> {
        Env {
            wakes: Wakes::Stack(Some(stack)),
            ..self
        }
    }

    /// An environment for one call to `layer`, the top of a stack that a
    /// driver runs, whose [`waker`](Self::waker) is the driver's `stack`
    /// and whose timers go into the driver's `timers`.
    pub(super) fn in_stack(
        now: Instant,
        entropy: &'a dyn Entropy,
        budget: &'a Budget,
        observer: &'a mut dyn Observe<E>,
        stack: &'a Arc<StackWake>,
        timers: &'a mut Timetable<T>,
        layer: &'static str,
    ) -> Env<'a, E, T> {
        let (alarms, refused) = timers.split();
        Env {
            now,
            entropy,
            budget,
            observing: observer.interested(),
            observer,
            room: MAX_DEPTH,
            wakes: Wakes::Stack(Some(stack)),
            alarms,
            refused,
            layer,
            world: None,
            moved: false,
        }
    }
}

impl<'a, E, T: Ord + Copy> Env<'a, E, T> {
    /// Whether `part` may run one level below the layer this environment
    /// is for: whether its [`depth`](Layer::depth) fits in what is left of
    /// [`MAX_DEPTH`] below this layer. A layer that adds a part while it
    /// runs checks the part with this before it keeps it.
    pub fn fits_below(&self, part: &impl Layer) -> bool {
        part.depth() < self.room
    }

    /// Arms `timer` to go off at `at`, moving it if it is armed. It goes
    /// off once, when time reaches `at`, and the driver hands it to
    /// [`on_timer`](Layer::on_timer).
    ///
    /// `at` must be later than [`now`](Self::now), unless `timer` is armed
    /// for `at` already, which changes nothing. Any other time is
    /// refused with [`NotAfterNow`], and the stack is ended for it, with
    /// an error that names this layer
    /// ([`DriverError::Timer`](super::DriverError::Timer)): a timer due
    /// now would be due again as soon as it fired, and nothing would move
    /// time on. A layer over an engine that reports a time that has come,
    /// such as a QUIC connection's next timeout, runs the engine's timeout
    /// first, until the engine reports a later time or none.
    pub fn arm(&mut self, timer: T, at: Instant) -> Result<(), NotAfterNow>
    where
        T: Ord + Copy,
    {
        self.alarms.arm(timer, at, self.now).inspect_err(|refused| {
            self.refused.get_or_insert(Refused {
                layer: self.layer,
                refused: *refused,
            });
        })
    }

    /// Disarms `timer`. Returns whether it was armed.
    pub fn disarm(&mut self, timer: &T) -> bool
    where
        T: Ord + Copy,
    {
        self.alarms.disarm(timer)
    }

    /// Disarms every armed timer of this layer's that `which` names: what
    /// a layer made of parts does when a part ends, so an ended part keeps
    /// no timers.
    pub fn disarm_where(&mut self, mut which: impl FnMut(&T) -> bool)
    where
        T: Ord + Copy,
    {
        self.alarms.disarm_where(&mut which);
    }

    /// The stack's timer due first, taken out, if this is the environment
    /// for the top of a stack and one is due now: what a driver fires. It
    /// is noted as fired.
    pub(super) fn take_due(&mut self) -> Option<T>
    where
        T: Ord + Copy,
    {
        let due = self.alarms.take_due(self.now);
        if due.is_some() {
            self.timer_fired();
        }
        due
    }

    /// Whether a timer was refused in the stack's call so far.
    pub(super) fn refused(&self) -> bool {
        self.refused.is_some()
    }

    /// Runs `body`, and takes the timer refused during it, if any. A timer
    /// refused before the call, by another part, is set aside for the call
    /// and put back after. A layer that ends only the part a refusal came
    /// from, as [`Children`](super::Children) ends one child, takes it so.
    pub(super) fn noted<R>(&mut self, body: impl FnOnce(&mut Self) -> R) -> (R, Option<Refused>) {
        let before = self.refused.take();
        let result = body(self);
        let found = self.refused.take();
        *self.refused = before;
        (result, found)
    }

    /// Gets this layer called again: for state that changes outside the
    /// layer's calls, such as a request another task makes. Waking it
    /// wakes whatever runs the stack, which then runs it
    /// ([`Driver::run`](super::Driver::run)), and a child of
    /// [`Children`](super::Children) is visited in that run. The waker
    /// stays good for as long as the layer runs in this stack, so a layer
    /// may keep the first one it gets.
    pub fn waker(&self) -> Waker {
        self.wakes.waker()
    }

    /// A waiter on a budget that wakes what [`waker`](Self::waker) wakes,
    /// for a layer that waits on a view of its own
    /// ([`Budget::wake_when_freed`]). Outside a driver it wakes nothing.
    pub fn waiter(&self) -> Waiter {
        let target = self
            .wakes
            .target()
            .unwrap_or_else(|| WakeTarget::Task(Arc::default()));
        Waiter::new(target)
    }

    /// What gets this layer called again, for a router that makes its
    /// children's wakers from it.
    pub(super) fn wakes(&self) -> Wakes<'_> {
        self.wakes
    }

    /// The run's time, read by the driver before this call.
    pub fn now(&self) -> Instant {
        self.now
    }

    /// The run's entropy. Every draw comes from the same stream, in the
    /// order the calls make them.
    pub fn entropy(&self) -> &dyn Entropy {
        self.entropy
    }

    /// The connection's budget. Charge before allocating.
    ///
    /// This is the old path for a layer's charges. The new one is the
    /// world's budget node of the proc the stack runs in
    /// ([`world`](Self::world)). Each area of the stdlib moves its layers'
    /// charges there, and once no layer charges this budget, it goes, and
    /// with it the shared [`Budget`] type.
    pub fn budget(&self) -> &Budget {
        self.budget
    }

    /// The budget node in the world's core of the proc this stack runs
    /// in, or `None` for a stack that runs in no proc, such as one called
    /// with [`new`](Self::new) and not [`reaching`](Self::reaching) one.
    /// A charge there that does not fit makes the proc wait for room, and
    /// the stack is called again once it fits.
    pub fn world(&mut self) -> Option<Room<'_>> {
        self.world.as_mut().map(Room::reborrow)
    }

    /// Whether anything keeps this call's reports. A report that costs
    /// work to build can be skipped when nothing does.
    pub fn observing(&self) -> bool {
        self.observing
    }

    /// Reports `report`, unless nothing keeps reports.
    pub fn report(&mut self, report: E) {
        if self.observing {
            self.observer.observe(report);
        }
    }

    /// Notes that this call took input: bytes or an item the layer held,
    /// or a part of it was offered, are now used up or handed on. A layer
    /// calls it where the input goes, not where it reports a change; an
    /// [`advance`](Layer::advance) that reports a change has taken input,
    /// made output, or had a timer fire before it.
    pub fn took_input(&mut self) {
        self.moved = true;
    }

    /// Notes that this call made output: a command, an event or work that
    /// a [`take_command`](Layer::take_command),
    /// [`take_event`](Layer::take_event),
    /// [`take_urgent`](Layer::take_urgent) or
    /// [`take_work`](Layer::take_work) now hands over, or that a part now
    /// holds.
    pub fn made_output(&mut self) {
        self.moved = true;
    }

    /// Notes that a timer fired in this call: one of the stack's, which the
    /// driver took out to hand to [`on_timer`](Layer::on_timer) and notes
    /// itself, or one of an engine the layer runs, such as a QUIC
    /// connection's timeout, which came due and which the layer ran.
    pub fn timer_fired(&mut self) {
        self.moved = true;
    }

    /// Whether this call, or a call into a part of it, took input, made
    /// output or had a timer fire so far, and forgets it: what the driver
    /// reads after each [`advance`](Layer::advance).
    pub(super) fn take_moved(&mut self) -> bool {
        core::mem::take(&mut self.moved)
    }

    /// Runs `body` with an environment for a part of this layer, one level
    /// below it, that reports as this layer does and whose timers are this
    /// layer's, named the same. A layer that counts itself in its
    /// [`depth`](Layer::depth) calls its parts through this or
    /// [`scoped`](Self::scoped).
    pub fn part<R>(&mut self, body: impl FnOnce(&mut Env<'_, E, T>) -> R) -> R {
        // The part shares everything with this layer but the depth left,
        // so it borrows this environment rather than a copy of it.
        let room = self.room;
        self.room = room.saturating_sub(1);
        let result = body(self);
        self.room = room;
        result
    }

    /// Runs a part one level below this layer with its own typed observer.
    /// Its observation interest comes from that observer; the clock,
    /// entropy, budget, timers and waker remain those of this call.
    pub fn observed<P, R>(
        &mut self,
        observer: &mut dyn Observe<P>,
        body: impl FnOnce(&mut Env<'_, P, T>) -> R,
    ) -> R
    where
        T: Ord + Copy,
    {
        let mut env = Env {
            now: self.now,
            entropy: self.entropy,
            budget: self.budget,
            observing: observer.interested(),
            observer,
            room: self.room.saturating_sub(1),
            wakes: self.wakes,
            alarms: Sink::Part(self.alarms.alarms()),
            refused: &mut *self.refused,
            layer: self.layer,
            world: self.world.as_mut().map(Room::reborrow),
            moved: false,
        };
        let result = body(&mut env);
        self.moved |= env.moved;
        result
    }

    /// Runs `body` on `part`, a part of this layer one level below it,
    /// with an environment whose reports `wrap` turns into this layer's
    /// and whose timers `nest` names among this layer's.
    pub fn scoped<L: Layer, R>(
        &mut self,
        part: &mut L,
        wrap: impl FnMut(L::Report) -> E,
        nest: impl Nest<T, L::Timer>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R
    where
        T: Ord + Copy,
    {
        let budget = self.budget;
        self.scoped_in(budget, part, wrap, nest, body)
    }

    /// Runs `body` on `part`, as [`scoped`](Self::scoped) does, charging
    /// its own `budget`: a child in a budget of its own, while time,
    /// entropy, timers and report ownership stay the layer's. The parent
    /// still accounts for its routing state.
    pub fn scoped_in<L: Layer, R>(
        &mut self,
        budget: &Budget,
        part: &mut L,
        wrap: impl FnMut(L::Report) -> E,
        nest: impl Nest<T, L::Timer>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R
    where
        T: Ord + Copy,
    {
        let wakes = self.wakes;
        self.scope(budget, wakes, part, wrap, nest, body)
    }

    /// Runs a call into a child of [`Children`](super::Children), as
    /// [`scoped_in`](Self::scoped_in) does, with the child's own waker,
    /// which gets the child visited.
    pub(super) fn scoped_child<L: Layer, R>(
        &mut self,
        budget: &Budget,
        child: &ChildWaker,
        part: &mut L,
        wrap: impl FnMut(L::Report) -> E,
        nest: impl Nest<T, L::Timer>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R
    where
        T: Ord + Copy,
    {
        let around = self.wakes;
        self.scope(budget, Wakes::Child(child, &around), part, wrap, nest, body)
    }

    /// Runs `body` on `part`, as [`scoped`](Self::scoped) does, with the
    /// part's timers in `timers`, a table of this layer's own, and its
    /// refusals this stack's: for a layer that hides the type of what it
    /// holds, such as a boxed stack, which keeps the timers of what it
    /// holds and arms one timer of its own for the earliest.
    pub fn scoped_in_table<L: Layer, R>(
        &mut self,
        timers: &mut Timetable<L::Timer>,
        part: &mut L,
        wrap: impl FnMut(L::Report) -> E,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R {
        let mut wrapped = Wrapped {
            inner: &mut *self.observer,
            wrap,
        };
        let (alarms, _) = timers.split();
        let mut env = Env {
            now: self.now,
            entropy: self.entropy,
            budget: self.budget,
            observer: &mut wrapped,
            observing: self.observing,
            room: self.room.saturating_sub(1),
            wakes: self.wakes,
            alarms,
            refused: &mut *self.refused,
            layer: core::any::type_name::<L>(),
            world: self.world.as_mut().map(Room::reborrow),
            moved: false,
        };
        let result = body(part, &mut env);
        self.moved |= env.moved;
        result
    }

    fn scope<L: Layer, R>(
        &mut self,
        budget: &Budget,
        wakes: Wakes<'_>,
        part: &mut L,
        wrap: impl FnMut(L::Report) -> E,
        nest: impl Nest<T, L::Timer>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R
    where
        T: Ord + Copy,
    {
        let mut wrapped = Wrapped {
            inner: &mut *self.observer,
            wrap,
        };
        let mut nested = Nested {
            outer: self.alarms.alarms(),
            nest,
        };
        let mut env = Env {
            now: self.now,
            entropy: self.entropy,
            budget,
            observer: &mut wrapped,
            observing: self.observing,
            room: self.room.saturating_sub(1),
            wakes,
            alarms: Sink::Part(&mut nested),
            refused: &mut *self.refused,
            layer: core::any::type_name::<L>(),
            world: self.world.as_mut().map(Room::reborrow),
            moved: false,
        };
        let result = body(part, &mut env);
        self.moved |= env.moved;
        result
    }
}

struct Wrapped<'b, E, F> {
    inner: &'b mut dyn Observe<E>,
    wrap: F,
}

impl<E, P, F: FnMut(P) -> E> Observe<P> for Wrapped<'_, E, F> {
    fn observe(&mut self, event: P) {
        self.inner.observe((self.wrap)(event));
    }

    fn interested(&self) -> bool {
        self.inner.interested()
    }
}
