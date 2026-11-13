use fictionet::time::Instant;
use fictionet::world::NotAfterNow;
use fictionet_buf::{FIXED_PLACES, Seq, Table};

/// A stack's armed timers: the table a [`Driver`](super::Driver) keeps,
/// with one entry per timer, each due at one time.
///
/// Arming a timer that is armed moves it. Of two timers due at the same
/// time, the one armed first comes first, so ties break the same way in
/// every run. Firing a timer takes it out: a timer is delivered once, and
/// a layer that wants time again arms again.
///
/// A timer is armed only for a time later than the time it is armed at.
/// So once the timers due at a time have fired, none is due until time
/// moves, and whatever waits for the table's [`next`](Self::next) time
/// always waits for a later one.
///
/// Its proof size `N`, the most timers it holds under Kani, is chosen
/// where it is declared, as for the containers it is made of.
pub struct Timetable<T, const N: usize = FIXED_PLACES> {
    entries: Entries<T, N>,
    /// The first timer this table's stack asked for at a time not later
    /// than its call's, since it was last [taken](Self::take_refused).
    refused: Option<Refused>,
}

/// The armed timers themselves.
pub(super) struct Entries<T, const N: usize> {
    /// Each armed timer, with when it is due and the arming that orders
    /// it among the timers due at that time.
    by_timer: Table<T, (Instant, u64), N>,
    /// The same timers, by when they are due.
    by_time: Table<(Instant, u64), T, N>,
    /// How many times a timer has been armed: the next arming's number.
    armed: u64,
}

/// A timer armed for a time not later than now, and the layer that asked
/// for it. The stack that holds such a layer is ended
/// ([`DriverError::Timer`](super::DriverError::Timer)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    /// The type name of the layer that armed the timer.
    pub layer: &'static str,
    /// The time it asked for, and the time of its call.
    pub refused: NotAfterNow,
}

/// Timers hold times and names, and names are fixed protocol identifiers,
/// never payload: there is no charge in them.
impl<T, const N: usize> fictionet_buf::Audit for Timetable<T, N> {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl<T: Ord + Clone, const N: usize> Default for Timetable<T, N> {
    fn default() -> Self {
        Timetable::new()
    }
}

impl<T: Ord + Clone, const N: usize> Timetable<T, N> {
    /// No timers.
    pub fn new() -> Timetable<T, N> {
        Timetable {
            entries: Entries {
                by_timer: Table::new(),
                by_time: Table::new(),
                armed: 0,
            },
            refused: None,
        }
    }

    /// Arms `timer` to go off at `at`, a time later than `now`, moving it
    /// if it is armed. A timer armed again for the time it is armed for
    /// stays as it is, in its place, even when that time has come: it
    /// still fires once. Any other time not later than `now` is refused,
    /// and the table is left as it was.
    pub fn arm(&mut self, timer: T, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        self.entries.arm(timer, at, now)
    }

    /// Disarms `timer`. Returns whether it was armed.
    pub fn disarm(&mut self, timer: &T) -> bool {
        self.entries.disarm(timer)
    }

    /// Disarms every timer `which` names.
    pub fn disarm_where(&mut self, mut which: impl FnMut(&T) -> bool) {
        self.entries.disarm_where(&mut which);
    }

    /// Takes out the timer due first, if it is due at `now`.
    pub fn take_due(&mut self, now: Instant) -> Option<T> {
        self.entries.take_due(now)
    }

    /// When the timer due first goes off.
    pub fn next(&self) -> Option<Instant> {
        self.entries.by_time.first().map(|(&(at, _), _)| at)
    }

    /// When `timer` goes off, if it is armed.
    pub fn get(&self, timer: &T) -> Option<Instant> {
        self.entries.by_timer.get(timer).map(|&(at, _)| at)
    }

    /// Disarms every timer.
    pub fn clear(&mut self) {
        let entries = &mut self.entries;
        while let Some((_, timer)) = entries.by_time.pop_first() {
            entries.by_timer.remove(&timer);
        }
    }

    /// How many timers are armed.
    pub fn len(&self) -> usize {
        self.entries.by_timer.len()
    }

    /// Whether none are armed.
    pub fn is_empty(&self) -> bool {
        self.entries.by_timer.is_empty()
    }

    /// The first timer refused since this was last called, if any, with
    /// the layer that asked for it.
    pub fn take_refused(&mut self) -> Option<Refused> {
        self.refused.take()
    }
}

impl<T: Ord + Clone> Timetable<T> {
    /// The timers and the note of what was refused, apart, for an
    /// environment that borrows both.
    pub(super) fn split(&mut self) -> (Sink<'_, T>, &mut Option<Refused>) {
        (Sink::Table(&mut self.entries), &mut self.refused)
    }
}

impl<T: Ord + Clone, const N: usize> Entries<T, N> {
    fn take_due(&mut self, now: Instant) -> Option<T> {
        let (&(at, _), _) = self.by_time.first()?;
        if at > now {
            return None;
        }
        let (_, timer) = self.by_time.pop_first()?;
        self.by_timer.remove(&timer);
        Some(timer)
    }
}

/// Where an environment's timers go: a stack's table itself, reached
/// directly, or a part's place in its layer's timers.
pub(super) enum Sink<'a, T> {
    Table(&'a mut Entries<T, FIXED_PLACES>),
    Part(&'a mut dyn Alarms<T>),
}

impl<T: Ord + Clone> Sink<'_, T> {
    pub(super) fn arm(&mut self, timer: T, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        match self {
            Sink::Table(entries) => entries.arm(timer, at, now),
            Sink::Part(alarms) => alarms.arm(timer, at, now),
        }
    }

    pub(super) fn disarm(&mut self, timer: &T) -> bool {
        match self {
            Sink::Table(entries) => entries.disarm(timer),
            Sink::Part(alarms) => alarms.disarm(timer),
        }
    }

    pub(super) fn disarm_where(&mut self, which: &mut dyn FnMut(&T) -> bool) {
        match self {
            Sink::Table(entries) => entries.disarm_where(which),
            Sink::Part(alarms) => alarms.disarm_where(which),
        }
    }

    /// The timer due first, taken out, if this is a stack's table and it
    /// is due at `now`: what a driver fires.
    pub(super) fn take_due(&mut self, now: Instant) -> Option<T> {
        match self {
            Sink::Table(entries) => entries.take_due(now),
            Sink::Part(_) => None,
        }
    }

    /// The same sink, borrowed for a part's call.
    pub(super) fn alarms(&mut self) -> &mut dyn Alarms<T> {
        match self {
            Sink::Table(entries) => &mut **entries,
            Sink::Part(alarms) => &mut **alarms,
        }
    }
}

/// Where a layer's timers go: a table, or a part's place in its layer's.
pub(super) trait Alarms<T> {
    /// Arms `timer` for `at`, a time later than `now`.
    fn arm(&mut self, timer: T, at: Instant, now: Instant) -> Result<(), NotAfterNow>;
    /// Disarms `timer`.
    fn disarm(&mut self, timer: &T) -> bool;
    /// Disarms every timer `which` names.
    fn disarm_where(&mut self, which: &mut dyn FnMut(&T) -> bool);
}

impl<T: Ord + Clone, const N: usize> Alarms<T> for Entries<T, N> {
    fn arm(&mut self, timer: T, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        let armed = self.by_timer.get(&timer).copied();
        // Armed again for the time it has, a timer stays as it is, due or
        // not: nothing is added, and it still fires once.
        if armed.is_some_and(|(armed, _)| armed == at) {
            return Ok(());
        }
        if at <= now {
            return Err(NotAfterNow { at, now });
        }
        if let Some(when) = armed {
            self.by_time.remove(&when);
        }
        let arming = self.armed;
        self.armed += 1;
        self.by_time.insert((at, arming), timer.clone());
        self.by_timer.insert(timer, (at, arming));
        Ok(())
    }

    fn disarm(&mut self, timer: &T) -> bool {
        match self.by_timer.remove(timer) {
            Some(when) => {
                self.by_time.remove(&when);
                true
            }
            None => false,
        }
    }

    fn disarm_where(&mut self, which: &mut dyn FnMut(&T) -> bool) {
        let mut gone: Seq<T, N> = Seq::new();
        for (timer, _) in self.by_timer.iter() {
            if which(timer) {
                gone.push(timer.clone());
            }
        }
        while let Some(timer) = gone.pop() {
            self.disarm(&timer);
        }
    }
}

/// How a part's timers are named among its layer's: how the layer names
/// a timer of the part's, and which of the layer's timers are the part's.
/// A layer made of parts gives each part's calls an environment whose
/// timers go into the layer's own through one of these
/// ([`Env::scoped`](super::Env::scoped)).
pub trait Nest<T, Q> {
    /// The layer's name for the part's timer `timer`.
    fn wrap(&self, timer: Q) -> T;
    /// The part's own name for `timer`, if it is one of the part's.
    fn unwrap<'t>(&self, timer: &'t T) -> Option<&'t Q>;
    /// The part asked for `timer` to be armed: for a layer that keeps the
    /// names of what each part armed, so it can disarm them when the part
    /// ends without looking through every timer of its stack.
    fn armed(&mut self, _timer: &Q) {}
    /// The part disarmed `timer`.
    fn disarmed(&mut self, _timer: &Q) {}
}

/// The lower part of a [`Side`](super::Side): the lower layer of a
/// [`Chain`](super::Chain), the first one of a [`Switch`](super::Switch),
/// or the first choice of a `Side` that is a layer.
#[derive(Clone, Copy, Debug)]
pub struct Lower;

/// The upper part of a [`Side`](super::Side).
#[derive(Clone, Copy, Debug)]
pub struct Upper;

impl<A, B> Nest<super::Side<A, B>, A> for Lower {
    fn wrap(&self, timer: A) -> super::Side<A, B> {
        super::Side::Lower(timer)
    }
    fn unwrap<'t>(&self, timer: &'t super::Side<A, B>) -> Option<&'t A> {
        match timer {
            super::Side::Lower(timer) => Some(timer),
            super::Side::Upper(_) => None,
        }
    }
}

impl<A, B> Nest<super::Side<A, B>, B> for Upper {
    fn wrap(&self, timer: B) -> super::Side<A, B> {
        super::Side::Upper(timer)
    }
    fn unwrap<'t>(&self, timer: &'t super::Side<A, B>) -> Option<&'t B> {
        match timer {
            super::Side::Upper(timer) => Some(timer),
            super::Side::Lower(_) => None,
        }
    }
}

/// A part whose timers are its layer's, named the same.
#[derive(Clone, Copy, Debug)]
pub struct Same;

impl<T> Nest<T, T> for Same {
    fn wrap(&self, timer: T) -> T {
        timer
    }
    fn unwrap<'t>(&self, timer: &'t T) -> Option<&'t T> {
        Some(timer)
    }
}

/// A part's place in its layer's timers, as a sink of the part's.
pub(super) struct Nested<'b, T, N> {
    pub(super) outer: &'b mut dyn Alarms<T>,
    pub(super) nest: N,
}

impl<T, Q: Clone, N: Nest<T, Q>> Alarms<Q> for Nested<'_, T, N> {
    fn arm(&mut self, timer: Q, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        self.nest.armed(&timer);
        self.outer.arm(self.nest.wrap(timer), at, now)
    }

    fn disarm(&mut self, timer: &Q) -> bool {
        self.nest.disarmed(timer);
        self.outer.disarm(&self.nest.wrap(timer.clone()))
    }

    fn disarm_where(&mut self, which: &mut dyn FnMut(&Q) -> bool) {
        let nest = &self.nest;
        self.outer
            .disarm_where(&mut |timer| nest.unwrap(timer).is_some_and(&mut *which));
    }
}
