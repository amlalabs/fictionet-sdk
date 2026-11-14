use fictionet::time::Instant;
use fictionet::world::NotAfterNow;
use fictionet_buf::{FIXED_PLACES, Fork, IndexedTable, Keys, Seq};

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
/// The earliest timer stays inline, so a single timer allocates nothing.
/// Additional timers use an indexed table; its proof size `N` bounds
/// that table under Kani, as for the containers it is made of.
pub struct Timetable<T: Ord + Copy, const N: usize = FIXED_PLACES> {
    entries: Entries<T, N>,
    /// The first timer this table's stack asked for at a time not later
    /// than its call's, since it was last [taken](Self::take_refused).
    refused: Option<Refused>,
}

/// The earliest timer and the remaining indexed timers. The arming
/// orders equal deadlines, and each timer is stored exactly once.
pub(super) struct Entries<T: Ord + Copy, const N: usize> {
    first: Option<((Instant, u64), Named<T>)>,
    by_time: IndexedTable<(Instant, u64), Named<T>, N>,
    /// How many times a timer has been armed: the next arming's number.
    armed: u64,
}

/// A timer's name, as an entry of the table, found under itself.
struct Named<T>(T);

impl<T: Ord + Copy> Keys for Named<T> {
    type Key = T;
    type Keys = [Option<T>; 1];

    fn keys(&self) -> Self::Keys {
        [Some(self.0)]
    }
}

impl<T: Ord + Copy, const N: usize> Entries<T, N> {
    /// When `timer` is due, and its arming, if it is armed.
    fn find(&self, timer: T) -> Option<(Instant, u64)> {
        self.first
            .as_ref()
            .filter(|(_, named)| named.0 == timer)
            .map(|(when, _)| *when)
            .or_else(|| self.by_time.matching(timer).next().map(|(when, _)| when))
    }

    fn first(&self) -> Option<(&(Instant, u64), &Named<T>)> {
        self.first.as_ref().map(|(when, named)| (when, named))
    }

    fn iter(&self) -> impl Iterator<Item = (&(Instant, u64), &Named<T>)> {
        self.first().into_iter().chain(self.by_time.iter())
    }

    fn len(&self) -> usize {
        usize::from(self.first.is_some()) + self.by_time.len()
    }

    fn insert(&mut self, when: (Instant, u64), named: Named<T>) {
        match &mut self.first {
            None => self.first = Some((when, named)),
            Some(first) if when < first.0 => {
                let (when, named) = std::mem::replace(first, (when, named));
                self.by_time.insert(when, named);
            }
            Some(_) => {
                self.by_time.insert(when, named);
            }
        }
    }

    fn remove(&mut self, when: &(Instant, u64)) -> Option<Named<T>> {
        if self.first.as_ref().is_some_and(|(first, _)| first == when) {
            let (_, named) = self.first.take().unwrap();
            self.first = self.by_time.pop_first();
            Some(named)
        } else {
            self.by_time.remove(when)
        }
    }

    fn pop_first(&mut self) -> Option<((Instant, u64), Named<T>)> {
        let first = self.first.take()?;
        self.first = self.by_time.pop_first();
        Some(first)
    }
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
impl<T: Ord + Copy, const N: usize> fictionet_buf::Audit for Timetable<T, N> {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// A fork has the same timers, due at the same times and in the same
/// order, and the same refusal waiting to be taken.
impl<T: Ord + Copy + Fork, const N: usize> Fork for Timetable<T, N> {
    fn fork(&self) -> Timetable<T, N> {
        Timetable {
            entries: Entries {
                first: self.entries.first.fork(),
                by_time: self.entries.by_time.fork(),
                armed: self.entries.armed,
            },
            refused: self.refused,
        }
    }
}

/// Two tables are equal when they arm the same timers for the same times,
/// in the same order, and wait on the same refusal: they fire the same.
impl<T: Ord + Copy, const N: usize> PartialEq for Timetable<T, N> {
    fn eq(&self, other: &Timetable<T, N>) -> bool {
        self.entries.first == other.entries.first
            && self.entries.by_time == other.entries.by_time
            && self.entries.armed == other.entries.armed
            && self.refused == other.refused
    }
}

impl<T: Ord + Copy, const N: usize> Eq for Timetable<T, N> {}

impl<T: Ord + Copy + std::hash::Hash, const N: usize> std::hash::Hash for Timetable<T, N> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.entries.first.hash(state);
        self.entries.by_time.hash(state);
        self.entries.armed.hash(state);
        (self.refused)
            .map(|r| (r.layer, r.refused.at, r.refused.now))
            .hash(state);
    }
}

/// Each timer's time goes to the basis, so a table is read relative to the
/// world's clock.
impl<T: Ord + Copy, const N: usize> fictionet::world::Rebase for Timetable<T, N> {
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        let mut armed = Vec::with_capacity(self.entries.len());
        while let Some(entry) = self.entries.pop_first() {
            armed.push(entry);
        }
        for ((mut at, arming), named) in armed {
            basis.time(&mut at);
            self.entries.insert((at, arming), named);
        }
    }
}

impl<T: PartialEq> PartialEq for Named<T> {
    fn eq(&self, other: &Named<T>) -> bool {
        self.0 == other.0
    }
}

impl<T: std::hash::Hash> std::hash::Hash for Named<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<T: Fork> Fork for Named<T> {
    fn fork(&self) -> Named<T> {
        Named(self.0.fork())
    }
}

impl<T: Ord + Copy, const N: usize> Default for Timetable<T, N> {
    fn default() -> Self {
        Timetable::new()
    }
}

impl<T: Ord + Copy, const N: usize> Timetable<T, N> {
    /// No timers.
    pub fn new() -> Timetable<T, N> {
        Timetable {
            entries: Entries {
                first: None,
                by_time: IndexedTable::new(),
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
        self.entries.first().map(|(&(at, _), _)| at)
    }

    /// When `timer` goes off, if it is armed.
    pub fn get(&self, timer: &T) -> Option<Instant> {
        self.entries.find(*timer).map(|(at, _)| at)
    }

    /// Disarms every timer.
    pub fn clear(&mut self) {
        while self.entries.pop_first().is_some() {}
    }

    /// How many timers are armed.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether none are armed.
    pub fn is_empty(&self) -> bool {
        self.entries.first.is_none()
    }

    /// The armed timers in the order they fire, each with its time as
    /// nanoseconds from `now`, and the refusal not yet taken: what decides
    /// the table's future, for an exploration's key. The arming numbers are
    /// left out, since only their order decides anything, and the order is
    /// the list's.
    #[cfg(feature = "explore")]
    #[allow(clippy::type_complexity)]
    pub fn exploration_key(
        &self,
        now: Instant,
    ) -> (Vec<(i128, T)>, Option<(&'static str, i128, i128)>) {
        let relative = |at: Instant| {
            at.since_start().as_nanos() as i128 - now.since_start().as_nanos() as i128
        };
        let armed = self
            .entries
            .iter()
            .map(|(&(at, _), timer)| (relative(at), timer.0))
            .collect();
        let refused = self.refused.map(|refused| {
            (
                refused.layer,
                relative(refused.refused.at),
                relative(refused.refused.now),
            )
        });
        (armed, refused)
    }

    /// The first timer refused since this was last called, if any, with
    /// the layer that asked for it.
    pub fn take_refused(&mut self) -> Option<Refused> {
        self.refused.take()
    }
}

impl<T: Ord + Copy> Timetable<T> {
    /// The timers and the note of what was refused, apart, for an
    /// environment that borrows both.
    pub(super) fn split(&mut self) -> (Sink<'_, T>, &mut Option<Refused>) {
        (Sink::Table(&mut self.entries), &mut self.refused)
    }
}

impl<T: Ord + Copy, const N: usize> Entries<T, N> {
    fn take_due(&mut self, now: Instant) -> Option<T> {
        let (&(at, _), _) = self.first()?;
        if at > now {
            return None;
        }
        let (_, Named(timer)) = self.pop_first()?;
        Some(timer)
    }
}

/// Where an environment's timers go: a stack's table itself, reached
/// directly, or a part's place in its layer's timers.
pub(super) enum Sink<'a, T: Ord + Copy> {
    Table(&'a mut Entries<T, FIXED_PLACES>),
    Part(&'a mut dyn Alarms<T>),
}

impl<T: Ord + Copy> Sink<'_, T> {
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

impl<T: Ord + Copy, const N: usize> Alarms<T> for Entries<T, N> {
    fn arm(&mut self, timer: T, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        let armed = self.find(timer);
        // Armed again for the time it has, a timer stays as it is, due or
        // not: nothing is added, and it still fires once.
        if armed.is_some_and(|(armed, _)| armed == at) {
            return Ok(());
        }
        if at <= now {
            return Err(NotAfterNow { at, now });
        }
        if let Some(when) = armed {
            self.remove(&when);
        }
        let arming = self.armed;
        self.armed += 1;
        self.insert((at, arming), Named(timer));
        Ok(())
    }

    fn disarm(&mut self, timer: &T) -> bool {
        match self.find(*timer) {
            Some(when) => {
                self.remove(&when);
                true
            }
            None => false,
        }
    }

    fn disarm_where(&mut self, which: &mut dyn FnMut(&T) -> bool) {
        let mut gone: Seq<(Instant, u64), N> = Seq::new();
        for (when, Named(timer)) in self.iter() {
            if which(timer) {
                gone.push(*when);
            }
        }
        while let Some(when) = gone.pop() {
            self.remove(&when);
        }
    }
}

/// A timer that has only to fire no later than a time, and the time it is
/// armed for, as its layer armed it.
///
/// A layer whose deadline moves later often, as an idle limit does on
/// each read, arms it through this: [`by`](Self::by) calls the
/// environment only when the timer has no time or a later one than asked,
/// so a deadline that moves later leaves the timer armed for the earlier
/// time. When that fires, the layer finds its deadline not yet come and
/// asks for the later time again. So the rules are kept here once: arm
/// only when the time needed is earlier than the timer's, forget the time
/// when the timer fires ([`fired`](Self::fired)), and forget it when the
/// timer is disarmed ([`disarm`](Self::disarm)).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Armed(Option<Instant>);

impl Armed {
    /// The time it is armed for, as nanoseconds from `now`, for an
    /// exploration's key.
    #[cfg(feature = "explore")]
    pub fn exploration_key(self, now: Instant) -> Option<i128> {
        self.0
            .map(|at| at.since_start().as_nanos() as i128 - now.since_start().as_nanos() as i128)
    }

    /// Has `timer` fire no later than `at`: arms it for `at` unless it is
    /// armed for that time or an earlier one. A time not later than now
    /// is refused as [`Env::arm`](super::Env::arm) refuses it.
    pub fn by<E, T: Ord + Copy>(
        &mut self,
        env: &mut super::Env<'_, E, T>,
        timer: T,
        at: Instant,
    ) -> Result<(), NotAfterNow> {
        if !self.needs(at) {
            return Ok(());
        }
        env.arm(timer, at)?;
        self.0 = Some(at);
        Ok(())
    }

    /// Whether [`by`](Self::by) with `at` would arm the timer: it has no
    /// time, or a later one. A layer that must check something costly
    /// before it arms asks this first.
    pub fn needs(&self, at: Instant) -> bool {
        self.0.is_none_or(|armed| armed > at)
    }

    /// The timer fired: the driver took it out.
    pub fn fired(&mut self) {
        self.0 = None;
    }

    /// Disarms `timer`, if it is armed.
    pub fn disarm<E, T: Ord + Copy>(&mut self, env: &mut super::Env<'_, E, T>, timer: &T) {
        if self.0.take().is_some() {
            env.disarm(timer);
        }
    }

    /// When the timer is armed for, if it is.
    pub fn at(&self) -> Option<Instant> {
        self.0
    }
}

/// An armed time holds no charge.
impl fictionet_buf::Audit for Armed {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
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

impl<T, Q: Copy, N: Nest<T, Q>> Alarms<Q> for Nested<'_, T, N> {
    fn arm(&mut self, timer: Q, at: Instant, now: Instant) -> Result<(), NotAfterNow> {
        self.nest.armed(&timer);
        self.outer.arm(self.nest.wrap(timer), at, now)
    }

    fn disarm(&mut self, timer: &Q) -> bool {
        self.nest.disarmed(timer);
        self.outer.disarm(&self.nest.wrap(*timer))
    }

    fn disarm_where(&mut self, which: &mut dyn FnMut(&Q) -> bool) {
        let nest = &self.nest;
        self.outer
            .disarm_where(&mut |timer| nest.unwrap(timer).is_some_and(&mut *which));
    }
}
