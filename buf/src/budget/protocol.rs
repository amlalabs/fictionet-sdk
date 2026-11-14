//! A budget's wake protocol: taking bytes, giving them back, and asking to
//! be woken once a refused charge could fit, written once over the
//! budget's shared counts and its waiter list.
//!
//! Every atomic operation the protocol does is one call on [`Shared`],
//! [`Record`], their [`Count`]s and [`Tally`]s, the locked [`Waiters`], or
//! a [`Wake`]. In production these are the budget's atomics and its
//! mutex, and the calls compile to what direct use of them would. The
//! explorer gives them plain counts on which each call is a step it
//! schedules, so it runs this same code with a taker and a releaser in
//! every order of their operations.

use std::sync::atomic::{AtomicU64, Ordering};

use super::{Refusals, Starved, changes, update};
use crate::retry::Count;

/// A 64-bit counter of a budget, each call one atomic operation on it.
pub trait Tally {
    /// The value now.
    fn load(&self) -> u64;

    /// Sets the value.
    fn store(&self, value: u64);

    /// Adds one, and returns the value before.
    fn fetch_add_one(&self) -> u64;
}

impl Tally for AtomicU64 {
    fn load(&self) -> u64 {
        AtomicU64::load(self, Ordering::SeqCst)
    }

    fn store(&self, value: u64) {
        AtomicU64::store(self, value, Ordering::SeqCst);
    }

    fn fetch_add_one(&self) -> u64 {
        AtomicU64::fetch_add(self, 1, Ordering::SeqCst)
    }
}

/// Something a release or an ask wakes: a runner's waiter.
pub trait Wake {
    /// Wakes it.
    fn wake(&self);
}

/// The budget's list of waiting runners, locked: only one holder at a
/// time reads or changes it, and dropping it lets go of the lock.
pub trait Waiters {
    /// A runner's waiter, as the list holds it.
    type Waiter: Wake;

    /// The waiters taken off the list at once; waking it wakes each, in
    /// the order they were added.
    type Taken: Wake + Default;

    /// Takes every waiter off the list.
    fn take(&mut self) -> Self::Taken;

    /// Puts `waiter` on the list, if it is not on it already.
    fn add(&mut self, waiter: &Self::Waiter);
}

/// What every handle and view of one budget shares: the limit, the bytes
/// used, the least refused need, the number of wakes, and the waiter
/// list.
pub trait Shared {
    /// The bytes used and the least refused need.
    type Count: Count;
    /// The number of wakes.
    type Tally: Tally;
    /// A runner's waiter.
    type Waiter: Wake;
    /// The waiter list, locked.
    type Waiters<'a>: Waiters<Waiter = Self::Waiter>
    where
        Self: 'a;

    /// The limit, which never changes.
    fn limit(&self) -> usize;

    /// The bytes used.
    fn used(&self) -> &Self::Count;

    /// The least need that a charge refused since the runners were last
    /// woken noted, or 0 if none.
    fn wanted(&self) -> &Self::Count;

    /// How many times the runners were woken.
    fn wakes(&self) -> &Self::Tally;

    /// The waiter list, once no other holder has it locked.
    fn lock(&self) -> Self::Waiters<'_>;

    /// The rule of the protocol the explorer has taken out, if any.
    #[cfg(feature = "explore")]
    fn mutation(&self) -> WakeMutation {
        WakeMutation::None
    }
}

/// One asker's record of refusals: how many charges through its view were
/// refused, the count as of the last one that needed more than the limit,
/// and what that one needed.
pub trait Record {
    /// What the refusal past the limit needed.
    type Count: Count;
    /// The refusals counted.
    type Tally: Tally;

    /// How many charges were refused.
    fn refused(&self) -> &Self::Tally;

    /// `refused` as of the last refusal past the limit, or 0.
    fn starved(&self) -> &Self::Tally;

    /// What that refusal needed.
    fn need(&self) -> &Self::Count;
}

/// A rule of the protocol taken out, for the explorer to show that its
/// properties catch the protocol without it. Only builds with the
/// `explore` feature have it.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum WakeMutation {
    /// Every rule kept.
    #[default]
    None,
    /// A refused charge does not try again after noting its need.
    NoLastTry,
    /// An asker that finds room for the least refused need wakes only
    /// itself, and leaves the need noted and the other waiters asleep, as
    /// the protocol did before it paid the wake a release owed.
    NoOwedWake,
    /// An asker does not look at the room: it registers unless a release
    /// woke the runners since its mark or no need is noted.
    NoRoomCheck,
    /// Both the last try and the asker's look at the room are taken out.
    NoRecheck,
    /// An asker ignores a release that woke the runners since its mark.
    NoWokenMark,
}

/// Whether the explorer took out a rule that `mutations` names.
#[cfg(feature = "explore")]
fn without(shared: &impl Shared, mutations: &[WakeMutation]) -> bool {
    mutations.contains(&shared.mutation())
}

/// Where `record`'s refusals and `shared`'s wakes stand.
pub fn refusals(shared: &impl Shared, record: &impl Record) -> Refusals {
    Refusals {
        refused: record.refused().load(),
        wakes: shared.wakes().load(),
    }
}

/// Whether a charge through `record`'s view was refused since `since`.
pub fn refused_since(record: &impl Record, since: Refusals) -> bool {
    record.refused().load() != since.refused
}

/// The need of the last charge through `record`'s view that needed more
/// than the limit since `since`, if one did.
pub fn starved_since(
    shared: &impl Shared,
    record: &impl Record,
    since: Refusals,
) -> Option<Starved> {
    let starved = record.starved().load();
    (starved > since.refused).then(|| Starved {
        need: record.need().load(),
        limit: shared.limit(),
    })
}

/// Takes what `fits` says of the room left, or nothing when it says
/// nothing fits, which happens only while less than `need` bytes fit.
/// The caller keeps `held` bytes throughout the attempt and any retry.
pub fn take_with(
    shared: &impl Shared,
    record: &impl Record,
    need: usize,
    held: usize,
    fits: impl Fn(usize) -> Option<usize>,
) -> Option<usize> {
    if let Some(taken) = try_take(shared, &fits) {
        return Some(taken);
    }
    let refused = record.refused().fetch_add_one() + 1;
    let limit = shared.limit();
    if need > limit.saturating_sub(held) {
        // No release can ever leave room for it: the view records it,
        // for its runner to end on, and no one is woken for it.
        record.need().store(held.saturating_add(need));
        record.starved().store(refused);
        return None;
    }
    // No room. The refusal is counted; note what it needs before
    // trying once more: a release that frees room after the first try
    // either comes before this try, which then takes the room, or sees
    // the need and wakes the runners once there is room for it.
    let _ = update(shared.wanted(), changes::note_need(need));
    #[cfg(feature = "explore")]
    if without(shared, &[WakeMutation::NoLastTry, WakeMutation::NoRecheck]) {
        return None;
    }
    try_take(shared, &fits)
}

/// One pass over the count: what `fits` says of the room left, if
/// anything.
pub fn try_take(shared: &impl Shared, fits: &impl Fn(usize) -> Option<usize>) -> Option<usize> {
    let limit = shared.limit();
    let before = update(shared.used(), changes::take(limit, fits)).ok()?;
    fits(limit.saturating_sub(before))
}

/// Gives back `bytes`, waking the runners if that leaves room for the
/// least that a charge refused since they were last woken needed.
pub fn release(shared: &impl Shared, bytes: usize) {
    if bytes == 0 {
        return;
    }
    let used = shared.used().fetch_sub(bytes) - bytes;
    let room = shared.limit().saturating_sub(used);
    let enough = update(shared.wanted(), changes::meet_need(room));
    if enough.is_err() {
        return;
    }
    let waiting = {
        let mut waiting = shared.lock();
        shared.wakes().fetch_add_one();
        waiting.take()
    };
    waiting.wake();
}

/// Wakes `waiter` once memory frees after a charge through `record`'s view
/// refused since `since`; [`Budget::wake_when_freed`](super::Budget::wake_when_freed)
/// says when.
pub fn wake_when_freed<S: Shared>(
    shared: &S,
    record: &impl Record,
    waiter: &S::Waiter,
    since: Refusals,
) {
    if !refused_since(record, since) || starved_since(shared, record, since).is_some() {
        return;
    }
    let mut waiting = shared.lock();
    let wanted = shared.wanted().load();
    let woken = shared.wakes().load() != since.wakes;
    #[cfg(feature = "explore")]
    let woken = woken && !without(shared, &[WakeMutation::NoWokenMark]);
    if woken || wanted == 0 {
        drop(waiting);
        waiter.wake();
        return;
    }
    #[cfg(feature = "explore")]
    let room_check = !without(
        shared,
        &[WakeMutation::NoRoomCheck, WakeMutation::NoRecheck],
    );
    #[cfg(not(feature = "explore"))]
    let room_check = true;
    if room_check && shared.limit().saturating_sub(shared.used().load()) >= wanted {
        // There is room for the least refused need, and no release
        // woke anyone for it: the release that made the room freed its
        // bytes before that need was noted, and its charge then took
        // room on its last try, leaving the need behind. That release
        // owed a wake; it happens here, as `release` does it. Without
        // it the need stays noted with room for it, and every runner
        // refused meanwhile, whatever it needs, is woken at once each
        // time it asks, in a loop, until something else is released
        // (the `NoOwedWake` control of `explore/src/budget_wake.rs`).
        #[cfg(feature = "explore")]
        let owed = !without(shared, &[WakeMutation::NoOwedWake])
            && shared.wanted().compare_exchange(wanted, 0).is_ok();
        #[cfg(not(feature = "explore"))]
        let owed = shared.wanted().compare_exchange(wanted, 0).is_ok();
        let others = if owed {
            shared.wakes().fetch_add_one();
            waiting.take()
        } else {
            Default::default()
        };
        drop(waiting);
        others.wake();
        waiter.wake();
        return;
    }
    waiting.add(waiter);
}
