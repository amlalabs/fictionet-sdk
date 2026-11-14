//! The compare-and-swap retry that a budget's read-modify-writes go
//! through, as a machine that takes one atomic step at a time.
//!
//! [`update`] drives it to the end, in production, on an [`AtomicUsize`].
//! The explorer steps two of them by hand on one plain count, choosing
//! which goes next, so every order of their loads and compare-exchanges is
//! tried on the machine production runs.

use std::ops::ControlFlow;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A count that the retry reads and swaps: an atomic one in production,
/// a plain one in the explorer.
pub trait Count {
    /// The value now.
    fn load(&self) -> usize;

    /// Puts `new` in place of `current` if the value is `current`, and
    /// returns `Ok(current)`. If it is not, changes nothing and returns
    /// `Err` with the value it is. It may also fail when the value is
    /// `current`, as a weak compare-exchange does, returning `Err` with
    /// that value; the retry then simply tries again.
    fn compare_exchange(&self, current: usize, new: usize) -> Result<usize, usize>;
}

impl Count for AtomicUsize {
    fn load(&self) -> usize {
        AtomicUsize::load(self, Ordering::SeqCst)
    }

    fn compare_exchange(&self, current: usize, new: usize) -> Result<usize, usize> {
        self.compare_exchange_weak(current, new, Ordering::SeqCst, Ordering::SeqCst)
    }
}

/// Where one read-modify-write stands: nothing read yet, or the value it
/// read last. The change it applies is not part of it: each
/// [`step`](Self::step) is handed the change, so the state is a plain
/// value that can be copied, compared and hashed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Retry {
    /// Nothing read yet.
    Unread,
    /// The value read last, by a load or by a compare-exchange that found
    /// the count changed.
    Read(usize),
}

impl Retry {
    /// Takes one step, which does at most one atomic operation on `count`.
    ///
    /// With nothing read, it loads the count. With a value read, it works
    /// out what `change` makes of that value. If `change` makes nothing,
    /// the update ends with `Err` and the value. If it makes a new value,
    /// the step tries to swap it in for the value read: the update ends
    /// with `Ok` and the value it replaced, or, when another update came in
    /// between, it goes on with the value the count holds now and calls
    /// `change` again on its next step.
    pub fn step(
        self,
        count: &impl Count,
        change: impl FnOnce(usize) -> Option<usize>,
    ) -> ControlFlow<Result<usize, usize>, Retry> {
        match self {
            Retry::Unread => ControlFlow::Continue(Retry::Read(count.load())),
            Retry::Read(value) => match change(value) {
                None => ControlFlow::Break(Err(value)),
                Some(new) => match count.compare_exchange(value, new) {
                    Ok(replaced) => ControlFlow::Break(Ok(replaced)),
                    Err(now) => ControlFlow::Continue(Retry::Read(now)),
                },
            },
        }
    }
}

/// Sets `count` to what `change` makes of its value, if it makes anything,
/// and returns the value it had: `Ok` if it changed, `Err` if not. It
/// steps a [`Retry`] to its end, calling `change` once for each attempt,
/// as [`AtomicUsize::try_update`] does.
pub fn update(
    count: &impl Count,
    mut change: impl FnMut(usize) -> Option<usize>,
) -> Result<usize, usize> {
    let mut retry = Retry::Unread;
    loop {
        match retry.step(count, &mut change) {
            ControlFlow::Continue(next) => retry = next,
            ControlFlow::Break(result) => return result,
        }
    }
}
