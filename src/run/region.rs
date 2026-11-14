//! Regions and joins: the run's groups of tasks, and what a task leaves
//! for whoever waits for it, as plain data in [`AsyncState`].

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Weak};
use std::task::Waker;

use fictionet_buf::{Arena, Id};

use super::{AsyncState, RunShared};
use crate::JoinError;

/// The name of a region in its run's state.
pub(crate) type RegionId = Id<Region>;

/// A region: a group of tasks that are cancelled together and end
/// together, as [`Cx`](crate::Cx#regions) describes. It is plain data in
/// the run's state, reached only from the run's own tasks.
pub(crate) struct Region {
    parent: Option<RegionId>,
    /// The regions made in it that are still there.
    children: Vec<RegionId>,
    /// Whether it was cancelled, shared with every context of it, which
    /// reads it from anywhere.
    cancelled: Arc<AtomicBool>,
    /// Cancelled by [`Cx::cancel`](crate::Cx::cancel): errors from then on
    /// are not kept.
    stopped: bool,
    /// The first error of the region.
    error: Option<crate::Error>,
    /// Some of its work ended with a cancel instead of finishing.
    cancel_ended: bool,
    /// Tasks here or below that started and have not ended.
    live: usize,
    /// Its owner saw it end: no more tasks may enter.
    completed: bool,
    /// The task that waits for `live` to reach zero.
    done: Option<Waker>,
    /// No context names it any more: it goes once its tasks have ended
    /// and the regions in it have gone.
    released: bool,
}

/// What every [`Cx`](crate::Cx) of one region shares: the region's name,
/// and whether it was cancelled, which reads the same from anywhere. When
/// the last clone goes, the run hears of it and lets the region go once
/// its tasks have ended.
pub(crate) struct RegionKey {
    pub(crate) id: RegionId,
    cancelled: Arc<AtomicBool>,
    run: Weak<RunShared>,
}

impl RegionKey {
    /// The key of region `id` of `regions`, in run `run`.
    pub(crate) fn new(id: RegionId, regions: &Regions, run: &Arc<RunShared>) -> Arc<RegionKey> {
        Arc::new(RegionKey {
            id,
            cancelled: regions.get(id).cancelled.clone(),
            run: Arc::downgrade(run),
        })
    }

    /// Whether the region was cancelled.
    pub(crate) fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

impl Drop for RegionKey {
    fn drop(&mut self) {
        if let Some(run) = self.run.upgrade() {
            run.release(super::Release::Region(self.id));
        }
    }
}

/// What a task leaves for whoever waits for it with
/// [`Task::join`](crate::Task::join), while its [`Task`](crate::Task)
/// is held.
#[derive(Default)]
pub(crate) struct Join {
    pub(crate) result: Option<Result<(), JoinError>>,
    pub(crate) waiter: Option<Waker>,
}

/// The regions of a run.
#[derive(Default)]
pub(crate) struct Regions {
    regions: Arena<Region>,
}

impl Regions {
    /// A new region, in `parent` if given. It starts cancelled if its
    /// parent is.
    pub(crate) fn add(&mut self, parent: Option<RegionId>) -> RegionId {
        let cancelled = parent.is_some_and(|parent| self.is_cancelled(parent));
        let id = self.regions.insert(Region {
            parent,
            children: Vec::new(),
            cancelled: Arc::new(AtomicBool::new(cancelled)),
            stopped: false,
            error: None,
            cancel_ended: false,
            live: 0,
            completed: false,
            done: None,
            released: false,
        });
        if let Some(parent) = parent.and_then(|parent| self.regions.get_mut(parent)) {
            parent.children.push(id);
        }
        id
    }

    fn get(&self, id: RegionId) -> &Region {
        self.regions
            .get(id)
            .expect("a region is there while a context names it")
    }

    fn get_mut(&mut self, id: RegionId) -> &mut Region {
        self.regions
            .get_mut(id)
            .expect("a region is there while a context names it")
    }

    pub(crate) fn is_cancelled(&self, id: RegionId) -> bool {
        self.get(id).cancelled.load(Ordering::Acquire)
    }

    /// The tasks of `id` and of the regions in it that have not ended.
    pub(crate) fn live(&self, id: RegionId) -> usize {
        self.get(id).live
    }

    /// Cancels `id` and every region in it. True if that cancelled
    /// anything.
    pub(crate) fn cancel(&mut self, id: RegionId) -> bool {
        let Some(region) = self.regions.get_mut(id) else {
            return false;
        };
        if region.cancelled.load(Ordering::Acquire) {
            return false;
        }
        region.cancelled.store(true, Ordering::Release);
        let children = region.children.clone();
        for child in children {
            self.cancel(child);
        }
        true
    }

    /// Stops `id` on purpose, as [`Cx::cancel`](crate::Cx::cancel) does.
    pub(crate) fn stop(&mut self, id: RegionId) -> bool {
        if let Some(region) = self.regions.get_mut(id) {
            region.stopped = true;
        }
        self.cancel(id)
    }

    /// Keeps `error` if it is the region's first and the region was not
    /// stopped. It cancels nothing: a failed task's error is kept with
    /// this before the task is dropped, and [`task_done`](Self::task_done)
    /// cancels after.
    pub(crate) fn record_error(&mut self, id: RegionId, error: crate::Error) {
        let region = self.get_mut(id);
        if region.error.is_none() && !region.stopped {
            region.error = Some(error);
        }
    }

    /// Records `error` if it is the first, and cancels the region.
    pub(crate) fn fail(&mut self, id: RegionId, error: crate::Error) -> bool {
        self.record_error(id, error);
        self.cancel(id)
    }

    /// Notes that work in the region ended with a cancel. It is not a
    /// failure: nothing is kept and nothing is cancelled.
    pub(crate) fn ended_by_cancel(&mut self, id: RegionId) {
        self.get_mut(id).cancel_ended = true;
    }

    /// Whether the region was cancelled from outside, not stopped, and
    /// some of its work ended with the cancel.
    pub(crate) fn cut_short(&self, id: RegionId) -> bool {
        let region = self.get(id);
        region.cancelled.load(Ordering::Acquire) && !region.stopped && region.cancel_ended
    }

    pub(crate) fn take_error(&mut self, id: RegionId) -> Option<crate::Error> {
        self.get_mut(id).error.take()
    }

    /// Counts a task starting in `id`, there and in every region above,
    /// unless `id` or a region above it has completed.
    pub(crate) fn try_start_task(&mut self, id: RegionId) -> bool {
        let mut at = Some(id);
        while let Some(region) = at.map(|id| self.get(id)) {
            if region.completed {
                return false;
            }
            at = region.parent;
        }
        let mut at = Some(id);
        while let Some(region) = at.map(|id| self.get_mut(id)) {
            region.live += 1;
            at = region.parent;
        }
        true
    }

    /// Counts a task of `id` as ended, there and in every region above,
    /// waking the owner of each that has none left. `failed` cancels `id`:
    /// the task's error was kept already. True if that cancelled anything.
    pub(crate) fn task_done(&mut self, id: RegionId, failed: bool) -> bool {
        let mut at = Some(id);
        while let Some(here) = at {
            let region = self.get_mut(here);
            region.live -= 1;
            if region.live == 0
                && let Some(done) = region.done.take()
            {
                done.wake();
            }
            at = region.parent;
            self.collect(here);
        }
        failed && self.cancel(id)
    }

    /// Whether every task of `id` and below has ended, which completes it:
    /// no task enters it after. Until then, `waker` is woken when they
    /// have.
    pub(crate) fn poll_done(&mut self, id: RegionId, waker: &Waker) -> bool {
        let region = self.get_mut(id);
        if region.live == 0 {
            region.completed = true;
            region.done = None;
            return true;
        }
        if region.done.as_ref().is_none_or(|old| !old.will_wake(waker)) {
            region.done = Some(waker.clone());
        }
        false
    }

    /// Notes that no context names `id` any more.
    pub(crate) fn release(&mut self, id: RegionId) {
        if let Some(region) = self.regions.get_mut(id) {
            region.released = true;
            self.collect(id);
        }
    }

    /// Takes `id` out once nothing needs it: no context names it, no task
    /// of it is left, and no region in it is left. Then its parent may go
    /// too.
    fn collect(&mut self, id: RegionId) {
        let Some(region) = self.regions.get(id) else {
            return;
        };
        if !region.released || region.live > 0 || !region.children.is_empty() {
            return;
        }
        let parent = region.parent;
        self.regions.remove(id);
        if let Some(parent) = parent
            && let Some(above) = self.regions.get_mut(parent)
        {
            above.children.retain(|&child| child != id);
            self.collect(parent);
        }
    }

    /// Makes `id`, whose tasks have all ended and which no other context
    /// names, the region of a new job in `parent`, the region it was made
    /// in: no error, no tasks, admission open, and cancelled only if
    /// `parent` is. The regions made in it before are no longer in it, so
    /// its new job's cancel does not reach them. Returns whether it could.
    pub(crate) fn renew(&mut self, id: RegionId, parent: RegionId) -> bool {
        let cancelled = self.is_cancelled(parent);
        let region = self.get_mut(id);
        if region.parent != Some(parent) || region.live != 0 {
            return false;
        }
        let old = std::mem::take(&mut region.children);
        region.cancelled.store(cancelled, Ordering::Release);
        region.stopped = false;
        region.error = None;
        region.cancel_ended = false;
        region.completed = false;
        region.done = None;
        for child in old {
            if let Some(child) = self.regions.get_mut(child) {
                child.parent = None;
            }
            self.collect(child);
        }
        true
    }
}

impl AsyncState {
    /// The join of the task spawned `seq`th, if its [`Task`](crate::Task)
    /// is held.
    pub(crate) fn join(&mut self, seq: u64) -> Option<&mut Join> {
        self.joins.get_mut(&seq)
    }
}
