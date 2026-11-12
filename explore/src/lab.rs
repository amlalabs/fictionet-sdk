//! A [lab](fictionet::lab) run one turn at a time, and the points at which
//! its environment may act.
//!
//! Each poll of a lab's future is one turn of its executor: it polls every
//! task that is ready, and when none is left it either wakes the tasks
//! waiting for the run to go idle or moves the clock to the next deadline.
//! [`LabRun`] polls that future itself, one turn per call, so an explorer
//! sees the world between any two turns.

use std::future::{Future, poll_fn};
use std::pin::{Pin, pin};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Wake, Waker};

use fictionet::{Cancelled, Cx, Seed};

/// Where a lab is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LabState {
    /// It has tasks left.
    Running,
    /// Every task ended, and none failed.
    Ended,
    /// The lab gave up with an error. In a world whose tasks all return
    /// `Ok`, that is the lab's own error: its tasks all wait, and nothing
    /// is due to wake them.
    Stalled,
}

/// A lab whose turns are taken one at a time.
pub struct LabRun {
    future: Option<Pin<Box<dyn Future<Output = fictionet::Result>>>>,
    state: LabState,
}

impl LabRun {
    /// A lab of `world` on `seed`, before its first turn.
    pub fn new<F, Fut>(seed: Seed, world: F) -> LabRun
    where
        F: FnOnce(Cx) -> Fut + Send + 'static,
        Fut: Future<Output = fictionet::Result> + Send + 'static,
    {
        LabRun {
            future: Some(Box::pin(fictionet::lab(seed, world))),
            state: LabState::Running,
        }
    }

    /// Takes one turn, if the lab is still running.
    pub fn turn(&mut self) {
        let Some(future) = &mut self.future else {
            return;
        };
        // The lab is polled again only when the explorer says, so what it
        // asks to be woken with is never needed.
        let mut cx = Context::from_waker(Waker::noop());
        if let Poll::Ready(result) = future.as_mut().poll(&mut cx) {
            self.state = match result {
                Ok(()) => LabState::Ended,
                Err(_) => LabState::Stalled,
            };
            self.future = None;
        }
    }

    /// Where the lab is.
    pub fn state(&self) -> LabState {
        self.state
    }
}

/// The point at which every task of a lab waits, before its clock moves:
/// where the environment may act.
///
/// A task that stands for the environment waits here with [`wait`]. When
/// the lab finds every task waiting, it wakes this one first, during the
/// turn that found them so, and the point is [reached](Self::reached) by
/// the time that turn ends. If the task waits here again with nothing done
/// in between, the lab moves its clock instead.
///
/// [`wait`]: Self::wait
#[derive(Clone, Default)]
pub struct IdlePoint(Arc<AtomicBool>);

impl IdlePoint {
    /// Waits as [`Cx::idle`] does, and marks the point reached when the
    /// lab wakes the wait.
    pub async fn wait(&self, fcx: &Cx) -> Result<(), Cancelled> {
        let mut idle = pin!(fcx.idle());
        poll_fn(|cx| {
            let mark = Waker::from(Arc::new(Mark {
                reached: self.0.clone(),
                task: cx.waker().clone(),
            }));
            idle.as_mut().poll(&mut Context::from_waker(&mark))
        })
        .await
    }

    /// Whether the last turn ended with every task waiting.
    pub fn reached(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }

    /// Forgets that the point was reached, before the next turn.
    pub fn clear(&self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Wakes the waiting task, and notes that the lab woke it.
struct Mark {
    reached: Arc<AtomicBool>,
    task: Waker,
}

impl Wake for Mark {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.reached.store(true, Ordering::Release);
        self.task.wake_by_ref();
    }
}
