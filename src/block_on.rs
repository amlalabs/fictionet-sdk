//! [`block_on`]: the executor for a world that needs no other.

use std::future::Future;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};

thread_local! {
    /// Pending runs driven by the innermost executor on this thread.
    static DEADLINES: std::cell::RefCell<Option<Vec<Weak<Wait>>>> = const {
        std::cell::RefCell::new(None)
    };
}

/// A run owns its pending deadline. The executor keeps only a weak handle,
/// so dropping the run also removes its wait.
#[derive(Default)]
pub(crate) struct Wait(crate::sync::Mutex<Option<Deadline>>);

impl Wait {
    pub(crate) fn clear(&self) {
        let old = self.0.lock().take();
        drop(old);
    }
}

/// Keeping the clock and elapsed deadline separate also represents finite
/// waits too far away to add to a host instant.
struct Deadline {
    clock: crate::world::RealClock,
    at: crate::time::Instant,
    waker: Waker,
}

impl Deadline {
    fn remaining(&self, now: crate::sys::Instant) -> std::time::Duration {
        self.clock.remaining(self.at, now)
    }
}

struct Deadlines(Option<Vec<Weak<Wait>>>);

impl Deadlines {
    fn enter() -> Self {
        Self(DEADLINES.replace(Some(Vec::new())))
    }
}

impl Drop for Deadlines {
    fn drop(&mut self) {
        DEADLINES.set(self.0.take());
    }
}

/// A pending real run reports its deadline to the executor polling it.
pub(crate) fn deadline(
    wait: &Arc<Wait>,
    clock: crate::world::RealClock,
    at: crate::time::Instant,
    waker: &Waker,
) {
    DEADLINES.with_borrow_mut(|deadlines| {
        let waits = deadlines.as_mut().expect(
            "a real run with a timer must be polled with fictionet::block_on on a thread of its own: \
             std::thread::spawn(|| fictionet::block_on(fictionet::run(..)))",
        );
        let weak = Arc::downgrade(wait);
        if !waits.iter().any(|old| old.ptr_eq(&weak)) {
            waits.push(weak);
        }
    });
    let deadline = Deadline {
        clock,
        at,
        waker: waker.clone(),
    };
    let old = wait.0.lock().replace(deadline);
    drop(old);
}

/// Wakes due runs through their own wakers, including runs inside a
/// combinator that polls only children whose wakers were woken.
fn timeout() -> Option<std::time::Duration> {
    let mut ready = Vec::new();
    let mut timeout = None;
    let now = crate::sys::Instant::now();
    DEADLINES.with_borrow_mut(|deadlines| {
        deadlines
            .as_mut()
            .expect("block_on owns the wait")
            .retain(|weak| {
                let Some(wait) = weak.upgrade() else {
                    return false;
                };
                let mut slot = wait.0.lock();
                let Some(deadline) = slot.as_ref() else {
                    return false;
                };
                let remaining = deadline.remaining(now);
                timeout =
                    Some(timeout.map_or(remaining, |old: std::time::Duration| old.min(remaining)));
                if remaining.is_zero() {
                    ready.push(slot.take().expect("the deadline is present").waker);
                    return false;
                }
                true
            });
    });
    // A waker may call user code, so invoke it outside every borrow and lock.
    for waker in ready {
        waker.wake();
    }
    timeout
}

/// Runs `future` on the current thread, blocking until it finishes, and
/// returns its output.
///
/// Use it for a world that needs no other executor. The thread sleeps while
/// `future` waits, and wakes when its waker is woken or a real
/// [`run`](crate::run) reaches its next deadline. During each poll, runs
/// leave their next deadline and waker in a slot they own. A thread-local
/// list holds weak handles to those slots, including runs a combinator did
/// not poll this time. This executor parks its thread until the earliest
/// deadline, then wakes the due runs through their own wakers. Repolling or
/// dropping a run clears its old deadline.
/// Each nested `block_on` parks on its own and temporarily replaces the
/// list, restoring the enclosing executor's waits even if the future panics.
///
/// In a browser (wasm32-unknown-unknown) a thread cannot sleep. There
/// `block_on` polls the future over and over, and a run steps its world
/// each time its next deadline has come, which holds the page's thread for
/// as long as the world runs. It suits a test, a Web Worker or Node.js.
///
/// `block_on` is not a tokio runtime. From tokio, give the run its own
/// thread with `std::thread::spawn(|| fictionet::block_on(fictionet::run(..)))`.
/// If the world uses tokio, enter the runtime's handle on that thread and
/// keep its driver running while awaiting the result over a channel.
///
/// The [Running a world](crate#running-a-world) example shows a complete `main`.
/// It uses this executor to run the world.
pub fn block_on<F: Future>(future: F) -> F::Output {
    #[cfg(not(target_arch = "wasm32"))]
    return park_on(future);
    #[cfg(target_arch = "wasm32")]
    return spin_on(future);
}

/// Sleeps the thread while `future` waits.
#[cfg(not(target_arch = "wasm32"))]
fn park_on<F: Future>(future: F) -> F::Output {
    use std::task::Wake;

    use std::sync::atomic::{AtomicBool, Ordering};

    /// The thread to unpark, and whether this `block_on`'s future was
    /// woken: a nested `block_on` on the same thread may take the park's
    /// token, so the flag is what says a wake came.
    struct Unpark {
        thread: std::thread::Thread,
        woken: AtomicBool,
    }
    impl Wake for Unpark {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.woken.store(true, Ordering::Release);
            self.thread.unpark();
        }
    }
    let unpark = Arc::new(Unpark {
        thread: std::thread::current(),
        woken: AtomicBool::new(false),
    });
    let waker = Waker::from(unpark.clone());
    let mut cx = Context::from_waker(&waker);
    let mut future = std::pin::pin!(future);
    let _deadlines = Deadlines::enter();
    loop {
        unpark.woken.store(false, Ordering::Release);
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        // Sleeps until a wake, or until the earliest deadline a run left,
        // which `timeout` wakes through that run's waker when it comes.
        loop {
            let left = timeout();
            if unpark.woken.load(Ordering::Acquire) {
                break;
            }
            match left {
                Some(left) => std::thread::park_timeout(left),
                None => std::thread::park(),
            }
        }
    }
}

/// Polls `future` again and again: a run polled with nothing to do fires
/// its own due timers.
#[cfg(target_arch = "wasm32")]
fn spin_on<F: Future>(future: F) -> F::Output {
    let mut cx = Context::from_waker(Waker::noop());
    let mut future = std::pin::pin!(future);
    let _deadlines = Deadlines::enter();
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        timeout();
        // Nothing else runs in this thread while it waits, and no
        // `setTimeout` can fire, so a timer coming due is only seen by
        // polling again.
        std::hint::spin_loop();
    }
}
