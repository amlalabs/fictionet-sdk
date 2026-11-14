//! [`block_on`]: the executor for a world that needs no other.

use std::future::Future;
use std::sync::atomic::{AtomicBool, Ordering};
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
pub(crate) struct Wait {
    deadline: crate::sync::Mutex<Option<Deadline>>,
    /// Set when a deadline is left, so that clearing a wait that holds
    /// none, as a busy run does at every poll, takes no lock. Only the run
    /// that owns the wait leaves and clears its deadline, one poll at a
    /// time; the executor only takes a deadline out.
    left: AtomicBool,
}

impl Wait {
    pub(crate) fn clear(&self) {
        if !self.left.load(Ordering::Acquire) {
            return;
        }
        self.left.store(false, Ordering::Relaxed);
        let old = self.deadline.lock().take();
        drop(old);
    }
}

/// Keeping the clock and elapsed deadline separate also represents finite
/// waits too far away to add to a host instant.
struct Deadline {
    clock: crate::world::RealClock,
    at: crate::time::Instant,
    waker: Waker,
    /// In a page, the `setTimeout` that wakes the run at the deadline.
    /// Dropping the deadline clears it.
    #[cfg(target_arch = "wasm32")]
    _timeout: Option<browser::Timeout>,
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
///
/// Outside `block_on`, a page's event loop polls the run, so the run arms
/// a `setTimeout` for its deadline. Anywhere else that panics.
pub(crate) fn deadline(
    wait: &Arc<Wait>,
    clock: crate::world::RealClock,
    at: crate::time::Instant,
    waker: &Waker,
) {
    let driven = DEADLINES.with_borrow_mut(|deadlines| {
        let Some(waits) = deadlines.as_mut() else {
            return false;
        };
        let weak = Arc::downgrade(wait);
        if !waits.iter().any(|old| old.ptr_eq(&weak)) {
            waits.push(weak);
        }
        true
    });
    #[cfg(not(target_arch = "wasm32"))]
    assert!(
        driven,
        "a real run with a timer must be polled with fictionet::block_on on a thread of its own: \
         std::thread::spawn(|| fictionet::block_on(fictionet::run(..)))"
    );
    let deadline = Deadline {
        clock,
        at,
        waker: waker.clone(),
        #[cfg(target_arch = "wasm32")]
        _timeout: (!driven).then(|| {
            browser::Timeout::arm(
                clock.remaining(at, crate::sys::Instant::now()),
                Arc::downgrade(wait),
            )
        }),
    };
    let old = wait.deadline.lock().replace(deadline);
    wait.left.store(true, Ordering::Release);
    drop(old);
}

/// The `setTimeout` that wakes a run in a page.
#[cfg(target_arch = "wasm32")]
mod browser {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::sync::Weak;

    use wasm_bindgen::prelude::*;

    use super::Wait;

    #[wasm_bindgen]
    extern "C" {
        #[wasm_bindgen(js_name = setTimeout)]
        fn set_timeout(handler: &JsValue, millis: f64) -> JsValue;
        #[wasm_bindgen(js_name = clearTimeout)]
        fn clear_timeout(id: &JsValue);
    }

    /// A timeout's id, and the closure it calls.
    type Armed = (JsValue, Closure<dyn FnMut()>);

    thread_local! {
        /// Each armed timeout's id and the closure it calls, by key. A
        /// `Closure` cannot leave its thread, and a run's deadline must be
        /// `Send`, so the deadline holds only the key. A page has one
        /// thread.
        static ARMED: RefCell<HashMap<u64, Armed>> =
            RefCell::new(HashMap::new());
        static NEXT: Cell<u64> = const { Cell::new(0) };
    }

    /// An armed `setTimeout`. Dropping it clears the timeout and frees its
    /// closure, whether or not it was called.
    pub(super) struct Timeout(u64);

    impl Timeout {
        /// Wakes the run waiting on `wait` after `left`, unless its
        /// deadline is cleared or replaced first.
        pub(super) fn arm(left: std::time::Duration, wait: Weak<Wait>) -> Timeout {
            // The closure drops this `Timeout` with the deadline it takes
            // out; wasm-bindgen frees a closure dropped during its own call
            // once that call returns.
            let fire = Closure::once(move || {
                let Some(wait) = wait.upgrade() else {
                    return;
                };
                let due = wait.deadline.lock().take();
                if let Some(due) = due {
                    due.waker.wake_by_ref();
                }
            });
            let id = set_timeout(fire.as_ref(), left.as_secs_f64() * 1000.0);
            let key = NEXT.replace(NEXT.get() + 1);
            ARMED.with_borrow_mut(|armed| armed.insert(key, (id, fire)));
            Timeout(key)
        }
    }

    impl Drop for Timeout {
        fn drop(&mut self) {
            let armed = ARMED
                .try_with(|armed| armed.borrow_mut().remove(&self.0))
                .ok()
                .flatten();
            if let Some((id, fire)) = armed {
                clear_timeout(&id);
                drop(fire);
            }
        }
    }
}

/// Wakes due runs through their own wakers, including runs inside a
/// combinator that polls only children whose wakers were woken.
fn timeout() -> Option<std::time::Duration> {
    let mut ready = Vec::new();
    let mut timeout = None;
    // Read the clock once, and only if some run left a deadline: a busy
    // run leaves none.
    let mut now = None;
    DEADLINES.with_borrow_mut(|deadlines| {
        deadlines
            .as_mut()
            .expect("block_on owns the wait")
            .retain(|weak| {
                let Some(wait) = weak.upgrade() else {
                    return false;
                };
                let mut slot = wait.deadline.lock();
                let Some(deadline) = slot.as_ref() else {
                    return false;
                };
                let now = *now.get_or_insert_with(crate::sys::Instant::now);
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
/// as long as the world runs. It suits a test, a Web Worker or Node.js. A
/// page hands [`run`](crate::run) to its event loop instead, for example
/// with `wasm_bindgen_futures::spawn_local`, and the run's timers fire from
/// `setTimeout`.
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
