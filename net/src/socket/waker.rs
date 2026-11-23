//! Waker registration for async runtimes, matching `smoltcp`'s
//! `WakerRegistration`.

#[cfg(target_has_atomic = "8")]
use core::sync::atomic::{AtomicBool, Ordering};
use core::task::Waker;

/// Tracks whether any waker has been registered in this process, letting the
/// poll loop skip per-socket waker checks when async wakers are unused.
#[cfg(target_has_atomic = "8")]
static ANY_REGISTERED: AtomicBool = AtomicBool::new(false);

/// Utility struct to register and wake a [`Waker`].
#[derive(Debug, Default)]
pub struct WakerRegistration {
    waker: Option<Waker>,
}

impl WakerRegistration {
    /// An empty registration holding no waker.
    #[must_use]
    pub const fn new() -> Self {
        Self { waker: None }
    }

    /// Whether any waker has ever been registered.
    #[inline]
    pub(crate) fn any_registered() -> bool {
        #[cfg(target_has_atomic = "8")]
        {
            ANY_REGISTERED.load(Ordering::Relaxed)
        }
        #[cfg(not(target_has_atomic = "8"))]
        {
            true
        }
    }

    /// Registers `waker`, overwriting any previous waker.
    ///
    /// If the stored waker wakes the same task (`will_wake`), it is kept
    /// without cloning.
    pub fn register(&mut self, waker: &Waker) {
        #[cfg(target_has_atomic = "8")]
        ANY_REGISTERED.store(true, Ordering::Relaxed);
        match self.waker {
            Some(ref existing) if existing.will_wake(waker) => {}
            _ => self.waker = Some(waker.clone()),
        }
    }

    /// Wakes the registered waker, if any, and clears it.
    pub fn wake(&mut self) {
        if let Some(waker) = self.waker.take() {
            waker.wake();
        }
    }

    /// Whether a waker is currently registered.
    #[must_use]
    pub const fn is_registered(&self) -> bool {
        self.waker.is_some()
    }
}
