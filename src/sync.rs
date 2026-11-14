//! Synchronization without mutex poisoning.

pub use std::sync::MutexGuard;

/// A mutex whose lock operation returns a guard without a poison error.
pub struct Mutex<T: ?Sized> {
    inner: std::sync::Mutex<T>,
}

impl<T> Mutex<T> {
    /// Creates a mutex holding `value`.
    pub const fn new(value: T) -> Self {
        Self {
            inner: std::sync::Mutex::new(value),
        }
    }
}

impl<T: ?Sized> Mutex<T> {
    /// Waits for exclusive access to the value.
    ///
    /// A proof checks one thread. `std`'s lock waits for the lock in a loop
    /// that Kani cannot bound, so under Kani this is [`Self::lock_alone`],
    /// what locking means when no other thread exists.
    pub fn lock(&self) -> MutexGuard<'_, T> {
        #[cfg(not(kani))]
        {
            self.inner.lock().unwrap_or_else(|e| e.into_inner())
        }
        #[cfg(kani)]
        {
            self.lock_alone()
        }
    }

    /// [`Self::lock`] on one thread: the lock is free, or this thread holds
    /// it already and would wait for itself for ever, which is a failure.
    #[cfg(any(kani, test))]
    fn lock_alone(&self) -> MutexGuard<'_, T> {
        match self.try_lock() {
            Some(guard) => guard,
            None => panic!("a thread locked a mutex it already holds"),
        }
    }

    /// Returns a guard if the lock is available, without waiting.
    pub fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        match self.inner.try_lock() {
            Ok(guard) => Some(guard),
            Err(std::sync::TryLockError::Poisoned(error)) => Some(error.into_inner()),
            Err(std::sync::TryLockError::WouldBlock) => None,
        }
    }

    /// Borrows the value exclusively without acquiring the lock.
    pub fn get_mut(&mut self) -> &mut T {
        self.inner.get_mut().unwrap_or_else(|e| e.into_inner())
    }
}

/// The lock is taken to visit what it guards.
impl<T: ?Sized + fictionet_buf::Audit> fictionet_buf::Audit for Mutex<T> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.lock().audit(held);
    }
}

impl<T: Default> Default for Mutex<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: ?Sized + std::fmt::Debug> std::fmt::Debug for Mutex<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Mutex").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::Mutex;

    /// On one thread, locking alone gives what `lock` gives: the guarded
    /// value, changed through the guard and kept after it, and the same
    /// after a panic poisoned the lock.
    #[test]
    fn locking_alone_gives_what_lock_gives() {
        let mutex = Mutex::new(1);
        *mutex.lock_alone() += 1;
        assert_eq!(*mutex.lock(), 2);
        *mutex.lock() += 1;
        assert_eq!(*mutex.lock_alone(), 3);

        let poisoned = std::sync::Arc::new(Mutex::new(5));
        let held = poisoned.clone();
        let _ = std::thread::spawn(move || {
            let _guard = held.lock();
            panic!("poisons the lock");
        })
        .join();
        let alone = *poisoned.lock_alone();
        assert_eq!(alone, *poisoned.lock());
    }

    /// Where `lock` would wait for ever for a lock its own thread holds,
    /// locking alone fails.
    #[test]
    #[should_panic(expected = "a thread locked a mutex it already holds")]
    fn locking_alone_a_held_lock_fails() {
        let mutex = Mutex::new(0);
        let _held = mutex.lock();
        drop(mutex.lock_alone());
    }

    #[test]
    fn guard_mutates_and_unlocks() {
        let mut mutex = Mutex::new(vec![1]);
        mutex.lock().push(2);
        assert_eq!(&*mutex.lock(), &[1, 2]);
        mutex.get_mut().push(3);
        assert_eq!(&*mutex.lock(), &[1, 2, 3]);
    }

    #[test]
    fn threads_serialize_updates() {
        let mutex = Mutex::new(0);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                let mutex = &mutex;
                scope.spawn(move || {
                    for _ in 0..1000 {
                        *mutex.lock() += 1;
                    }
                });
            }
        });
        assert_eq!(*mutex.lock(), 4000);
    }

    #[test]
    fn panic_releases_lock() {
        let mutex = Mutex::new(0);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            *mutex.lock() = 7;
            panic!("release guard");
        }));
        assert!(result.is_err(), "the closure panics while holding the lock");
        assert_eq!(*mutex.lock(), 7);
    }
}
