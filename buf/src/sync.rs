//! A mutex without poisoning: what it guards is consistent between any two
//! statements, so a panic elsewhere leaves nothing to recover.

use std::sync::{MutexGuard, TryLockError};

pub(crate) struct Mutex<T> {
    inner: std::sync::Mutex<T>,
}

impl<T> Mutex<T> {
    pub(crate) const fn new(value: T) -> Self {
        Self {
            inner: std::sync::Mutex::new(value),
        }
    }

    /// The guard, once no other thread holds the lock.
    ///
    /// A proof checks one thread. `std`'s lock waits for the lock in a loop
    /// that Kani cannot bound, so under Kani this is [`Self::lock_alone`],
    /// what locking means when no other thread exists.
    pub(crate) fn lock(&self) -> MutexGuard<'_, T> {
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

    /// The guard, unless another thread holds the lock.
    pub(crate) fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        match self.inner.try_lock() {
            Ok(guard) => Some(guard),
            Err(TryLockError::Poisoned(error)) => Some(error.into_inner()),
            Err(TryLockError::WouldBlock) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
