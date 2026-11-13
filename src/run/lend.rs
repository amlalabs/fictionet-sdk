//! The lend: a task's [`Env`], lent to the async code the task polls, for
//! the length of one poll.
//!
//! An async task is a proc of its run's world. When the world steps it,
//! [`Async`](super::Async) polls the task's future, and the future reaches
//! the world through the same `Env` the step was given: the task lends it
//! here before the poll and takes it back after. A [`Run`](crate::Run)
//! inside the future borrows it for one step of its primitive and gives
//! it back.
//!
//! The lend is a pointer in a mutex-guarded cell. It is set on entry to
//! the poll and cleared on exit, a panic included, so nothing reaches the
//! `Env` once the step that owns it has returned. Only the thread that
//! lent it reaches it, and only one borrow at a time: a borrow takes the
//! pointer out of the cell and puts it back when it is done, so a second
//! borrow while the first is out finds nothing.

use std::marker::PhantomData;
use std::ptr::NonNull;
use std::task::Waker;
use std::thread::ThreadId;

use crate::sync::Mutex;
use crate::world::Env;

/// A cell that holds a task's `Env` while the task is polled.
pub(crate) struct Lend<S, P> {
    cell: Mutex<Cell>,
    of: PhantomData<fn(&mut Env<'_, S, P>)>,
}

/// What the cell holds.
enum Cell {
    /// No task is being polled.
    Empty,
    /// A task is being polled on `thread`, with its waker `waker`, and its
    /// `Env` is at `env` when it is not out.
    Lent {
        thread: ThreadId,
        /// The waker's data pointer, to tell the task's own waker from
        /// any other. It is compared, never followed.
        waker: *const (),
        /// The `Env`, or `None` while a borrow has it out.
        env: Option<NonNull<()>>,
    },
}

// SAFETY: the pointers in a `Cell` are followed only on the thread that
// lent them (`Lend::borrow` checks `thread`), and only between the lend and
// its end, which `Lend::lend` keeps inside the borrow of the `Env` it was
// given. Another thread only compares them.
#[allow(unsafe_code)]
unsafe impl Send for Cell {}

impl<S, P> Lend<S, P> {
    /// An empty cell.
    pub(crate) fn new() -> Lend<S, P> {
        Lend {
            cell: Mutex::new(Cell::Empty),
            of: PhantomData,
        }
    }

    /// Lends `env` for the length of `poll`, to code on this thread that
    /// [`borrow`](Self::borrow)s it, with `waker` named as the waker of the
    /// task being polled. The cell is empty again when this returns, or
    /// unwinds.
    ///
    /// # Panics
    ///
    /// If something is lent already: one task is polled at a time.
    pub(crate) fn lend<R>(
        &self,
        env: &mut Env<'_, S, P>,
        waker: &Waker,
        poll: impl FnOnce() -> R,
    ) -> R {
        /// Empties the cell when the poll ends, however it ends.
        struct Clear<'a>(&'a Mutex<Cell>);
        impl Drop for Clear<'_> {
            fn drop(&mut self) {
                *self.0.lock() = Cell::Empty;
            }
        }
        {
            let mut cell = self.cell.lock();
            assert!(
                matches!(*cell, Cell::Empty),
                "a run polls one task at a time"
            );
            *cell = Cell::Lent {
                thread: std::thread::current().id(),
                waker: waker.data(),
                env: Some(NonNull::from(env).cast()),
            };
        }
        let _clear = Clear(&self.cell);
        poll()
    }

    /// Calls `use_env` with the lent `Env`, if a task is being polled on
    /// this thread and no other borrow has it out, and gives back what it
    /// returns; `None` otherwise.
    pub(crate) fn borrow<R>(
        &self,
        use_env: impl for<'a, 'w> FnOnce(&'a mut Env<'w, S, P>) -> R,
    ) -> Option<R> {
        /// Puts the `Env` back in the cell when the borrow ends, however
        /// it ends.
        struct Back<'a> {
            cell: &'a Mutex<Cell>,
            env: NonNull<()>,
        }
        impl Drop for Back<'_> {
            fn drop(&mut self) {
                if let Cell::Lent { env, .. } = &mut *self.cell.lock() {
                    *env = Some(self.env);
                }
            }
        }
        let here = std::thread::current().id();
        let out = {
            let mut cell = self.cell.lock();
            match &mut *cell {
                Cell::Lent { thread, env, .. } if *thread == here => env.take()?,
                _ => return None,
            }
        };
        let back = Back {
            cell: &self.cell,
            env: out,
        };
        // SAFETY: `out` was made in `lend` from an `&mut Env` whose borrow
        // lasts until `lend` returns, and `lend` empties the cell before it
        // returns. The cell held `out`, so `lend` has not returned, and the
        // `Env` is alive. This thread is the one that lent it, so `lend` is
        // further up this thread's stack, waiting for the poll to return,
        // and touches the `Env` no more until then. The pointer was taken
        // out of the cell above, so no other borrow has it until `back`
        // puts it back. So this is the only reference to the `Env` while
        // `use_env` runs. Its lifetime parameter is erased here, and
        // `use_env` is generic over it, so it cannot keep the `Env` or
        // anything borrowed from it past this call.
        #[allow(unsafe_code)]
        let env = unsafe { out.cast::<Env<'_, S, P>>().as_mut() };
        let result = use_env(env);
        drop(back);
        Some(result)
    }

    /// Whether `waker` is the waker of the task being polled now.
    pub(crate) fn is_polling(&self, waker: &Waker) -> bool {
        match &*self.cell.lock() {
            Cell::Lent { waker: polled, .. } => std::ptr::eq(*polled, waker.data()),
            Cell::Empty => false,
        }
    }
}

/// The lend's tests, which Miri runs too, with Tree Borrows:
/// `MIRIFLAGS=-Zmiri-tree-borrows cargo +nightly miri test --lib run::lend`.
#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::task::Poll;

    use super::*;
    use crate::time::{Instant, ms};
    use crate::world::{Edge, Step, World, lab};

    /// The lend of a test world whose procs are `P`, and the waker its
    /// task is polled with.
    struct Shared<P> {
        lend: Lend<Vec<Instant>, P>,
        waker: Waker,
    }

    fn shared<P>() -> Arc<Shared<P>> {
        Arc::new(Shared {
            lend: Lend::new(),
            waker: Waker::noop().clone(),
        })
    }

    /// Steps `part`, alone in a world, until it is done.
    fn run<P: Step<Vec<Instant>, P, Output = ()>>(part: P) -> Vec<Instant> {
        let mut world: World<Vec<Instant>, P> = World::new(Vec::new());
        world.spawn(None, part);
        lab(&mut world, &mut Edge::new()).unwrap();
        std::mem::take(world.state_mut())
    }

    /// Lends its `Env` and, inside the lend, borrows it as a future would:
    /// notes the time in the state and sleeps 1 ms, three times.
    struct Sleeper {
        shared: Arc<Shared<Sleeper>>,
        steps: u32,
    }

    impl Step<Vec<Instant>, Sleeper> for Sleeper {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Vec<Instant>, Sleeper>) -> Poll<()> {
            self.steps += 1;
            let steps = self.steps;
            let shared = self.shared.clone();
            shared.lend.lend(env, &shared.waker, || {
                assert!(shared.lend.is_polling(&shared.waker));
                let poll = shared.lend.borrow(|env| {
                    // A second borrow while the first is out finds nothing.
                    assert!(shared.lend.borrow(|_| ()).is_none());
                    let now = env.now();
                    env.state().push(now);
                    if steps < 3 {
                        env.wake_at(now + ms(1)).unwrap();
                        Poll::Pending
                    } else {
                        Poll::Ready(())
                    }
                });
                // The `Env` is back for the next borrow.
                assert!(shared.lend.borrow(|_| ()).is_some());
                poll.expect("lent on this thread")
            })
        }
    }

    #[test]
    fn a_borrow_reaches_the_lent_env_and_the_waits_it_declares_hold() {
        let shared = shared();
        let times = run(Sleeper {
            shared: shared.clone(),
            steps: 0,
        });
        let at = |n| Instant::from_since_start(ms(n));
        assert_eq!(times, [at(0), at(1), at(2)]);
        assert!(shared.lend.borrow(|_| ()).is_none(), "nothing lent after");
        assert!(!shared.lend.is_polling(&shared.waker));
    }

    /// Lends its `Env` and has another thread try to borrow it, and tell
    /// the task's waker, while the lend is in place.
    struct Across(Arc<Shared<Across>>);

    impl Step<Vec<Instant>, Across> for Across {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Vec<Instant>, Across>) -> Poll<()> {
            let shared = self.0.clone();
            shared.lend.lend(env, &shared.waker, || {
                let other = shared.clone();
                let (borrowed, polling) = std::thread::spawn(move || {
                    (
                        other.lend.borrow(|_| ()).is_some(),
                        other.lend.is_polling(&other.waker),
                    )
                })
                .join()
                .unwrap();
                assert!(!borrowed, "only the thread that lent the Env reaches it");
                assert!(polling, "another thread may still tell the task's waker");
                shared.lend.borrow(|env| {
                    let now = env.now();
                    env.state().push(now);
                });
            });
            Poll::Ready(())
        }
    }

    #[test]
    fn another_thread_never_reaches_the_lent_env() {
        let times = run(Across(shared()));
        assert_eq!(times.len(), 1, "the lending thread reached it");
    }

    /// Lends its `Env`, and panics while a borrow has it out.
    struct Panics(Arc<Shared<Panics>>);

    impl Step<Vec<Instant>, Panics> for Panics {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Vec<Instant>, Panics>) -> Poll<()> {
            let shared = self.0.clone();
            shared.lend.lend(env, &shared.waker, || {
                shared.lend.borrow(|_| panic!("a poll that panics"));
            });
            Poll::Ready(())
        }
    }

    #[test]
    fn a_poll_that_panics_leaves_nothing_lent() {
        let shared = shared();
        let mut world: World<Vec<Instant>, Panics> = World::new(Vec::new());
        world.spawn(None, Panics(shared.clone()));
        let unwound =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| world.step(world.now())));
        assert!(unwound.is_err());
        assert!(shared.lend.borrow(|_| ()).is_none());
        assert!(!shared.lend.is_polling(&shared.waker));
    }
}
