//! The lend: a task's [`Env`], lent to the async code the task polls, for
//! the length of one poll.
//!
//! An async task is a proc of its run's world. When the world steps it,
//! [`Async`](super::Async) polls the task's future, and the future reaches
//! the world through the same `Env` the step was given: the task lends it
//! here before the poll and takes it back after. A [`Run`](crate::Run)
//! inside the future, and the interfaces and waits of a `Cx`, borrow it
//! for one call and give it back.
//!
//! The lend is a pointer in a cell, set on entry to the poll and cleared
//! on exit, a panic included, so nothing reaches the `Env` once the step
//! that owns it has returned. Only the thread that lent it reaches it, and
//! only one borrow at a time: a borrow takes the pointer out of the cell
//! and puts it back when it is done, so a second borrow while the first is
//! out finds nothing. The cell is three atomics, not a mutex: the one
//! thread that may follow the pointer is the one that set it, and another
//! thread only reads which thread that is and which waker it polls with.

use std::marker::PhantomData;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use std::task::Waker;

use crate::world::Env;

/// A cell that holds a task's `Env` while the task is polled.
pub(crate) struct Lend<S, P> {
    /// The thread polling a task ([`thread`]), or zero when none is.
    thread: AtomicUsize,
    /// The data pointer of the polled task's waker, to tell its own waker
    /// from any other. It is compared, never followed.
    waker: AtomicPtr<()>,
    /// The `Env`, while it is lent and no borrow has it out.
    env: AtomicPtr<()>,
    of: PhantomData<fn(&mut Env<'_, S, P>)>,
}

std::thread_local! {
    /// A byte whose address names its thread, for as long as the thread
    /// runs. It holds nothing.
    static HERE: u8 = const { 0 };
}

/// This thread's name: the address of its [`HERE`], never zero.
fn thread() -> usize {
    HERE.with(|here| std::ptr::from_ref(here).addr())
}

impl<S, P> Lend<S, P> {
    /// An empty cell.
    pub(crate) fn new() -> Lend<S, P> {
        Lend {
            thread: AtomicUsize::new(0),
            waker: AtomicPtr::new(null_mut()),
            env: AtomicPtr::new(null_mut()),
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
        struct Clear<'a, S, P>(&'a Lend<S, P>);
        impl<S, P> Drop for Clear<'_, S, P> {
            fn drop(&mut self) {
                self.0.env.store(null_mut(), Ordering::Release);
                self.0.waker.store(null_mut(), Ordering::Relaxed);
                self.0.thread.store(0, Ordering::Release);
            }
        }
        let lent = self
            .thread
            .compare_exchange(0, thread(), Ordering::AcqRel, Ordering::Acquire);
        assert!(lent.is_ok(), "a run polls one task at a time");
        self.waker.store(waker.data().cast_mut(), Ordering::Relaxed);
        let clear = Clear(self);
        self.env
            .store(std::ptr::from_mut(env).cast(), Ordering::Release);
        let polled = poll();
        drop(clear);
        polled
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
            cell: &'a AtomicPtr<()>,
            env: *mut (),
        }
        impl Drop for Back<'_> {
            fn drop(&mut self) {
                self.cell.store(self.env, Ordering::Release);
            }
        }
        if self.thread.load(Ordering::Acquire) != thread() {
            return None;
        }
        // Only the lending thread gets here, and it is the only thread
        // that touches the pointer, so taking it out needs no atomic swap:
        // a load and a store, which no other thread can come between.
        let out = self.env.load(Ordering::Acquire);
        if out.is_null() {
            return None;
        }
        self.env.store(null_mut(), Ordering::Relaxed);
        let back = Back {
            cell: &self.env,
            env: out,
        };
        // SAFETY: `out` was made in `lend` from an `&mut Env` whose borrow
        // lasts until `lend` returns, and `lend` empties the cell before it
        // returns; or in `lend_again`, likewise, from an `&mut Env` it
        // holds until it has emptied the cell again. The cell held `out`, and this thread is the one that
        // lent it, so `lend` is further up this thread's stack, waiting for
        // the poll to return: the `Env` is alive, and `lend` touches it no
        // more until then. The pointer was taken out of the cell above, so
        // no other borrow has it until `back` puts it back. So this is the
        // only reference to the `Env` while `use_env` runs. Its lifetime
        // parameter is erased here, and `use_env` is generic over it, so it
        // cannot keep the `Env` or anything borrowed from it past this call.
        #[allow(unsafe_code)]
        let env = unsafe { &mut *out.cast::<Env<'_, S, P>>() };
        let result = use_env(env);
        drop(back);
        Some(result)
    }

    /// Puts `env` in the cell for the length of `with`, from inside a
    /// [`borrow`](Self::borrow) on this thread, which took the lent `Env`
    /// out: for code handed the `Env` by a step that reaches the world
    /// through the lend, such as the runner of an opened stack under a
    /// read of its connection. The cell is empty again when this returns,
    /// or unwinds, and the borrow puts its own `Env` back when it ends.
    ///
    /// # Panics
    ///
    /// If no task is being polled on this thread, or the cell holds an
    /// `Env`: it is lent again only from inside a borrow.
    pub(crate) fn lend_again<R>(&self, env: &mut Env<'_, S, P>, with: impl FnOnce() -> R) -> R {
        /// Empties the cell when `with` ends, however it ends.
        struct Out<'a>(&'a AtomicPtr<()>);
        impl Drop for Out<'_> {
            fn drop(&mut self) {
                self.0.store(null_mut(), Ordering::Release);
            }
        }
        assert!(
            self.thread.load(Ordering::Acquire) == thread(),
            "an Env is lent again only while its task is polled"
        );
        assert!(
            self.env.load(Ordering::Acquire).is_null(),
            "an Env is lent again only from inside a borrow"
        );
        // SAFETY of what a borrow inside `with` does with this pointer:
        // it is made from `env`, an `&mut Env` this call holds until it
        // returns, and touches no more while `with` runs, so a borrow that
        // follows it has the only reference to the `Env`. The cell held no
        // pointer (checked above): the borrow that took the lent `Env` out
        // is further up this thread's stack, and the only thread that
        // follows the pointer is this one (checked above). `Out` empties
        // the cell before this returns or unwinds, so no borrow reaches
        // `env` after its reference ends, and the outer borrow then puts
        // back its own pointer when it ends.
        self.env
            .store(std::ptr::from_mut(env).cast(), Ordering::Release);
        let out = Out(&self.env);
        let result = with();
        drop(out);
        result
    }

    /// Whether `waker` is the waker of the task being polled now.
    pub(crate) fn is_polling(&self, waker: &Waker) -> bool {
        self.thread.load(Ordering::Acquire) != 0
            && std::ptr::eq(self.waker.load(Ordering::Relaxed), waker.data())
    }
}

/// The lend's tests, which Miri runs too, under Stacked Borrows and Tree
/// Borrows: `cargo +nightly miri test --lib run::lend`, and again with
/// `MIRIFLAGS=-Zmiri-tree-borrows`.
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

    /// Lends its `Env`, borrows it, and lends the borrowed `Env` again to
    /// code that borrows it in turn, as a connection's runner under a read
    /// does: each borrow notes the time in the state, the outer one before
    /// and after the inner one. With `panics`, the inner borrow panics.
    struct Nested {
        shared: Arc<Shared<Nested>>,
        panics: bool,
    }

    impl Step<Vec<Instant>, Nested> for Nested {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Vec<Instant>, Nested>) -> Poll<()> {
            let shared = self.shared.clone();
            let panics = self.panics;
            shared.lend.lend(env, &shared.waker, || {
                shared.lend.borrow(|env| {
                    let now = env.now();
                    env.state().push(now);
                    let inner = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        shared.lend.lend_again(env, || {
                            let reached = shared.lend.borrow(|env| {
                                // Only one borrow at a time, inside too.
                                assert!(shared.lend.borrow(|_| ()).is_none());
                                assert!(!panics, "an inner borrow that panics");
                                let now = env.now();
                                env.state().push(now);
                            });
                            assert!(reached.is_some(), "the Env lent again is reached");
                        });
                    }));
                    assert_eq!(inner.is_err(), panics);
                    // The cell is empty again: the outer borrow still has
                    // the `Env` out, and uses it.
                    assert!(shared.lend.borrow(|_| ()).is_none());
                    let now = env.now();
                    env.state().push(now);
                });
                // The outer borrow put its `Env` back.
                assert!(shared.lend.borrow(|_| ()).is_some());
            });
            Poll::Ready(())
        }
    }

    #[test]
    fn an_env_lent_again_inside_a_borrow_is_reached_and_given_back() {
        for panics in [false, true] {
            let shared = shared();
            let times = run(Nested {
                shared: shared.clone(),
                panics,
            });
            // The inner borrow's note is missing when it panicked first.
            assert_eq!(times.len(), if panics { 2 } else { 3 });
            assert!(shared.lend.borrow(|_| ()).is_none(), "nothing lent after");
        }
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
