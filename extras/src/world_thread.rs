//! A real world run on a thread of its own, beside tokio.
//!
//! [`fictionet::run`] never waits inside its poll. [`fictionet::block_on`]
//! owns the wait, so a real run needs a thread to itself. Code that runs
//! on tokio starts its world with [`WorldThread::spawn`], then awaits the
//! handle for the run's result.
//!
//! The run's thread enters a tokio runtime, so the world's code may use
//! tokio. That runtime must keep its driver running while the world runs:
//! a multi-thread runtime does so by itself, and a current-thread runtime
//! does so while the caller awaits the handle inside it.
//!
//! ```no_run
//! # async fn example() -> fictionet::Result {
//! use fictionet_extras::world_thread::WorldThread;
//!
//! let mut world = WorldThread::spawn(fictionet::Seed::random(), |fcx| async move {
//!     // Build the world with `fcx`.
//! #   let _ = fcx;
//!     Ok(())
//! })?;
//! tokio::select! {
//!     result = &mut world => return result,
//!     _ = tokio::signal::ctrl_c() => {}
//! }
//! world.stop();
//! world.await
//! # }
//! ```

use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, ready};

/// A world run on a thread of its own.
///
/// Await it for the run's result, or [`join`](Self::join) it from code that
/// is not async. A panic in the run resumes in the caller when it takes the
/// result. Dropping the handle stops the run, as [`stop`](Self::stop) does,
/// and leaves the thread to end by itself.
pub struct WorldThread {
    /// Taken when the result is.
    thread: Option<std::thread::JoinHandle<()>>,
    result: tokio::sync::oneshot::Receiver<fictionet::Result>,
    world: Arc<Mutex<World>>,
}

/// Where the run stands, as [`WorldThread::stop`] sees it.
enum World {
    /// The world function has not started.
    Starting,
    /// The world function has started. Cancelling its `Cx` stops the run.
    Running(fictionet::Cx),
    /// A stop was asked for, or the run has ended.
    Stopped,
}

/// Marks the run ended when the thread leaves the run, by returning or by
/// a panic, and so drops the world's `Cx` with the rest of the run.
struct Ended(Arc<Mutex<World>>);

impl Drop for Ended {
    fn drop(&mut self) {
        *self.0.lock().unwrap() = World::Stopped;
    }
}

impl WorldThread {
    /// Starts `world` as a real run from `seed` on a new thread, with the
    /// current tokio runtime entered there.
    ///
    /// # Panics
    ///
    /// Panics when called outside a tokio runtime.
    pub fn spawn<F, Fut>(seed: fictionet::Seed, world: F) -> std::io::Result<Self>
    where
        F: FnOnce(fictionet::Cx) -> Fut + Send + 'static,
        Fut: Future<Output = fictionet::Result> + Send + 'static,
    {
        Self::spawn_on(tokio::runtime::Handle::current(), seed, world)
    }

    /// Starts `world` as a real run from `seed` on a new thread, with
    /// `runtime` entered there.
    pub fn spawn_on<F, Fut>(
        runtime: tokio::runtime::Handle,
        seed: fictionet::Seed,
        world: F,
    ) -> std::io::Result<Self>
    where
        F: FnOnce(fictionet::Cx) -> Fut + Send + 'static,
        Fut: Future<Output = fictionet::Result> + Send + 'static,
    {
        let state = Arc::new(Mutex::new(World::Starting));
        let (send, result) = tokio::sync::oneshot::channel();
        let shared = state.clone();
        let thread = std::thread::Builder::new()
            .name("world".into())
            .spawn(move || {
                let _entered = runtime.enter();
                let ended = Ended(shared.clone());
                let ran = fictionet::block_on(fictionet::run(seed, move |fcx| {
                    let start = {
                        let mut state = shared.lock().unwrap();
                        let start = matches!(*state, World::Starting);
                        if start {
                            *state = World::Running(fcx.clone());
                        }
                        start
                    };
                    async move {
                        // A run stopped before it started ends at once.
                        if start { world(fcx).await } else { Ok(()) }
                    }
                }));
                drop(ended);
                // Nothing waits for the result once the handle is dropped.
                let _ = send.send(ran);
            })?;
        Ok(Self {
            thread: Some(thread),
            result,
            world: state,
        })
    }

    /// Stops the run: cancels the world, which [`fictionet::run`] reports
    /// as a clean end. Returns at once. The run ends when every task has
    /// reached its next wait. Calling it again, or after the run has
    /// ended, does nothing.
    pub fn stop(&self) {
        let mut world = self.world.lock().unwrap();
        if let World::Running(fcx) = std::mem::replace(&mut *world, World::Stopped) {
            drop(world);
            fcx.cancel();
        }
    }

    /// Whether this handle has already given the run's result. Polling it
    /// again then panics.
    pub fn is_terminated(&self) -> bool {
        self.thread.is_none()
    }

    /// Blocks until the run ends, and returns its result. A panic in the
    /// run resumes here. Use it only off tokio's worker threads.
    pub fn join(mut self) -> fictionet::Result {
        let thread = self.thread.take().expect("the result is taken once");
        if let Err(panic) = thread.join() {
            std::panic::resume_unwind(panic);
        }
        self.result
            .try_recv()
            .expect("the world's thread sends its result unless it panics")
    }
}

impl Future for WorldThread {
    type Output = fictionet::Result;

    /// Waits for the run's result. A panic in the run resumes here.
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<fictionet::Result> {
        let received = ready!(Pin::new(&mut self.result).poll(cx));
        let thread = self.thread.take().expect("the result is taken once");
        // The thread has sent its result or unwound, so this join is brief.
        if let Err(panic) = thread.join() {
            std::panic::resume_unwind(panic);
        }
        Poll::Ready(received.expect("the world's thread sends its result unless it panics"))
    }
}

impl Drop for WorldThread {
    fn drop(&mut self) {
        self.stop();
    }
}

#[cfg(test)]
mod tests {
    use super::WorldThread;
    use std::sync::mpsc;
    use std::time::Duration;

    /// Starts a world whose one task sleeps for an hour, and waits until
    /// that task is waiting. The receiver gets whether the sleep was cut
    /// short.
    fn sleeping_world(runtime: tokio::runtime::Handle) -> (WorldThread, mpsc::Receiver<bool>) {
        let (started, waiting) = mpsc::channel();
        let (send, slept) = mpsc::channel();
        let world =
            WorldThread::spawn_on(runtime, fictionet::Seed::from_u64(1), |fcx| async move {
                fcx.spawn(move |fcx| async move {
                    let sleep = fcx.sleep(Duration::from_secs(3600));
                    started.send(()).unwrap();
                    send.send(sleep.await.is_err()).unwrap();
                    Ok(())
                });
                Ok(())
            })
            .unwrap();
        waiting.recv().unwrap();
        (world, slept)
    }

    fn runtime() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_multi_thread()
            .worker_threads(1)
            .enable_all()
            .build()
            .unwrap()
    }

    #[test]
    fn stop_ends_a_world_that_would_run_for_an_hour() {
        let runtime = runtime();
        let (mut world, slept) = sleeping_world(runtime.handle().clone());
        world.stop();
        runtime.block_on(&mut world).unwrap();
        assert!(world.is_terminated());
        assert!(slept.recv().unwrap());
    }

    #[test]
    fn dropping_the_handle_stops_the_run() {
        let runtime = runtime();
        let (world, slept) = sleeping_world(runtime.handle().clone());
        drop(world);
        assert!(slept.recv().unwrap());
    }

    #[derive(Debug, PartialEq)]
    struct Answer(u32);

    impl std::fmt::Display for Answer {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "the answer is {}", self.0)
        }
    }

    impl std::error::Error for Answer {}

    #[tokio::test]
    async fn the_world_uses_the_callers_runtime_and_its_error_comes_back() {
        let (send, receive) = tokio::sync::oneshot::channel();
        let world = WorldThread::spawn(fictionet::Seed::from_u64(3), |fcx| async move {
            // The world's thread entered this test's runtime, so the task
            // runs there.
            let answer = fcx
                .race(None, tokio::spawn(async move { receive.await.unwrap() }))
                .await?
                .map_err(fictionet::Error::msg)?;
            Err(fictionet::Error::from(Answer(answer)))
        })
        .unwrap();
        send.send(7).unwrap();
        let error = world.await.unwrap_err();
        assert_eq!(error.downcast_ref::<Answer>(), Some(&Answer(7)));
    }

    #[tokio::test]
    #[should_panic(expected = "the world panicked")]
    async fn a_panic_in_the_run_reaches_the_caller() {
        let world = WorldThread::spawn(fictionet::Seed::from_u64(4), |_| async move {
            panic!("the world panicked");
        })
        .unwrap();
        let _ = world.await;
    }

    #[test]
    fn join_gives_the_result_to_code_that_is_not_async() {
        let runtime = runtime();
        let world = WorldThread::spawn_on(
            runtime.handle().clone(),
            fictionet::Seed::from_u64(5),
            |fcx| async move {
                fcx.sleep(Duration::from_millis(1)).await?;
                Err(fictionet::Error::from(Answer(9)))
            },
        )
        .unwrap();
        let error = world.join().unwrap_err();
        assert_eq!(error.downcast_ref::<Answer>(), Some(&Answer(9)));
    }
}
