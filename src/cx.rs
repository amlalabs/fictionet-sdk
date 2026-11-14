use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Waker};

use crate::run::{AsyncState, OUTSIDE, RegionKey, Release, RunProc, RunShared};
use crate::time::{Duration, Instant};
use crate::world::Step;

/// The context that world code runs in.
///
/// A `Cx` is how world code reads the time, waits, draws random numbers and
/// starts background tasks. Fictionet has no global clock and no global
/// executor, so all four go through a `Cx`. That is why every stdlib
/// function that waits or starts a task takes `&Cx` as its first argument.
/// [`run`](crate::run) gives the world function its first `Cx`. In
/// signatures and examples it is called `fcx`; `cx` is the std task
/// context, as in tokio and futures.
///
/// A run's tasks are the procs of a world, and a `Cx` reaches that world
/// through the task being polled: the world lends the task its
/// [`Env`](crate::world::Env) for the length of each poll. So a `Cx` works
/// only inside its run's own tasks, while the run polls them, and so do
/// the interfaces and waits made with it. Used anywhere else, such as in
/// a tokio task or on another thread, they panic with a message that says
/// so. These work anywhere: [`now`](Cx::now), [`mode`](Cx::mode),
/// the budgets and the randomness, [`is_cancelled`](Cx::is_cancelled), and
/// [`cancel`](Cx::cancel), which a harness may call from another thread to
/// stop a world.
///
/// [`Cx::run`] runs any [`Step`] of the world as a future: the waits of a
/// `Cx` are such steps.
///
/// # Regions
///
/// A region is a group of tasks that are cancelled together, and that their
/// owner waits for. Every `Cx` belongs to one region. [`Cx::spawn`] starts a
/// task in the caller's region and gives it a `Cx` of its own in that same
/// region. A clone of a `Cx` belongs to the same region too.
///
/// [`run`](crate::run) makes the outermost region, and the world function
/// is its first task. So the tasks the world starts, and the tasks those
/// tasks start, all share the world's region. Some stdlib code makes a
/// region inside the caller's for work that may fail on its own: for
/// example, [`web::Sites`](crate::stdlib::web::Sites) gives each HTTP
/// connection its own region, and runs its HTTP/2 streams in it. Cancelling
/// a region also cancels every region inside it.
///
/// Three rules hold for every region:
///
/// - A region ends only after all of its tasks have ended. No task outlives
///   the region that owns it.
/// - When the function that owns a region returns `Ok`, the region is not
///   cancelled. Its tasks keep running until they end on their own, or
///   until the region is cancelled from outside. This is how a world can
///   wire its network, return `Ok(())`, and leave the network running.
/// - When a task in the region returns an error, the region is cancelled.
///   The first error comes out once all of the region's tasks have ended.
///   A [`Cancelled`] is not such an error: it says a wait was cancelled.
///   [`Cx::cancel`] cancels a region without an error, and the region then
///   ends with `Ok`, unless a task failed before the cancel.
///
/// Once [`Cx::region`] returns, a retained `Cx` cannot start more tasks in
/// that region. Spawning returns a task whose join reports
/// [`JoinError::Cancelled`]. Cancellation alone does not close admission:
/// tasks in an active region can still spawn work to finish shutting down.
///
/// [`running`](crate::guide::running#what-ends-what) has a table of every way a
/// world and its tasks end.
///
#[doc = include_str!("../docs/diagrams/regions.svg")]
///
/// # Waiting
///
/// [`Cx::sleep`] and [`Cx::sleep_until`] wait on the run's clock.
/// [`Timer`] is a deadline wait for manual polling.
///
/// # Stopping
///
/// Stopping is cooperative. Cancelling a region does not drop its tasks.
/// Instead, [`Cx::cancelled`] finishes for every `Cx` in the region, and
/// waits such as `recv` and `sleep` return early with [`Cancelled`], or
/// with their error type's `Cancelled` variant, before held data or a due
/// deadline. Each task then ends on its own, usually by passing that error
/// up with `?`. A task that ends with a cancel has not failed, so its region
/// keeps no error for it.
///
/// Two waits give ready results precedence: [`Cx::race`] polls its work
/// before checking cancellation, and [`Task::join`] returns an already
/// stored task result before checking the joining `Cx`'s cancellation.
///
/// Only Fictionet's own waits see a cancel. A task waiting on something
/// else, such as a database query on tokio, is not interrupted, and keeps
/// its region open until that wait ends. Such a task races the wait
/// against [`Cx::cancelled`], as
/// [`running`](crate::guide::running#cancellation-is-cooperative) shows.
///
/// Stdlib tasks stop when their region is cancelled, or when they have
/// nothing left to do because the [`End`](crate::End)s they
/// read from have closed. Packets still in flight when a task stops are
/// lost, as they would be on a real network link that is unplugged.
#[derive(Clone)]
pub struct Cx {
    pub(crate) run: Arc<RunShared>,
    pub(crate) region: Arc<RegionKey>,
    pub(crate) job_lease: Option<ContextLease>,
}

/// A job's returned contexts may start work after its first result.
/// The runner owns one reference; borrowed contexts own the others.
/// The runner gives a drained job's lease, with its region, to its next
/// job when nothing else holds either ([`Cx::retire_job_context`]).
pub(crate) struct ContextLease(Arc<ContextLeaseState>);

struct ContextLeaseState {
    references: AtomicUsize,
    waiter: crate::sync::Mutex<Option<Waker>>,
    /// Kept borrowed while this lease lives: a nested job keeps its
    /// parent's context borrowed.
    parent: Option<ContextLease>,
}

impl ContextLease {
    fn new(parent: Option<ContextLease>) -> Self {
        Self(Arc::new(ContextLeaseState {
            references: AtomicUsize::new(1),
            waiter: crate::sync::Mutex::new(None),
            parent,
        }))
    }

    /// Makes this lease the lease of a new job under `parent`, when
    /// nothing else holds it: no borrowed context and no nested job's
    /// lease. Returns whether it could; otherwise nothing changes.
    fn renew(&mut self, parent: Option<ContextLease>) -> bool {
        let Some(state) = Arc::get_mut(&mut self.0) else {
            return false;
        };
        *state.references.get_mut() = 1;
        *state.waiter.get_mut() = None;
        state.parent = parent;
        true
    }

    fn poll_unborrowed(&self, cx: &mut Context<'_>) -> Poll<()> {
        let mut waiter = self.0.waiter.lock();
        if self.0.references.load(Ordering::Acquire) == 1 {
            let old = waiter.take();
            drop(waiter);
            drop(old);
            return Poll::Ready(());
        }
        if waiter.as_ref().is_none_or(|old| !old.will_wake(cx.waker())) {
            let old = waiter.replace(cx.waker().clone());
            drop(waiter);
            drop(old);
        }
        Poll::Pending
    }
}

impl Clone for ContextLease {
    fn clone(&self) -> Self {
        let lease = self.0.clone();
        lease.references.fetch_add(1, Ordering::Relaxed);
        Self(lease)
    }
}

impl Drop for ContextLease {
    fn drop(&mut self) {
        if self.0.references.fetch_sub(1, Ordering::AcqRel) == 2 {
            let waiter = self.0.waiter.lock().take();
            if let Some(waiter) = waiter {
                waiter.wake();
            }
        }
    }
}

/// A context holds no charge: what its tasks hold, they hold themselves.
impl fictionet_buf::Audit for Cx {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl Cx {
    /// A context for one job of the runner whose context this is: a
    /// region of its own inside this one, which the job's tasks run in and
    /// whose failure ends the job, and a lease that tells the runner when
    /// the contexts the job lent out are gone. `spare`, the context of an
    /// earlier job of the same runner ([`retire_job_context`]), is used
    /// again when it was made under this context, so a runner whose jobs
    /// come and go allocates for its first jobs only. Otherwise, or with
    /// no spare, both are made new.
    ///
    /// [`retire_job_context`]: Cx::retire_job_context
    pub(crate) fn job_context(&self, spare: Option<Cx>) -> Cx {
        if let Some(mut spare) = spare
            && Arc::ptr_eq(&spare.run, &self.run)
            && Arc::strong_count(&spare.region) == 1
            && self
                .run
                .state(|state| state.regions.renew(spare.region.id, self.region.id))
            && let Some(lease) = &mut spare.job_lease
            && lease.renew(self.job_lease.clone())
        {
            return spare;
        }
        Cx {
            run: self.run.clone(),
            region: self.child_region(),
            job_lease: Some(ContextLease::new(self.job_lease.clone())),
        }
    }

    /// A context for the job of a step that is not a task, in `region`,
    /// a region made for it: a lease of its own tells when the contexts
    /// the job lent out are gone, as [`job_context`](Cx::job_context)'s
    /// does.
    pub(crate) fn for_job(run: Arc<RunShared>, region: Arc<RegionKey>) -> Cx {
        Cx {
            run,
            region,
            job_lease: Some(ContextLease::new(None)),
        }
    }

    /// The context of a job whose tasks have all ended, kept for the
    /// runner's next job ([`job_context`](Cx::job_context)) when nothing
    /// else holds its region or its lease: no task, no context the job
    /// lent out, no nested job. So no one can see the next job's work
    /// through it. Otherwise its region is cancelled, so whatever still
    /// holds it sees its job over, and there is nothing to keep.
    pub(crate) fn retire_job_context(mut self) -> Option<Cx> {
        if Arc::strong_count(&self.region) == 1
            && self
                .job_lease
                .as_mut()
                .is_some_and(|lease| lease.renew(None))
        {
            return Some(self);
        }
        self.cancel_region(false);
        None
    }

    pub(crate) fn poll_job_context_released(&self, cx: &mut Context<'_>) -> Poll<()> {
        self.job_lease
            .as_ref()
            .map_or(Poll::Ready(()), |lease| lease.poll_unborrowed(cx))
    }

    /// Whether every task of this context's region, and of the regions in
    /// it, has ended, which completes the region: no task enters it after.
    /// Until then `cx`'s waker is woken when they have.
    pub(crate) fn poll_region_done(&self, cx: &mut Context<'_>) -> Poll<()> {
        let id = self.region.id;
        if self
            .run
            .state(|state| state.regions.poll_done(id, cx.waker()))
        {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    }

    /// Takes this context's region's first error, if any.
    pub(crate) fn take_region_error(&self) -> Option<crate::Error> {
        let id = self.region.id;
        self.run.state(|state| state.regions.take_error(id))
    }

    /// Fails this context's region with `error`, if it is its first: the
    /// region is cancelled.
    pub(crate) fn fail_region(&self, error: crate::Error) {
        let id = self.region.id;
        self.run.state(|state| {
            if state.regions.fail(id, error) {
                state.wake_everyone();
            }
        });
    }

    /// Cancels this context's region, now from inside the run, or at its
    /// next turn from anywhere else. From inside a call that has the
    /// task's `Env` out, such as a connection's read, it takes effect once
    /// that call returns. `stop` makes it a clean stop, as
    /// [`cancel`](Cx::cancel) is.
    fn cancel_region(&self, stop: bool) {
        let id = self.region.id;
        if self
            .run
            .try_state(|state| state.cancel_region(id, stop))
            .is_none()
        {
            self.run.cancel_later(id, stop);
        }
    }

    /// The current time on the run's clock: how long ago the run started.
    ///
    /// Under [`run`](crate::run) this is real time, read from the system's
    /// monotonic clock. Under [`lab`](crate::lab), it starts at zero and
    /// advances only when no task is ready. It works anywhere.
    pub fn now(&self) -> Instant {
        self.run.now()
    }

    /// The run's source of mux identities. Every stack and protocol in this
    /// run takes its child scopes from this source, including later arrivals.
    pub fn child_scopes(&self) -> &crate::stdlib::layer::ScopeSource {
        &self.run.environment.child_scopes
    }

    /// What makes this world's budgets. A [`lab`](crate::lab) checks when
    /// it ends that every budget its world made this way counts nothing,
    /// and panics naming where a budget that still counts bytes was made:
    /// a charge that outlived every task in the world was lost. Pass it to
    /// a layer that makes budgets of its own.
    pub fn budgets(&self) -> &crate::Budgets {
        &self.run.environment.budgets
    }

    /// A budget of at most `limit` bytes for something in this world, such
    /// as a sandbox, a host or a connection, made by [`budgets`](Self::budgets).
    #[track_caller]
    pub fn budget(&self, limit: usize) -> crate::Budget {
        self.budgets().budget(limit)
    }

    /// A budget that never refuses, made as [`budget`](Self::budget)
    /// makes one, for something in this world that is not limited.
    #[track_caller]
    pub fn unlimited_budget(&self) -> crate::Budget {
        self.budgets().unlimited()
    }

    /// Returns the run's clock mode.
    pub fn mode(&self) -> crate::RunMode {
        self.run.mode
    }

    /// Runs `step`, a [`RunStep`], as a future: each poll steps
    /// it once with the `Env` the task being polled was lent, and the
    /// future is ready when the step is. What the step waits for readies
    /// the task. Dropped before it is done, the step is cancelled
    /// ([`Step::cancel`]), and gives back what it holds.
    ///
    /// ```
    /// # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |fcx| async move {
    /// fcx.run(fictionet::world::sleep(fictionet::time::ms(5))).await;
    /// assert_eq!(fcx.now().since_start(), fictionet::time::ms(5));
    /// # Ok(()) }))?;
    /// # Ok::<(), fictionet::Error>(())
    /// ```
    pub fn run<T: RunStep + Unpin>(&self, step: T) -> Run<T> {
        Run {
            run: self.run.clone(),
            step: Some(step),
        }
    }

    /// Runs `step` as [`run`](Self::run) does, until this `Cx`'s
    /// [region](Cx#regions) is cancelled: then the step is cancelled
    /// ([`Step::cancel`]), and the result is the step's error for a
    /// cancel, such as [`ConnError::Cancelled`] for a read of a
    /// connection. The cancel is looked at first, each time the step is
    /// stepped, as it is for [`Cx::sleep`].
    ///
    /// This is how async code waits on a step whose error can say it was
    /// cancelled, such as the reads and writes of a
    /// [`Connection`](crate::stdlib::network::Connection), so that a loop
    /// over them stops on its own when its region is cancelled.
    ///
    /// [`ConnError::Cancelled`]: crate::stdlib::network::ConnError::Cancelled
    pub fn until_cancelled<T>(&self, step: T) -> Run<UntilCancelled<'_, T>>
    where
        T: RunStep + Unpin,
        T::Output: FromCancelled,
    {
        self.run(UntilCancelled {
            fcx: self,
            step: Some(step),
        })
    }

    /// Calls `with` with the [`Env`](crate::world::Env) of the task being
    /// polled, for a future written by hand that moves steps or
    /// connections on, such as an adapter to another library's I/O traits.
    /// What `with` waits for through the `Env` readies the task, and a
    /// future polled with a waker other than its task's own is polled
    /// again at the task's next step.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks, and inside another call of it.
    pub(crate) fn poll_with<R>(
        &self,
        cx: &mut Context<'_>,
        with: impl for<'a, 'w> FnOnce(&'a mut crate::world::Env<'w, AsyncState, RunProc>) -> Poll<R>,
    ) -> Poll<R> {
        self.run.step_in(cx, with)
    }

    /// Moves a call of a connection on in the task being polled, as
    /// [`poll_with`](Self::poll_with) does, for a future written by hand
    /// around one, such as a stack's runner or the tokio adapter:
    /// [`ConnError::Cancelled`](crate::stdlib::network::ConnError::Cancelled)
    /// instead once this `Cx`'s [region](Cx#regions) is cancelled, so the
    /// future stops on its own then, as one run with
    /// [`until_cancelled`](Self::until_cancelled) does.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks, and inside another call of it.
    pub(crate) fn poll_unless_cancelled<T>(
        &self,
        cx: &mut Context<'_>,
        with: impl for<'a, 'w> FnOnce(
            &'a mut crate::world::Env<'w, AsyncState, RunProc>,
        ) -> Poll<Result<T, crate::stdlib::network::ConnError>>,
    ) -> Poll<Result<T, crate::stdlib::network::ConnError>> {
        if self.is_cancelled() {
            return Poll::Ready(Err(crate::stdlib::network::ConnError::Cancelled));
        }
        self.poll_with(cx, with)
    }

    /// Calls `with` with the [`Env`](crate::world::Env) of the task being
    /// polled, for a call that never waits, such as
    /// [`DatagramSocket::send_to`](crate::stdlib::network::DatagramSocket::send_to).
    ///
    /// # Panics
    ///
    /// Outside the run's tasks, and inside another call of it.
    pub(crate) fn with_env<R>(
        &self,
        with: impl for<'a, 'w> FnOnce(&'a mut crate::world::Env<'w, AsyncState, RunProc>) -> R,
    ) -> R {
        let done = self
            .run
            .lend
            .borrow(with)
            .unwrap_or_else(|| panic!("{OUTSIDE}"));
        self.run.cancel_queued();
        done
    }

    /// Waits for the next packet sent to `end` from the other end of its
    /// link, as a step run with [`run`](Self::run).
    ///
    /// Returns [`RecvError::Closed`](crate::RecvError::Closed) once the
    /// other end is gone and every packet it sent has been received.
    /// Returns early with [`RecvError::Cancelled`](crate::RecvError::Cancelled)
    /// if this `Cx`'s [region](Cx#regions) is cancelled. So a loop that
    /// waits on `recv` stops on its own when its region is cancelled, with
    /// no extra code. A receive dropped before it is done forgets its wait,
    /// so the end may then move to another task.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run the end's link was made in, and when
    /// another task waits to receive at `end`: an end belongs to one task
    /// at a time (see [`End`](crate::End)).
    pub fn recv<'a>(&'a self, end: &'a mut crate::End) -> Run<crate::Recv<'a>> {
        self.run(crate::Recv::new(self, end))
    }

    /// Polls for the next packet sent to `end`, for a future written by
    /// hand that waits on an end among other things, such as a task that
    /// carries packets between an end and a socket.
    ///
    /// When there is none yet, the task being polled waits at the end until
    /// a packet comes or the link closes, and it keeps waiting there after
    /// this returns, until it is stepped again: a hand-written future polls
    /// again each time it is woken. A receive with [`recv`](Self::recv)
    /// instead forgets its wait when it is dropped.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run the end's link was made in, and when
    /// another task waits to receive at `end` (see [`End`](crate::End)).
    pub fn poll_recv(
        &self,
        end: &mut crate::End,
        cx: &mut Context<'_>,
    ) -> Poll<Result<crate::Packet, crate::RecvError>> {
        let mut recv = crate::Recv::new(self, end);
        self.run
            .step_in(cx, |env| crate::world::Step::step(&mut recv, env))
    }

    /// Calls `with` with the budget node in the run's world of the task
    /// being polled, as a step of that task reaches it: a stack driven in
    /// the task charges it through [`Driver::within`](crate::stdlib::layer::Driver::within).
    /// A charge that does not fit there makes the task wait for room, and
    /// it is polled again once the charge fits.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks, where no step of a task is being taken.
    pub fn room<R>(&self, with: impl FnOnce(crate::world::Room<'_>) -> R) -> R {
        self.run
            .lend
            .borrow(|env| with(env.room()))
            .unwrap_or_else(|| panic!("{OUTSIDE}"))
    }

    /// Waits until the run's clock reaches `deadline`.
    ///
    /// Returns immediately if `deadline` has already passed. Returns early
    /// with [`Cancelled`] if this `Cx`'s [region](Cx#regions) is cancelled.
    pub async fn sleep_until(&self, deadline: Instant) -> Result<(), Cancelled> {
        let mut timer = Timer::new(self);
        poll_fn(|cx| timer.poll_until(cx, deadline)).await
    }

    /// Waits for `d` to pass.
    ///
    /// Returns early with [`Cancelled`] if this `Cx`'s [region](Cx#regions)
    /// is cancelled.
    pub async fn sleep(&self, d: Duration) -> Result<(), Cancelled> {
        let deadline = self
            .now()
            .since_start()
            .checked_add(d)
            .unwrap_or(Duration::MAX);
        self.sleep_until(Instant::from_since_start(deadline)).await
    }

    /// Fills `out` with random bytes from the run's stream.
    ///
    /// World code should draw all of its randomness from the [`Cx`], so
    /// that every random choice in a world goes through one place. The
    /// stream is ChaCha20, started from the run's [`Seed`](crate::Seed):
    /// a run with the same seed that makes the same calls in the same order
    /// gets the same bytes. [`random_u64`](Self::random_u64) and
    /// [`random_f64`](Self::random_f64) read the same stream.
    pub fn fill_random(&self, out: &mut [u8]) {
        crate::Entropy::fill_random(&self.run.environment.entropy, out);
    }

    /// A random 64-bit number: the next eight bytes of the run's stream
    /// ([`fill_random`](Self::fill_random)), read as little-endian.
    pub fn random_u64(&self) -> u64 {
        crate::Entropy::random_u64(self)
    }

    /// A random number from 0 up to, but not including, 1.
    ///
    /// Use it for choices such as "10% of the time":
    /// `fcx.random_f64() < 0.1`.
    pub fn random_f64(&self) -> f64 {
        crate::Entropy::random_f64(self)
    }

    /// Lets the other ready tasks of the run go first, then continues in
    /// the run's next turn.
    ///
    /// All of a run's tasks share one thread, and a task keeps that thread
    /// until it waits. A loop that always has more to do, such as one reading
    /// a busy [`End`](crate::End), calls this now and then so it
    /// cannot starve the rest of the run. Stdlib tasks yield after at most 64
    /// packets or messages in a row.
    ///
    /// A turn is not a length of time ([Taking
    /// turns](fn@crate::run#taking-turns)), so yielding is not a way to
    /// make time pass: in a lab the next turn comes at the same instant. A
    /// world adds delay with its links, such as
    /// [`delay`](crate::stdlib::network::delay), or waits with
    /// [`sleep`](Self::sleep).
    ///
    /// Returns [`Cancelled`] instead if this `Cx`'s [region](Cx#regions) is
    /// cancelled.
    pub async fn yield_now(&self) -> Result<(), Cancelled> {
        let mut yielded = false;
        poll_fn(|cx| {
            if self.is_cancelled() {
                return Poll::Ready(Err(Cancelled));
            }
            if yielded {
                return Poll::Ready(Ok(()));
            }
            yielded = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        })
        .await
    }

    /// Starts `work` as a background task in this `Cx`'s
    /// [region](Cx#regions), and returns immediately.
    ///
    /// `work` is called with a new `Cx` in the same region, and the future it
    /// returns runs as its own task, a proc of the run's world, from the
    /// run's next turn. The returned [`Task`] lets you wait for it with
    /// [`Task::join`]. Dropping the `Task` does not stop the work: the
    /// region owns it, not the handle.
    ///
    /// If the region has completed, the returned task joins with
    /// [`JoinError::Cancelled`]. `work` is still called to construct the
    /// future, but that future is dropped without being polled. An active
    /// region still accepts tasks after cancellation; their waits see the
    /// cancel as usual.
    ///
    /// **If `work` returns an error, its region fails.** The region is
    /// cancelled, so its other tasks stop, and the error goes to whoever
    /// owns the region. For the world's region, that means the error comes
    /// out of [`run`](crate::run). A failure deep inside a world therefore
    /// reaches the harness instead of disappearing. Work that is allowed to
    /// fail, such as serving one connection, handles its own errors and
    /// returns `Ok(())`.
    ///
    /// A cancel is not a failure. Work that returns [`Cancelled`], or an
    /// error whose `Cancelled` variant says a wait was cancelled, ended
    /// because its region, or the region of a `Cx` it waited on, was
    /// cancelled. Its region keeps nothing and is not cancelled by it.
    ///
    /// A panic is not caught: it unwinds out of the run, which ends there.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    #[track_caller]
    pub fn spawn<F, Fut>(&self, work: F) -> Task
    where
        F: FnOnce(Cx) -> Fut,
        Fut: Future<Output = crate::Result> + Send + 'static,
    {
        let future = work(self.clone());
        let region = self.region.id;
        let seq = self
            .run
            .state(|state| state.admit(region, Box::pin(future)));
        Task {
            run: self.run.clone(),
            seq,
        }
    }

    /// Waits until no task of this run is ready, before a lab's clock
    /// jumps to its next deadline. Work spawned or woken by other tasks is
    /// drained first. This does not wait for future timers or host I/O.
    ///
    /// Useful for inspecting a closed world's state after it has processed
    /// its current input. The instant stays unchanged in a lab. Returns
    /// [`Cancelled`] if this context's region is cancelled.
    ///
    /// ```
    /// # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |cx| async move {
    /// let start = cx.now();
    /// cx.idle().await?;
    /// assert_eq!(cx.now(), start);
    /// # Ok(()) }))?;
    /// # Ok::<(), fictionet::Error>(())
    /// ```
    pub async fn idle(&self) -> Result<(), Cancelled> {
        /// Takes the wait out of the run's state if it is dropped first.
        struct Wait<'a> {
            fcx: &'a Cx,
            key: Option<u64>,
        }
        impl Drop for Wait<'_> {
            fn drop(&mut self) {
                if let Some(key) = self.key {
                    let removed = self.fcx.run.try_state(|state| state.idle.remove(&key));
                    drop(removed);
                }
            }
        }
        let mut wait = Wait {
            fcx: self,
            key: None,
        };
        poll_fn(|cx| {
            if self.is_cancelled() {
                return Poll::Ready(Err(Cancelled));
            }
            self.run.state(|state| {
                if let Some(key) = wait.key
                    && !state.idle.contains_key(&key)
                {
                    wait.key = None;
                    return Poll::Ready(Ok(()));
                }
                let key = *wait.key.get_or_insert_with(|| {
                    state.next_idle += 1;
                    state.next_idle
                });
                state.idle.insert(key, cx.waker().clone());
                Poll::Pending
            })
        })
        .await
    }

    /// Waits until this `Cx`'s [region](Cx#regions) is cancelled.
    ///
    /// Returns immediately if it already is.
    pub async fn cancelled(&self) {
        poll_fn(|_| {
            if self.is_cancelled() {
                Poll::Ready(())
            } else {
                Poll::Pending
            }
        })
        .await
    }

    /// Runs `fut` until it finishes, `deadline` passes, or this `Cx`'s
    /// [region](Cx#regions) is cancelled. `None` waits with no deadline.
    ///
    /// Each poll tries `fut` first: a ready output wins even if the region
    /// is already cancelled or the deadline is due. If `fut` is pending,
    /// cancellation wins over the deadline. This is an exception to the
    /// cancellation-first behavior of waits such as [`Cx::sleep`].
    ///
    /// To race more than one thing, join them into `fut` with
    /// [`std::future::poll_fn`]: the first one ready gives the output.
    ///
    /// ```
    /// # {
    /// # fictionet::block_on(fictionet::run(fictionet::Seed::random(), |fcx| async move {
    /// use fictionet::RaceError;
    /// let late = fcx.race(Some(fcx.now() + std::time::Duration::from_millis(5)), std::future::pending::<()>()).await;
    /// assert_eq!(late, Err(RaceError::Deadline));
    /// assert_eq!(fcx.race(None, async { 7 }).await, Ok(7));
    /// # Ok(()) }))?;
    /// # }
    /// # Ok::<(), fictionet::Error>(())
    /// ```
    pub async fn race<T>(
        &self,
        deadline: Option<Instant>,
        fut: impl Future<Output = T>,
    ) -> Result<T, RaceError> {
        let mut fut = std::pin::pin!(fut);
        let mut sleep = std::pin::pin!(deadline.map(|d| self.sleep_until(d)));
        let mut cancelled = std::pin::pin!(self.cancelled());
        poll_fn(|cx| {
            if let Poll::Ready(v) = fut.as_mut().poll(cx) {
                return Poll::Ready(Ok(v));
            }
            if cancelled.as_mut().poll(cx).is_ready() {
                return Poll::Ready(Err(RaceError::Cancelled));
            }
            if let Some(sleep) = sleep.as_mut().as_pin_mut() {
                match sleep.poll(cx) {
                    Poll::Ready(Ok(())) => return Poll::Ready(Err(RaceError::Deadline)),
                    Poll::Ready(Err(_)) => return Poll::Ready(Err(RaceError::Cancelled)),
                    Poll::Pending => {}
                }
            }
            Poll::Pending
        })
        .await
    }

    /// Whether this `Cx`'s [region](Cx#regions) has been cancelled. It works
    /// anywhere.
    pub fn is_cancelled(&self) -> bool {
        self.region.is_cancelled()
    }

    /// A new region inside this one, and its key.
    fn child_region(&self) -> Arc<RegionKey> {
        self.run.state(|state| {
            let id = state.regions.add(Some(self.region.id));
            RegionKey::new(id, &state.regions, &self.run)
        })
    }

    /// Stops this `Cx`'s [region](Cx#regions) on purpose: cancels it, and
    /// every region inside it, as a clean shutdown rather than a failure.
    ///
    /// Returns immediately. Every task in the region then stops at its next
    /// wait, as after any cancel (see [Stopping](Cx#stopping)). The region
    /// reports success: errors that its tasks return after this call are
    /// not kept, and the [`Cancelled`] that a task passes up with `?` is
    /// never a failure. An error from before the call is still reported.
    ///
    /// The world function and every task it spawns share the world's
    /// region, so calling this on any of their `Cx`s stops the whole world,
    /// and [`run`](crate::run) returns `Ok(())` once every task has ended.
    /// Some stdlib code runs work in a region of its own inside the world's,
    /// and hands that region's `Cx` to callbacks: for example,
    /// [`web::Sites`](crate::stdlib::web::Sites) runs each HTTP connection
    /// in the connection's own region. Calling `cancel` on such a `Cx`
    /// stops only that connection. To stop the world from there, keep a
    /// clone of the world's `Cx` and cancel that.
    ///
    /// This works from anywhere: a harness can keep a clone and call it
    /// from another thread. Called outside the run's tasks, it takes effect
    /// at the run's next turn.
    pub fn cancel(&self) {
        self.cancel_region(true);
    }

    /// Runs `f` in a new region inside this one, and waits for that region
    /// to end: until `f` has returned and all tasks in that region and its
    /// descendants have ended.
    ///
    /// `f` runs inside the task that awaits this. Its work is cancelled when
    /// this region is. For work that is allowed to fail as a whole, such as
    /// serving one connection with its HTTP/2 streams. Once all of the new
    /// region's work has ended, this returns, as [`run`](crate::run) does:
    ///
    /// - `Ok(())` when every task, and `f`, returned `Ok`, or when the new
    ///   region was stopped with [`Cx::cancel`].
    /// - `Err` with the first failure when `f` or any of its work returned
    ///   an error that is not a cancel. The new region is cancelled by it;
    ///   this region is not failed by it: the caller decides.
    /// - `Err` with [`Cancelled`] when the new region was cancelled from
    ///   outside, because this region was, and some of its work ended with
    ///   the cancel instead of finishing.
    ///
    /// Before returning, the new region closes admission. A retained `Cx`
    /// cannot reopen it with [`Cx::spawn`]. Completion does not itself
    /// cancel the region.
    ///
    /// Dropping the returned future before it finishes cancels the new
    /// region without blocking. Its tasks remain counted in the enclosing
    /// region until they end; their errors have no dropped owner to return to.
    pub async fn region<F, Fut>(&self, f: F) -> crate::Result
    where
        F: FnOnce(Cx) -> Fut,
        Fut: Future<Output = crate::Result>,
    {
        /// Cancels the region if this future is dropped before the region
        /// ended, so that its work stops instead of running on unowned.
        struct CancelOnDrop(Option<Cx>);
        impl Drop for CancelOnDrop {
            fn drop(&mut self) {
                if let Some(child) = self.0.take() {
                    child.cancel_region(false);
                }
            }
        }
        let child = Cx {
            run: self.run.clone(),
            region: self.child_region(),
            job_lease: self.job_lease.clone(),
        };
        let mut guard = CancelOnDrop(Some(child.clone()));
        let id = child.region.id;
        // `f`'s future is dropped only after its error is kept: dropping it
        // can close interfaces, which can wake code that cancels.
        let mut work = Box::pin(f(child.clone()));
        let result = work.as_mut().await;
        if let Err(e) = result {
            if is_cancel(&*e) {
                self.run.state(|state| state.regions.ended_by_cancel(id));
            } else {
                child.fail_region(e);
            }
        }
        drop(work);
        poll_fn(|cx| child.poll_region_done(cx)).await;
        guard.0 = None;
        let (error, cut_short) = self
            .run
            .state(|state| (state.regions.take_error(id), state.regions.cut_short(id)));
        match error {
            Some(e) => Err(e),
            None if cut_short => Err(Cancelled.into()),
            None => Ok(()),
        }
    }
}

/// A step of the run's world: what [`Cx::run`] runs as a future.
///
/// Every [`Step`] of the run's world is one, and a step written for any
/// world is a step of the run's world. A caller writes the bound, and
/// reads the step's [`Output`](Step::Output), without naming the world's
/// state or proc type. [`Cx::run`] also needs the step to be [`Unpin`].
///
/// ```
/// use fictionet::{Cx, RunStep};
///
/// async fn execute<T: RunStep + Unpin>(fcx: &Cx, step: T) -> T::Output {
///     fcx.run(step).await
/// }
///
/// # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |fcx| async move {
/// let delay = fictionet::time::ms(5);
/// let step = fictionet::world::map(fictionet::world::sleep(delay), (), |(), ()| 42);
/// assert_eq!(execute(&fcx, step).await, 42);
/// assert_eq!(fcx.now().since_start(), delay);
/// # Ok(()) }))?;
/// # Ok::<(), fictionet::Error>(())
/// ```
pub trait RunStep: Step<AsyncState, RunProc> {}

impl<T: Step<AsyncState, RunProc>> RunStep for T {}

/// A [`RunStep`] run as a future, made by [`Cx::run`].
pub struct Run<T: RunStep> {
    run: Arc<RunShared>,
    /// The step, until it is done.
    step: Option<T>,
}

impl<T: RunStep + Unpin> Future for Run<T> {
    type Output = T::Output;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<T::Output> {
        let this = self.get_mut();
        let step = this
            .step
            .as_mut()
            .expect("a Run is not polled after it is done");
        let polled = this.run.step_in(cx, |env| step.step(env));
        if polled.is_ready() {
            this.step = None;
        }
        polled
    }
}

/// What a step gives that can say its wait was cancelled: a `Result`
/// whose error can be made from [`Cancelled`]. [`Cx::until_cancelled`]
/// runs such steps.
pub trait FromCancelled {
    /// The output for a step stopped by a cancel.
    fn cancelled() -> Self;
}

impl<T, E: From<Cancelled>> FromCancelled for Result<T, E> {
    fn cancelled() -> Self {
        Err(Cancelled.into())
    }
}

/// The step behind [`Cx::until_cancelled`]: `T`, until a region is
/// cancelled.
pub struct UntilCancelled<'a, T> {
    fcx: &'a Cx,
    /// The step, until the cancel ends it.
    step: Option<T>,
}

impl<T> Step<AsyncState, RunProc> for UntilCancelled<'_, T>
where
    T: RunStep,
    T::Output: FromCancelled,
{
    type Output = T::Output;

    fn step(&mut self, env: &mut crate::world::Env<'_, AsyncState, RunProc>) -> Poll<T::Output> {
        if self.fcx.is_cancelled() {
            if let Some(step) = self.step.take() {
                step.cancel(env);
            }
            return Poll::Ready(T::Output::cancelled());
        }
        self.step
            .as_mut()
            .expect("a step is not stepped after it is done")
            .step(env)
    }

    fn cancel(self, env: &mut crate::world::Env<'_, AsyncState, RunProc>) {
        if let Some(step) = self.step {
            step.cancel(env);
        }
    }
}

impl<T: RunStep> Drop for Run<T> {
    fn drop(&mut self) {
        if let Some(step) = self.step.take() {
            // A step dropped where no `Env` is lent, as with its run, holds
            // what it holds until the world goes.
            let _ = self.run.lend.borrow(move |env| step.cancel(env));
        }
    }
}

/// A deadline wait for a task that polls by hand, such as a TCP endpoint's
/// driver, and the wait behind [`Cx::sleep_until`].
///
/// Each poll sets the timer's deadline, which lasts until it comes, the
/// timer is polled for another, or the timer is dropped. The task it was
/// polled in keeps it: each time the world steps that task, the task asks
/// to be stepped again at its earliest deadline, and wakes the waker each
/// deadline that has come was polled with. So the waker is woken once the
/// deadline passes even if the timer is not polled again before then.
pub struct Timer {
    fcx: Cx,
    /// The timer's name, and the task its deadline is in, once it is set.
    set: Option<(u64, u64)>,
}

impl Timer {
    /// A timer of this context's run and region.
    pub fn new(fcx: &Cx) -> Self {
        Self {
            fcx: fcx.clone(),
            set: None,
        }
    }

    /// The instant this timer wakes its task at, if it is set. It may be
    /// earlier than the deadline last polled for. `None` outside the run's
    /// tasks.
    #[cfg(feature = "explore")]
    pub fn registered_deadline(&self) -> Option<Instant> {
        let (id, seq) = self.set?;
        self.fcx
            .run
            .try_state(|state| state.timer_at(id, seq))
            .flatten()
    }

    /// Takes its deadline out, if it has one.
    fn clear(&mut self) {
        if let Some((id, seq)) = self.set.take() {
            // A timer dropped where the run is out of reach, such as with
            // its run, leaves its deadline to come once, with no one to
            // wake but its task.
            let _ = self.fcx.run.try_state(|state| state.clear_timer(id, seq));
        }
    }

    /// Polls for `deadline` to pass: `Ready(Ok(()))` once it has. Until
    /// then, the task is readied when it passes or when the owning region
    /// is cancelled. Cancellation returns `Ready(Err(Cancelled))`, even if
    /// the deadline has passed. `Duration::MAX` waits only for
    /// cancellation, as does a deadline past what the clock can hold.
    ///
    /// # Panics
    ///
    /// Outside the run's tasks.
    pub fn poll_until(
        &mut self,
        cx: &mut Context<'_>,
        deadline: Instant,
    ) -> Poll<Result<(), Cancelled>> {
        if self.fcx.is_cancelled() {
            return Poll::Ready(Err(Cancelled));
        }
        if self.fcx.now() >= deadline {
            self.clear();
            return Poll::Ready(Ok(()));
        }
        if deadline.since_start() == Duration::MAX {
            self.clear();
            return Poll::Pending;
        }
        let set = self.set;
        let waker = cx.waker();
        self.set = self.fcx.run.state(|state| {
            let id = set.map_or_else(|| state.timer_id(), |(id, _)| id);
            let seq = state.set_timer(id, set.map(|(_, seq)| seq), deadline, waker)?;
            Some((id, seq))
        });
        Poll::Pending
    }
}

impl Drop for Timer {
    fn drop(&mut self) {
        self.clear();
    }
}

/// Why [`Task::join`] has no `Ok` for its task.
#[derive(Clone, Debug)]
pub enum JoinError {
    /// The task returned this error. It is the same error its region
    /// keeps, shared, not a copy: downcast it to the task's own type.
    Failed(crate::Error),
    /// The task did not finish: it ended with a cancel, or the region of
    /// the `Cx` passed to `join` was cancelled with no task result ready,
    /// or admission was refused because the task's region had completed.
    Cancelled,
}

impl std::fmt::Display for JoinError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            JoinError::Failed(_) => f.write_str("the task failed"),
            JoinError::Cancelled => f.write_str("the join stopped"),
        }
    }
}

impl std::error::Error for JoinError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            JoinError::Failed(e) => Some(&**e),
            JoinError::Cancelled => Some(&Cancelled),
        }
    }
}

impl From<Cancelled> for JoinError {
    fn from(_: Cancelled) -> Self {
        JoinError::Cancelled
    }
}

/// A handle to a background task started with [`Cx::spawn`].
///
/// Dropping it detaches the task: the task keeps running, because its
/// [region](Cx#regions) owns it, not the handle. A task stops when it
/// returns, or when its region is cancelled, together with the rest of the
/// region. Keep the handle to wait for the task with [`Task::join`].
pub struct Task {
    run: Arc<RunShared>,
    /// The task's place in spawn order, while its join is kept; `None` for
    /// a task its region refused.
    seq: Option<u64>,
}

impl Task {
    /// Waits for the task to end. `Ok(())` if it returned `Ok`.
    ///
    /// If the task failed, this returns [`JoinError::Failed`] with the
    /// task's own error, the same one its region keeps, as [`Cx::spawn`]
    /// says. Each poll checks for a stored task result before checking
    /// `fcx`'s cancellation. Any stored result wins, including `Ok(())`.
    /// A failure is stored before it cancels the region, so a joiner in
    /// that same region still gets the error.
    ///
    /// If no result is ready and `fcx`'s region is cancelled, this returns
    /// [`JoinError::Cancelled`]. It also returns `Cancelled` if the task
    /// ended with a cancel, or was refused because its region had
    /// completed.
    pub async fn join(self, fcx: &Cx) -> Result<(), JoinError> {
        if self.seq.is_none() {
            return Err(JoinError::Cancelled);
        }
        poll_fn(|cx| {
            let seq = self.seq.expect("checked above");
            let result = self.run.state(|state| {
                let join = state.join(seq).expect("a held task's join is kept");
                match join.result.take() {
                    Some(result) => Some(result),
                    None => {
                        if join
                            .waiter
                            .as_ref()
                            .is_none_or(|w| !w.will_wake(cx.waker()))
                        {
                            join.waiter = Some(cx.waker().clone());
                        }
                        None
                    }
                }
            });
            if let Some(result) = result {
                return Poll::Ready(result);
            }
            if fcx.is_cancelled() {
                return Poll::Ready(Err(JoinError::Cancelled));
            }
            Poll::Pending
        })
        .await
    }
}

impl Drop for Task {
    fn drop(&mut self) {
        if let Some(seq) = self.seq.take() {
            let removed = self.run.try_state(|state| state.joins.remove(&seq));
            match removed {
                Some(join) => drop(join),
                None => self.run.release(Release::Join(seq)),
            }
        }
    }
}

/// The one value that means "the [region](Cx#regions) was cancelled".
///
/// Every Fictionet function that waits takes a `&Cx` and returns a
/// `Result`. When the region of that `Cx` is cancelled, the wait returns
/// early, and its error says so in one of two ways:
///
/// - Waits that cannot fail any other way return this value:
///   [`Cx::sleep`], [`Cx::sleep_until`], [`Cx::yield_now`],
///   [`Attachments::get`](crate::Attachments::get),
///   [`Attachments::next`](crate::Attachments::next) and
///   [`Ports::next`](crate::stdlib::network::ports::Ports::next).
/// - Waits with an error type of their own return its `Cancelled` variant,
///   which `?` makes from this value and whose
///   [`source`](std::error::Error::source) is this value:
///   [`RecvError::Cancelled`](crate::RecvError::Cancelled),
///   [`ConnError::Cancelled`](crate::stdlib::network::ConnError::Cancelled),
///   [`RaceError::Cancelled`], [`JoinError::Cancelled`],
///   [`HandshakeError::Cancelled`](crate::stdlib::services::tls::HandshakeError::Cancelled)
///   and [`StackError::Cancelled`](crate::stdlib::services::stack::StackError::Cancelled).
///
/// A cancel is never reported as `None`, as `Ok`, or as another error such
/// as a broken connection. A task passes the error up with `?`, and so
/// stops. A task that ends with a cancel has not failed: its region does
/// not keep the error and is not cancelled by it (see [`Cx::spawn`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cancelled;

/// Whether `e` reports a cancel: it is [`Cancelled`], or `Cancelled` is in
/// its chain of [`source`](std::error::Error::source)s, as it is for every
/// error type's `Cancelled` variant.
pub(crate) fn is_cancel(e: &(dyn std::error::Error + 'static)) -> bool {
    std::iter::successors(Some(e), |e| e.source()).any(|e| e.is::<Cancelled>())
}

/// Why [`Cx::race`] ended without its future's output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RaceError {
    /// The deadline passed first.
    Deadline,
    /// The region was cancelled first.
    Cancelled,
}

impl std::fmt::Display for RaceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            RaceError::Deadline => "the deadline passed",
            RaceError::Cancelled => "the race stopped",
        })
    }
}

impl std::error::Error for RaceError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            RaceError::Deadline => None,
            RaceError::Cancelled => Some(&Cancelled),
        }
    }
}

impl From<Cancelled> for RaceError {
    fn from(_: Cancelled) -> Self {
        RaceError::Cancelled
    }
}

impl std::fmt::Display for Cancelled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the region was cancelled")
    }
}

impl std::error::Error for Cancelled {}

impl crate::Entropy for Cx {
    fn fill_random(&self, out: &mut [u8]) {
        Cx::fill_random(self, out);
    }
}

#[cfg(test)]
mod context_lease_tests {
    use super::*;
    use std::task::Wake;

    struct Wakes(AtomicUsize);
    impl Wake for Wakes {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn the_last_borrow_wakes_the_waiting_runner() {
        let owner = ContextLease::new(None);
        let first = owner.clone();
        let second = first.clone();
        let wakes = Arc::new(Wakes(AtomicUsize::new(0)));
        let waker = Waker::from(wakes.clone());
        let mut cx = Context::from_waker(&waker);
        assert!(owner.poll_unborrowed(&mut cx).is_pending());
        drop(first);
        assert_eq!(wakes.0.load(Ordering::Relaxed), 0);
        drop(second);
        assert_eq!(wakes.0.load(Ordering::Relaxed), 1);
        assert!(owner.poll_unborrowed(&mut cx).is_ready());
    }

    #[test]
    fn a_nested_job_keeps_its_parent_context_borrowed() {
        let parent = ContextLease::new(None);
        let child = ContextLease::new(Some(parent.clone()));
        let borrowed = child.clone();
        let mut cx = Context::from_waker(Waker::noop());
        drop(child);
        assert!(parent.poll_unborrowed(&mut cx).is_pending());
        drop(borrowed);
        assert!(parent.poll_unborrowed(&mut cx).is_ready());
    }

    /// A lease is renewed only while nothing else holds it, and then for
    /// its new job alone: borrowed once, it is unborrowed again, and it
    /// keeps its new parent borrowed while it lives, not its old one.
    #[test]
    fn a_renewed_lease_is_its_new_jobs_alone() {
        let old = ContextLease::new(None);
        let new = ContextLease::new(None);
        let mut lease = ContextLease::new(Some(old.clone()));
        let borrowed = lease.clone();
        assert!(!lease.renew(Some(new.clone())), "a borrowed lease");
        drop(borrowed);
        assert!(lease.renew(Some(new.clone())));
        let mut cx = Context::from_waker(Waker::noop());
        assert!(lease.poll_unborrowed(&mut cx).is_ready());
        assert!(
            old.poll_unborrowed(&mut cx).is_ready(),
            "the old parent is free"
        );
        assert!(new.poll_unborrowed(&mut cx).is_pending());
        drop(lease);
        assert!(new.poll_unborrowed(&mut cx).is_ready());
    }
}
