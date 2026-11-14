//! Work owned by a proc whose lifetime follows its movable handle.

use std::sync::{Arc, Weak};
use std::task::{Poll, Waker};

use super::{AsyncState, JobRegion, KeptAsk, RunOwn, RunPickStep, RunProc, Waking};
use crate::stdlib::layer::{Audit, Held, LayerWork, Works};
use crate::sync::Mutex;
use crate::world::{Env, ProcId, Step};

/// A world that places movable work in a proc of its own.
/// Results return to the caller and must not contain core capabilities
/// owned by the worker. Work returning those stays in a local [`Works`].
pub trait Keeping<P>: Waking + Sized {
    /// Makes the owner of a new work table.
    fn keep_works<W>(env: &mut Env<'_, Self, P>) -> KeptWorks<W>
    where
        W: LayerWork<Self, P> + Send + 'static;

    /// Enters the work's owner, retaining the job region it started in.
    fn enter_works<R>(
        env: &mut Env<'_, Self, P>,
        owner: ProcId,
        _region: Option<&JobRegion>,
        call: impl FnOnce(&mut Env<'_, Self, P>) -> R,
    ) -> Option<R> {
        env.enter(owner, call)
    }
}

struct Shared<W> {
    works: Works<W>,
    caller: Option<Waker>,
    closed: bool,
}

/// A movable handle whose work always runs under its owner's environment.
/// New places are reserved before work leaves its layer. Dropping the
/// handle cancels immediately when the run lends an environment, or wakes
/// the owner to cancel on its next step.
pub struct KeptWorks<W> {
    shared: Weak<Mutex<Shared<W>>>,
    owner: Option<ProcId>,
    region: Option<JobRegion>,
    release: Option<Box<dyn FnOnce() + Send>>,
    waiting: Option<(ProcId, KeptAsk)>,
}

impl<W> Default for KeptWorks<W> {
    fn default() -> Self {
        Self {
            shared: Weak::new(),
            owner: None,
            region: None,
            release: None,
            waiting: None,
        }
    }
}

impl<W> KeptWorks<W> {
    /// Binds a new handle to the proc that owns its work. `release` must
    /// arrange a step of that proc when the handle is dropped; it may
    /// also enter the owner to cancel work synchronously.
    pub fn attach(&mut self, owner: ProcId, release: impl FnOnce() + Send + 'static) {
        assert!(self.owner.is_none(), "a work handle is attached once");
        self.owner = Some(owner);
        self.release = Some(Box::new(release));
    }
    /// The work that has not completed.
    pub fn len(&self) -> usize {
        self.shared
            .upgrade()
            .map_or(0, |shared| shared.lock().works.len())
    }
    /// Whether no work remains.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Whether its owner lives, or no owner was needed yet.
    pub fn is_live(&self) -> bool {
        self.owner.is_none() || self.shared.strong_count() != 0
    }

    fn wait<S: Waking, P>(&mut self, env: &mut Env<'_, S, P>, shared: &mut Shared<W>) {
        if self.owner == Some(env.id()) {
            return;
        }
        if self
            .waiting
            .as_ref()
            .is_some_and(|(owner, _)| *owner != env.id())
        {
            self.waiting = None;
        }
        let (_, ask) = self.waiting.get_or_insert_with(|| {
            let ask = env.ask();
            (env.id(), env.state().keep_ask(ask))
        });
        let _ = env.ask_again(ask.id());
        shared.caller = Some(env.state().answering(ask.id()));
    }

    /// Ensures the resource owner exists and registers its current caller.
    pub fn owner<S: Keeping<P>, P>(&mut self, env: &mut Env<'_, S, P>) -> Option<ProcId>
    where
        W: LayerWork<S, P> + Send + 'static,
    {
        if self.owner.is_none() {
            *self = S::keep_works(env);
        }
        let shared = self.shared.upgrade()?;
        self.wait(env, &mut shared.lock());
        self.owner
    }

    pub(crate) fn region(&self) -> Option<JobRegion> {
        self.region.clone()
    }

    /// Runs a resource transition under this handle's durable owner.
    /// The same owner holds its layer and work across moves between tasks.
    pub fn enter<S: Keeping<P>, P, R>(
        &mut self,
        env: &mut Env<'_, S, P>,
        call: impl FnOnce(&mut Env<'_, S, P>) -> R,
    ) -> Option<R>
    where
        W: LayerWork<S, P> + Send + 'static,
    {
        let owner = self.owner(env)?;
        S::enter_works(env, owner, self.region.as_ref(), call)
    }

    /// Runs a complete resource turn, declaring work and layer waits together.
    pub fn turn<S: Keeping<P>, P, R>(
        &mut self,
        env: &mut Env<'_, S, P>,
        call: impl FnOnce(&mut Env<'_, S, P>, &mut Works<W>) -> R,
    ) -> Option<R>
    where
        W: LayerWork<S, P> + Send + 'static,
    {
        let owner = self.owner(env)?;
        let shared = self.shared.upgrade()?;
        S::enter_works(env, owner, self.region.as_ref(), |env| {
            call(env, &mut shared.lock().works)
        })
    }

    pub(crate) fn enter_existing<S, P, R>(
        &self,
        env: &mut Env<'_, S, P>,
        call: impl FnOnce(&mut Env<'_, S, P>) -> R,
    ) -> Option<R> {
        env.enter(self.owner?, call)
    }

    /// Reserves places under the work's owner before taking new work.
    /// Call this before [`step`](Self::step) in a turn: admission enters
    /// the owner too, and stepping declares what the owner waits for.
    pub fn take<S: Keeping<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        next: impl FnMut(&mut Env<'_, S, P>) -> Option<W>,
    ) -> bool
    where
        W: LayerWork<S, P> + Send + 'static,
    {
        if self.owner.is_none() {
            *self = S::keep_works(env);
        }
        let Some(shared) = self.shared.upgrade() else {
            return false;
        };
        let mut shared = shared.lock();
        self.wait(env, &mut shared);
        S::enter_works(env, self.owner.unwrap(), self.region.as_ref(), |env| {
            shared.works.take(env, next)
        })
        .unwrap_or(false)
    }

    /// Steps work and delivers each result under the same durable owner.
    pub fn step<S: Keeping<P>, P, E>(
        &mut self,
        env: &mut Env<'_, S, P>,
        mut done: impl FnMut(&mut Env<'_, S, P>, W::Output) -> Result<(), E>,
    ) -> Result<bool, E>
    where
        W: LayerWork<S, P>,
    {
        let Some(shared) = self.shared.upgrade() else {
            return Ok(false);
        };
        self.wait(env, &mut shared.lock());
        S::enter_works(env, self.owner.unwrap(), self.region.as_ref(), |env| {
            let mut output = None;
            let progressed = match shared.lock().works.step(env, |_, result| {
                output = Some(result);
                Err::<(), _>(())
            }) {
                Ok(progressed) => progressed,
                Err(()) => true,
            };
            if let Some(output) = output {
                done(env, output)?;
            }
            Ok(progressed)
        })
        .unwrap_or(Ok(false))
    }

    /// Cancels all work under its owner's environment.
    pub fn cancel<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        W: LayerWork<S, P>,
    {
        if let (Some(owner), Some(shared)) = (self.owner, self.shared.upgrade()) {
            let mut shared = shared.lock();
            shared.closed = true;
            env.enter(owner, |env| shared.works.cancel(env));
            env.ring(owner);
        }
        self.release = None;
        *self = Self::default();
    }
}

impl<W> Drop for KeptWorks<W> {
    fn drop(&mut self) {
        if let Some(shared) = self.shared.upgrade() {
            shared.lock().closed = true;
        }
        if let Some(release) = self.release.take() {
            release();
        }
    }
}
impl<W: Audit> Audit for KeptWorks<W> {
    fn audit(&self, held: &mut Held) {
        if let Some(shared) = self.shared.upgrade()
            && held.first(Arc::as_ptr(&shared))
        {
            shared.lock().works.audit(held);
        }
    }
}

/// The work's owner. Its wakes notify whichever proc currently holds it.
pub struct WorkProc<W> {
    shared: Arc<Mutex<Shared<W>>>,
}

impl<W: Audit> Audit for WorkProc<W> {
    fn audit(&self, held: &mut Held) {
        if held.first(Arc::as_ptr(&self.shared)) {
            self.shared.lock().works.audit(held);
        }
    }
}

impl<W> WorkProc<W> {
    /// Makes an empty owner and its handle. Spawn the owner independently
    /// of its caller, then bind the handle with [`KeptWorks::attach`].
    pub fn new() -> (Self, KeptWorks<W>) {
        let shared = Arc::new(Mutex::new(Shared {
            works: Works::new(),
            caller: None,
            closed: false,
        }));
        let handle = KeptWorks {
            shared: Arc::downgrade(&shared),
            owner: None,
            region: None,
            release: None,
            waiting: None,
        };
        (Self { shared }, handle)
    }
}

impl<S: Waking, P, W: LayerWork<S, P>> Step<S, P> for WorkProc<W> {
    type Output = ();
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let mut shared = self.shared.lock();
        if shared.closed {
            shared.works.cancel(env);
            return Poll::Ready(());
        }
        if let Some(caller) = shared.caller.take() {
            caller.wake();
        }
        Poll::Pending
    }
    fn cancel(self, env: &mut Env<'_, S, P>) {
        let mut shared = self.shared.lock();
        shared.works.cancel(env);
        if let Some(caller) = shared.caller.take() {
            caller.wake();
        }
    }
}

impl Keeping<RunProc> for AsyncState {
    fn keep_works<W>(env: &mut Env<'_, Self, RunProc>) -> KeptWorks<W>
    where
        W: LayerWork<Self, RunProc> + Send + 'static,
    {
        let region = JobRegion::current(env.state()).expect("the stack runs in a region");
        let (worker, mut handle) = WorkProc::new();
        let owner = env.spawn_free(RunOwn::Work(RunPickStep::new(worker)));
        let run = env.state().run.clone();
        let released = handle.shared.clone();
        let parent = region.clone();
        let release = move || {
            let Some(run) = run.upgrade() else { return };
            let Some(shared) = released.upgrade() else {
                return;
            };
            run.lend.borrow(|env| {
                Self::enter_works(env, owner, Some(&parent), |env| {
                    shared.lock().works.cancel(env)
                });
                env.ring(owner);
            });
            run.release(super::Release::Proc(owner));
        };
        handle.attach(owner, release);
        handle.region = Some(region);
        handle
    }

    fn enter_works<R>(
        env: &mut Env<'_, Self, RunProc>,
        owner: ProcId,
        region: Option<&JobRegion>,
        call: impl FnOnce(&mut Env<'_, Self, RunProc>) -> R,
    ) -> Option<R> {
        env.enter(owner, |env| super::in_job_region(env, region, call))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::world::{AskId, Charge};
    use crate::{Seed, block_on, lab};

    #[derive(Default)]
    struct Signal {
        started: bool,
        ready: bool,
        cancelled: usize,
        waker: Option<Waker>,
    }

    impl fictionet_buf::Audit for Signal {
        fn audit(&self, held: &mut fictionet_buf::Held) {
            if self.waker.is_some() {
                held.unseen::<Waker>();
            }
        }
    }

    #[derive(fictionet_buf::Audit)]
    struct Waiting {
        // Core reservations are accounted by the world itself.
        #[audit(skip)]
        charge: Option<Charge>,
        ask: Option<AskId>,
        signal: Arc<Mutex<Signal>>,
    }

    impl Step<AsyncState, RunProc> for Waiting {
        type Output = u64;
        fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<u64> {
            if self.charge.is_none() {
                self.charge = Some(env.charge(512).expect("the work fits"));
                self.signal.lock().started = true;
            }
            if self.signal.lock().ready {
                env.release(self.charge.take().unwrap());
                if let Some(ask) = self.ask.take() {
                    env.forget(ask);
                }
                return Poll::Ready(17);
            }
            let ask = *self.ask.get_or_insert_with(|| env.ask());
            let _ = env.ask_again(ask);
            self.signal.lock().waker = Some(env.state().answering(ask));
            Poll::Pending
        }
        fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
            if let Some(charge) = self.charge {
                env.release(charge);
            }
            if let Some(ask) = self.ask {
                env.forget(ask);
            }
            self.signal.lock().cancelled += 1;
        }
    }
    impl LayerWork<AsyncState, RunProc> for Waiting {}

    struct Submit {
        work: Option<Waiting>,
        handle: Option<KeptWorks<Waiting>>,
    }
    impl Submit {
        fn new(signal: Arc<Mutex<Signal>>) -> Self {
            Self {
                work: Some(Waiting {
                    charge: None,
                    ask: None,
                    signal,
                }),
                handle: Some(KeptWorks::default()),
            }
        }
    }
    impl Step<AsyncState, RunProc> for Submit {
        type Output = KeptWorks<Waiting>;
        fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
            if self.handle.as_mut().unwrap().take(env, || self.work.take()) {
                self.handle
                    .as_mut()
                    .unwrap()
                    .step(env, |_, _| -> Result<(), std::convert::Infallible> {
                        panic!("the work waits for its signal")
                    })
                    .unwrap();
                Poll::Ready(self.handle.take().unwrap())
            } else {
                Poll::Pending
            }
        }
    }

    struct Receive(KeptWorks<Waiting>);
    impl Step<AsyncState, RunProc> for Receive {
        type Output = u64;
        fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<u64> {
            let mut output = None;
            self.0
                .step(env, |_, value| {
                    output = Some(value);
                    Ok::<_, std::convert::Infallible>(())
                })
                .unwrap();
            output.map_or(Poll::Pending, Poll::Ready)
        }
    }

    #[test]
    fn dropping_work_cancels_it_while_its_caller_keeps_running() {
        block_on(lab(Seed::from_u64(91), |fcx| async move {
            for _ in 0..8 {
                let signal = Arc::new(Mutex::new(Signal::default()));
                let handle = fcx.run(Submit::new(signal.clone())).await;
                assert!(signal.lock().started);
                drop(handle);
                assert_eq!(signal.lock().cancelled, 1);
            }
            Ok(())
        }))
        .unwrap();
    }

    #[test]
    fn pending_work_survives_its_creator_and_finishes_in_another_task() {
        block_on(lab(Seed::from_u64(92), |fcx| async move {
            let slot = Arc::new(Mutex::new(None));
            let delivered = slot.clone();
            let signal = Arc::new(Mutex::new(Signal::default()));
            let started = signal.clone();
            let creator = fcx.spawn(move |cx| async move {
                *delivered.lock() = Some(cx.run(Submit::new(started)).await);
                Ok(())
            });
            creator.join(&fcx).await?;
            let handle = slot.lock().take().unwrap();
            assert!(handle.is_live());
            assert!(signal.lock().started);
            let waker = {
                let mut signal = signal.lock();
                signal.ready = true;
                signal.waker.take().unwrap()
            };
            waker.wake();
            assert_eq!(fcx.run(Receive(handle)).await, 17);
            assert_eq!(signal.lock().cancelled, 0);
            Ok(())
        }))
        .unwrap();
    }
}
