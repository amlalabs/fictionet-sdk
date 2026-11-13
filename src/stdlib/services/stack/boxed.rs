use std::any::Any;
use std::task::{Context, Poll};

use fictionet::Cx;
use fictionet::stdlib::layer::{
    Admit, Audit, ByteStream, CommandOf, Env, EventOf, Layer, Port, Timetable, Top,
};
use fictionet::time::Instant;

use super::Job;

/// A report of a boxed stack.
pub struct BoxReport {
    inner: Box<dyn core::fmt::Debug + Send>,
    bytes: Option<usize>,
}

/// A boxed report is opaque: the audit names it rather than see into it.
impl Audit for BoxReport {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        held.unseen::<Self>();
    }
}

impl core::fmt::Debug for BoxReport {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.inner.fmt(f)
    }
}
/// Why a boxed stack gave up.
pub type BoxError = Box<dyn core::error::Error + Send + Sync>;
/// The result of a boxed stack's work: the allocation its work was in.
pub type BoxDone = Box<dyn Any + Send>;

/// A boxed stack's work: a job erased once, in one allocation, which its
/// result comes back in. Boxing it again allocates nothing.
pub struct BoxWork(Option<Box<dyn ErasedJob>>);

impl BoxWork {
    pub(super) fn new<J: Job + Audit>(boxing: Boxing<J>) -> BoxWork
    where
        J::Done: Send + 'static,
    {
        BoxWork(Some(Box::new(boxing)))
    }
}

/// Boxed work holds what the job in it holds.
impl Audit for BoxWork {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        if let Some(job) = &self.0 {
            job.audit(held);
        }
    }
}

impl Job for BoxWork {
    type Done = BoxDone;

    fn cancelled(&self) -> bool {
        self.0.as_ref().is_some_and(|job| job.cancelled())
    }

    fn poll(&mut self, fcx: Option<&Cx>, cx: &mut Context<'_>) -> Poll<BoxDone> {
        let job = self
            .0
            .as_mut()
            .expect("boxed work is polled until it is done, not after");
        std::task::ready!(job.poll(fcx, cx));
        Poll::Ready(self.0.take().expect("the job that just finished").finish())
    }

    fn erase(self) -> BoxWork {
        self
    }

    fn claim(done: BoxDone) -> Result<BoxDone, BoxDone> {
        Ok(done)
    }
}

/// What [`BoxWork`] needs of a job.
trait ErasedJob: Send + Audit {
    fn cancelled(&self) -> bool;
    /// Moves the work on. Once it is ready, its result waits inside.
    fn poll(&mut self, fcx: Option<&Cx>, cx: &mut Context<'_>) -> Poll<()>;
    /// The result, in this allocation.
    fn finish(self: Box<Self>) -> BoxDone;
}

/// A stack's work, then its result, in one allocation.
pub(super) struct Boxing<J: Job> {
    /// The work, until it is done.
    job: Option<J>,
    /// Its result, until it is claimed.
    pub(super) done: Option<J::Done>,
}

impl<J: Job> Boxing<J> {
    pub(super) fn new(job: J) -> Boxing<J> {
        Boxing {
            job: Some(job),
            done: None,
        }
    }
}

/// The job holds what it holds. Its result waits here only between the
/// poll that made it and the claim right after, within one call of the
/// runner, so no audit between calls finds one.
impl<J: Job + Audit> Audit for Boxing<J> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.job.audit(held);
    }
}

impl<J: Job + Audit> ErasedJob for Boxing<J>
where
    J::Done: Send + 'static,
{
    fn cancelled(&self) -> bool {
        self.job.as_ref().is_some_and(Job::cancelled)
    }

    fn poll(&mut self, fcx: Option<&Cx>, cx: &mut Context<'_>) -> Poll<()> {
        let Some(job) = &mut self.job else {
            return Poll::Ready(());
        };
        let done = std::task::ready!(job.poll(fcx, cx));
        // Released as soon as it is done, as the work's contract asks.
        self.job = None;
        self.done = Some(done);
        Poll::Ready(())
    }

    fn finish(self: Box<Self>) -> BoxDone {
        self
    }
}

/// Any stack between ports `Lo` and `Up` behind one type: for whatever
/// picks a stack at run time from an open set, such as the server that
/// answers a name on a shared TLS port.
///
/// Its reports, work, results and errors are boxed. It keeps the boxed
/// stack's timers in a [`Timetable`] of its own and arms one timer of its
/// own, never later than the earliest; when that fires, every one of the
/// stack's timers that is due goes off, in order. A stack chosen from a
/// closed set needs no box: a [`Side`](fictionet::stdlib::layer::Side) of
/// the choices is a layer.
pub struct Boxed<Lo: Port = ByteStream, Up: Port = Top> {
    inner: Box<dyn Erased<Lo, Up>>,
}

/// A boxed stack holds what the stack in it holds.
impl<Lo: Port, Up: Port> Audit for Boxed<Lo, Up> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.inner.audit(held);
    }
}

impl<Lo: Port, Up: Port> Boxed<Lo, Up> {
    /// `stack`, boxed.
    pub fn new<L>(stack: L) -> Boxed<Lo, Up>
    where
        L: Layer<Lower = Lo, Upper = Up> + Audit + Send + 'static,
        L::Report: core::fmt::Debug + Send + 'static,
        L::Work: Job<Done = L::Done> + Audit,
        L::Done: Send + 'static,
        L::Error: Into<BoxError> + Send + Sync + 'static,
    {
        assert!(
            stack.depth() < fictionet::stdlib::layer::MAX_DEPTH,
            "composition is too deep"
        );
        Boxed {
            inner: Box::new(Kept {
                layer: stack,
                timers: Timetable::new(),
                armed: None,
            }),
        }
    }
}

/// A boxed stack and its timers.
struct Kept<L: Layer> {
    layer: L,
    timers: Timetable<L::Timer>,
    /// When the box's own timer is armed for, as it last armed it. Firing
    /// takes the timer out, and so clears this.
    armed: Option<Instant>,
}

/// The stack holds what it holds; its timers hold no charge.
impl<L: Layer + Audit> Audit for Kept<L> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.layer.audit(held);
    }
}

/// The environment a boxed stack is called with, from the box's.
type BoxEnv<'e> = Env<'e, BoxReport>;

/// What [`Boxed`] needs of a stack, with its types boxed.
trait Erased<Lo: Port, Up: Port>: Send + Audit {
    fn depth(&self) -> usize;
    fn is_terminal(&self) -> bool;
    fn waits_for_memory(&self) -> bool;
    fn on_event(
        &mut self,
        env: &mut BoxEnv<'_>,
        event: EventOf<Lo>,
    ) -> Result<Admit<EventOf<Lo>>, BoxError>;
    fn on_command(
        &mut self,
        env: &mut BoxEnv<'_>,
        command: CommandOf<Up>,
    ) -> Result<Admit<CommandOf<Up>>, BoxError>;
    fn on_timer(&mut self, env: &mut BoxEnv<'_>) -> Result<(), BoxError>;
    fn on_done(&mut self, env: &mut BoxEnv<'_>, done: BoxDone) -> Result<(), BoxError>;
    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError>;
    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>>;
    fn take_event(&mut self) -> Option<EventOf<Up>>;
    fn take_urgent(&mut self) -> Option<EventOf<Up>>;
    fn take_work(&mut self) -> Option<BoxWork>;
}

fn boxed<L: Layer>(report: L::Report) -> BoxReport
where
    L::Report: core::fmt::Debug + Send + 'static,
{
    let bytes =
        L::report_bytes(&report).and_then(|n| n.checked_add(std::mem::size_of::<L::Report>()));
    BoxReport {
        inner: Box::new(report),
        bytes,
    }
}

fn error<E: Into<BoxError>>(e: E) -> BoxError {
    e.into()
}

impl<L: Layer> Kept<L>
where
    L::Report: core::fmt::Debug + Send + 'static,
{
    /// Calls the stack, one level below the box, with its timers in the
    /// box's table, then arms the box's own timer for the earliest of
    /// them.
    fn call<R>(
        &mut self,
        env: &mut BoxEnv<'_>,
        body: impl FnOnce(&mut L, &mut Env<'_, L::Report, L::Timer>) -> R,
    ) -> R {
        let Kept { layer, timers, .. } = self;
        let result = env.scoped_in_table(timers, layer, boxed::<L>, body);
        self.arm(env);
        result
    }

    /// Arms the box's timer for the stack's earliest. The box's timer is
    /// never later than the earliest of the stack's: one of the stack's
    /// that has come and not yet fired has the box's own due by then, so
    /// it is left as it is. The box calls its environment only when the
    /// earliest moves earlier or goes, or after its own timer fired.
    fn arm(&mut self, env: &mut BoxEnv<'_>) {
        let next = self.timers.next();
        if next == self.armed {
            return;
        }
        // An earliest that moved later keeps the box's timer armed for the
        // earlier time: when it fires, nothing of the stack's is due, and
        // the box arms the later time then.
        if let (Some(at), Some(armed)) = (next, self.armed)
            && at > armed
        {
            return;
        }
        match next {
            None => {
                env.disarm(&());
                self.armed = None;
            }
            Some(at) if at > env.now() => {
                let _ = env.arm((), at);
                self.armed = next;
            }
            Some(_) => {}
        }
    }
}

impl<L, Lo: Port, Up: Port> Erased<Lo, Up> for Kept<L>
where
    L: Layer<Lower = Lo, Upper = Up> + Audit + Send,
    L::Report: core::fmt::Debug + Send + 'static,
    L::Work: Job<Done = L::Done> + Audit,
    L::Done: Send + 'static,
    L::Error: Into<BoxError> + Send + Sync + 'static,
{
    fn depth(&self) -> usize {
        Layer::depth(&self.layer)
    }
    fn is_terminal(&self) -> bool {
        Layer::is_terminal(&self.layer)
    }
    fn waits_for_memory(&self) -> bool {
        Layer::waits_for_memory(&self.layer)
    }

    fn on_event(
        &mut self,
        env: &mut BoxEnv<'_>,
        event: EventOf<Lo>,
    ) -> Result<Admit<EventOf<Lo>>, BoxError> {
        self.call(env, |layer, env| layer.on_event(env, event))
            .map_err(error)
    }

    fn on_command(
        &mut self,
        env: &mut BoxEnv<'_>,
        command: CommandOf<Up>,
    ) -> Result<Admit<CommandOf<Up>>, BoxError> {
        self.call(env, |layer, env| layer.on_command(env, command))
            .map_err(error)
    }

    /// Every timer of the stack's that is due goes off, in order. Each
    /// timer the stack arms meanwhile is for a later time, so this ends.
    fn on_timer(&mut self, env: &mut BoxEnv<'_>) -> Result<(), BoxError> {
        // The driver took the box's timer out to fire it.
        self.armed = None;
        while let Some(timer) = self.timers.take_due(env.now()) {
            self.call(env, |layer, env| layer.on_timer(env, timer))
                .map_err(error)?;
        }
        self.arm(env);
        Ok(())
    }

    fn on_done(&mut self, env: &mut BoxEnv<'_>, done: BoxDone) -> Result<(), BoxError> {
        // Only this stack's own work comes back here.
        let Ok(done) = <L::Work as Job>::claim(done) else {
            return Ok(());
        };
        self.call(env, |layer, env| layer.on_done(env, done))
            .map_err(error)
    }

    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError> {
        self.call(env, |layer, env| layer.advance(env))
            .map_err(error)
    }

    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>> {
        self.call(env, |layer, env| layer.take_command(env))
    }

    fn take_event(&mut self) -> Option<EventOf<Up>> {
        Layer::take_event(&mut self.layer)
    }

    fn take_urgent(&mut self) -> Option<EventOf<Up>> {
        Layer::take_urgent(&mut self.layer)
    }

    fn take_work(&mut self) -> Option<BoxWork> {
        Layer::take_work(&mut self.layer).map(Job::erase)
    }
}

impl<J: Job + ?Sized> Job for Box<J> {
    type Done = J::Done;

    fn cancelled(&self) -> bool {
        (**self).cancelled()
    }

    fn poll(&mut self, fcx: Option<&Cx>, cx: &mut Context<'_>) -> Poll<J::Done> {
        (**self).poll(fcx, cx)
    }
}

impl<Lo: Port, Up: Port> Layer for Boxed<Lo, Up> {
    type Lower = Lo;
    type Upper = Up;
    type Report = BoxReport;
    fn report_bytes(report: &BoxReport) -> Option<usize> {
        report.bytes
    }
    /// The box's one timer, armed for the boxed stack's earliest.
    type Timer = ();
    type Work = BoxWork;
    type Done = BoxDone;
    type Error = BoxError;

    fn depth(&self) -> usize {
        1 + self.inner.depth()
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }
    fn waits_for_memory(&self) -> bool {
        self.inner.waits_for_memory()
    }

    fn on_event(
        &mut self,
        env: &mut BoxEnv<'_>,
        event: EventOf<Lo>,
    ) -> Result<Admit<EventOf<Lo>>, BoxError> {
        self.inner.on_event(env, event)
    }

    fn on_command(
        &mut self,
        env: &mut BoxEnv<'_>,
        command: CommandOf<Up>,
    ) -> Result<Admit<CommandOf<Up>>, BoxError> {
        self.inner.on_command(env, command)
    }

    fn on_timer(&mut self, env: &mut BoxEnv<'_>, (): ()) -> Result<(), BoxError> {
        self.inner.on_timer(env)
    }

    fn on_done(&mut self, env: &mut BoxEnv<'_>, done: BoxDone) -> Result<(), BoxError> {
        self.inner.on_done(env, done)
    }

    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError> {
        self.inner.advance(env)
    }

    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>> {
        self.inner.take_command(env)
    }

    fn take_event(&mut self) -> Option<EventOf<Up>> {
        self.inner.take_event()
    }

    fn take_urgent(&mut self) -> Option<EventOf<Up>> {
        self.inner.take_urgent()
    }

    fn take_work(&mut self) -> Option<BoxWork> {
        self.inner.take_work()
    }
}
