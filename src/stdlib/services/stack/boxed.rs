use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::Arc;
use std::task::{Poll, ready};

use fictionet::stdlib::layer::{
    Admit, Armed, Audit, ByteStream, CommandOf, Env, EventOf, Layer, LayerWork, Port, Timetable,
    Top,
};
use fictionet::sync::Mutex;
use fictionet::world::{Env as WorldEnv, Step};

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

/// The results of a boxed stack's work, in the order the work finished,
/// until the box hands them to the stack. Each piece of the stack's work
/// goes out with a handle on it, so a result reaches the stack it came
/// from with its own type.
pub struct BoxResults<D>(Arc<Mutex<VecDeque<D>>>);

impl<D: Audit> Audit for BoxResults<D> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        if held.first(Arc::as_ptr(&self.0)) {
            self.0.lock().audit(held);
        }
    }
}

impl<D> BoxResults<D> {
    fn new() -> BoxResults<D> {
        BoxResults(Arc::new(Mutex::new(VecDeque::new())))
    }

    fn handle(&self) -> BoxResults<D> {
        BoxResults(self.0.clone())
    }

    fn next(&self) -> Option<D> {
        self.0.lock().pop_front()
    }
}

/// A boxed stack's work in the world of state `S` and procs `P`: the
/// stack's own work behind one type. When it is done, its result waits
/// for the stack it came from, and the work gives the runner `()`, which
/// the runner hands the box ([`Layer::on_done`]).
///
/// It does not fork: a fork of the work would still hand its result to
/// the stack it was forked from.
pub struct ErasedWork<S, P>(Box<dyn Erasing<S, P>>);

/// What [`ErasedWork`] needs of the work in it.
trait Erasing<S, P>: Send + Audit {
    /// Moves the work on. Once it is done, its result waits for its stack.
    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()>;
    fn cancel(self: Box<Self>, env: &mut WorldEnv<'_, S, P>);
    fn ended(&self) -> bool;
}

/// A stack's work, and where its result goes.
struct Erasure<W, D> {
    work: W,
    results: BoxResults<D>,
}

/// Work and its shared result queue stay visible from either owner.
impl<W: Audit, D: Audit> Audit for Erasure<W, D> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.work.audit(held);
        self.results.audit(held);
    }
}

impl<S, P, W> Erasing<S, P> for Erasure<W, W::Output>
where
    W: LayerWork<S, P> + Audit + Send,
    W::Output: Audit + Send,
{
    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        let done = ready!(self.work.step(env));
        self.results.0.lock().push_back(done);
        Poll::Ready(())
    }

    fn cancel(self: Box<Self>, env: &mut WorldEnv<'_, S, P>) {
        self.work.cancel(env);
    }

    fn ended(&self) -> bool {
        self.work.ended()
    }
}

impl<S, P> Step<S, P> for ErasedWork<S, P> {
    type Output = ();

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        self.0.step(env)
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.0.cancel(env);
    }
}

impl<S, P> LayerWork<S, P> for ErasedWork<S, P> {
    fn ended(&self) -> bool {
        self.0.ended()
    }
}

/// Boxed work holds what the work in it holds.
impl<S, P> Audit for ErasedWork<S, P> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.0.audit(held);
    }
}

/// How the work of stack `L` goes into a box whose work is this:
/// [`ErasedWork`] for a box that takes stacks with work, or
/// [`Infallible`] for a box that takes only stacks with none.
pub trait Erases<L: Layer>: Sized {
    /// The stack's work, as the box's, its result to go to `results`.
    fn erase(work: L::Work, results: &BoxResults<L::Done>) -> Self;
}

impl<L, S, P> Erases<L> for ErasedWork<S, P>
where
    L: Layer,
    L::Work: LayerWork<S, P, Output = L::Done> + Audit + Send + 'static,
    L::Done: Audit + Send + 'static,
    S: 'static,
    P: 'static,
{
    fn erase(work: L::Work, results: &BoxResults<L::Done>) -> ErasedWork<S, P> {
        ErasedWork(Box::new(Erasure {
            work,
            results: results.handle(),
        }))
    }
}

impl<L: Layer<Work = Infallible>> Erases<L> for Infallible {
    fn erase(work: Infallible, _: &BoxResults<L::Done>) -> Infallible {
        work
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
///
/// `W` is what its work is: [`ErasedWork`] in the world the box runs in
/// ([`RunBoxedWork`](fictionet::RunBoxedWork) in a run), whose results go
/// back to the stack they came from, typed, through a queue the box
/// keeps, so the box hears `()` when work is done. A box whose `W` is
/// [`Infallible`] takes only stacks that ask the world for no work, and
/// asks for none itself, so it runs where no work can be stepped, such as a
/// TCP connection's own proc.
pub struct Boxed<Lo: Port = ByteStream, Up: Port = Top, W = Infallible> {
    inner: Box<dyn Erased<Lo, Up, W>>,
}

/// A boxed stack holds what the stack in it holds.
impl<Lo: Port, Up: Port, W> Audit for Boxed<Lo, Up, W> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.inner.audit(held);
    }
}

impl<Lo: Port, Up: Port, W> Boxed<Lo, Up, W> {
    /// `stack`, boxed.
    pub fn new<L>(stack: L) -> Boxed<Lo, Up, W>
    where
        L: Layer<Lower = Lo, Upper = Up> + Audit + Send + 'static,
        L::Report: core::fmt::Debug + Send + 'static,
        L::Done: Audit + Send + 'static,
        W: Erases<L>,
        L::Error: Into<BoxError> + Send + Sync + 'static,
    {
        assert!(
            stack.depth() < fictionet::stdlib::layer::MAX_DEPTH,
            "composition is too deep"
        );
        Boxed {
            inner: Box::new(Kept::new(stack)),
        }
    }
}

/// A boxed stack and its timers.
pub(crate) struct Kept<L: Layer> {
    layer: L,
    timers: Timetable<L::Timer>,
    /// The box's own timer.
    armed: Armed,
    /// Where the stack's work leaves its results: made when the stack
    /// first hands out work.
    results: Option<BoxResults<L::Done>>,
}

impl<L: Layer> Kept<L> {
    pub(crate) fn new(layer: L) -> Self {
        Self {
            layer,
            timers: Timetable::new(),
            armed: Armed::default(),
            results: None,
        }
    }
    pub(crate) fn layer(&self) -> &L {
        &self.layer
    }
    pub(crate) fn layer_mut(&mut self) -> &mut L {
        &mut self.layer
    }
}

/// The stack holds what it holds; its timers hold no charge.
impl<L: Layer + Audit> Audit for Kept<L>
where
    L::Done: Audit,
{
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.layer.audit(held);
        self.results.audit(held);
    }
}

/// The environment a boxed stack is called with, from the box's.
type BoxEnv<'e> = Env<'e, BoxReport>;

/// What [`Boxed`] needs of a stack, with its types boxed.
pub(crate) trait Erased<Lo: Port, Up: Port, W>: Send + Audit {
    fn depth(&self) -> usize;
    fn is_terminal(&self) -> bool;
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
    /// The stack hears the results its work left, in the order the work
    /// finished. Pieces of work that finish in one call of the runner each
    /// hand the box `()`: the first `on_done` hears all of them, in finish
    /// order, and the calls after it find none.
    fn on_done(&mut self, env: &mut BoxEnv<'_>) -> Result<(), BoxError>;
    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError>;
    fn cancel(&mut self, env: &mut BoxEnv<'_>);
    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>>;
    fn take_event(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>>;
    fn take_urgent(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>>;
    fn take_work(&mut self, env: &mut BoxEnv<'_>) -> Option<W>;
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

    /// Arms the box's timer for the stack's earliest. The box's timer has
    /// only to fire no later than the earliest ([`Armed`]): an earliest
    /// that moved later keeps it, and it fires, finds nothing of the
    /// stack's due, and arms the later time. One of the stack's that has
    /// come and not yet fired has the box's own due by then, so it is left
    /// as it is. A stack with no timers has the box's disarmed.
    fn arm(&mut self, env: &mut BoxEnv<'_>) {
        match self.timers.next() {
            None => self.armed.disarm(env, &()),
            Some(at) if at > env.now() => {
                let _ = self.armed.by(env, (), at);
            }
            Some(_) => {}
        }
    }
}

impl<L, Lo: Port, Up: Port, W: Erases<L>> Erased<Lo, Up, W> for Kept<L>
where
    L: Layer<Lower = Lo, Upper = Up> + Audit + Send,
    L::Report: core::fmt::Debug + Send + 'static,
    L::Done: Audit + Send,
    L::Error: Into<BoxError> + Send + Sync + 'static,
{
    fn depth(&self) -> usize {
        Layer::depth(&self.layer)
    }
    fn is_terminal(&self) -> bool {
        Layer::is_terminal(&self.layer)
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
        self.armed.fired();
        while let Some(timer) = self.timers.take_due(env.now()) {
            self.call(env, |layer, env| layer.on_timer(env, timer))
                .map_err(error)?;
        }
        self.arm(env);
        Ok(())
    }

    fn on_done(&mut self, env: &mut BoxEnv<'_>) -> Result<(), BoxError> {
        while let Some(done) = self.results.as_ref().and_then(BoxResults::next) {
            self.call(env, |layer, env| layer.on_done(env, done))
                .map_err(error)?;
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError> {
        self.call(env, |layer, env| layer.advance(env))
            .map_err(error)
    }

    fn cancel(&mut self, env: &mut BoxEnv<'_>) {
        self.call(env, |layer, env| layer.cancel(env));
        self.results = None;
        self.timers.clear();
        self.armed.disarm(env, &());
    }

    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>> {
        self.call(env, |layer, env| layer.take_command(env))
    }

    fn take_event(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>> {
        self.call(env, |layer, env| layer.take_event(env))
    }

    fn take_urgent(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>> {
        self.call(env, |layer, env| layer.take_urgent(env))
    }

    fn take_work(&mut self, env: &mut BoxEnv<'_>) -> Option<W> {
        let work = self.call(env, |layer, env| layer.take_work(env))?;
        let results = self.results.get_or_insert_with(BoxResults::new);
        Some(W::erase(work, results))
    }
}

impl<Lo: Port, Up: Port, W> Layer for Boxed<Lo, Up, W> {
    type Lower = Lo;
    type Upper = Up;
    type Report = BoxReport;
    fn report_bytes(report: &BoxReport) -> Option<usize> {
        report.bytes
    }
    /// The box's one timer, armed for the boxed stack's earliest.
    type Timer = ();
    type Work = W;
    /// The box's work leaves its results with the stack.
    type Done = ();
    type Error = BoxError;

    fn depth(&self) -> usize {
        1 + self.inner.depth()
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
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

    fn on_done(&mut self, env: &mut BoxEnv<'_>, (): ()) -> Result<(), BoxError> {
        self.inner.on_done(env)
    }

    fn advance(&mut self, env: &mut BoxEnv<'_>) -> Result<bool, BoxError> {
        self.inner.advance(env)
    }

    fn cancel(&mut self, env: &mut BoxEnv<'_>) {
        self.inner.cancel(env);
    }

    fn take_command(&mut self, env: &mut BoxEnv<'_>) -> Option<CommandOf<Lo>> {
        self.inner.take_command(env)
    }

    fn take_event(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>> {
        self.inner.take_event(env)
    }

    fn take_urgent(&mut self, env: &mut BoxEnv<'_>) -> Option<EventOf<Up>> {
        self.inner.take_urgent(env)
    }

    fn take_work(&mut self, env: &mut BoxEnv<'_>) -> Option<W> {
        self.inner.take_work(env)
    }
}
