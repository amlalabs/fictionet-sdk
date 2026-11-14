use std::collections::VecDeque;
use std::sync::{Arc, Weak};
use std::task::{Context, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Audit, Budget, ByteStream, Chunk, Driver, DriverError, EventOf, Held, Layer,
    StreamCommand, StreamEvent,
};
use fictionet::time::Instant;
use fictionet::{Entropy, RunWork, Seed, SeededEntropy, TaskWorks};

/// How many rounds a harness call makes before it calls the stack stuck:
/// a stack that keeps moving with no new input never settles.
const ROUNDS: usize = 1 << 20;

/// Does a stack's work for a [`Harness`]: whatever steps a layer's
/// [`Work`](Layer::Work), which neither a layer nor the harness ever does.
///
/// [`TaskWorks`] is the one the live runners use: made in a task of a
/// run, such as a [`lab`](fictionet::lab)'s, it steps the work with that
/// task's `Env`, and gives the stack the run's entropy and clock. Work
/// that runs async code, such as a handler's answer, runs it in tasks of
/// the run, so the test lets the run move between calls of the harness,
/// as with [`Cx::idle`](fictionet::Cx::idle).
///
/// A worker holds the work it is doing, and what that work holds of the
/// stack's budget is part of the harness's audit.
pub trait Worker<L: Layer>: Send + Audit {
    /// Takes the stack's new work from `driver`, moves all of it on once,
    /// and gives the stack what finished. Returns whether anything moved.
    fn work(&mut self, driver: &mut Driver<L>) -> Result<bool, L::Error>;

    /// How much work is running.
    fn running(&self) -> usize;

    /// The entropy of the world the work runs in, which the stack then
    /// draws from instead of the harness's seed. `None` keeps the seed.
    fn entropy(&self) -> Option<Arc<dyn Entropy>> {
        None
    }

    /// The time of the world the work runs in, which the harness's clock
    /// then follows. `None` for a clock that moves only when the test
    /// moves it.
    fn now(&self) -> Option<Instant> {
        None
    }
}

/// Steps the stack's work in the run's task that calls the harness. Work
/// not done waits for the next call.
///
/// # Panics
///
/// When the harness runs the stack outside the run's tasks.
impl<L> Worker<L> for TaskWorks<L::Work>
where
    L: Layer,
    L::Work: RunWork<Output = L::Done> + Audit,
{
    fn work(&mut self, driver: &mut Driver<L>) -> Result<bool, L::Error> {
        let took = self.take(|| driver.take_work());
        // The harness has no waker of its own: the task that calls it is
        // readied by the work it waits for.
        let cx = Context::from_waker(Waker::noop());
        let finished = self.step(&cx, |done| driver.complete(done))?;
        Ok(took || finished)
    }

    fn running(&self) -> usize {
        self.len()
    }

    fn entropy(&self) -> Option<Arc<dyn Entropy>> {
        Some(Arc::new(self.cx().clone()))
    }

    fn now(&self) -> Option<Instant> {
        Some(self.cx().now())
    }
}

/// Runs a stack over a byte stream with no runtime, for tests and fuzz
/// targets.
///
/// The harness plays the peer and the transport. It gives the stack the
/// peer's bytes and keeps what the stack refuses until the stack takes it.
/// It takes the stack's output only as fast as the test allows
/// ([`withhold`](Self::withhold), [`allow`](Self::allow),
/// [`allow_all`](Self::allow_all)), taking part of a write when it has room
/// for part, and reports each byte it takes as written. The clock stands
/// still until [`advance`](Self::advance) moves it, and entropy comes from a
/// seeded stream. Every call runs the stack until nothing more moves.
///
/// The stack's work waits for the test ([`work`](Self::work),
/// [`complete`](Self::complete)), unless the harness has a
/// [`Worker`] ([`with_worker`](Self::with_worker)): then the worker does it
/// each time the harness runs the stack.
///
/// Every call that runs the stack is audited ([`Audit`]) when it ends:
/// what the stack, its driver, the worker, the peer's unread input and the
/// holders the test named hold of the stack's budget must equal what the
/// budget counts. A charge that nothing holds any more, or that sits where
/// the audit cannot reach, fails the first call that ends after it was
/// lost, whether the stack lost it in that call, in its constructor or
/// through [`driver`](Self::driver). The failure names the stack's type
/// and the bytes. A test that keeps charges of the stack's budget names
/// them. What it holds itself, such as a charge that fills the budget or
/// work it took and has not answered, it hands to the harness to
/// [`hold`](Self::hold), in a mutex when it cannot be shared between
/// threads. A holder it shares with the stack, such as chunks a layer
/// shares with it, it names with [`audit_also`](Self::audit_also).
///
/// The audit cannot see into a future a handler returns
/// ([`Held::unseen`]). A stack whose handler future keeps part of a
/// request, as a [`Reply::Later`](crate::stdlib::web::httpd::Reply::Later)
/// handler that holds the request does, fails the audit while that future
/// runs. Such a test copies what the future keeps into a holder it names
/// with [`audit_also`](Self::audit_also).
pub struct Harness<L: Layer<Lower = ByteStream>> {
    driver: Driver<L>,
    /// What the peer sent that the stack has not taken.
    input: VecDeque<StreamEvent>,
    /// Bytes the transport took that the stack has not heard about.
    unreported: u64,
    output: Vec<u8>,
    /// Bytes the transport may still take; `None` for any number.
    room: Option<usize>,
    ended: bool,
    reset: bool,
    /// Whether the stack refused input as closed.
    input_closed: bool,
    worker: Option<Box<dyn Worker<L>>>,
    /// What the test keeps that holds charges of the stack's budget.
    also: Vec<Box<dyn Audit + Send>>,
    /// What the last audit found, kept so later audits allocate nothing.
    found: Held,
}

impl<L: Layer<Lower = ByteStream>> Harness<L> {
    /// Runs `layer` at time zero, with entropy from `seed` and no limit on
    /// what it holds.
    pub fn new(seed: Seed, layer: L) -> Harness<L> {
        Harness::with_budget(seed, layer, Budget::unlimited())
    }

    /// The same, charging `budget`.
    pub fn with_budget(seed: Seed, layer: L, budget: Budget) -> Harness<L> {
        let entropy = Arc::new(SeededEntropy::new(seed));
        Harness {
            driver: Driver::new(layer, entropy, budget, Instant::ZERO),
            input: VecDeque::new(),
            unreported: 0,
            output: Vec::new(),
            room: None,
            ended: false,
            reset: false,
            input_closed: false,
            worker: None,
            also: Vec::new(),
            found: Held::new(),
        }
    }

    /// From now on `worker` does the stack's work, each time the harness
    /// runs the stack. A worker in a world gives the stack that world's
    /// entropy and clock: give it before anything runs.
    pub fn with_worker(mut self, worker: impl Worker<L> + 'static) -> Harness<L> {
        if let Some(entropy) = worker.entropy() {
            let now = worker.now().unwrap_or(self.driver.now());
            self.driver.rebind(entropy, now);
        }
        self.worker = Some(Box::new(worker));
        self
    }

    /// Audits `holder` with the stack from now on: something the test keeps
    /// that holds charges of the stack's budget, such as a shared list of
    /// the charges and work it holds, or what a layer shares with it.
    pub fn audit_also(&mut self, holder: impl Audit + Send + 'static) {
        self.also.push(Box::new(holder));
    }

    /// Audits `value` with the stack for as long as the test keeps the
    /// handle this returns: for what the test holds of the stack's budget
    /// itself, such as a charge that fills the budget so that the stack
    /// waits for room. Dropping the last handle drops `value`, and the
    /// audit stops looking for it.
    pub fn hold<T: Audit + Send + Sync + 'static>(&mut self, value: T) -> Arc<T> {
        let value = Arc::new(value);
        self.also.push(Box::new(WhileHeld(Arc::downgrade(&value))));
        value
    }

    /// How much of the stack's work the worker is doing.
    pub fn jobs(&self) -> usize {
        self.worker.as_ref().map_or(0, |worker| worker.running())
    }

    /// From now on the transport takes nothing.
    pub fn withhold(&mut self) {
        self.room = Some(0);
    }

    /// The next piece of work the stack asks for.
    pub fn work(&mut self) -> Option<L::Work> {
        self.driver.take_work()
    }

    /// Every byte the transport took.
    pub fn output(&self) -> &[u8] {
        &self.output
    }

    /// Takes the bytes the transport took so far.
    pub fn take_output(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.output)
    }

    /// Bytes the peer sent that the stack has not taken yet.
    pub fn unread(&self) -> usize {
        self.input
            .iter()
            .map(|event| match event {
                StreamEvent::Data(chunk) => chunk.len(),
                _ => 0,
            })
            .sum()
    }

    /// The bytes the transport may still take, `None` for any number, for
    /// explorations.
    #[cfg(feature = "explore")]
    pub fn room(&self) -> Option<usize> {
        self.room
    }

    /// Whether the stack ended its direction.
    pub fn ended(&self) -> bool {
        self.ended
    }

    /// Whether the stack reset the connection.
    pub fn was_reset(&self) -> bool {
        self.reset
    }

    /// Whether the stack refused the peer's input as closed: it will read
    /// nothing more.
    pub fn input_closed(&self) -> bool {
        self.input_closed
    }

    /// The stack.
    pub fn layer(&self) -> &L {
        self.driver.layer()
    }

    /// The driver, for what the harness does not wrap.
    pub fn driver(&mut self) -> &mut Driver<L> {
        &mut self.driver
    }
}

/// What the test holds through a handle from [`Harness::hold`], audited
/// while the test keeps the handle.
struct WhileHeld<T>(Weak<T>);

impl<T: Audit> Audit for WhileHeld<T> {
    fn audit(&self, held: &mut Held) {
        self.0.upgrade().audit(held);
    }
}

/// The calls that run the stack, each audited when it ends.
impl<L: Layer<Lower = ByteStream> + Audit> Harness<L>
where
    EventOf<L::Upper>: Audit,
    L::Report: Audit,
{
    /// The peer sends `bytes`.
    #[track_caller]
    pub fn push(&mut self, bytes: &[u8]) -> Result<(), L::Error> {
        if !bytes.is_empty() {
            let chunk = Chunk::unpaid(bytes.to_vec());
            self.input.push_back(StreamEvent::Data(chunk));
        }
        self.settle()
    }

    /// The peer will send nothing more.
    #[track_caller]
    pub fn end(&mut self) -> Result<(), L::Error> {
        self.input.push_back(StreamEvent::Ended);
        self.settle()
    }

    /// Lets the transport take `bytes` more.
    #[track_caller]
    pub fn allow(&mut self, bytes: usize) -> Result<(), L::Error> {
        if let Some(room) = &mut self.room {
            *room = room.saturating_add(bytes);
        }
        self.settle()
    }

    /// From now on the transport takes everything.
    #[track_caller]
    pub fn allow_all(&mut self) -> Result<(), L::Error> {
        self.room = None;
        self.settle()
    }

    /// Moves the clock by `d`. Timers that come due go off in order, each
    /// at its own time.
    #[track_caller]
    pub fn advance(&mut self, d: Duration) -> Result<(), L::Error> {
        assert!(
            self.worker
                .as_ref()
                .and_then(|worker| worker.now())
                .is_none(),
            "the world moves the clock of a harness in a world"
        );
        let until = self.driver.now() + d;
        // Every timer is armed for a time later than its call's, so each
        // round moves the clock on.
        while let Some(at) = self.driver.deadline().filter(|at| *at <= until) {
            self.driver.set_now(at);
            self.settle()?;
        }
        self.driver.set_now(until);
        self.settle()
    }

    /// Gives the stack the result of work it asked for.
    #[track_caller]
    pub fn complete(&mut self, done: L::Done) -> Result<(), L::Error> {
        let result = self.driver.complete(done).and_then(|()| self.run());
        self.audit();
        result
    }

    /// Runs the stack until nothing more moves, then audits it.
    #[track_caller]
    pub fn settle(&mut self) -> Result<(), L::Error> {
        let result = self.run();
        self.audit();
        result
    }

    /// Panics unless what the stack, its driver, the worker, the peer's
    /// unread input and the holders the test named hold of the stack's
    /// budget is exactly what the budget counts.
    #[track_caller]
    fn audit(&mut self) {
        let Harness {
            driver,
            input,
            worker,
            also,
            found,
            ..
        } = self;
        found.clear();
        driver.audit(found);
        input.audit(found);
        worker.audit(found);
        also.audit(found);
        if let Err(unaccounted) = found.accounts_for(driver.budget()) {
            panic!(
                "{}: {unaccounted}. The audit visited the stack, its driver, the worker, the \
                 unread input and what the test named with audit_also",
                std::any::type_name::<L>(),
            );
        }
    }

    /// Runs the stack until nothing more moves.
    ///
    /// Panics if a layer arms a timer for a time not later than now
    /// ([`DriverError::Timer`]) or reports a change with nothing moved
    /// ([`DriverError::Unmoved`]): that is a fault in the layer under test,
    /// not something its peer did.
    fn run(&mut self) -> Result<(), L::Error> {
        if let Some(now) = self.worker.as_ref().and_then(|worker| worker.now()) {
            self.driver.set_now(now);
        }
        for _ in 0..ROUNDS {
            let mut moved = false;
            if self.unreported > 0 {
                match self.driver.deliver(StreamEvent::Written(self.unreported))? {
                    Admit::Blocked(_) => {}
                    _ => {
                        self.unreported = 0;
                        moved = true;
                    }
                }
            }
            if let Some(worker) = &mut self.worker {
                moved |= worker.work(&mut self.driver)?;
            }
            while let Some(event) = self.input.pop_front() {
                match self.driver.deliver(event)? {
                    Admit::Taken => moved = true,
                    Admit::Closed(_) => {
                        self.input_closed = true;
                        moved = true;
                    }
                    Admit::Partial(rest) => {
                        self.input.push_front(rest);
                        moved = true;
                        break;
                    }
                    Admit::Blocked(event) => {
                        self.input.push_front(event);
                        break;
                    }
                }
            }
            moved |= match self.driver.run() {
                Ok(moved) => moved,
                Err(DriverError::Layer(e)) => return Err(e),
                Err(DriverError::Timer { layer, refused }) => {
                    panic!("{layer} armed {refused}")
                }
                Err(DriverError::Unmoved { layer }) => {
                    panic!("{layer} reported a change with nothing moved")
                }
            };
            let Harness {
                driver,
                unreported,
                output,
                room,
                ended,
                reset,
                ..
            } = self;
            moved |= driver.send_below(|command| match command {
                _ if *ended || *reset => Admit::Closed(command),
                StreamCommand::Write(mut chunk) => {
                    let n = chunk.len().min(room.unwrap_or(usize::MAX));
                    if n == 0 && !chunk.is_empty() {
                        return Admit::Blocked(StreamCommand::Write(chunk));
                    }
                    output.extend_from_slice(&chunk[..n]);
                    chunk.advance(n);
                    *unreported += n as u64;
                    if let Some(room) = room {
                        *room -= n;
                    }
                    if chunk.is_empty() {
                        Admit::Taken
                    } else {
                        Admit::Partial(StreamCommand::Write(chunk))
                    }
                }
                StreamCommand::End => {
                    *ended = true;
                    Admit::Taken
                }
                StreamCommand::Reset => {
                    *reset = true;
                    Admit::Taken
                }
            });
            if !moved {
                return Ok(());
            }
        }
        panic!("the stack kept moving with no new input");
    }
}
