use std::collections::VecDeque;
use std::sync::Arc;
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Audit, Budget, ByteStream, Chunk, Driver, EventOf, Held, Layer, StreamCommand,
    StreamEvent,
};
use fictionet::time::Instant;
use fictionet::{Entropy, Seed, SeededEntropy};

/// How many rounds a harness call makes before it calls the stack stuck:
/// a stack that keeps moving with no new input never settles.
const ROUNDS: usize = 1 << 20;

/// Does a stack's work for a [`Harness`]: whatever polls the futures that
/// a layer's [`Work`](Layer::Work) carries, which neither a layer nor the
/// harness ever does.
///
/// [`services::stack::Polling`](fictionet::stdlib::services::stack::Polling)
/// is the one the live runners use, with or without a world.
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
/// Every call that runs the stack is audited ([`Audit`]): what the stack,
/// its driver, the worker and the peer's unread input hold of the stack's
/// budget must account for every byte the budget counts. What the test
/// holds itself, such as a charge that fills the budget, or work it took,
/// is counted when the call begins and must be the same when it ends: the
/// test does not run during a call. So a charge that nothing holds any
/// more, or that sits where the audit cannot reach, fails the call that
/// left it there, with the stack's type and the bytes. A test that keeps
/// what the stack hands out, such as chunks a layer shares with it, names
/// that holder ([`audit_also`](Self::audit_also)).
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
    /// that holds charges of the stack's budget and may come to hold more
    /// during a call, as a layer shares what it receives with the test.
    pub fn audit_also(&mut self, holder: impl Audit + Send + 'static) {
        self.also.push(Box::new(holder));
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

/// What the stack's budget counted when a call began, and what the harness
/// audits held of it then. The difference is what the test holds itself.
#[derive(Clone, Copy)]
struct Before {
    counted: usize,
    held: usize,
}

impl Before {
    /// The bytes counted that nothing the harness audits holds.
    fn outside(&self) -> i128 {
        self.counted as i128 - self.held as i128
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
        let before = self.before();
        if !bytes.is_empty() {
            let chunk = Chunk::unpaid(bytes.to_vec());
            self.input.push_back(StreamEvent::Data(chunk));
        }
        self.settled(before)
    }

    /// The peer will send nothing more.
    #[track_caller]
    pub fn end(&mut self) -> Result<(), L::Error> {
        let before = self.before();
        self.input.push_back(StreamEvent::Ended);
        self.settled(before)
    }

    /// Lets the transport take `bytes` more.
    #[track_caller]
    pub fn allow(&mut self, bytes: usize) -> Result<(), L::Error> {
        let before = self.before();
        if let Some(room) = &mut self.room {
            *room = room.saturating_add(bytes);
        }
        self.settled(before)
    }

    /// From now on the transport takes everything.
    #[track_caller]
    pub fn allow_all(&mut self) -> Result<(), L::Error> {
        let before = self.before();
        self.room = None;
        self.settled(before)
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
        let before = self.before();
        let until = self.driver.now() + d;
        while let Some(at) = self.driver.deadline().filter(|at| *at <= until) {
            self.driver.set_now(at);
            self.settled(before)?;
            if self.driver.deadline() == Some(at) {
                // The stack keeps that timer due; its steps are bounded.
                break;
            }
        }
        self.driver.set_now(until);
        self.settled(before)
    }

    /// Gives the stack the result of work it asked for. The audit counts
    /// from once the stack has the result, which the test held before.
    #[track_caller]
    pub fn complete(&mut self, done: L::Done) -> Result<(), L::Error> {
        self.driver.complete(done)?;
        self.settle()
    }

    /// Runs the stack until nothing more moves, then audits it.
    #[track_caller]
    pub fn settle(&mut self) -> Result<(), L::Error> {
        let before = self.before();
        self.settled(before)
    }

    /// Runs the stack until nothing more moves, then audits it against
    /// where its budget stood `before` the call.
    #[track_caller]
    fn settled(&mut self, before: Before) -> Result<(), L::Error> {
        let result = self.run();
        self.audit(before);
        result
    }

    /// What the stack, its driver, the worker, the peer's unread input and
    /// what the test named hold, and what the stack's budget counts.
    fn held(&mut self) -> Before {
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
        let budget = driver.budget();
        Before {
            counted: budget.used(),
            held: found.of(budget),
        }
    }

    fn before(&mut self) -> Before {
        self.held()
    }

    /// Panics unless every byte the stack's budget counts that the test
    /// did not hold `before` the call is held by what the harness audits.
    #[track_caller]
    fn audit(&mut self, before: Before) {
        let now = self.held();
        let lost = now.outside() - before.outside();
        if lost == 0 {
            return;
        }
        let what = if lost > 0 {
            format!("{lost} bytes leaked in this call")
        } else {
            format!("{} bytes held twice or never charged in this call", -lost)
        };
        let mut message = format!(
            "{}: {what}: its budget counts {} bytes and the stack, its driver, the worker \
             and the unread input hold {}, and the test held {} of the budget's bytes \
             itself when the call began",
            std::any::type_name::<L>(),
            now.counted,
            now.held,
            before.outside(),
        );
        if let Err(unaccounted) = self.found.accounts_for(self.driver.budget())
            && !unaccounted.unseen.is_empty()
        {
            message.push_str(&format!(
                "; the audit cannot see into {}",
                unaccounted.unseen.join(", ")
            ));
        }
        panic!("{message}");
    }

    /// Runs the stack until nothing more moves.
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
            moved |= self.driver.run()?;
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
