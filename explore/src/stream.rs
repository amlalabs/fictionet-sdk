//! The real stream runner, [`stack::stream`], over a connection that may
//! refuse, split, close and reset, with an echo stack on top.
//!
//! A lab runs the runner in a region of its own, beside a peer task that
//! stands for everything outside: whenever every task waits, the explorer
//! chooses what happens next. The peer may send its bytes one at a time or
//! together, end its direction, read some of what waits to be written or
//! nothing, or reset the connection. The stack may end its direction
//! early, reset the connection, refuse input for a while on a timer of its
//! own, ask for more memory than the budget's whole limit, or have a child
//! wait for memory on a view of its own. Other connections may fill the
//! budget, before the runner starts or later, and give it back. The run's
//! region may be cancelled. Or a millisecond passes, or nothing happens
//! until the next deadline.
//!
//! The stack ([`Echo`]) is the shape of `Chain<Framed, PlcServer>`: it
//! takes one byte at a time, gives it back when it runs, and ends its
//! direction once it heard the end of its input. Its timer, its reset,
//! its early end and its memory are the moves above.
//!
//! These properties are checked on every state ([`Property`]):
//!
//! - **ReadOnlyWhenTaken.** The connection is read only while the stack has
//!   taken or refused every byte read before, and its input is not over.
//! - **InputKept.** The stack takes the bytes read in order, each once,
//!   and when every task waits, the runner holds bytes only that the stack
//!   refused.
//! - **WrittenOnce.** Each byte the connection took is reported to the
//!   stack once, and by the time every task waits, it has been.
//! - **EndAfterWrites.** The connection is shut only after it took every
//!   byte the stack wrote.
//! - **IdleNeedsQuiet.** The idle limit ends the stack's input only after
//!   no byte moved either way for the whole limit while the runner waited
//!   with nothing to write, nothing held, and no wait for memory by the
//!   runner, the stack or its child.
//! - **StallNeedsNoProgress.** The write limit gives up only after the
//!   connection took nothing of the held output for the whole limit.
//! - **ResetHeardOnBreak.** A run that ends because the connection broke
//!   offers the stack a reset once; a run that ends any other way offers
//!   none.
//! - **EndsAreEarned.** A finished run has the stack's direction shut; an
//!   idle end came from the idle limit; a reset end from the stack's own
//!   reset; a budget end from a need past the whole limit.
//! - **FinishNeedsInput.** A run finishes only once both directions are
//!   over.
//! - **CancelEnds.** A run whose region is cancelled ends, with
//!   `StackError::Cancelled`, before every task waits again.
//!
//! On the graph, with both limits set, every run eventually ends. Idle
//! points do not discharge that obligation. Other connections eventually
//! release the memory they hold, and no cycle may keep the clock still.
//!
//! [`Wrong`] holds the controls: one wrong part each, in the stack or in
//! the limits, that must break exactly the property it names.
//!
//! # The key
//!
//! The key is the state the code holds, with every time relative to now:
//! everything the stack, the connection, the peer and the budget hold, the
//! times the properties measure from, and the runner's own state, which the
//! production runner leaves in a [`StreamProbe`] after each poll behind the
//! `explore` feature: the input and output it holds, its read buffer, what
//! it has not flushed or reported, its idle and write clocks, the ends of
//! both directions, its memory flag, its work, how it stopped and the
//! instant its timer is registered to wake it. The runner changes only
//! while it is polled, so the last snapshot is its state.
//!
//! One part of the state cannot be read: which tasks the lab has woken and
//! not yet polled. At a point where every task waits there are none, and
//! the key holds no move. Between two such points, the states follow from
//! the point the last move left, the move, and the number of turns since,
//! so there the key holds those three. The command runs these
//! explorations with [`audit`](crate::audit), which replays every merge
//! and requires it to step like the state it merged with under every
//! choice.

use std::collections::VecDeque;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Poll, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, Chunk, Env, Layer, StreamCommand, StreamEvent, Top, Waiter,
};
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection};
use fictionet::stdlib::services::stack::{
    self, StackError, StreamEnd, StreamLimits, StreamProbe, StreamSnapshot,
};
use fictionet::time::{Instant, ms};
use fictionet::{AsyncState, Cx, RunProc, Seed, world};

use crate::lab::{IdlePoint, LabRun, LabState};
use crate::runners::Never;
use crate::{Model, StateKey};

/// What the explored world may do: the constants of one exploration.
#[derive(Clone, Copy, Debug)]
pub struct Setup {
    /// Bytes the peer sends in all.
    pub bytes: u8,
    /// The runner's limits.
    pub limits: StreamLimits,
    /// How long the stack may refuse input on a timer of its own, once.
    pub pause: Option<Duration>,
    /// The stack writes a byte of its own when its timer fires.
    pub speaks: bool,
    /// The stack may reset the connection.
    pub stack_may_reset: bool,
    /// The stack may end its direction before its input is over.
    pub stack_may_end_early: bool,
    /// The peer may reset the connection.
    pub peer_may_reset: bool,
    /// The run's region may be cancelled.
    pub cancel: bool,
    /// Memory that other connections fill and give back, or `None` for a
    /// budget with no limit.
    pub memory: Option<Memory>,
}

/// Memory shared with other connections.
#[derive(Clone, Copy, Debug)]
pub struct Memory {
    /// How many times the others may fill the budget.
    pub fills: u8,
    /// The stack may ask for more than the budget's whole limit.
    pub starve: bool,
    /// A child of the stack may wait for memory on a view of its own.
    pub child: bool,
}

/// The budget's limit when memory runs out: room for the runner's read
/// buffer of 16 KiB and what it and the stack copy, until the others fill
/// it.
const LIMIT: usize = 64 * 1024;

/// Bytes the stack takes before it must run.
const ROOM: usize = 1;

impl Setup {
    /// The runner with both limits, a stack that may pause, reset and end
    /// early, and a peer that may reset and stop reading.
    pub fn base() -> Setup {
        Setup {
            bytes: 2,
            limits: StreamLimits {
                idle: Some(ms(2)),
                write_timeout: Some(ms(2)),
            },
            pause: Some(ms(3)),
            speaks: false,
            stack_may_reset: true,
            stack_may_end_early: true,
            peer_may_reset: true,
            cancel: true,
            memory: None,
        }
    }

    /// Memory that runs out and frees, a stack that may need more than the
    /// whole limit, and a child that waits for memory.
    pub fn memory() -> Setup {
        Setup {
            pause: None,
            stack_may_reset: false,
            peer_may_reset: false,
            cancel: false,
            memory: Some(Memory {
                fills: 1,
                starve: true,
                child: true,
            }),
            ..Setup::base()
        }
    }

    /// A stack that writes a byte of its own when its timer fires.
    pub fn speaks() -> Setup {
        Setup {
            pause: Some(ms(1)),
            speaks: true,
            stack_may_reset: false,
            peer_may_reset: false,
            ..Setup::base()
        }
    }

    /// How far back the runner's clocks can reach: the longest limit or
    /// pause.
    pub fn horizon(&self) -> Duration {
        [
            self.limits.idle,
            self.limits.write_timeout,
            self.pause,
            Some(Duration::ZERO),
        ]
        .into_iter()
        .flatten()
        .max()
        .unwrap_or_default()
    }
}

/// A control: one wrong part, and the property it must break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrong {
    /// The stack hands its End down before the bytes it still has to
    /// write: EndAfterWrites.
    EndBeforeWrites,
    /// The stack's child waits for memory and the stack does not say so
    /// (`Layer::waits_for_memory`): IdleNeedsQuiet.
    HidesChildWait,
    /// The stack's child waits for memory with no waiter, so the release
    /// that makes room wakes nothing: the run never ends, a deadlock.
    ChildNeverWakes,
    /// No write limit, under a peer that stops reading: the run never
    /// ends, a deadlock.
    NoWriteLimit,
    /// The stack says it is terminal once it has sent its End, while it
    /// still reads: FinishNeedsInput.
    TerminalWhileReading,
    /// The stack rearms its pause after every timer firing and never
    /// accepts the held input: the run never terminates as time advances.
    RearmsForever,
    /// One rule changed inside the production runner.
    Runner(stack::StreamMutation),
}

impl Wrong {
    /// The setup the control runs in.
    pub fn setup(self) -> Setup {
        match self {
            Wrong::EndBeforeWrites | Wrong::TerminalWhileReading | Wrong::RearmsForever => {
                Setup::base()
            }
            Wrong::HidesChildWait | Wrong::ChildNeverWakes => Setup::memory(),
            Wrong::NoWriteLimit => Setup {
                limits: StreamLimits {
                    write_timeout: None,
                    ..Setup::base().limits
                },
                ..Setup::base()
            },
            Wrong::Runner(mutation) => match mutation {
                stack::StreamMutation::IgnoreStarvation
                | stack::StreamMutation::IdleWhileMemory => Setup::memory(),
                stack::StreamMutation::KeepIdleOnWrite => Setup::speaks(),
                _ => Setup::base(),
            },
        }
    }
}

/// The runner over one setup, with every part right or one wrong.
pub struct Stream {
    /// What the world may do.
    pub setup: Setup,
    /// The wrong part, for a control.
    pub wrong: Option<Wrong>,
}

impl Stream {
    /// The runner over `setup`, every part right.
    pub fn new(setup: Setup) -> Stream {
        Stream { setup, wrong: None }
    }

    /// The control `wrong`, in its setup.
    pub fn control(wrong: Wrong) -> Stream {
        Stream {
            setup: wrong.setup(),
            wrong: Some(wrong),
        }
    }
}

/// A property of the runner, checked on every state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// The connection is read only while the stack has taken or refused
    /// every byte read before, and its input is not over.
    ReadOnlyWhenTaken,
    /// The stack takes the bytes read in order, each once; when every task
    /// waits, the runner holds only bytes the stack refused.
    InputKept,
    /// Each byte the connection took is reported once, by the time every
    /// task waits.
    WrittenOnce,
    /// The connection is shut only after it took every byte written.
    EndAfterWrites,
    /// The idle limit ends input only after the whole limit with nothing
    /// moving, nothing held and no wait for memory.
    IdleNeedsQuiet,
    /// The write limit gives up only after the whole limit with output
    /// held and none of it taken.
    StallNeedsNoProgress,
    /// A broken connection offers the stack a reset once; any other end
    /// offers none.
    ResetHeardOnBreak,
    /// Each way a run ends has its cause.
    EndsAreEarned,
    /// A run finishes only once both directions are over.
    FinishNeedsInput,
    /// A cancelled run ends with `StackError::Cancelled` before every task
    /// waits again.
    CancelEnds,
}

/// How the run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ending {
    /// `StreamEnd::Finished`.
    Finished,
    /// `StreamEnd::Idle`.
    Idle,
    /// `StreamEnd::Reset`.
    Reset,
    /// `StreamEnd::Budget`.
    Budget,
    /// `StreamEnd::Conn`, timed out or not.
    Conn {
        /// The write limit ran out (`ConnError::TimedOut`).
        timed_out: bool,
    },
    /// `StackError::Cancelled`.
    Cancelled,
    /// `StackError::Timer`, which the stack here never calls for.
    Timer,
    /// `StackError::Unmoved`, which the stack here never calls for.
    Unmoved,
}

/// One thing the environment may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Choice {
    /// The lab takes its next turn.
    Turn,
    /// Every task waits and nothing happens: the lab moves its clock to
    /// the next deadline, or stops if there is none.
    Wait,
    /// Every task waits and a millisecond passes, or less if a deadline
    /// comes first: the peer acts between deadlines.
    Tick,
    /// The peer sends this many more bytes.
    Send(u8),
    /// The peer ends its direction.
    Fin,
    /// The peer reads this many of the bytes waiting to be written.
    Read(u8),
    /// The peer resets the connection.
    Reset,
    /// The stack ends its direction before its input is over.
    EndEarly,
    /// The stack resets the connection.
    StackReset,
    /// The stack refuses input until its timer fires.
    Pause,
    /// The stack asks for more than the budget's whole limit.
    Starve,
    /// A child of the stack starts to wait for memory.
    ChildWaits,
    /// The others charge the budget full.
    Fill,
    /// The others give back what they hold.
    Free,
    /// The run's region is cancelled.
    Cancel,
}

/// What the world and the explorer share.
struct Shared {
    conn: Conn,
    echo: EchoState,
    memory: Option<MemoryState>,
    run: RunState,
    truth: Truth,
    /// The move the peer makes at the next point where every task waits.
    next: Option<Choice>,
}

fn lock(shared: &Mutex<Shared>) -> MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The connection, as the peer and the runner see it.
#[derive(Default)]
struct Conn {
    /// Bytes the peer has yet to send.
    left: u8,
    /// The next byte it sends.
    next: u8,
    /// Sent and not yet read.
    inbox: VecDeque<u8>,
    /// The peer ended its direction.
    fin: bool,
    /// The peer reset the connection.
    gone: bool,
    /// Bytes read, in all.
    read: u8,
    /// A read returned the end.
    eof_read: bool,
    /// Bytes the peer will still take.
    room: u8,
    /// Bytes the connection took, in order.
    took: Vec<u8>,
    /// The runner's side was shut down.
    shut: bool,
    /// A read came while the stack held input or its input was over.
    bad_read: bool,
    reader: Option<Waker>,
    writer: Option<Waker>,
    goner: Option<Waker>,
}

impl Conn {
    fn wake_reader(&mut self) {
        if let Some(waker) = self.reader.take() {
            waker.wake();
        }
    }

    fn wake_writer(&mut self) {
        if let Some(waker) = self.writer.take() {
            waker.wake();
        }
    }

    fn wake_all(&mut self) {
        self.wake_reader();
        self.wake_writer();
        if let Some(waker) = self.goner.take() {
            waker.wake();
        }
    }
}

/// Where the stack is with its direction, or with its reset.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
enum Handing {
    /// Not yet.
    #[default]
    No,
    /// It wants to, and has not handed the command down.
    Wanted,
    /// It handed the command down.
    Given,
}

/// The stack's state, read by the explorer while the runner owns it.
#[derive(Default)]
struct EchoState {
    /// The bytes it took, in order.
    took: Vec<u8>,
    /// Bytes it refused as closed.
    refused: u8,
    /// Its last answer to bytes was `Blocked`.
    blocked: bool,
    /// Taken and not yet run, with their charge.
    held: Option<(u8, Charge)>,
    /// Queued to be written.
    out: Vec<u8>,
    /// Every byte it queued to be written, in order.
    wrote: Vec<u8>,
    end: Handing,
    reset: Handing,
    /// It heard its input end.
    heard_end: bool,
    /// It heard the end without the peer ending its direction: the idle
    /// limit ended it.
    idled: bool,
    /// Its input is over: it heard the end or a reset, or refused bytes as
    /// closed.
    over: bool,
    heard_reset: bool,
    /// Times it was offered a reset.
    resets: u8,
    /// Bytes reported to it as written.
    reported: u64,
    /// When its timer fires; it refuses input until then. The layer's own
    /// note of what it armed, which the driver's table also holds.
    timer: Option<Instant>,
    /// It was asked to pause, and arms its timer in its next call.
    pause_wanted: bool,
    /// Pauses it may still take.
    pauses: u8,
    /// Bytes of its own it wrote when its timer fired.
    spoke: u8,
    /// It was asked to end its direction early.
    end_early: bool,
    /// It was asked to reset the connection.
    reset_wanted: bool,
    /// It was asked to need more than the whole limit.
    starve_wanted: bool,
    /// It needed more than the whole limit.
    starving: bool,
    /// A charge of its own was refused, and it waits for memory.
    waits: bool,
    child: Child,
    /// What wakes it when the explorer asks something of it.
    waker: Option<Waker>,
}

/// A child of the stack that charges through a view of its own.
#[derive(Default)]
struct Child {
    /// It was asked to start.
    begin: bool,
    /// It waits for memory.
    waiting: bool,
    view: Option<Budget>,
    waiter: Option<Waiter>,
}

/// The budget, and what the others hold of it.
struct MemoryState {
    budget: Budget,
    others: Option<Charge>,
    fills: u8,
}

/// The run, as the explorer sees it.
#[derive(Default)]
struct RunState {
    ending: Option<Ending>,
    /// The region was cancelled while the run went on.
    cancelled: bool,
    /// The world's context, for its clock.
    world: Option<Cx>,
    /// The run's region.
    region: Option<Cx>,
    /// Turns since the last move.
    turns: u32,
}

/// What the properties about time measure the runner against, kept at
/// each point where every task waits.
#[derive(Default)]
struct Truth {
    /// The first such point since the last byte moved that found the run
    /// waiting for its peer with nothing outstanding.
    quiet_from: Option<Instant>,
    /// When output began to be held, or last moved while held.
    stuck_from: Option<Instant>,
    holding: bool,
    read: u8,
    took: usize,
    /// The idle limit ended input too early.
    early_idle: bool,
    /// The write limit gave up too early.
    early_stall: bool,
}

impl Shared {
    fn now(&self) -> Instant {
        self.run.world.as_ref().map_or(Instant::ZERO, Cx::now)
    }

    /// Bytes the runner holds that the stack has not taken or refused.
    fn input_held(&self) -> usize {
        let echo = &self.echo;
        usize::from(self.conn.read) - echo.took.len() - usize::from(echo.refused)
    }

    /// Output the stack wrote that the connection has not taken, or an
    /// End it handed down that has not gone out.
    fn output_held(&self) -> bool {
        self.echo.wrote.len() > self.conn.took.len()
            || (self.echo.end == Handing::Given && !self.conn.shut)
    }

    /// Whether the run waits for memory: the stack or its child, or the
    /// runner, which has no read buffer and no room to pay for one.
    fn memory_wait(&self) -> bool {
        let echo = &self.echo;
        let runner = self.memory.as_ref().is_some_and(|memory| {
            let held = echo.held.as_ref().map_or(0, |(_, c)| c.bytes());
            let others = memory.others.as_ref().map_or(0, Charge::bytes);
            memory.others.is_some() && memory.budget.used() - others - held == 0
        });
        echo.waits || echo.child.waiting || (runner && !echo.over && self.input_held() == 0)
    }

    /// The truth at a point where every task waits, as of now.
    fn settle(&mut self) {
        let now = self.now();
        let moved_in = self.conn.read != self.truth.read;
        let moved_out = self.conn.took.len() != self.truth.took;
        let holding = self.output_held();
        let busy = holding
            || self.echo.over
            || self.input_held() > 0
            || (self.conn.eof_read && !self.echo.heard_end)
            || self.memory_wait();
        let truth = &mut self.truth;
        if moved_in || moved_out || busy {
            truth.quiet_from = None;
        }
        if !busy {
            truth.quiet_from.get_or_insert(now);
        }
        truth.stuck_from = match (holding, truth.holding) {
            (false, _) => None,
            (true, false) => Some(now),
            (true, true) if moved_out => Some(now),
            (true, true) => truth.stuck_from,
        };
        truth.holding = holding;
        truth.read = self.conn.read;
        truth.took = self.conn.took.len();
    }
}

/// The stack: an echo with room for one byte.
pub struct Echo {
    shared: Arc<Mutex<Shared>>,
    wrong: Option<Wrong>,
    speaks: bool,
    idle: Option<Duration>,
    pause: Option<Duration>,
}

impl Echo {
    fn terminal(&self, echo: &EchoState) -> bool {
        self.wrong == Some(Wrong::TerminalWhileReading) && echo.end == Handing::Given
    }

    /// Arms the pause it was asked for, if any: it refuses input until its
    /// timer fires.
    fn pause(&self, echo: &mut EchoState, env: &mut Env<'_, ()>) {
        if !std::mem::take(&mut echo.pause_wanted) {
            return;
        }
        let pause = self
            .pause
            .expect("a pause is asked for only in a setup with one");
        let at = env.now() + pause;
        if env.arm((), at).is_ok() {
            echo.timer = Some(at);
        }
    }
}

impl Layer for Echo {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Never;

    fn is_terminal(&self) -> bool {
        self.terminal(&lock(&self.shared).echo)
    }

    fn waits_for_memory(&self) -> bool {
        lock(&self.shared).echo.child.waiting && self.wrong != Some(Wrong::HidesChildWait)
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Never> {
        let mut shared = lock(&self.shared);
        let shared = &mut *shared;
        let echo = &mut shared.echo;
        echo.waker.get_or_insert_with(|| env.waker());
        self.pause(echo, env);
        Ok(match event {
            StreamEvent::Data(chunk) if echo.over => {
                echo.refused += u8::try_from(chunk.len()).expect("a few bytes");
                Admit::Closed(StreamEvent::Data(chunk))
            }
            StreamEvent::Data(mut chunk) => {
                let room = ROOM - usize::from(echo.held.is_some());
                let charge = (echo.timer.is_none() && room > 0)
                    .then(|| env.budget().charge(1))
                    .flatten();
                let Some(charge) = charge else {
                    echo.waits = echo.timer.is_none() && room > 0;
                    echo.blocked = true;
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                };
                echo.waits = false;
                echo.blocked = false;
                let byte = chunk[0];
                echo.took.push(byte);
                echo.held = Some((byte, charge));
                if chunk.len() > 1 {
                    chunk.advance(1);
                    Admit::Partial(StreamEvent::Data(chunk))
                } else {
                    Admit::Taken
                }
            }
            StreamEvent::Ended => {
                // An end the peer did not send, or a second one, comes from
                // the idle limit.
                let idled = echo.heard_end || (!shared.conn.eof_read && !shared.conn.gone);
                echo.heard_end = true;
                echo.over = true;
                if idled {
                    echo.idled = true;
                    let now = env.now();
                    let idle = self.idle.expect("only the idle limit ends input");
                    shared.truth.early_idle |= shared
                        .truth
                        .quiet_from
                        .is_none_or(|quiet| now < quiet + idle);
                }
                Admit::Taken
            }
            StreamEvent::Reset => {
                echo.resets += 1;
                if echo.over {
                    Admit::Closed(StreamEvent::Reset)
                } else {
                    echo.heard_reset = true;
                    echo.over = true;
                    Admit::Taken
                }
            }
            StreamEvent::Written(n) => {
                echo.reported += n;
                Admit::Taken
            }
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match never {},
        })
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: std::convert::Infallible,
    ) -> Result<Admit<std::convert::Infallible>, Never> {
        match command {}
    }

    fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Never> {
        let mut shared = lock(&self.shared);
        let echo = &mut shared.echo;
        echo.timer = None;
        if self.wrong == Some(Wrong::RearmsForever) {
            let at = env.now() + ms(1);
            if env.arm((), at).is_ok() {
                echo.timer = Some(at);
            }
        }
        if self.speaks && echo.end == Handing::No && !echo.heard_reset {
            let byte = 100 + echo.spoke;
            echo.spoke += 1;
            echo.out.push(byte);
            echo.wrote.push(byte);
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Never> {
        let mut shared = lock(&self.shared);
        let echo = &mut shared.echo;
        echo.waker.get_or_insert_with(|| env.waker());
        self.pause(echo, env);
        let mut moved = false;
        // The byte it holds goes back out, unless its direction has ended.
        if let Some((byte, charge)) = echo.held.take() {
            drop(charge);
            if echo.end == Handing::No && !echo.heard_reset {
                echo.out.push(byte);
                echo.wrote.push(byte);
            }
            env.made_output();
            moved = true;
        }
        if echo.starve_wanted || echo.starving {
            // More than the whole limit: no release can make room.
            let limit = env.budget().limit();
            echo.starving |= env.budget().charge(limit + 1).is_none();
            echo.starve_wanted = false;
        }
        // The child's start, which input asked for, is taken.
        if child(&mut echo.child, env, self.wrong) {
            env.took_input();
            moved = true;
        }
        if echo.reset_wanted && echo.reset == Handing::No && !echo.heard_reset {
            echo.reset = Handing::Wanted;
            env.made_output();
            moved = true;
        }
        if (echo.heard_end || echo.end_early)
            && echo.end == Handing::No
            && !echo.heard_reset
            && !echo.child.waiting
        {
            echo.end = Handing::Wanted;
            env.made_output();
            moved = true;
        }
        Ok(moved)
    }

    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<StreamCommand> {
        let mut shared = lock(&self.shared);
        let echo = &mut shared.echo;
        if echo.heard_reset {
            return None;
        }
        let end_first = self.wrong == Some(Wrong::EndBeforeWrites);
        if !echo.out.is_empty() && !(end_first && echo.end == Handing::Wanted) {
            let Some(chunk) = Chunk::copy_of(env.budget(), &echo.out) else {
                echo.waits = true;
                return None;
            };
            echo.waits = false;
            echo.out.clear();
            return Some(StreamCommand::Write(chunk));
        }
        if echo.reset == Handing::Wanted {
            echo.reset = Handing::Given;
            return Some(StreamCommand::Reset);
        }
        if echo.end == Handing::Wanted {
            echo.end = Handing::Given;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self) -> Option<std::convert::Infallible> {
        None
    }
}

/// Moves the stack's child on: it starts when asked, charges through its
/// own view, and waits for memory while that view refuses it. Returns
/// whether it moved.
fn child(child: &mut Child, env: &mut Env<'_, ()>, wrong: Option<Wrong>) -> bool {
    if !(child.begin || child.waiting) {
        return false;
    }
    child.begin = false;
    let view = child.view.get_or_insert_with(|| env.budget().view());
    let since = view.refusals();
    if view.charge(1).is_some() {
        child.waiting = false;
        child.waiter = None;
        return true;
    }
    child.waiting = true;
    if wrong != Some(Wrong::ChildNeverWakes) {
        let waiter = child.waiter.get_or_insert_with(|| env.waiter());
        view.wake_when_freed(waiter, since);
    }
    false
}

/// The connection the runner reads and writes.
struct Pipe {
    shared: Arc<Mutex<Shared>>,
}

impl Connection<AsyncState, RunProc> for Pipe {
    fn poll_read(
        &mut self,
        env: &mut world::Env<'_, AsyncState, RunProc>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.shared);
        let held = shared.input_held() > 0 || shared.conn.eof_read || shared.echo.over;
        let conn = &mut shared.conn;
        if conn.gone {
            return Poll::Ready(Err(ConnError::Reset));
        }
        // A read that brings bytes or the end while the runner holds what
        // it read before, or after its input is over.
        conn.bad_read |= held && (!conn.inbox.is_empty() || conn.fin);
        if !conn.inbox.is_empty() {
            let n = conn.inbox.len().min(buf.len());
            for (slot, byte) in buf.iter_mut().zip(conn.inbox.drain(..n)) {
                *slot = byte;
            }
            conn.read += u8::try_from(n).expect("a few bytes");
            return Poll::Ready(Ok(n));
        }
        if conn.fin {
            conn.eof_read = true;
            return Poll::Ready(Ok(0));
        }
        conn.reader = Some(env.task_waker());
        Poll::Pending
    }

    fn poll_write(
        &mut self,
        env: &mut world::Env<'_, AsyncState, RunProc>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let conn = &mut lock(&self.shared).conn;
        if conn.gone {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if conn.room == 0 {
            conn.writer = Some(env.task_waker());
            return Poll::Pending;
        }
        let n = data.len().min(usize::from(conn.room));
        conn.took.extend_from_slice(&data[..n]);
        conn.room -= u8::try_from(n).expect("a few bytes");
        Poll::Ready(Ok(n))
    }

    /// The end goes out once the peer reads again.
    fn poll_shutdown(
        &mut self,
        env: &mut world::Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(), ConnError>> {
        let conn = &mut lock(&self.shared).conn;
        if conn.gone {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if conn.room == 0 {
            conn.writer = Some(env.task_waker());
            return Poll::Pending;
        }
        conn.shut = true;
        Poll::Ready(Ok(()))
    }

    fn poll_gone(&self, env: &mut world::Env<'_, AsyncState, RunProc>) -> Poll<()> {
        let conn = &mut lock(&self.shared).conn;
        if conn.gone {
            return Poll::Ready(());
        }
        conn.goner = Some(env.task_waker());
        Poll::Pending
    }
}

/// Runs the real runner over the pipe and the echo, and keeps how it ended.
async fn run(fcx: Cx, shared: Arc<Mutex<Shared>>, echo: Echo, setup: Setup, probe: StreamProbe) {
    let budget = lock(&shared)
        .memory
        .as_ref()
        .map_or_else(Budget::unlimited, |memory| memory.budget.clone());
    let pipe = Pipe {
        shared: shared.clone(),
    };
    let mutation = match echo.wrong {
        Some(Wrong::Runner(mutation)) => Some(mutation),
        _ => None,
    };
    let result = stack::stream_explored(
        &fcx,
        pipe,
        &ConnInfo::default(),
        echo,
        budget,
        (setup.limits, mutation, probe),
        |()| {},
    )
    .await;
    let ending = match result {
        Ok(StreamEnd::Finished) => Ending::Finished,
        Ok(StreamEnd::Idle) => Ending::Idle,
        Ok(StreamEnd::Reset) => Ending::Reset,
        Ok(StreamEnd::Budget(_)) => Ending::Budget,
        Ok(StreamEnd::Conn(e)) => Ending::Conn {
            timed_out: e == ConnError::TimedOut,
        },
        Err(StackError::Cancelled) => Ending::Cancelled,
        Err(StackError::Timer { .. }) => Ending::Timer,
        Err(StackError::Unmoved { .. }) => Ending::Unmoved,
        // A panic of the explored stack is a failure of the exploration.
        Err(StackError::Panicked(note)) => std::panic::resume_unwind(note),
        Err(StackError::Layer(never)) => match never {},
    };
    let mut shared = lock(&shared);
    let now = fcx.now();
    if let (Ending::Conn { timed_out: true }, Some(limit)) = (ending, setup.limits.write_timeout) {
        shared.truth.early_stall = shared
            .truth
            .stuck_from
            .is_none_or(|stuck| now < stuck + limit);
    }
    shared.run.ending = Some(ending);
}

/// A lab of the runner and its peer, between two turns.
pub struct World {
    run: LabRun,
    shared: Arc<Mutex<Shared>>,
    idle: IdlePoint,
    horizon: Duration,
    /// Where the runner leaves its state after each poll.
    probe: StreamProbe,
    /// The key of the point where every task waited that the last move
    /// left, and the move, until every task waits again.
    left: Option<Box<(Key, Choice)>>,
}

impl World {
    /// Every task waits for the peer, or the lab has stopped.
    fn waits(&self) -> bool {
        self.run.state() != LabState::Running || self.idle.reached()
    }
}

/// What a state means. Every time is relative to now.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    lab: LabState,
    idle: bool,
    ending: Option<Ending>,
    cancelled: bool,
    turns: u32,
    /// Between two points where every task waits: the key of the point
    /// the last move left and the move. Which tasks the lab has woken
    /// decides the states in between, and no part can report it.
    left: Option<Box<(Key, Choice)>>,
    /// The runner's own state, as its last poll left it.
    runner: Option<StreamSnapshot>,
    conn: ConnKey,
    echo: EchoKey,
    memory: Option<(usize, usize, u8)>,
    truth: (
        Option<Duration>,
        Option<Duration>,
        bool,
        u8,
        usize,
        bool,
        bool,
    ),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ConnKey {
    left: u8,
    inbox: usize,
    fin: bool,
    gone: bool,
    read: u8,
    eof_read: bool,
    room: u8,
    took: Vec<u8>,
    shut: bool,
    bad_read: bool,
    waiting: (bool, bool, bool),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct EchoKey {
    took: Vec<u8>,
    refused: u8,
    blocked: bool,
    held: Option<u8>,
    out: Vec<u8>,
    wrote: Vec<u8>,
    end: Handing,
    reset: Handing,
    flags: [bool; 14],
    resets: u8,
    reported: u64,
    timer: Option<Duration>,
    pauses: u8,
    spoke: u8,
}

/// `at` as a time from `now`: how long until it, or how long since.
fn until(at: Instant, now: Instant) -> Duration {
    at.since_start().saturating_sub(now.since_start())
}

fn since(at: Instant, now: Instant) -> Duration {
    now.since_start().saturating_sub(at.since_start())
}

impl StateKey for World {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let shared = lock(&self.shared);
        let now = shared.now();
        let (conn, echo, truth) = (&shared.conn, &shared.echo, &shared.truth);
        Key {
            lab: self.run.state(),
            idle: self.idle.reached(),
            ending: shared.run.ending,
            cancelled: shared.run.cancelled,
            turns: shared.run.turns,
            left: self.left.clone(),
            runner: self.probe.snapshot(now, self.horizon),
            conn: ConnKey {
                left: conn.left,
                inbox: conn.inbox.len(),
                fin: conn.fin,
                gone: conn.gone,
                read: conn.read,
                eof_read: conn.eof_read,
                room: conn.room,
                took: conn.took.clone(),
                shut: conn.shut,
                bad_read: conn.bad_read,
                waiting: (
                    conn.reader.is_some(),
                    conn.writer.is_some(),
                    conn.goner.is_some(),
                ),
            },
            echo: EchoKey {
                took: echo.took.clone(),
                refused: echo.refused,
                blocked: echo.blocked,
                held: echo.held.as_ref().map(|(byte, _)| *byte),
                out: echo.out.clone(),
                wrote: echo.wrote.clone(),
                end: echo.end,
                reset: echo.reset,
                flags: [
                    echo.heard_end,
                    echo.idled,
                    echo.over,
                    echo.heard_reset,
                    echo.end_early,
                    echo.reset_wanted,
                    echo.starve_wanted,
                    echo.starving,
                    echo.waits,
                    echo.child.begin,
                    echo.child.waiting,
                    echo.pause_wanted,
                    echo.child.view.is_some(),
                    echo.child.waiter.is_some(),
                ],
                resets: echo.resets,
                reported: echo.reported,
                timer: echo.timer.map(|at| until(at, now)),
                pauses: echo.pauses,
                spoke: echo.spoke,
            },
            memory: shared.memory.as_ref().map(|memory| {
                (
                    memory.budget.used(),
                    memory.others.as_ref().map_or(0, Charge::bytes),
                    memory.fills,
                )
            }),
            truth: (
                truth.quiet_from.map(|at| since(at, now).min(self.horizon)),
                truth.stuck_from.map(|at| since(at, now).min(self.horizon)),
                truth.holding,
                truth.read,
                truth.took,
                truth.early_idle,
                truth.early_stall,
            ),
        }
    }

    fn clock(&self) -> Instant {
        lock(&self.shared).now()
    }
}

impl Model for Stream {
    type State = World;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> World {
        let setup = self.setup;
        let shared = Arc::new(Mutex::new(Shared {
            conn: Conn {
                left: setup.bytes,
                ..Conn::default()
            },
            echo: EchoState {
                pauses: u8::from(setup.pause.is_some()),
                ..EchoState::default()
            },
            memory: setup.memory.map(|memory| MemoryState {
                budget: Budget::new(LIMIT),
                others: None,
                fills: memory.fills,
            }),
            run: RunState::default(),
            truth: Truth::default(),
            next: None,
        }));
        let idle = IdlePoint::default();
        let probe = StreamProbe::default();
        let echo = Echo {
            shared: shared.clone(),
            wrong: self.wrong,
            speaks: setup.speaks,
            idle: setup.limits.idle,
            pause: setup.pause,
        };
        let world = {
            let (shared, idle, probe) = (shared.clone(), idle.clone(), probe.clone());
            move |fcx: Cx| async move {
                lock(&shared).run.world = Some(fcx.clone());
                let runner = shared.clone();
                let runner_probe = probe.clone();
                fcx.spawn(move |fcx| async move {
                    // A region of its own, so that cancelling it stops the
                    // run and nothing else.
                    let _ = fcx
                        .region(|region| async move {
                            lock(&runner).run.region = Some(region.clone());
                            run(region, runner, echo, setup, runner_probe).await;
                            Ok(())
                        })
                        .await;
                    Ok(())
                });
                loop {
                    idle.wait(&fcx).await?;
                    let next = {
                        let mut shared = lock(&shared);
                        if shared.run.ending.is_some() {
                            return Ok(());
                        }
                        shared.next.take()
                    };
                    match next {
                        Some(Choice::Tick) => fcx.sleep(ms(1)).await?,
                        Some(choice) => {
                            peer(&shared, choice);
                            // A move is work: the lab looks for the next
                            // point where every task waits before it moves
                            // its clock.
                            fcx.yield_now().await?;
                        }
                        None => {}
                    }
                }
            }
        };
        World {
            run: LabRun::new(Seed::from_u64(0), world),
            shared,
            idle,
            horizon: setup.horizon(),
            probe,
            left: None,
        }
    }

    fn choices(&self, world: &World, out: &mut Vec<Choice>) {
        if world.run.state() != LabState::Running {
            return;
        }
        let shared = lock(&world.shared);
        // Before the runner's first turn the others may have filled the
        // budget already, so that it cannot pay for its read buffer.
        let fresh = shared.run.world.is_none();
        if fresh && shared.memory.as_ref().is_some_and(|m| m.fills > 0) {
            out.extend([Choice::Turn, Choice::Fill]);
            return;
        }
        if !world.idle.reached() || shared.run.ending.is_some() {
            out.push(Choice::Turn);
            return;
        }
        let setup = &self.setup;
        let (conn, echo) = (&shared.conn, &shared.echo);
        let open = !conn.fin && !conn.gone;
        if open && conn.left > 0 {
            out.push(Choice::Send(1));
            if conn.left > 1 {
                out.push(Choice::Send(conn.left));
            }
        }
        if open {
            out.push(Choice::Fin);
        }
        if conn.writer.is_some() && !conn.gone {
            out.push(Choice::Read(1));
            out.push(Choice::Read(2));
        }
        if setup.peer_may_reset && !conn.gone {
            out.push(Choice::Reset);
        }
        let speaking = echo.end == Handing::No && !echo.heard_reset;
        if setup.stack_may_end_early && speaking && !echo.end_early {
            out.push(Choice::EndEarly);
        }
        if setup.stack_may_reset && echo.reset == Handing::No && !echo.heard_reset {
            out.push(Choice::StackReset);
        }
        if echo.pauses > 0 && echo.timer.is_none() && !echo.over {
            out.push(Choice::Pause);
        }
        if let (Some(memory), Some(state)) = (setup.memory, &shared.memory) {
            if memory.starve && !echo.starving && !echo.starve_wanted {
                out.push(Choice::Starve);
            }
            if memory.child
                && state.others.is_some()
                && speaking
                && echo.child.view.is_none()
                && !echo.child.begin
            {
                out.push(Choice::ChildWaits);
            }
            if state.others.is_none() && state.fills > 0 {
                out.push(Choice::Fill);
            }
            if state.others.is_some() {
                out.push(Choice::Free);
            }
        }
        if self.setup.cancel && !shared.run.cancelled {
            out.push(Choice::Cancel);
        }
        // Time passing last, so that the search tries every move first.
        // A permanent environment wait cannot discard an outstanding
        // memory release. Explicit ticks still permit any finite delay.
        if !shared.memory.as_ref().is_some_and(|m| m.others.is_some()) {
            out.push(Choice::Wait);
        }
        out.push(Choice::Tick);
    }

    fn apply(&self, world: &mut World, choice: Choice) {
        if choice != Choice::Turn {
            world.left = Some(Box::new((world.key(), choice)));
        }
        {
            let mut shared = lock(&world.shared);
            let run = &mut shared.run;
            if choice == Choice::Turn {
                run.turns += 1;
            } else {
                run.turns = 0;
                if shared.run.world.is_none() {
                    // Before the lab's first turn there is no peer task yet,
                    // and a charge wakes nothing.
                    fill(shared.memory.as_mut().expect("memory to fill"));
                } else {
                    shared.next = (choice != Choice::Wait).then_some(choice);
                }
            }
        }
        world.idle.clear();
        world.run.turn();
        let mut shared = lock(&world.shared);
        if world.idle.reached() && shared.run.ending.is_none() {
            shared.settle();
        }
        drop(shared);
        if world.waits() {
            world.left = None;
        }
    }

    fn check(&self, world: &World) -> Result<(), Property> {
        let shared = lock(&world.shared);
        let (conn, echo, truth) = (&shared.conn, &shared.echo, &shared.truth);
        let waiting = world.idle.reached() && shared.run.ending.is_none();
        if conn.bad_read {
            return Err(Property::ReadOnlyWhenTaken);
        }
        let in_order = echo.took.iter().copied().eq(0..echo.took.len() as u8);
        let counted = echo.took.len() + usize::from(echo.refused) <= usize::from(conn.read);
        let refused_only = shared.input_held() == 0 || echo.blocked;
        let eof_given = !conn.eof_read || echo.heard_end || echo.over;
        if !(in_order && counted) || (waiting && !(refused_only && eof_given)) {
            return Err(Property::InputKept);
        }
        let took = conn.took.len() as u64;
        if echo.reported > took || (waiting && echo.reported != took) {
            return Err(Property::WrittenOnce);
        }
        if conn.shut && conn.took != echo.wrote {
            return Err(Property::EndAfterWrites);
        }
        if truth.early_idle {
            return Err(Property::IdleNeedsQuiet);
        }
        if truth.early_stall {
            return Err(Property::StallNeedsNoProgress);
        }
        if let Some(ending) = shared.run.ending {
            let offered = match ending {
                Ending::Conn { .. } => echo.resets == 1,
                Ending::Finished | Ending::Idle | Ending::Reset | Ending::Budget => {
                    echo.resets == 0
                }
                Ending::Cancelled | Ending::Timer | Ending::Unmoved => true,
            };
            if !offered {
                return Err(Property::ResetHeardOnBreak);
            }
            let earned = match ending {
                Ending::Finished => conn.shut && !echo.idled,
                Ending::Idle => conn.shut && echo.idled,
                Ending::Reset => echo.reset == Handing::Given,
                Ending::Budget => echo.starving,
                Ending::Conn { .. } | Ending::Cancelled => true,
                Ending::Timer | Ending::Unmoved => false,
            };
            if !earned {
                return Err(Property::EndsAreEarned);
            }
            if matches!(ending, Ending::Finished | Ending::Idle) && !echo.over {
                return Err(Property::FinishNeedsInput);
            }
            if shared.run.cancelled && ending != Ending::Cancelled {
                return Err(Property::CancelEnds);
            }
        }
        if waiting && shared.run.cancelled {
            return Err(Property::CancelEnds);
        }
        Ok(())
    }

    /// Settled when every task waits for the peer, or the lab has ended.
    /// A lab that stopped with the run still going is settled only while
    /// the others hold memory. The separate eventuality check requires
    /// the run to finish under fair release of that memory.
    fn settled(&self, world: &World) -> bool {
        let shared = lock(&world.shared);
        match world.run.state() {
            LabState::Running => world.waits(),
            LabState::Ended => true,
            LabState::Stalled => {
                shared.run.ending.is_none()
                    && shared
                        .memory
                        .as_ref()
                        .is_some_and(|memory| memory.others.is_some())
            }
        }
    }

    fn eventually(&self, world: &World) -> bool {
        lock(&world.shared).run.ending.is_some()
    }

    fn fair_choice(&self, _: &World, choice: &Choice) -> bool {
        *choice == Choice::Free
    }

    fn fair_pending(&self, world: &World) -> bool {
        lock(&world.shared)
            .memory
            .as_ref()
            .is_some_and(|memory| memory.others.is_some())
    }
}

/// The others charge all the room the budget has left.
fn fill(memory: &mut MemoryState) {
    let room = memory.budget.limit() - memory.budget.used();
    memory.others = memory.budget.charge(room);
    memory.fills -= 1;
}

/// The peer makes `choice`, inside the lab.
fn peer(shared: &Mutex<Shared>, choice: Choice) {
    let mut shared = lock(shared);
    let shared = &mut *shared;
    let (conn, echo) = (&mut shared.conn, &mut shared.echo);
    match choice {
        Choice::Turn | Choice::Wait | Choice::Tick => {}
        Choice::Send(n) => {
            for _ in 0..n {
                conn.inbox.push_back(conn.next);
                conn.next += 1;
            }
            conn.left -= n;
            conn.wake_reader();
        }
        Choice::Fin => {
            conn.fin = true;
            conn.wake_reader();
        }
        Choice::Read(n) => {
            conn.room += n;
            conn.wake_writer();
        }
        Choice::Reset => {
            conn.gone = true;
            conn.wake_all();
        }
        Choice::EndEarly => echo.end_early = true,
        Choice::StackReset => echo.reset_wanted = true,
        Choice::Pause => {
            echo.pause_wanted = true;
            echo.pauses -= 1;
        }
        Choice::Starve => echo.starve_wanted = true,
        Choice::ChildWaits => echo.child.begin = true,
        Choice::Fill => fill(shared.memory.as_mut().expect("memory to fill")),
        Choice::Free => {
            shared.memory.as_mut().expect("memory to free").others = None;
        }
        Choice::Cancel => {
            shared.run.cancelled = true;
            if let Some(region) = &shared.run.region {
                region.cancel();
            }
        }
    }
    // What the stack was asked to do, it does when it runs next: it wakes
    // itself for it, as a layer does for state that changes outside its
    // calls. The peer's moves and the budget's wake only what waits on them.
    let asked = matches!(
        choice,
        Choice::EndEarly | Choice::StackReset | Choice::Pause | Choice::Starve | Choice::ChildWaits
    );
    if let (true, Some(waker)) = (asked, &shared.echo.waker) {
        waker.wake_by_ref();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    /// Makes each of `moves` at the next point where every task waits,
    /// with the peer reading whatever waits to be written first, checking
    /// every state; then lets time pass until the lab ends.
    fn by_hand(model: &Stream, moves: &[Choice]) -> World {
        let mut world = model.start();
        let mut moves = moves.iter().copied();
        while world.run.state() == LabState::Running {
            let choice = {
                let shared = lock(&world.shared);
                if !world.idle.reached() || shared.run.ending.is_some() {
                    Choice::Turn
                } else if shared.conn.writer.is_some() {
                    Choice::Read(2)
                } else {
                    moves.next().unwrap_or(Choice::Wait)
                }
            };
            model.apply(&mut world, choice);
            assert_eq!(model.check(&world), Ok(()), "after {choice:?}");
        }
        world
    }

    /// One run by hand, so the properties are not met by a stack that
    /// never hears from its peer: the peer sends its bytes, reads them
    /// back, and ends its direction. The run finishes with every byte
    /// taken once, in order, and written back before the end.
    #[test]
    fn a_peer_that_sends_and_ends_gets_its_bytes_back() {
        let model = Stream::new(Setup::base());
        let world = by_hand(&model, &[Choice::Send(2), Choice::Fin]);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Ended);
        assert_eq!(shared.run.ending, Some(Ending::Finished));
        assert_eq!(shared.echo.took, [0, 1]);
        assert_eq!(shared.conn.took, shared.echo.wrote);
        assert_eq!(shared.echo.reported, 2);
        assert!(shared.conn.shut);
    }

    /// A peer that sends nothing has its input ended by the idle limit,
    /// no sooner than the limit, and the run ends idle.
    #[test]
    fn a_quiet_peer_is_ended_by_the_idle_limit() {
        let model = Stream::new(Setup::base());
        let world = by_hand(&model, &[]);
        let shared = lock(&world.shared);
        assert_eq!(shared.run.ending, Some(Ending::Idle));
        assert!(shared.echo.idled);
        let idle = model.setup.limits.idle.expect("an idle limit");
        assert!(shared.now() >= Instant::ZERO + idle);
    }

    #[test]
    fn a_rearming_runner_fails_termination_despite_idle_points() {
        let model = Stream::control(Wrong::RearmsForever);
        let report = explore(
            &model,
            Bounds {
                states: 2_000_000,
                depth: 100_000,
            },
        );
        let Verdict::Eventually { path, cycle } = report.verdict else {
            panic!("expected an endless runner: {report:?}");
        };
        assert!(!cycle.is_empty());
        let mut world = replay(&model, &path);
        for _ in 0..3 {
            let before = world.clock();
            let key = world.key();
            let mut idled = model.settled(&world);
            for &choice in &cycle {
                model.apply(&mut world, choice);
                assert_eq!(model.check(&world), Ok(()));
                assert!(!model.eventually(&world));
                idled |= world.idle.reached();
            }
            assert!(idled);
            assert!(world.clock() > before);
            assert_eq!(world.key(), key);
        }
    }
}
