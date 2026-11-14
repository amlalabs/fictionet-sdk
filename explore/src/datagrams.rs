//! The real datagram runner, [`fictionet::run::datagrams`], over a socket that
//! queues what arrives and may close, with a stack the shape of the Search
//! time server on top.
//!
//! A lab runs the runner in a region of its own, beside a peer task that
//! stands for everything outside: whenever every task waits, the explorer
//! chooses what happens next. A datagram may reach the socket, the socket
//! may close, other connections may fill the budget and give it back, so
//! that a datagram received meanwhile is dropped, and the run's region may
//! be cancelled. Or a millisecond passes, or nothing happens until the
//! next deadline.
//!
//! The runner has an idle limit a millisecond longer than the stack's
//! timer, so a run that nothing moves ends with it, and a run whose stack
//! waits on its timer does not.
//!
//! Each datagram says what the stack ([`Server`]) does with it
//! ([`Plan`]): answer it, say nothing, refuse the next datagrams until a
//! timer of its own fires and then send one of its own, or close the
//! socket, with one more datagram queued after the close. When it hears
//! that the socket closed it still owes more replies than the runner makes
//! rounds before it lets the world run, and it sends them one per round,
//! as a stack that drains a queue through one slot does.
//!
//! These properties are checked on every state ([`Property`]):
//!
//! - **InOrderOnce.** The stack takes every datagram the socket received,
//!   in order, once, except those dropped for want of memory; the runner
//!   receives only while it holds no datagram the stack has not taken;
//!   and when every task waits, it holds one only that the stack refused.
//! - **ReturnHasReason.** A run finishes only because the stack closed the
//!   socket or heard it close, and ends idle only once it has earned it
//!   (IdleNeedsQuiet).
//! - **SentInOrder.** Each datagram the stack hands down goes to the socket
//!   at once, once, in order, until the stack closes it.
//! - **NothingAfterEnd.** Nothing goes out after the stack closed the
//!   socket.
//! - **CloseFlushes.** When the socket closes, the stack hears it and sends
//!   everything it still has before the run finishes. Only the idle limit
//!   may end the run first, while the stack waits for memory to send.
//! - **CloseEnds.** Once the socket closed and the stack has sent
//!   everything it has, the run finishes before every task waits again,
//!   and does not wait for the idle limit.
//! - **IdleNeedsQuiet.** The idle limit ends the run only after no datagram
//!   came in or went out for the whole limit, while the runner held no
//!   datagram the stack refused. A wait for memory is quiet: a stack whose
//!   sends never fit ends with the idle limit. The stack here never hands
//!   a datagram back for memory, so a datagram the runner holds is always
//!   one the stack refused until its timer fires.
//! - **CancelEnds.** A run whose region is cancelled ends, with
//!   `StackError::Cancelled`, before every task waits again.
//!
//! On the graph: **TimerFires**, a timer the stack armed goes off, even if
//! no datagram comes, and once the socket closes the run ends. The
//! recurring target is a finished run or an open socket with no timer
//! armed. Other connections eventually release their memory. Idle points
//! alone do not discharge the timer or close obligations, and no cycle may
//! keep the clock still.
//!
//! # The key
//!
//! The key is everything the stack, the socket, the peer and the budget
//! hold, with times relative to now, the time IdleNeedsQuiet measures
//! from, the number of turns since the last move, and the runner's own
//! clock. The production runner leaves that clock, when its idle limit
//! started counting, in a [`DatagramProbe`] before each wait, behind the
//! `explore` feature. It changes only while the runner runs, so the last
//! one left is the runner's. The rest of what `run_datagrams` holds
//! follows from the key: the datagram it holds is what the socket handed
//! over less what the stack took and what was dropped; whether the socket
//! closed is whether the socket said so; it hands no datagram on for a
//! completion. Its count of waits, after which it lets the world run,
//! reaches its limit only under a stack that arms its timer for ever, a
//! control whose run never ends either way.
//!
//! What went out, as the socket and the stack each record it, is left out
//! of the key. A state in which the two records differ breaks SentInOrder
//! and is never merged, so in every state that is merged they are equal,
//! and what goes out later, and every later check, follows from the rest
//! of the key. Without them a stack that sends for ever comes back to a
//! state it was in.

use std::collections::VecDeque;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Poll, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, Charge, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Env, Layer,
    Top,
};
use fictionet::stdlib::network::DatagramSocket;
use fictionet::stdlib::services::stack::{
    self, DatagramEnd, DatagramLimits, DatagramProbe, DatagramReport, DatagramSnapshot, StackError,
};
use fictionet::time::{Instant, ms};
use fictionet::{AsyncState, Cx, RecvError, RunProc, Seed, world};

use crate::lab::{IdlePoint, LabRun, LabState};
use crate::runners::Never;
use crate::{Model, StateKey};

/// What the explored world may do: the constants of one exploration.
#[derive(Clone, Copy, Debug)]
pub struct Setup {
    /// Datagrams that reach the socket in all.
    pub datagrams: u8,
    /// Replies the stack still owes once it hears the socket close.
    pub backlog: u16,
    /// How long the stack's timer runs.
    pub delay: Duration,
    /// Datagrams may tell the stack to close the socket.
    pub stack_may_end: bool,
    /// How many times other connections may fill the budget.
    pub fills: u8,
    /// The runner's idle limit.
    pub limits: DatagramLimits,
}

impl Setup {
    /// Three datagrams, any plan for each, a backlog past the rounds the
    /// runner makes before it lets the world run, memory that may run out
    /// once, and an idle limit a millisecond past the stack's timer.
    pub fn base() -> Setup {
        Setup {
            datagrams: 3,
            backlog: 65,
            delay: ms(2),
            stack_may_end: true,
            fills: 1,
            limits: DatagramLimits { idle: ms(3) },
        }
    }

    /// How far back the runner's clock and the quiet time can reach: the
    /// longer of the idle limit and the stack's timer.
    pub fn horizon(&self) -> Duration {
        self.limits.idle.max(self.delay)
    }
}

/// The budget's limit: room for what the runner and the stack copy, until
/// the others fill it.
const LIMIT: usize = 4 * 1024;

/// What a datagram tells the stack to do with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
pub enum Plan {
    /// Answer it.
    Answer,
    /// Say nothing.
    Silent,
    /// Refuse datagrams until a timer fires, and then send one.
    Arm,
    /// Close the socket, with one more datagram queued after the close.
    Bye,
}

impl Plan {
    const ALL: [Plan; 4] = [Plan::Answer, Plan::Silent, Plan::Arm, Plan::Bye];

    fn byte(self) -> u8 {
        self as u8
    }

    fn of(byte: u8) -> Plan {
        Plan::ALL[usize::from(byte)]
    }
}

/// A property of the runner, checked on every state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// Every datagram received is taken in order, once, unless dropped;
    /// the runner receives only while it holds none; when every task
    /// waits, it holds one only that the stack refused.
    InOrderOnce,
    /// A run finishes only for the stack's close or the socket's, and ends
    /// idle only once it has earned it.
    ReturnHasReason,
    /// What the stack hands down goes out at once, once, in order.
    SentInOrder,
    /// Nothing goes out after the stack closed the socket.
    NothingAfterEnd,
    /// A socket that closes gets everything the stack still has before
    /// the run finishes.
    CloseFlushes,
    /// A socket that closed, once the stack sent everything it has, ends
    /// the run, finished, before every task waits again.
    CloseEnds,
    /// The idle limit ends the run only after the whole limit with no
    /// datagram in or out and none held.
    IdleNeedsQuiet,
    /// A cancelled run ends with `StackError::Cancelled` before every task
    /// waits again.
    CancelEnds,
}

/// How the run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
pub enum Ending {
    /// `DatagramEnd::Finished`.
    Finished,
    /// `DatagramEnd::Idle`.
    Idle,
    /// `StackError::Cancelled`.
    Cancelled,
    /// `StackError::Timer`, which the stack here never calls for.
    Timer,
    /// `StackError::Unmoved`, which the stack here never calls for.
    Unmoved,
}

/// One thing the environment may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
pub enum Choice {
    /// The lab takes its next turn.
    Turn,
    /// Every task waits and nothing happens: the lab moves its clock to
    /// the next deadline, or stops if there is none.
    Wait,
    /// Every task waits and a millisecond passes, or less if a deadline
    /// comes first: the peer acts between deadlines.
    Tick,
    /// A datagram with this plan reaches the socket.
    Arrive(Plan),
    /// The socket closes: it hands over what it queued, then says so.
    Close,
    /// The others charge the budget full.
    Fill,
    /// The others give back what they hold.
    Free,
    /// The run's region is cancelled.
    Cancel,
}

/// A datagram the stack sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
enum Out {
    /// The answer to a datagram.
    Reply(u8),
    /// The datagram its timer sends.
    Tick(u8),
    /// The datagram it queued after its close.
    Late(u8),
    /// One it owed when the socket closed.
    Owed(u16),
    /// Its close.
    End,
    /// The datagram a timer that arms itself again sends each time it
    /// fires.
    Again,
}

impl Out {
    fn bytes(self) -> [u8; 3] {
        let [hi, lo] = match self {
            Out::Owed(n) => n.to_be_bytes(),
            Out::Reply(n) | Out::Tick(n) | Out::Late(n) => [0, n],
            Out::End | Out::Again => [0, 0],
        };
        let kind = match self {
            Out::Reply(_) => 0,
            Out::Tick(_) => 1,
            Out::Late(_) => 2,
            Out::Owed(_) => 3,
            Out::End => 4,
            Out::Again => 5,
        };
        [kind, hi, lo]
    }

    fn of(bytes: &[u8]) -> Out {
        let n = u16::from_be_bytes([bytes[1], bytes[2]]);
        match bytes[0] {
            0 => Out::Reply(bytes[2]),
            1 => Out::Tick(bytes[2]),
            2 => Out::Late(bytes[2]),
            3 => Out::Owed(n),
            4 => Out::End,
            5 => Out::Again,
            kind => unreachable!("the stack sends no datagram of kind {kind}"),
        }
    }
}

/// What the world and the explorer share.
#[derive(fictionet_buf::Audit)]
struct Shared {
    socket: SocketState,
    server: ServerState,
    memory: MemoryState,
    run: RunState,
    truth: Truth,
    /// The move the peer makes at the next point where every task waits.
    next: Option<Choice>,
}

/// What IdleNeedsQuiet measures the runner against, kept at each point
/// where every task waits.
#[derive(Default, fictionet_buf::Audit)]
struct Truth {
    /// The first such point since a datagram last came in or went out
    /// that found the runner holding none. The socket clears it as a
    /// datagram passes.
    quiet_from: Option<Instant>,
    /// The idle limit ended the run too early.
    early_idle: bool,
}

fn lock(shared: &Mutex<Shared>) -> MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The socket, as the peer and the runner see it.
#[derive(Default, fictionet_buf::Audit)]
struct SocketState {
    /// Arrived and not yet received: each datagram's number and plan.
    queue: VecDeque<(u8, Plan)>,
    /// Datagrams that arrived, numbered from 1.
    arrived: u8,
    /// The peer closed it.
    closed: bool,
    /// Datagrams the runner received.
    received: u8,
    /// The runner was told it closed.
    told_closed: bool,
    /// What went out before the stack closed it, in order.
    sent: Vec<Out>,
    /// A receive came while the runner held a datagram.
    bad_receive: bool,
    /// Something went out after the stack closed it.
    after_end: bool,
    reader: Option<Waker>,
}

/// The stack's state, read by the explorer while the runner owns it.
#[derive(Default, fictionet_buf::Audit)]
struct ServerState {
    /// The datagrams it took, in order.
    seen: Vec<u8>,
    /// Its last answer to a datagram was `Blocked`.
    blocked: bool,
    /// Queued to be handed down.
    out: VecDeque<Out>,
    /// What it handed down before its close, in order.
    handed: Vec<Out>,
    /// It handed its close down.
    ended: bool,
    /// It heard that the socket closed.
    heard_end: bool,
    /// Replies it still owes.
    owe: u16,
    /// One it owed is queued and not yet handed down.
    slot: bool,
    /// When its timer fires; it refuses datagrams until then. The layer's
    /// own note of what it armed, which the driver's table also holds.
    timer: Option<Instant>,
    ticks: u8,
    /// A copy it made for a datagram was refused, and it waits for memory.
    waits: bool,
}

/// The budget, and what the others hold of it.
#[derive(fictionet_buf::Audit)]
struct MemoryState {
    budget: Budget,
    others: Option<Charge>,
    fills: u8,
    /// Datagrams the runner dropped for want of memory, by number.
    dropped: Vec<u8>,
}

/// The run, as the explorer sees it.
#[derive(Default)]
struct RunState {
    ending: Option<Ending>,
    cancelled: bool,
    world: Option<Cx>,
    region: Option<Cx>,
    turns: u32,
}

impl fictionet_buf::Audit for RunState {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.ending.audit(held);
        if self.world.is_some() || self.region.is_some() {
            held.unseen::<Cx>();
        }
    }
}

impl Shared {
    fn now(&self) -> Instant {
        self.run.world.as_ref().map_or(Instant::ZERO, Cx::now)
    }

    /// The datagrams received, less those dropped, in order.
    fn kept(&self) -> impl Iterator<Item = u8> + '_ {
        (1..=self.socket.received).filter(|n| !self.memory.dropped.contains(n))
    }

    /// Datagrams the runner holds that the stack has not taken.
    fn held(&self) -> usize {
        self.kept().count().saturating_sub(self.server.seen.len())
    }

    /// The truth at a point where every task waits, as of now. A datagram
    /// the runner holds is under way; a wait for memory is not.
    fn settle(&mut self) {
        let now = self.now();
        if self.held() > 0 {
            self.truth.quiet_from = None;
        } else {
            self.truth.quiet_from.get_or_insert(now);
        }
    }

    /// Whether the socket closed and the stack heard it and has sent
    /// everything it had, so that nothing is left for the run to do.
    fn closed_and_flushed(&self) -> bool {
        let server = &self.server;
        self.socket.told_closed && server.heard_end && server.owe == 0 && server.out.is_empty()
    }
}

/// The address a datagram with number `n` comes from.
fn peer(n: u8) -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), u16::from(n))
}

const LOCAL: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 123);

/// The stack: a time server that answers, waits, closes and owes.
#[derive(fictionet_buf::Audit)]
pub struct Server {
    shared: Arc<Mutex<Shared>>,
    delay: Duration,
    backlog: u16,
    /// The control's wrong part: the timer arms itself again each time it
    /// fires, and sends a datagram each time.
    rearms: bool,
}

impl Server {
    fn fresh(&self) -> Self {
        lock(&self.shared).server = ServerState::default();
        Self {
            shared: self.shared.clone(),
            delay: self.delay,
            backlog: self.backlog,
            rearms: self.rearms,
        }
    }
}

impl Layer for Server {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Never;

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Never> {
        let server = &mut lock(&self.shared).server;
        Ok(match event {
            DatagramEvent::Datagram(datagram) if server.timer.is_some() => {
                server.blocked = true;
                Admit::Blocked(DatagramEvent::Datagram(datagram))
            }
            DatagramEvent::Datagram(datagram) => {
                server.blocked = false;
                let [n, plan] = datagram.payload() else {
                    panic!("every datagram is a number and a plan");
                };
                server.seen.push(*n);
                match Plan::of(*plan) {
                    Plan::Answer => server.out.push_back(Out::Reply(*n)),
                    Plan::Silent => {}
                    Plan::Arm => {
                        let at = env.now() + self.delay;
                        if env.arm((), at).is_ok() {
                            server.timer = Some(at);
                        }
                    }
                    Plan::Bye => {
                        server.out.push_back(Out::End);
                        server.out.push_back(Out::Late(*n));
                    }
                }
                Admit::Taken
            }
            DatagramEvent::Ended => {
                server.heard_end = true;
                server.owe = self.backlog;
                Admit::Taken
            }
            DatagramEvent::Sent(_) => Admit::Taken,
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
        let server = &mut lock(&self.shared).server;
        server.timer = None;
        if self.rearms {
            let at = env.now() + self.delay;
            if env.arm((), at).is_ok() {
                server.timer = Some(at);
            }
            // It sends so that the run is never idle: a quiet run would
            // end with the idle limit, and its timer must stay armed for
            // ever. Like a stack that drains one slot, it keeps at most one
            // of these waiting to go out, so a wait for memory does not
            // pile them up.
            if !server.out.contains(&Out::Again) {
                server.out.push_back(Out::Again);
            }
            return Ok(());
        }
        server.ticks += 1;
        server.out.push_back(Out::Tick(server.ticks));
        Ok(())
    }

    /// Queues one reply it owes, once the last one went down.
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Never> {
        let server = &mut lock(&self.shared).server;
        if server.owe == 0 || server.slot {
            return Ok(false);
        }
        server.out.push_back(Out::Owed(server.owe));
        server.owe -= 1;
        server.slot = true;
        env.made_output();
        Ok(true)
    }

    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<DatagramCommand<SocketAddr>> {
        let server = &mut lock(&self.shared).server;
        let out = *server.out.front()?;
        let command = match out {
            Out::End => {
                server.ended = true;
                DatagramCommand::End
            }
            _ => {
                let Some(payload) = Chunk::copy_of(env.budget(), &out.bytes()) else {
                    server.waits = true;
                    return None;
                };
                if !server.ended {
                    server.handed.push(out);
                }
                DatagramCommand::Send(Datagram::new(payload, peer(0)))
            }
        };
        server.waits = false;
        server.slot &= !matches!(out, Out::Owed(_));
        server.out.pop_front();
        Some(command)
    }

    fn take_event(&mut self) -> Option<std::convert::Infallible> {
        None
    }
}

/// The socket the runner receives from and sends to.
struct Socket {
    shared: Arc<Mutex<Shared>>,
}

impl DatagramSocket<AsyncState, RunProc> for Socket {
    fn poll_recv(
        &mut self,
        env: &mut world::Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        let mut shared = lock(&self.shared);
        let held = shared.held() > 0 || shared.socket.told_closed;
        let shared = &mut *shared;
        let socket = &mut shared.socket;
        // A receive that brings a datagram or the close while the runner
        // holds one, or after it was told the socket closed.
        socket.bad_receive |= held && (!socket.queue.is_empty() || socket.closed);
        if let Some((n, plan)) = socket.queue.pop_front() {
            socket.received += 1;
            shared.truth.quiet_from = None;
            return Poll::Ready(Ok((vec![n, plan.byte()], peer(n))));
        }
        if socket.closed {
            socket.told_closed = true;
            return Poll::Ready(Err(RecvError::Closed));
        }
        socket.reader = Some(env.task_waker());
        Poll::Pending
    }

    fn send_to(&mut self, _: &mut world::Env<'_, AsyncState, RunProc>, data: &[u8], _: SocketAddr) {
        let mut shared = lock(&self.shared);
        shared.truth.quiet_from = None;
        let ended = shared.server.ended;
        let socket = &mut shared.socket;
        if ended {
            socket.after_end = true;
        } else {
            socket.sent.push(Out::of(data));
        }
    }
}

/// Runs the real runner over the socket and the server under `limits`,
/// leaving its state in `probe`, and keeps how it ended.
async fn run(
    fcx: Cx,
    shared: Arc<Mutex<Shared>>,
    server: Server,
    wrong: Option<Wrong>,
    (limits, probe): (DatagramLimits, DatagramProbe),
) {
    let budget = lock(&shared).memory.budget.clone();
    let socket = Socket {
        shared: shared.clone(),
    };
    let reports = shared.clone();
    let report = move |report| {
        if let DatagramReport::Dropped { from, .. } = report {
            let n = u8::try_from(from.port()).expect("numbered from a port below 256");
            lock(&reports).memory.dropped.push(n);
        }
    };
    let result = match wrong {
        Some(Wrong::FreshConversation) => {
            fcx.run(fictionet::run::datagrams_recreated(
                &fcx,
                socket,
                LOCAL,
                (server, Server::fresh),
                budget,
                (limits, probe),
                report,
            ))
            .await
        }
        Some(Wrong::Runner(mutation)) => {
            fcx.run(fictionet::run::datagrams_explored(
                &fcx,
                socket,
                LOCAL,
                server,
                budget,
                (limits, Some(mutation), probe),
                report,
            ))
            .await
        }
        None | Some(Wrong::RearmsForever) => {
            fcx.run(fictionet::run::datagrams_explored(
                &fcx,
                socket,
                LOCAL,
                server,
                budget,
                (limits, None, probe),
                report,
            ))
            .await
        }
    };
    let ending = match result {
        Ok(DatagramEnd::Finished) => Ending::Finished,
        Ok(DatagramEnd::Idle) => Ending::Idle,
        Err(StackError::Cancelled) => Ending::Cancelled,
        Err(StackError::Timer { .. }) => Ending::Timer,
        Err(StackError::Unmoved { .. }) => Ending::Unmoved,
        // A panic of the explored stack is a failure of the exploration.
        Err(StackError::Panicked(note)) => std::panic::resume_unwind(note),
        Err(StackError::Layer(never)) => match never {},
    };
    let mut shared = lock(&shared);
    if ending == Ending::Idle {
        let now = fcx.now();
        shared.truth.early_idle = shared
            .truth
            .quiet_from
            .is_none_or(|quiet| now < quiet + limits.idle);
    }
    shared.run.ending = Some(ending);
}

/// The runner over one setup.
pub struct DatagramRun {
    /// What the world may do.
    pub setup: Setup,
    /// The control's wrong part, if any.
    pub wrong: Option<Wrong>,
}

/// One wrong part, each a control that must break what it names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrong {
    /// One rule turned off inside the production runner.
    Runner(stack::DatagramMutation),
    /// The production runner makes a fresh stack for every datagram it
    /// receives: InOrderOnce.
    FreshConversation,
    /// The stack arms its timer again each time it fires, and sends a
    /// datagram each time so that the idle limit never ends the run: its
    /// timer stays armed for ever, against TimerFires.
    RearmsForever,
}

impl DatagramRun {
    /// The production runner with every rule intact.
    pub fn new(setup: Setup) -> Self {
        Self { setup, wrong: None }
    }

    /// The base setup with one wrong part.
    pub fn control(wrong: Wrong) -> Self {
        Self {
            setup: Setup::base(),
            wrong: Some(wrong),
        }
    }
}

/// A lab of the runner and its peer, between two turns.
pub struct World {
    run: LabRun,
    shared: Arc<Mutex<Shared>>,
    idle: IdlePoint,
    horizon: Duration,
    /// Where the runner leaves its state before each wait.
    probe: DatagramProbe,
}

/// What a state means. Every time is relative to now. What went out is
/// left out, as the module's notes say.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    lab: LabState,
    idle: bool,
    ending: Option<Ending>,
    cancelled: bool,
    turns: u32,
    /// The runner's own clock, as it left it before its last wait.
    runner: Option<DatagramSnapshot>,
    socket: SocketKey,
    server: ServerKey,
    memory: (usize, usize, u8, Vec<u8>),
    /// How long the run has been quiet, up to the horizon, and whether the
    /// idle limit ended it too early.
    truth: (Option<Duration>, bool),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct SocketKey {
    queue: Vec<(u8, Plan)>,
    arrived: u8,
    closed: bool,
    received: u8,
    told_closed: bool,
    bad_receive: bool,
    after_end: bool,
    reading: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ServerKey {
    seen: Vec<u8>,
    blocked: bool,
    out: Vec<Out>,
    ended: bool,
    heard_end: bool,
    owe: u16,
    slot: bool,
    timer: Option<Duration>,
    ticks: u8,
    waits: bool,
}

impl StateKey for World {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let shared = lock(&self.shared);
        let now = shared.now();
        let (socket, server, memory) = (&shared.socket, &shared.server, &shared.memory);
        Key {
            lab: self.run.state(),
            idle: self.idle.reached(),
            ending: shared.run.ending,
            cancelled: shared.run.cancelled,
            turns: shared.run.turns,
            runner: self.probe.snapshot(now, self.horizon),
            socket: SocketKey {
                queue: socket.queue.iter().copied().collect(),
                arrived: socket.arrived,
                closed: socket.closed,
                received: socket.received,
                told_closed: socket.told_closed,
                bad_receive: socket.bad_receive,
                after_end: socket.after_end,
                reading: socket.reader.is_some(),
            },
            server: ServerKey {
                seen: server.seen.clone(),
                blocked: server.blocked,
                out: server.out.iter().copied().collect(),
                ended: server.ended,
                heard_end: server.heard_end,
                owe: server.owe,
                slot: server.slot,
                timer: server
                    .timer
                    .map(|at| at.since_start().saturating_sub(now.since_start())),
                ticks: server.ticks,
                waits: server.waits,
            },
            memory: (
                memory.budget.used(),
                memory.others.as_ref().map_or(0, Charge::bytes),
                memory.fills,
                memory.dropped.clone(),
            ),
            truth: (
                shared.truth.quiet_from.map(|at| {
                    now.since_start()
                        .saturating_sub(at.since_start())
                        .min(self.horizon)
                }),
                shared.truth.early_idle,
            ),
        }
    }

    fn clock(&self) -> Instant {
        lock(&self.shared).now()
    }
}

impl Model for DatagramRun {
    type State = World;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> World {
        let setup = self.setup;
        let wrong = self.wrong;
        let shared = Arc::new(Mutex::new(Shared {
            socket: SocketState::default(),
            server: ServerState::default(),
            memory: MemoryState {
                budget: Budget::new(LIMIT),
                others: None,
                fills: setup.fills,
                dropped: Vec::new(),
            },
            run: RunState::default(),
            truth: Truth::default(),
            next: None,
        }));
        let idle = IdlePoint::default();
        let probe = DatagramProbe::default();
        let server = Server {
            shared: shared.clone(),
            delay: setup.delay,
            backlog: setup.backlog,
            rearms: wrong == Some(Wrong::RearmsForever),
        };
        let world = {
            let (shared, idle, probe) = (shared.clone(), idle.clone(), probe.clone());
            move |fcx: Cx| async move {
                lock(&shared).run.world = Some(fcx.clone());
                let runner = shared.clone();
                fcx.spawn(move |fcx| async move {
                    // A region of its own, so that cancelling it stops the
                    // run and nothing else.
                    let _ = fcx
                        .region(|region| async move {
                            lock(&runner).run.region = Some(region.clone());
                            run(region, runner, server, wrong, (setup.limits, probe)).await;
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
                            move_peer(&shared, choice);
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
        }
    }

    fn choices(&self, world: &World, out: &mut Vec<Choice>) {
        if world.run.state() != LabState::Running {
            return;
        }
        let shared = lock(&world.shared);
        if !world.idle.reached() || shared.run.ending.is_some() {
            out.push(Choice::Turn);
            return;
        }
        let (socket, memory) = (&shared.socket, &shared.memory);
        if !socket.closed && socket.arrived < self.setup.datagrams {
            out.extend(
                Plan::ALL
                    .into_iter()
                    .filter(|plan| self.setup.stack_may_end || *plan != Plan::Bye)
                    .map(Choice::Arrive),
            );
        }
        if !socket.closed {
            out.push(Choice::Close);
        }
        if memory.others.is_none() && memory.fills > 0 {
            out.push(Choice::Fill);
        }
        if memory.others.is_some() {
            out.push(Choice::Free);
        }
        if !shared.run.cancelled {
            out.push(Choice::Cancel);
        }
        // Time passing last, so that the search tries every move first.
        // Keep the environment's outstanding release available. Ticks
        // still allow it to delay the release while time advances.
        if memory.others.is_none() {
            out.push(Choice::Wait);
        }
        out.push(Choice::Tick);
    }

    fn apply(&self, world: &mut World, choice: Choice) {
        {
            let mut shared = lock(&world.shared);
            if choice == Choice::Turn {
                shared.run.turns += 1;
            } else {
                shared.run.turns = 0;
                shared.next = (choice != Choice::Wait).then_some(choice);
            }
        }
        world.idle.clear();
        world.run.turn();
        let mut shared = lock(&world.shared);
        if world.idle.reached() && shared.run.ending.is_none() {
            shared.settle();
        }
    }

    fn check(&self, world: &World) -> Result<(), Property> {
        let shared = lock(&world.shared);
        let (socket, server) = (&shared.socket, &shared.server);
        let waiting = world.idle.reached() && shared.run.ending.is_none();
        let prefix = server
            .seen
            .iter()
            .copied()
            .eq(shared.kept().take(server.seen.len()));
        let held = shared.held();
        let refused_only = match held {
            0 => socket.queue.is_empty(),
            1 => server.blocked,
            _ => false,
        };
        let end_heard = !socket.told_closed || server.heard_end;
        if socket.bad_receive || !prefix || held > 1 || (waiting && !(refused_only && end_heard)) {
            return Err(Property::InOrderOnce);
        }
        let drained = server.out.is_empty() || server.waits;
        if socket.sent != server.handed || (waiting && !drained) {
            return Err(Property::SentInOrder);
        }
        if socket.after_end {
            return Err(Property::NothingAfterEnd);
        }
        if shared.truth.early_idle {
            return Err(Property::IdleNeedsQuiet);
        }
        // A run with nothing left to do after the close finishes at once:
        // it neither waits nor ends with the idle limit.
        let closed_and_flushed = shared.closed_and_flushed();
        if closed_and_flushed && (waiting || shared.run.ending == Some(Ending::Idle)) {
            return Err(Property::CloseEnds);
        }
        if let Some(ending) = shared.run.ending {
            let reason = match ending {
                Ending::Finished => server.heard_end || server.ended,
                Ending::Idle => !shared.truth.early_idle,
                Ending::Cancelled => shared.run.cancelled,
                Ending::Timer | Ending::Unmoved => false,
            };
            if !reason {
                return Err(Property::ReturnHasReason);
            }
            let flushed = server.owe == 0 && server.out.is_empty();
            if ending == Ending::Finished && server.heard_end && !server.ended && !flushed {
                return Err(Property::CloseFlushes);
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
    /// A lab that stopped with the run still going is settled while the
    /// run waits for datagrams on an open socket with no timer armed, or
    /// for memory the others hold, which they give back in a fair world.
    fn settled(&self, world: &World) -> bool {
        let shared = lock(&world.shared);
        match world.run.state() {
            LabState::Running => world.idle.reached(),
            LabState::Ended => true,
            LabState::Stalled => {
                shared.run.ending.is_none()
                    && ((!shared.socket.closed && shared.server.timer.is_none())
                        || shared.memory.others.is_some())
            }
        }
    }

    fn recurring(&self, world: &World) -> bool {
        let shared = lock(&world.shared);
        shared.run.ending.is_some() || (!shared.socket.closed && shared.server.timer.is_none())
    }

    fn fair_choice(&self, _: &World, choice: &Choice) -> bool {
        *choice == Choice::Free
    }

    fn fair_pending(&self, world: &World) -> bool {
        lock(&world.shared).memory.others.is_some()
    }
}

/// The peer makes `choice`, inside the lab.
fn move_peer(shared: &Mutex<Shared>, choice: Choice) {
    let mut shared = lock(shared);
    let shared = &mut *shared;
    let socket = &mut shared.socket;
    match choice {
        Choice::Turn | Choice::Wait | Choice::Tick => {}
        Choice::Arrive(plan) => {
            socket.arrived += 1;
            socket.queue.push_back((socket.arrived, plan));
        }
        Choice::Close => socket.closed = true,
        Choice::Fill => {
            let memory = &mut shared.memory;
            let room = memory.budget.limit() - memory.budget.used();
            memory.others = memory.budget.charge(room);
            memory.fills -= 1;
        }
        Choice::Free => shared.memory.others = None,
        Choice::Cancel => {
            shared.run.cancelled = true;
            if let Some(region) = &shared.run.region {
                region.cancel();
            }
        }
    }
    if let Some(reader) = shared.socket.reader.take() {
        reader.wake();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Makes each of `moves` at the next point where every task waits,
    /// checking every state, then lets time pass until the lab ends.
    fn by_hand(model: &DatagramRun, moves: &[Choice]) -> World {
        let mut world = model.start();
        let mut moves = moves.iter().copied();
        while world.run.state() == LabState::Running {
            let choice = {
                let shared = lock(&world.shared);
                if !world.idle.reached() || shared.run.ending.is_some() {
                    Choice::Turn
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
    /// never hears from its peer: a datagram to answer, then the close.
    /// The run finishes with the answer and every owed reply sent, each
    /// once, in the order the stack handed them down.
    #[test]
    fn a_closed_socket_gets_the_answer_and_every_owed_reply() {
        let model = DatagramRun::new(Setup::base());
        let world = by_hand(&model, &[Choice::Arrive(Plan::Answer), Choice::Close]);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Ended);
        assert_eq!(shared.run.ending, Some(Ending::Finished));
        assert_eq!(shared.server.seen, [1]);
        assert_eq!(shared.server.owe, 0);
        assert_eq!(
            shared.server.handed.len(),
            1 + usize::from(model.setup.backlog)
        );
        assert_eq!(shared.socket.sent, shared.server.handed);
    }

    /// A datagram that tells the stack to wait holds the next one up until
    /// the stack's timer goes off, with no datagram coming; then the next
    /// one is taken, and the socket's close ends the run.
    #[test]
    fn a_waiting_stack_takes_the_next_datagram_after_its_timer() {
        let model = DatagramRun::new(Setup::base());
        let moves = [
            Choice::Arrive(Plan::Arm),
            Choice::Arrive(Plan::Silent),
            Choice::Wait,
            Choice::Close,
        ];
        let world = by_hand(&model, &moves);
        let shared = lock(&world.shared);
        assert_eq!(shared.run.ending, Some(Ending::Finished));
        assert_eq!(shared.server.seen, [1, 2]);
        assert_eq!(shared.server.ticks, 1);
    }

    /// One run by hand, so IdleNeedsQuiet is not met by a run that never
    /// idles: a millisecond in, a datagram the stack says nothing to, and
    /// then nothing more. The idle limit ends the run, no sooner than the
    /// whole limit after that datagram came in.
    #[test]
    fn a_quiet_run_ends_at_its_idle_limit_after_the_last_datagram() {
        let model = DatagramRun::new(Setup::base());
        let world = by_hand(&model, &[Choice::Tick, Choice::Arrive(Plan::Silent)]);
        let shared = lock(&world.shared);
        assert_eq!(shared.run.ending, Some(Ending::Idle));
        assert_eq!(shared.server.seen, [1]);
        assert!(shared.now() >= Instant::ZERO + ms(1) + model.setup.limits.idle);
    }
}
