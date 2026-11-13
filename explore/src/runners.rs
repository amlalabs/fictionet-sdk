//! The real stack runners over a family of layers that treat their timers
//! in different ways.
//!
//! [`stack::datagrams`] and [`stack::stream`] run a layer stack inside a
//! lab, over a socket or a connection that the explorer feeds. The layer is
//! one of the family in [`Kind`]: two act on every timer that comes due,
//! and three keep a due timer and do nothing for it. A peer task stands for
//! the environment. Whenever every task waits, the peer delivers one more
//! input, closes its side, or lets time pass, as the explorer chooses.
//!
//! The property is that no cycle keeps the clock still, and that a run
//! ends the way its layer calls for: a layer that acts on every timer ends
//! with [`Ending::Finished`] once its peer closes, and a layer that kept a
//! due timer and did nothing for it is ended by its runner with
//! `StackError::Timer`, which the deadline rule adds. A lab that stalls
//! while the layer has a timer armed and its run is still going has lost
//! that timer's wake, and the explorer reports it as a deadlock.
//! The recurring target additionally requires a finished run or an open
//! carrier with no timer armed, even across cycles containing idle points.
//!
//! Before the deadline rule, the runners spun on such a layer: the timer
//! was due, so the runner's wait for it ended at once, the layer did
//! nothing, and the runner waited again, with the lab's clock never moving.
//! The explorer reported that as a cycle with the clock still.

use std::collections::VecDeque;
use std::future::{Future, poll_fn};
use std::marker::PhantomData;
use std::net::{Ipv4Addr, SocketAddr};
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, CommandOf, Datagram, DatagramCommand, DatagramEvent,
    Datagrams, Env, EventOf, Layer, Port, StreamCommand, StreamEvent, TimerFault, Top,
};
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, DatagramSocket};
use fictionet::stdlib::services::stack::{self, DatagramEnd, StackError, StreamEnd, StreamLimits};
use fictionet::time::{Instant, ms};
use fictionet::{Cx, RecvError, Seed};

use crate::lab::{IdlePoint, LabRun, LabState};
use crate::{Model, StateKey};

/// How a layer of the family treats its timer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// Arms a timer 1 ms after an input, and answers once when it fires.
    Answers,
    /// Fires 1 ms after the start and 1 ms after that, answering each
    /// time, then stops.
    Ticks,
    /// Has a timer due from the start, and does nothing for it.
    IdleOnDue,
    /// Has no timer until an input comes, then one due at once, and does
    /// nothing for it.
    IdleAfterInput,
    /// Keeps one timer due for ever and works for it once at each instant,
    /// declining it until time moves.
    OncePerTime,
    /// Arms a timer 1 ms after an input, as [`Kind::Answers`] does, but
    /// never declares it as its deadline, so the runner never sleeps until
    /// it. This is a control: the lab stalls with the timer armed, and the
    /// explorer must report a deadlock.
    Undeclared,
    /// Arms a timer 1 ms after the start and again 1 ms after each firing,
    /// for ever. This is a control: time moves and the runner fires every
    /// timer, but the layer always has one armed, so the recurring target
    /// is never met again and the explorer must report it.
    RearmsForever,
}

impl Kind {
    /// The family the property is about. [`Kind::Undeclared`], the
    /// control, is left out.
    pub const ALL: [Kind; 5] = [
        Kind::Answers,
        Kind::Ticks,
        Kind::IdleOnDue,
        Kind::IdleAfterInput,
        Kind::OncePerTime,
    ];

    /// Whether the layer may keep a due timer and do nothing for it.
    pub fn faulty(self) -> bool {
        matches!(
            self,
            Kind::IdleOnDue | Kind::IdleAfterInput | Kind::OncePerTime
        )
    }
}

/// How a runner returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ending {
    /// `StackError::Timer` with `TimerFault::DueAndIdle`: the ending a layer
    /// that kept a due timer and did nothing for it calls for.
    DueAndIdle,
    /// `StackError::Timer` with `TimerFault::TerminalWithDeadline`, which no
    /// layer of the family calls for.
    TerminalWithDeadline,
    /// `DatagramEnd::Finished` or `StreamEnd::Finished`.
    Finished,
    /// `StreamEnd::Idle`.
    Idle,
    /// `StreamEnd::Reset`.
    Reset,
    /// `DatagramEnd::Budget` or `StreamEnd::Budget`.
    Budget,
    /// `StreamEnd::Conn`.
    Conn,
    /// `StackError::Cancelled`.
    Cancelled,
}

impl Ending {
    fn of<T>(result: Result<T, StackError<Never>>, end: impl FnOnce(T) -> Ending) -> Ending {
        match result {
            Ok(done) => end(done),
            Err(StackError::Cancelled) => Ending::Cancelled,
            Err(StackError::Layer(never)) => match never {},
            Err(StackError::Timer { fault, .. }) => match fault {
                TimerFault::DueAndIdle => Ending::DueAndIdle,
                TimerFault::TerminalWithDeadline => Ending::TerminalWithDeadline,
            },
        }
    }

    /// Whether a run that ended so ended as its layer calls for, given
    /// whether the layer kept a due timer and did nothing for it.
    fn as_called_for(self, stuck: bool) -> bool {
        match self {
            Ending::Finished => !stuck,
            Ending::DueAndIdle => stuck,
            Ending::TerminalWithDeadline => false,
            Ending::Idle | Ending::Reset | Ending::Budget | Ending::Conn | Ending::Cancelled => {
                false
            }
        }
    }
}

/// The family's error: they never give up on a connection.
#[derive(Debug)]
pub enum Never {}

/// A runner, and the carrier it runs a layer over.
pub trait Carrier: Send + 'static {
    /// The port the layer runs over.
    type Port: Port;

    /// The runner's name, for reports.
    const NAME: &'static str;

    /// What an event from the carrier is to the layer.
    fn input(event: EventOf<Self::Port>) -> Input;

    /// A command that sends `payload` to the peer.
    fn reply(payload: Chunk) -> CommandOf<Self::Port>;

    /// The command that ends the layer's side.
    fn end() -> CommandOf<Self::Port>;

    /// Runs `layer` with the real runner, over a carrier that `shared`
    /// feeds and records, until the runner returns.
    fn run(
        fcx: Cx,
        shared: Arc<Mutex<Shared>>,
        layer: Probe<Self>,
    ) -> impl Future<Output = Ending> + Send
    where
        Self: Sized;
}

/// What an event from the carrier is to a layer of the family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Bytes or a datagram from the peer.
    Data,
    /// The peer will send nothing more.
    Ended,
    /// Anything else, such as a write completion.
    Other,
}

/// [`stack::datagrams`] over a socket.
pub struct DatagramRunner;

/// [`stack::stream`] over a connection, with no idle or write limit.
pub struct StreamRunner;

const LOCAL: SocketAddr = SocketAddr::new(std::net::IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 7);
const PEER: SocketAddr = SocketAddr::new(std::net::IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 9);

impl Carrier for DatagramRunner {
    type Port = Datagrams<SocketAddr>;
    const NAME: &'static str = "the datagram runner";

    fn input(event: DatagramEvent<SocketAddr>) -> Input {
        match event {
            DatagramEvent::Datagram(_) => Input::Data,
            DatagramEvent::Ended => Input::Ended,
            DatagramEvent::Sent(_) => Input::Other,
        }
    }

    fn reply(payload: Chunk) -> DatagramCommand<SocketAddr> {
        DatagramCommand::Send(Datagram::new(payload, PEER))
    }

    fn end() -> DatagramCommand<SocketAddr> {
        DatagramCommand::End
    }

    async fn run(fcx: Cx, shared: Arc<Mutex<Shared>>, layer: Probe<Self>) -> Ending {
        let socket = Socket { shared };
        let result =
            stack::datagrams(&fcx, socket, LOCAL, layer, Budget::unlimited(), |_| {}).await;
        Ending::of(result, |end| match end {
            DatagramEnd::Finished => Ending::Finished,
            DatagramEnd::Budget(_) => Ending::Budget,
        })
    }
}

impl Carrier for StreamRunner {
    type Port = ByteStream;
    const NAME: &'static str = "the stream runner";

    fn input(event: StreamEvent) -> Input {
        match event {
            StreamEvent::Data(_) => Input::Data,
            StreamEvent::Ended | StreamEvent::Reset => Input::Ended,
            StreamEvent::Written(_)
            | StreamEvent::ReceiveReset(_)
            | StreamEvent::SendStopped(_) => Input::Other,
        }
    }

    fn reply(payload: Chunk) -> StreamCommand {
        StreamCommand::Write(payload)
    }

    fn end() -> StreamCommand {
        StreamCommand::End
    }

    async fn run(fcx: Cx, shared: Arc<Mutex<Shared>>, layer: Probe<Self>) -> Ending {
        let pipe = Pipe { shared };
        let limits = StreamLimits {
            idle: None,
            write_timeout: None,
        };
        let info = ConnInfo::default();
        let result = stack::stream(
            &fcx,
            pipe,
            &info,
            layer,
            Budget::unlimited(),
            limits,
            |_| {},
        )
        .await;
        Ending::of(result, |end| match end {
            StreamEnd::Finished => Ending::Finished,
            StreamEnd::Idle => Ending::Idle,
            StreamEnd::Reset => Ending::Reset,
            StreamEnd::Budget(_) => Ending::Budget,
            StreamEnd::Conn(_) => Ending::Conn,
        })
    }
}

/// What the world and the explorer share: the layer's state, the carrier,
/// the peer, and what ran in the last turn.
pub struct Shared {
    layer: LayerState,
    carrier: CarrierState,
    peer: Peer,
    ran: Ran,
    ending: Option<Ending>,
    fcx: Option<Cx>,
}

fn lock(shared: &Mutex<Shared>) -> MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// A layer of the family. Its state lives in [`Shared`], so the explorer
/// reads it while the runner owns the layer.
pub struct Probe<C> {
    shared: Arc<Mutex<Shared>>,
    carrier: PhantomData<fn() -> C>,
}

/// The state of a layer of the family.
struct LayerState {
    kind: Kind,
    armed: Option<Instant>,
    /// Replies owed to the peer.
    replies: u8,
    end: End,
    /// The instant at which an [`Kind::OncePerTime`] layer last worked.
    worked: Option<Instant>,
    /// Timers a [`Kind::Ticks`] layer has acted on.
    ticks: u8,
    /// It was offered a due timer and did nothing for it.
    stuck: bool,
}

/// How far a layer is with ending its side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum End {
    /// Open.
    Open,
    /// Its input ended: it ends its side once it owes nothing and has no
    /// timer.
    Wanted,
    /// It handed over the command that ends its side.
    Sent,
}

impl LayerState {
    fn new(kind: Kind) -> LayerState {
        let armed = match kind {
            Kind::Ticks | Kind::RearmsForever => Some(Instant::ZERO + ms(1)),
            Kind::IdleOnDue | Kind::OncePerTime => Some(Instant::ZERO),
            Kind::Answers | Kind::IdleAfterInput | Kind::Undeclared => None,
        };
        LayerState {
            kind,
            armed,
            replies: 0,
            end: End::Open,
            worked: None,
            ticks: 0,
            stuck: false,
        }
    }

    fn input(&mut self, now: Instant) {
        match self.kind {
            Kind::Answers | Kind::Undeclared => {
                self.armed.get_or_insert(now + ms(1));
            }
            Kind::IdleAfterInput => self.armed = Some(now),
            Kind::Ticks | Kind::IdleOnDue | Kind::OncePerTime | Kind::RearmsForever => {}
        }
    }

    /// The due timer: whether the layer did anything for it.
    fn timer(&mut self, now: Instant) -> bool {
        match self.kind {
            Kind::Answers | Kind::Undeclared => {
                self.armed = None;
                self.replies += 1;
                true
            }
            Kind::Ticks => {
                self.ticks += 1;
                self.replies += 1;
                self.armed = (self.ticks < 2).then(|| now + ms(1));
                true
            }
            Kind::RearmsForever => {
                self.armed = Some(now + ms(1));
                true
            }
            Kind::IdleOnDue | Kind::IdleAfterInput => {
                self.stuck = true;
                false
            }
            Kind::OncePerTime if self.worked == Some(now) => {
                self.stuck = true;
                false
            }
            Kind::OncePerTime => {
                self.worked = Some(now);
                true
            }
        }
    }
}

impl<C: Carrier> Layer for Probe<C> {
    type Lower = C::Port;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Never;

    fn is_terminal(&self) -> bool {
        lock(&self.shared).layer.end == End::Sent
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: EventOf<C::Port>,
    ) -> Result<Admit<EventOf<C::Port>>, Never> {
        let mut shared = lock(&self.shared);
        shared.ran.layer = true;
        match C::input(event) {
            Input::Data => shared.layer.input(env.now()),
            Input::Ended if shared.layer.end == End::Open => shared.layer.end = End::Wanted,
            Input::Ended | Input::Other => {}
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: std::convert::Infallible,
    ) -> Result<Admit<std::convert::Infallible>, Never> {
        match command {}
    }

    fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<bool, Never> {
        let mut shared = lock(&self.shared);
        shared.ran.layer = true;
        Ok(shared.layer.timer(env.now()))
    }

    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<CommandOf<C::Port>> {
        let mut shared = lock(&self.shared);
        shared.ran.layer = true;
        let layer = &mut shared.layer;
        if layer.replies > 0 {
            let payload = Chunk::copy_of(env.budget(), b"r")?;
            layer.replies -= 1;
            return Some(C::reply(payload));
        }
        if layer.end == End::Wanted && layer.armed.is_none() {
            layer.end = End::Sent;
            return Some(C::end());
        }
        None
    }

    fn take_event(&mut self) -> Option<std::convert::Infallible> {
        None
    }

    fn deadline(&self) -> Option<(Instant, ())> {
        let shared = lock(&self.shared);
        match shared.layer.kind {
            Kind::Undeclared => None,
            Kind::Answers
            | Kind::Ticks
            | Kind::IdleOnDue
            | Kind::IdleAfterInput
            | Kind::OncePerTime
            | Kind::RearmsForever => shared.layer.armed.map(|at| (at, ())),
        }
    }
}

/// The far side of the carrier, as the peer and the runner see it.
#[derive(Default)]
struct CarrierState {
    /// Datagrams of one byte each, or bytes, from the peer.
    inbox: VecDeque<u8>,
    /// The peer closed its side.
    closed: bool,
    /// Datagrams sent, or writes taken, from the layer.
    sent: u8,
    /// The layer's side was shut down.
    shut: bool,
    /// The runner waiting for input.
    reader: Option<Waker>,
}

impl CarrierState {
    fn read(&mut self, cx: &mut Context<'_>) -> Poll<Option<u8>> {
        if let Some(byte) = self.inbox.pop_front() {
            return Poll::Ready(Some(byte));
        }
        if self.closed {
            return Poll::Ready(None);
        }
        self.reader = Some(cx.waker().clone());
        Poll::Pending
    }

    fn wake(&mut self) {
        if let Some(reader) = self.reader.take() {
            reader.wake();
        }
    }
}

/// A datagram socket the peer feeds.
struct Socket {
    shared: Arc<Mutex<Shared>>,
}

impl DatagramSocket for Socket {
    fn recv(
        &mut self,
        _: &Cx,
    ) -> impl Future<Output = Result<(Vec<u8>, SocketAddr), RecvError>> + Send {
        let shared = self.shared.clone();
        poll_fn(move |cx| {
            let mut shared = lock(&shared);
            shared.ran.carrier = true;
            shared.carrier.read(cx).map(|byte| match byte {
                Some(byte) => Ok((vec![byte], PEER)),
                None => Err(RecvError::Closed),
            })
        })
    }

    fn send_to(&mut self, _: &[u8], _: SocketAddr) {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.sent += 1;
    }
}

/// A connection the peer feeds.
struct Pipe {
    shared: Arc<Mutex<Shared>>,
}

impl Connection for Pipe {
    fn poll_read(
        &mut self,
        _: &Cx,
        cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        let mut read = 0;
        while read < buf.len() {
            match shared.carrier.read(cx) {
                Poll::Ready(Some(byte)) => {
                    buf[read] = byte;
                    read += 1;
                }
                // Bytes read before the end, or before a wait, come first.
                Poll::Ready(None) | Poll::Pending if read > 0 => break,
                Poll::Ready(None) => return Poll::Ready(Ok(0)),
                Poll::Pending => return Poll::Pending,
            }
        }
        Poll::Ready(Ok(read))
    }

    fn poll_write(
        &mut self,
        _: &Cx,
        _: &mut Context<'_>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.sent += 1;
        Poll::Ready(Ok(data.len()))
    }

    fn poll_shutdown(&mut self, _: &Cx, _: &mut Context<'_>) -> Poll<Result<(), ConnError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.shut = true;
        Poll::Ready(Ok(()))
    }
}

/// The peer: how many inputs it may still send, and what it does at the
/// next point where every task waits.
struct Peer {
    left: u8,
    next: Option<Move>,
}

/// What the peer does when every task waits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Move {
    Deliver,
    Close,
}

/// Which parts of the world ran in a turn.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ran {
    /// The peer, which is the world's root task.
    peer: bool,
    /// Any entry point of the layer.
    layer: bool,
    /// The socket or connection.
    carrier: bool,
}

/// One thing the environment may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The lab takes its next turn.
    Turn,
    /// Every task waits: the peer sends one more datagram or byte, and the
    /// lab takes its next turn.
    Deliver,
    /// Every task waits: the peer closes its side, and the lab takes its
    /// next turn.
    Close,
    /// Every task waits: the peer does nothing, and the lab takes its next
    /// turn, which moves the clock.
    Wait,
}

/// One runner over one layer of the family, with a peer that may send up
/// to `inputs` inputs and close.
pub struct Runner<C> {
    /// The layer.
    pub kind: Kind,
    /// How many inputs the peer may send.
    pub inputs: u8,
    carrier: PhantomData<fn() -> C>,
}

impl<C> Runner<C> {
    /// The runner over a layer of `kind`, with a peer that may send up to
    /// `inputs` inputs.
    pub fn new(kind: Kind, inputs: u8) -> Runner<C> {
        Runner {
            kind,
            inputs,
            carrier: PhantomData,
        }
    }
}

/// A lab of the runner and its peer, between two turns.
pub struct World {
    run: LabRun,
    shared: Arc<Mutex<Shared>>,
    idle: IdlePoint,
}

/// What a state of the world means.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    lab: LabState,
    idle: bool,
    ran: Ran,
    ending: Option<Ending>,
    /// The layer's timer, relative to now: zero when due.
    armed: Option<Duration>,
    replies: u8,
    end: End,
    worked_now: bool,
    ticks: u8,
    stuck: bool,
    inbox: usize,
    closed: bool,
    sent: u8,
    shut: bool,
    left: u8,
}

impl StateKey for World {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let now = self.clock();
        let shared = lock(&self.shared);
        let (layer, carrier) = (&shared.layer, &shared.carrier);
        Key {
            lab: self.run.state(),
            idle: self.idle.reached(),
            ran: shared.ran,
            ending: shared.ending,
            armed: layer
                .armed
                .map(|at| at.since_start().saturating_sub(now.since_start())),
            replies: layer.replies,
            end: layer.end,
            worked_now: layer.worked == Some(now),
            ticks: layer.ticks,
            stuck: layer.stuck,
            inbox: carrier.inbox.len(),
            closed: carrier.closed,
            sent: carrier.sent,
            shut: carrier.shut,
            left: shared.peer.left,
        }
    }

    fn clock(&self) -> Instant {
        lock(&self.shared)
            .fcx
            .as_ref()
            .map_or(Instant::ZERO, Cx::now)
    }
}

/// Why a state is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// The run ended in a way its layer does not call for.
    Ended {
        /// How it ended.
        ending: Ending,
        /// Whether the layer kept a due timer and did nothing for it.
        stuck: bool,
    },
    /// The layer kept a due timer and did nothing for it, and every task
    /// waits again, or the lab has stopped, with its run still going.
    StuckAndRunning,
}

impl<C: Carrier> Model for Runner<C> {
    type State = World;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> World {
        let shared = Arc::new(Mutex::new(Shared {
            layer: LayerState::new(self.kind),
            carrier: CarrierState::default(),
            peer: Peer {
                left: self.inputs,
                next: None,
            },
            ran: Ran::default(),
            ending: None,
            fcx: None,
        }));
        let idle = IdlePoint::default();
        let world = {
            let (shared, idle) = (shared.clone(), idle.clone());
            move |fcx: Cx| async move {
                {
                    let mut s = lock(&shared);
                    s.ran.peer = true;
                    s.fcx = Some(fcx.clone());
                }
                let runner = shared.clone();
                fcx.spawn(move |fcx| async move {
                    let layer = Probe {
                        shared: runner.clone(),
                        carrier: PhantomData,
                    };
                    let ending = C::run(fcx, runner.clone(), layer).await;
                    lock(&runner).ending = Some(ending);
                    Ok(())
                });
                loop {
                    idle.wait(&fcx).await?;
                    let mut s = lock(&shared);
                    s.ran.peer = true;
                    if s.ending.is_some() {
                        return Ok(());
                    }
                    match s.peer.next.take() {
                        Some(Move::Deliver) => s.carrier.inbox.push_back(b'q'),
                        Some(Move::Close) => s.carrier.closed = true,
                        None => continue,
                    }
                    s.carrier.wake();
                }
            }
        };
        World {
            run: LabRun::new(Seed::from_u64(0), world),
            shared,
            idle,
        }
    }

    fn choices(&self, world: &World, out: &mut Vec<Choice>) {
        if world.run.state() != LabState::Running {
            return;
        }
        let shared = lock(&world.shared);
        if !world.idle.reached() || shared.ending.is_some() {
            out.push(Choice::Turn);
            return;
        }
        out.push(Choice::Wait);
        if !shared.carrier.closed {
            if shared.peer.left > 0 {
                out.push(Choice::Deliver);
            }
            out.push(Choice::Close);
        }
    }

    fn apply(&self, world: &mut World, choice: Choice) {
        {
            let mut shared = lock(&world.shared);
            match choice {
                Choice::Turn | Choice::Wait => {}
                Choice::Deliver => {
                    shared.peer.left -= 1;
                    shared.peer.next = Some(Move::Deliver);
                }
                Choice::Close => shared.peer.next = Some(Move::Close),
            }
            shared.ran = Ran::default();
        }
        world.idle.clear();
        world.run.turn();
    }

    fn check(&self, world: &World) -> Result<(), Violation> {
        let shared = lock(&world.shared);
        match shared.ending {
            Some(ending) if !ending.as_called_for(shared.layer.stuck) => Err(Violation::Ended {
                ending,
                stuck: shared.layer.stuck,
            }),
            None if shared.layer.stuck && world.waits() => Err(Violation::StuckAndRunning),
            _ => Ok(()),
        }
    }

    /// A world is settled when every task waits for the peer, or the lab
    /// has stopped, unless the lab stalled with the run still going while
    /// its layer has a timer armed. The runner should have been sleeping
    /// until that timer, so the lab would have moved its clock to it instead
    /// of stalling: the wake was lost, and the explorer reports a deadlock.
    fn settled(&self, world: &World) -> bool {
        world.waits() && !world.lost_timer()
    }

    fn recurring(&self, world: &World) -> bool {
        let shared = lock(&world.shared);
        shared.ending.is_some() || (!shared.carrier.closed && shared.layer.armed.is_none())
    }
}

impl World {
    /// Every task waits for the peer, or the lab has stopped.
    fn waits(&self) -> bool {
        self.run.state() != LabState::Running || self.idle.reached()
    }

    /// The lab stalled, with the run still going, while the layer has a
    /// timer armed.
    fn lost_timer(&self) -> bool {
        let shared = lock(&self.shared);
        self.run.state() == LabState::Stalled
            && shared.ending.is_none()
            && shared.layer.armed.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    const BOUNDS: Bounds = Bounds {
        states: 100_000,
        depth: 10_000,
    };

    /// A layer that acts on every timer meets the property under both
    /// runners, and a run in which its peer sends and closes ends finished
    /// with its answers sent.
    #[test]
    fn layers_that_act_on_their_timers_hold_under_both_runners() {
        for kind in Kind::ALL.into_iter().filter(|kind| !kind.faulty()) {
            holds(&Runner::<DatagramRunner>::new(kind, 2));
            holds(&Runner::<StreamRunner>::new(kind, 2));
        }
    }

    /// The control for a lost wake: a layer that arms a timer and never
    /// declares it leaves the lab nothing to wake, so the lab stalls with the
    /// run still going, and the explorer reports a deadlock under both
    /// runners.
    #[test]
    fn a_timer_the_layer_never_declares_is_a_deadlock() {
        lost_wake::<DatagramRunner>();
        lost_wake::<StreamRunner>();
    }

    fn lost_wake<C: Carrier>() {
        let model = Runner::<C>::new(Kind::Undeclared, 2);
        let report = explore(&model, BOUNDS);
        let Verdict::Deadlock { path } = &report.verdict else {
            panic!("under {}: {report}", C::NAME);
        };
        let world = replay(&model, path);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Stalled);
        assert_eq!(shared.ending, None);
        assert!(shared.layer.armed.is_some());
    }

    fn holds<C: Carrier>(model: &Runner<C>) {
        explored_holds(model);
        let world = by_hand(model);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Ended);
        assert_eq!(shared.ending, Some(Ending::Finished));
        let answers = match model.kind {
            Kind::Answers => 1,
            _ => 2,
        };
        assert!(
            shared.carrier.sent >= answers,
            "{} sent",
            shared.carrier.sent
        );
    }

    /// A layer that keeps a due timer and does nothing for it meets the
    /// property under both runners too, and a run of it by hand is ended
    /// by its runner with `StackError::Timer`.
    #[test]
    fn layers_that_skip_a_due_timer_are_ended_by_their_runner() {
        for kind in Kind::ALL.into_iter().filter(|kind| kind.faulty()) {
            ended_for_its_timer(&Runner::<DatagramRunner>::new(kind, 2));
            ended_for_its_timer(&Runner::<StreamRunner>::new(kind, 2));
        }
    }

    fn ended_for_its_timer<C: Carrier>(model: &Runner<C>) {
        explored_holds(model);
        let world = by_hand(model);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Ended);
        assert!(shared.layer.stuck);
        assert_eq!(shared.ending, Some(Ending::DueAndIdle));
    }

    fn explored_holds<C: Carrier>(model: &Runner<C>) {
        let report = explore(model, BOUNDS);
        assert!(
            matches!(report.verdict, Verdict::Holds),
            "{:?} under {}: {report}",
            model.kind,
            C::NAME
        );
    }

    /// One run by hand, so the property is not met by a layer that never
    /// hears from its peer: whenever every task waits, let time pass while
    /// the layer has a timer, else send one input, then close.
    fn by_hand<C: Carrier>(model: &Runner<C>) -> World {
        let mut world = model.start();
        let mut delivered = false;
        while world.run.state() == LabState::Running {
            let choice = {
                let shared = lock(&world.shared);
                if !world.idle.reached() || shared.ending.is_some() {
                    Choice::Turn
                } else if shared.layer.armed.is_some() {
                    Choice::Wait
                } else if !delivered {
                    delivered = true;
                    Choice::Deliver
                } else {
                    Choice::Close
                }
            };
            model.apply(&mut world, choice);
        }
        world
    }
}
