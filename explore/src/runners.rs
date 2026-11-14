//! The real stack runners over a family of layers that treat their timers
//! in different ways.
//!
//! [`fictionet::run::datagrams`] and [`fictionet::run::stream`] run a layer stack inside a
//! lab, over a socket or a connection that the explorer feeds. The layer is
//! one of the family in [`Kind`]: two act on every timer that fires, two do
//! nothing when theirs fires, and one asks for a timer at the time of its
//! call. A peer task stands for the environment. Whenever every task
//! waits, the peer delivers one more input, closes its side, or lets time
//! pass, as the explorer chooses.
//!
//! The datagram runner runs with an idle limit of [`DATAGRAM_IDLE`], past
//! every timer of the family, and the stream runner with no limits.
//!
//! The property is that no cycle keeps the clock still, and that a run
//! ends the way its layer calls for. Timers are pushed: a layer arms them
//! through its environment, and the driver takes a timer out when it
//! fires. So a layer that does nothing for a timer that fired has no timer
//! left and ends with [`Ending::Finished`] once its peer closes, like a
//! layer that acts on its timers; and a layer that asks for a timer at the
//! time of its call is refused, and its runner ends it with
//! `StackError::Timer`. Under the datagram runner a run may also end with
//! [`Ending::Idle`], but only once it has earned it: no datagram came in
//! or went out for the whole idle limit. The run is measured for that at
//! each point where every task waits, as the datagram exploration does.
//!
//! A run whose layer's own timer was due by the time the idle limit ended
//! it has lost that timer's wake: the runner should have woken for the
//! timer first. The explorer reports it as [`Violation::TimerWakeLost`].
//! Under the stream runner, with no limits, the same lost wake leaves the
//! lab stalled while the layer has a timer armed and its run is still
//! going, and the explorer reports it as a deadlock.
//! The recurring target additionally requires a finished run or an open
//! carrier with no timer armed, even across cycles containing idle points.
//!
//! The key holds what the layer, the carrier and the peer hold, the time
//! the run has been quiet, and the datagram runner's own clock, which it
//! leaves in a [`DatagramProbe`] before each wait. How many datagrams or
//! writes the layer sent is left out: no property and no later step reads
//! the count, and without it a layer that sends for ever comes back to a
//! state it was in.
//!
//! Before the deadline rule, the runners spun on a layer that kept a due
//! timer and did nothing for it: the timer was due, so the runner's wait
//! for it ended at once, the layer did nothing, and the runner waited
//! again, with the lab's clock never moving. The explorer reported that as
//! a cycle with the clock still. Under the deadline rule the runner ended
//! such a layer with `StackError::Timer`. Under pushed timers it cannot
//! keep a timer due: the same layer now finishes.

use std::collections::VecDeque;
use std::future::Future;
use std::marker::PhantomData;
use std::net::{Ipv4Addr, SocketAddr};
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Poll, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, CommandOf, Datagram, DatagramCommand, DatagramEvent,
    Datagrams, Env, EventOf, Layer, Port, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, DatagramSocket};
use fictionet::stdlib::services::stack::{
    DatagramEnd, DatagramLimits, DatagramProbe, DatagramSnapshot, StackError, StreamEnd,
    StreamLimits,
};
use fictionet::time::{Instant, ms};
use fictionet::{AsyncState, Cx, RecvError, RunProc, Seed, world};

use crate::lab::{IdlePoint, LabRun, LabState};
use crate::{Model, StateKey};

/// How a layer of the family treats its timer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
pub enum Kind {
    /// Arms a timer 1 ms after an input, and answers once when it fires.
    Answers,
    /// Fires 1 ms after the start and 1 ms after that, answering each
    /// time, then stops.
    Ticks,
    /// Arms a timer 1 ms after the start, and does nothing when it fires.
    /// Under the deadline rule the same layer kept that timer due and was
    /// ended for it.
    Ignores,
    /// Arms a timer 1 ms after an input, and does nothing when it fires.
    IgnoresInput,
    /// Asks for a timer at the time of the call that brings it an input:
    /// a timer that would be due for ever, which is refused.
    ArmsNow,
    /// Arms a timer 1 ms after an input, as [`Kind::Answers`] does, but
    /// never gives it to its environment, so the runner never sleeps until
    /// it. This is a control. Under the datagram runner the idle limit ends
    /// the run with the timer overdue, and the explorer must report
    /// [`Violation::TimerWakeLost`]; under the stream runner the lab stalls
    /// with the timer armed, and the explorer must report a deadlock.
    Undeclared,
    /// Arms a timer 1 ms after the start and again 1 ms after each firing,
    /// for ever, and sends a reply each time it fires. It sends so that the
    /// run is never idle: a quiet run would end with the datagram runner's
    /// idle limit, and the timer must stay armed for ever. This is a
    /// control: time moves and the runner fires every timer, but the layer
    /// always has one armed, so the recurring target is never met again
    /// and the explorer must report it.
    RearmsForever,
}

impl Kind {
    /// The family the property is about. The controls, [`Kind::Undeclared`]
    /// and [`Kind::RearmsForever`], are left out.
    pub const ALL: [Kind; 5] = [
        Kind::Answers,
        Kind::Ticks,
        Kind::Ignores,
        Kind::IgnoresInput,
        Kind::ArmsNow,
    ];
}

/// How a runner returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
pub enum Ending {
    /// `StackError::Timer`: a layer asked for a timer at a time not later
    /// than its call's.
    Timer,
    /// `StackError::Unmoved`: a layer reported a change with nothing moved.
    Unmoved,
    /// `DatagramEnd::Finished` or `StreamEnd::Finished`.
    Finished,
    /// `DatagramEnd::Idle` or `StreamEnd::Idle`.
    Idle,
    /// `StreamEnd::Reset`.
    Reset,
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
            Err(StackError::Timer { .. }) => Ending::Timer,
            Err(StackError::Unmoved { .. }) => Ending::Unmoved,
            // A panic of the explored stack is a failure of the exploration.
            Err(StackError::Panicked(note)) => std::panic::resume_unwind(note),
        }
    }

    /// Whether a run that ended so ended as its layer calls for, given
    /// whether a timer the layer asked for was refused and whether an idle
    /// end was earned.
    fn as_called_for(self, refused: bool, idle_earned: bool) -> bool {
        match self {
            Ending::Finished => !refused,
            Ending::Timer => refused,
            Ending::Idle => !refused && idle_earned,
            Ending::Unmoved | Ending::Reset | Ending::Conn | Ending::Cancelled => false,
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

    /// The runner's idle limit, if it has one.
    const IDLE: Option<Duration>;

    /// What an event from the carrier is to the layer.
    fn input(event: EventOf<Self::Port>) -> Input;

    /// A command that sends `payload` to the peer.
    fn reply(payload: Chunk) -> CommandOf<Self::Port>;

    /// The command that ends the layer's side.
    fn end() -> CommandOf<Self::Port>;

    /// Runs `layer` with the real runner, over a carrier that `shared`
    /// feeds and records, until the runner returns. A runner with an idle
    /// limit leaves its clock in `probe` before each wait.
    fn run(
        fcx: Cx,
        shared: Arc<Mutex<Shared>>,
        layer: Probe<Self>,
        probe: DatagramProbe,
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

/// [`fictionet::run::datagrams`] over a socket, with an idle limit of
/// [`DATAGRAM_IDLE`].
pub struct DatagramRunner;

/// [`fictionet::run::stream`] over a connection, with no idle or write limit.
pub struct StreamRunner;

/// The datagram runner's idle limit: past every timer the family arms, so
/// that a run ends idle only once its layer has nothing armed, unless the
/// runner lost the wake of a timer that was.
pub const DATAGRAM_IDLE: Duration = Duration::from_millis(5);

const LOCAL: SocketAddr = SocketAddr::new(std::net::IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 7);
const PEER: SocketAddr = SocketAddr::new(std::net::IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 9);

impl Carrier for DatagramRunner {
    type Port = Datagrams<SocketAddr>;
    const NAME: &'static str = "the datagram runner";
    const IDLE: Option<Duration> = Some(DATAGRAM_IDLE);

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

    async fn run(
        fcx: Cx,
        shared: Arc<Mutex<Shared>>,
        layer: Probe<Self>,
        probe: DatagramProbe,
    ) -> Ending {
        let socket = Socket { shared };
        let limits = DatagramLimits {
            idle: DATAGRAM_IDLE,
        };
        let result = fcx
            .run(fictionet::run::datagrams_explored(
                &fcx,
                socket,
                LOCAL,
                layer,
                Budget::unlimited(),
                (limits, None, probe),
                |_| {},
            ))
            .await;
        Ending::of(result, |end| match end {
            DatagramEnd::Finished => Ending::Finished,
            DatagramEnd::Idle => Ending::Idle,
        })
    }
}

impl Carrier for StreamRunner {
    type Port = ByteStream;
    const NAME: &'static str = "the stream runner";
    const IDLE: Option<Duration> = None;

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

    /// With no limits it keeps no clock that can end the run, and leaves
    /// nothing in `probe`.
    async fn run(
        fcx: Cx,
        shared: Arc<Mutex<Shared>>,
        layer: Probe<Self>,
        _: DatagramProbe,
    ) -> Ending {
        let pipe = Pipe { shared };
        let limits = StreamLimits {
            idle: None,
            write_timeout: None,
        };
        let info = ConnInfo::default();
        let result = fcx
            .run(fictionet::run::stream(
                &fcx,
                pipe,
                &info,
                layer,
                Budget::unlimited(),
                limits,
                |_| {},
            ))
            .await;
        Ending::of(result, |end| match end {
            StreamEnd::Finished => Ending::Finished,
            StreamEnd::Idle => Ending::Idle,
            StreamEnd::Reset => Ending::Reset,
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
    truth: Truth,
    fcx: Option<Cx>,
}

/// What an idle end is measured against, kept at each point where every
/// task waits, and what the run's end showed.
#[derive(Default, fictionet_buf::Audit)]
struct Truth {
    /// The first such point since an input came in or a reply went out
    /// that found no input waiting to be read. The carrier clears it as
    /// an input or a reply passes.
    quiet_from: Option<Instant>,
    /// The run ended idle and had earned it.
    idle_earned: bool,
    /// The run ended idle while the layer's own timer was due: the runner
    /// lost that timer's wake.
    wake_lost: bool,
}

impl fictionet_buf::Audit for Shared {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.layer.audit(held);
        self.carrier.audit(held);
        self.peer.audit(held);
        self.ran.audit(held);
        self.ending.audit(held);
        self.truth.audit(held);
        if self.fcx.is_some() {
            held.unseen::<Cx>();
        }
    }
}

impl Shared {
    fn now(&self) -> Instant {
        self.fcx.as_ref().map_or(Instant::ZERO, Cx::now)
    }

    /// The truth at a point where every task waits, as of now.
    fn settle(&mut self) {
        let now = self.now();
        if self.carrier.inbox.is_empty() {
            self.truth.quiet_from.get_or_insert(now);
        } else {
            self.truth.quiet_from = None;
        }
    }

    /// Notes how the run ended, as of `now`: whether an idle end was
    /// earned under `idle`, the runner's limit, and whether it lost the
    /// wake of the layer's timer.
    fn end(&mut self, ending: Ending, now: Instant, idle: Option<Duration>) {
        if ending == Ending::Idle {
            let quiet = self.truth.quiet_from;
            self.truth.idle_earned =
                idle.is_some_and(|limit| quiet.is_some_and(|quiet| now >= quiet + limit));
            self.truth.wake_lost = self.layer.armed.is_some_and(|at| at <= now);
        }
        self.ending = Some(ending);
    }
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

impl<C> fictionet_buf::Audit for Probe<C> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.shared.audit(held);
    }
}

/// The state of a layer of the family.
#[derive(fictionet_buf::Audit)]
struct LayerState {
    kind: Kind,
    /// Whether it has armed what it arms at the start.
    started: bool,
    /// Its timer, from when it is armed until it fires: the layer's own
    /// note of what it armed, which the driver's table also holds, except
    /// for [`Kind::Undeclared`]'s.
    armed: Option<Instant>,
    /// Replies owed to the peer.
    replies: u8,
    end: End,
    /// Timers a [`Kind::Ticks`] layer has acted on.
    ticks: u8,
    /// A timer fired and the layer did nothing for it.
    ignored: bool,
    /// A timer it asked for was refused.
    refused: bool,
}

/// How far a layer is with ending its side.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Audit)]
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
        LayerState {
            kind,
            started: false,
            armed: None,
            replies: 0,
            end: End::Open,
            ticks: 0,
            ignored: false,
            refused: false,
        }
    }

    /// Arms the timer for `at`, noting it, or noting the refusal.
    fn arm(&mut self, env: &mut Env<'_, ()>, at: Instant) {
        match env.arm((), at) {
            Ok(()) => self.armed = Some(at),
            Err(_) => self.refused = true,
        }
    }

    /// What it arms at the start, in its first call.
    fn start(&mut self, env: &mut Env<'_, ()>) {
        if std::mem::replace(&mut self.started, true) {
            return;
        }
        match self.kind {
            Kind::Ticks | Kind::Ignores | Kind::RearmsForever => self.arm(env, env.now() + ms(1)),
            Kind::Answers | Kind::IgnoresInput | Kind::ArmsNow | Kind::Undeclared => {}
        }
    }

    fn input(&mut self, env: &mut Env<'_, ()>) {
        let now = env.now();
        match self.kind {
            Kind::Answers | Kind::IgnoresInput if self.armed.is_none() => {
                self.arm(env, now + ms(1));
            }
            Kind::Undeclared => {
                self.armed.get_or_insert(now + ms(1));
            }
            Kind::ArmsNow => self.arm(env, now),
            Kind::Answers
            | Kind::IgnoresInput
            | Kind::Ticks
            | Kind::Ignores
            | Kind::RearmsForever => {}
        }
    }

    /// The timer fired: the driver took it out.
    fn timer(&mut self, env: &mut Env<'_, ()>) {
        self.armed = None;
        match self.kind {
            Kind::Answers => self.replies += 1,
            Kind::Ticks => {
                self.ticks += 1;
                self.replies += 1;
                if self.ticks < 2 {
                    self.arm(env, env.now() + ms(1));
                }
            }
            Kind::RearmsForever => {
                // It sends so that the run is never idle, and its timer
                // stays armed for ever.
                self.replies += 1;
                self.arm(env, env.now() + ms(1));
            }
            Kind::Ignores | Kind::IgnoresInput => self.ignored = true,
            Kind::ArmsNow | Kind::Undeclared => unreachable!("{:?} arms nothing", self.kind),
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
            Input::Data => shared.layer.input(env),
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

    fn on_timer(&mut self, env: &mut Env<'_, ()>, (): ()) -> Result<(), Never> {
        let mut shared = lock(&self.shared);
        shared.ran.layer = true;
        shared.layer.timer(env);
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Never> {
        let mut shared = lock(&self.shared);
        shared.ran.layer = true;
        shared.layer.start(env);
        Ok(false)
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
}

/// The far side of the carrier, as the peer and the runner see it.
#[derive(Default, fictionet_buf::Audit)]
struct CarrierState {
    /// Datagrams of one byte each, or bytes, from the peer.
    inbox: VecDeque<u8>,
    /// The peer closed its side.
    closed: bool,
    /// Datagrams sent, or writes taken, from the layer. Only the tests by
    /// hand read it, so the key leaves it out.
    sent: u32,
    /// The layer's side was shut down.
    shut: bool,
    /// The runner waiting for input.
    reader: Option<Waker>,
}

impl CarrierState {
    fn read(&mut self, env: &mut world::Env<'_, AsyncState, RunProc>) -> Poll<Option<u8>> {
        if let Some(byte) = self.inbox.pop_front() {
            return Poll::Ready(Some(byte));
        }
        if self.closed {
            return Poll::Ready(None);
        }
        self.reader = Some(env.task_waker());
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

impl DatagramSocket<AsyncState, RunProc> for Socket {
    fn poll_recv(
        &mut self,
        env: &mut world::Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        let read = shared.carrier.read(env);
        if let Poll::Ready(Some(_)) = read {
            shared.truth.quiet_from = None;
        }
        read.map(|byte| match byte {
            Some(byte) => Ok((vec![byte], PEER)),
            None => Err(RecvError::Closed),
        })
    }

    fn send_to(&mut self, _: &mut world::Env<'_, AsyncState, RunProc>, _: &[u8], _: SocketAddr) {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.sent += 1;
        shared.truth.quiet_from = None;
    }
}

/// A connection the peer feeds.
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
        shared.ran.carrier = true;
        let mut read = 0;
        while read < buf.len() {
            match shared.carrier.read(env) {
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
        if read > 0 {
            shared.truth.quiet_from = None;
        }
        Poll::Ready(Ok(read))
    }

    fn poll_write(
        &mut self,
        _: &mut world::Env<'_, AsyncState, RunProc>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.sent += 1;
        shared.truth.quiet_from = None;
        Poll::Ready(Ok(data.len()))
    }

    fn poll_shutdown(
        &mut self,
        _: &mut world::Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(), ConnError>> {
        let mut shared = lock(&self.shared);
        shared.ran.carrier = true;
        shared.carrier.shut = true;
        Poll::Ready(Ok(()))
    }
}

/// The peer: how many inputs it may still send, and what it does at the
/// next point where every task waits.
#[derive(fictionet_buf::Audit)]
struct Peer {
    left: u8,
    next: Option<Move>,
}

/// What the peer does when every task waits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, fictionet_buf::Audit)]
enum Move {
    Deliver,
    Close,
}

/// Which parts of the world ran in a turn.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, fictionet_buf::Audit)]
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
    /// How far back the runner's clock and the quiet time can reach.
    horizon: Duration,
    /// Where the datagram runner leaves its clock before each wait.
    probe: DatagramProbe,
}

/// What a state of the world means. How many replies went out is left
/// out, as the module's notes say.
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
    started: bool,
    ticks: u8,
    ignored: bool,
    refused: bool,
    inbox: usize,
    closed: bool,
    shut: bool,
    left: u8,
    /// The datagram runner's clock, as it left it before its last wait.
    runner: Option<DatagramSnapshot>,
    /// How long the run has been quiet, up to the horizon; whether an idle
    /// end was earned; whether a timer's wake was lost.
    truth: (Option<Duration>, bool, bool),
}

impl StateKey for World {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let shared = lock(&self.shared);
        let now = shared.now();
        let (layer, carrier, truth) = (&shared.layer, &shared.carrier, &shared.truth);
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
            started: layer.started,
            ticks: layer.ticks,
            ignored: layer.ignored,
            refused: layer.refused,
            inbox: carrier.inbox.len(),
            closed: carrier.closed,
            shut: carrier.shut,
            left: shared.peer.left,
            runner: self.probe.snapshot(now, self.horizon),
            truth: (
                truth.quiet_from.map(|at| {
                    now.since_start()
                        .saturating_sub(at.since_start())
                        .min(self.horizon)
                }),
                truth.idle_earned,
                truth.wake_lost,
            ),
        }
    }

    fn clock(&self) -> Instant {
        lock(&self.shared).now()
    }
}

/// Why a state is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// The run ended in a way its layer does not call for.
    Ended {
        /// How it ended.
        ending: Ending,
        /// Whether a timer the layer asked for was refused.
        refused: bool,
    },
    /// A timer the layer asked for was refused, and every task waits
    /// again, or the lab has stopped, with its run still going.
    RefusedAndRunning,
    /// The idle limit ended the run while the layer's own timer was due:
    /// the runner lost that timer's wake, and should have woken for it
    /// before the limit ran out.
    TimerWakeLost,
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
            truth: Truth::default(),
            fcx: None,
        }));
        let idle = IdlePoint::default();
        let probe = DatagramProbe::default();
        let world = {
            let (shared, idle, probe) = (shared.clone(), idle.clone(), probe.clone());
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
                    let ending = C::run(fcx.clone(), runner.clone(), layer, probe).await;
                    lock(&runner).end(ending, fcx.now(), C::IDLE);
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
            // The family's timers run 1 ms.
            horizon: C::IDLE.unwrap_or_default().max(ms(1)),
            probe,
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
        let mut shared = lock(&world.shared);
        if world.idle.reached() && shared.ending.is_none() {
            shared.settle();
        }
    }

    fn check(&self, world: &World) -> Result<(), Violation> {
        let shared = lock(&world.shared);
        let (refused, truth) = (shared.layer.refused, &shared.truth);
        match shared.ending {
            Some(Ending::Idle) if truth.wake_lost => Err(Violation::TimerWakeLost),
            Some(ending) if !ending.as_called_for(refused, truth.idle_earned) => {
                Err(Violation::Ended { ending, refused })
            }
            None if refused && world.waits() => Err(Violation::RefusedAndRunning),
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
        for kind in [Kind::Answers, Kind::Ticks] {
            finishes(&Runner::<DatagramRunner>::new(kind, 2));
            finishes(&Runner::<StreamRunner>::new(kind, 2));
        }
    }

    /// The control the deadline rule was written for, a layer that does
    /// nothing for its timer, now meets the property and finishes: the
    /// timer fired once and is gone, so nothing keeps the clock still and
    /// nothing has to end the run. Under the deadline rule its runner ended
    /// it with `StackError::Timer`, and before that rule the explorer
    /// found a cycle with the clock still.
    #[test]
    fn layers_that_do_nothing_for_their_timer_finish_under_both_runners() {
        for kind in [Kind::Ignores, Kind::IgnoresInput] {
            for world in [
                finishes(&Runner::<DatagramRunner>::new(kind, 2)),
                finishes(&Runner::<StreamRunner>::new(kind, 2)),
            ] {
                assert!(lock(&world.shared).layer.ignored, "{kind:?}");
            }
        }
    }

    /// A layer that asks for a timer at the time of its call meets the
    /// property under both runners, and a run of it by hand is ended by
    /// its runner with `StackError::Timer`.
    #[test]
    fn a_layer_that_asks_for_a_timer_now_is_ended_by_its_runner() {
        ended_for_its_timer(&Runner::<DatagramRunner>::new(Kind::ArmsNow, 2));
        ended_for_its_timer(&Runner::<StreamRunner>::new(Kind::ArmsNow, 2));
    }

    /// The control for a lost wake under the datagram runner: a layer that
    /// arms a timer and never gives it to its environment leaves the
    /// runner only its idle limit to wake for, so the limit ends the run
    /// with the layer's timer overdue, and the explorer reports the lost
    /// wake.
    #[test]
    fn a_timer_the_layer_never_arms_is_lost_under_the_datagram_runner() {
        let model = Runner::<DatagramRunner>::new(Kind::Undeclared, 2);
        let report = explore(&model, BOUNDS);
        let Verdict::Violated { path, violation } = &report.verdict else {
            panic!("under {}: {report}", DatagramRunner::NAME);
        };
        assert_eq!(*violation, Violation::TimerWakeLost);
        let world = replay(&model, path);
        let shared = lock(&world.shared);
        assert_eq!(shared.ending, Some(Ending::Idle));
        assert!(
            shared.layer.armed.is_some_and(|at| at <= shared.now()),
            "the layer's timer was due when the run ended"
        );
    }

    /// The same control under the stream runner, which has no limits: the
    /// lab has nothing to wake, so it stalls with the run still going, and
    /// the explorer reports a deadlock.
    #[test]
    fn a_timer_the_layer_never_arms_is_a_deadlock_under_the_stream_runner() {
        let model = Runner::<StreamRunner>::new(Kind::Undeclared, 2);
        let report = explore(&model, BOUNDS);
        let Verdict::Deadlock { path } = &report.verdict else {
            panic!("under {}: {report}", StreamRunner::NAME);
        };
        let world = replay(&model, path);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Stalled);
        assert_eq!(shared.ending, None);
        assert!(shared.layer.armed.is_some());
    }

    /// The property holds, and a run by hand ends finished with the
    /// layer's answers sent.
    fn finishes<C: Carrier>(model: &Runner<C>) -> World {
        explored_holds(model);
        let world = by_hand(model);
        {
            let shared = lock(&world.shared);
            assert_eq!(world.run.state(), LabState::Ended);
            assert_eq!(shared.ending, Some(Ending::Finished), "{:?}", model.kind);
            assert!(
                shared.carrier.sent >= answers(model.kind),
                "{} sent",
                shared.carrier.sent
            );
        }
        world
    }

    /// How many answers a run in which the peer sends one input gets.
    fn answers(kind: Kind) -> u32 {
        match kind {
            Kind::Answers => 1,
            Kind::Ticks => 2,
            Kind::Ignores
            | Kind::IgnoresInput
            | Kind::ArmsNow
            | Kind::Undeclared
            | Kind::RearmsForever => 0,
        }
    }

    fn ended_for_its_timer<C: Carrier>(model: &Runner<C>) {
        explored_holds(model);
        let world = by_hand(model);
        let shared = lock(&world.shared);
        assert_eq!(world.run.state(), LabState::Ended);
        assert!(shared.layer.refused);
        assert_eq!(shared.ending, Some(Ending::Timer));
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
