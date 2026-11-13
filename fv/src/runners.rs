//! The stack runners, [`stack::stream`] and [`stack::datagrams`], each in a
//! lab over a carrier the input drives: a connection that may take its
//! writes whole, in part or not at all, deliver the peer's bytes in pieces,
//! end, and reset; a socket that may queue datagrams and close. On each
//! runs a small scripted layer that echoes what it takes and arms a timer
//! one millisecond after each input. The run's region may be cancelled.
//!
//! The lab runs one task for the environment beside the two runners. When
//! every task waits, it does the input's next choice; then the lab runs
//! until every task waits again. The properties, from the layer-runtime
//! models these runners' explorations replaced (`explore/src/stream.rs`,
//! `explore/src/datagrams.rs`, `explore/src/runners.rs`):
//!
//! * **Every byte once and in order** (`InputKept`, `WrittenOnce`): the
//!   layer takes the bytes the peer sent, in order, each once; the
//!   connection takes the bytes the layer wrote, in order, each once; and
//!   each byte the connection took is reported to the layer once, all of
//!   them by the time every task waits.
//! * **The end comes after the writes** (`EndAfterWrites`): the connection
//!   is shut only after it took every byte the layer wrote.
//! * **Every datagram once and in order** (`InOrderOnce`, `SentInOrder`,
//!   `NothingAfterEnd`): the layer takes the datagrams the socket received,
//!   in order, each once; the socket sends the ones the layer handed down,
//!   in order, each once, and nothing after the layer closed it.
//! * **A due timer fires** (`TimerFires`): when every task waits, no timer
//!   of a layer is due and not yet fired.
//! * **Cancellation reaches the layer** (`CancelEnds`): once a run's region
//!   is cancelled, by the time every task waits again the run has returned
//!   `StackError::Cancelled` and its layer is gone.
//! * **A run ends when its carrier is done** (`CloseEnds`, `ReturnHasReason`):
//!   at the end of the input the peer ends its direction, reads everything,
//!   and closes the socket; then each run that was not cancelled or reset
//!   returns `Finished`, having echoed every byte and datagram.
//!
//! The runners' idle and write limits are off: each run lasts as long as
//! its carrier does, so that its end is the carrier's.

use std::collections::VecDeque;
use std::future::{Future, poll_fn};
use std::net::{Ipv4Addr, SocketAddr};
use std::pin::{Pin, pin};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Env,
    Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, DatagramSocket};
use fictionet::stdlib::services::stack::{self, DatagramEnd, StackError, StreamEnd, StreamLimits};
use fictionet::time::Instant;
use fictionet::{Cancelled, Cx, RecvError, Seed as Entropy};

use crate::input::Input;
use crate::seed::Seed;
use crate::spec::Spec;

/// The most choices one input makes, bytes the peer sends, and datagrams.
const STEPS: usize = 40;
const BYTES: usize = 64;
const GRAMS: usize = 16;
/// The most turns between two points where every task waits. A run that
/// takes more keeps the lab busy with its clock still.
const TURNS: usize = 20_000;
/// The idle points the end of a run may take.
const ENDING: usize = 64;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn peer() -> SocketAddr {
    SocketAddr::new(Ipv4Addr::new(10, 0, 0, 2).into(), 4000)
}

/// How a run returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Ending {
    Finished,
    Reset,
    Cancelled,
    Other,
}

/// What the stream side holds: the connection's state, the layer's, and
/// how the run ended.
#[derive(Default)]
struct StreamSide {
    /// Bytes the peer sent, and those not yet read.
    sent: Vec<u8>,
    unread: VecDeque<u8>,
    /// The most the connection hands over in one read.
    piece: usize,
    peer_ended: bool,
    peer_reset: bool,
    /// Bytes the connection may still take; what it took; whether it shut.
    room: usize,
    taken: Vec<u8>,
    shut: bool,
    read_waker: Option<Waker>,
    write_waker: Option<Waker>,
    /// The layer: what it took, what it handed down, what it heard was
    /// written, its timer and its end.
    took: Vec<u8>,
    wrote: Vec<u8>,
    out: Vec<u8>,
    reported: u64,
    timer: Option<Instant>,
    heard_end: bool,
    heard_reset: bool,
    end_given: bool,
    layer_gone: bool,
    waker: Option<Waker>,
    region: Option<Cx>,
    cancelled: bool,
    ending: Option<Ending>,
}

/// What the datagram side holds.
#[derive(Default)]
struct GramSide {
    /// Datagrams that reached the socket, and those not yet received.
    arrived: Vec<Vec<u8>>,
    queue: VecDeque<Vec<u8>>,
    closed: bool,
    recv_waker: Option<Waker>,
    /// Datagrams the socket sent.
    sent: Vec<Vec<u8>>,
    /// The layer: what it took, what it handed down, its timer and end.
    took: Vec<Vec<u8>>,
    handed: Vec<Vec<u8>>,
    out: VecDeque<Vec<u8>>,
    timer: Option<Instant>,
    heard_end: bool,
    end_given: bool,
    /// The socket's sends when the layer closed it.
    sent_at_end: Option<usize>,
    layer_gone: bool,
    waker: Option<Waker>,
    region: Option<Cx>,
    cancelled: bool,
    ending: Option<Ending>,
}

#[derive(Default)]
struct Shared {
    stream: StreamSide,
    grams: GramSide,
    /// The lab's time at the last point where every task waited.
    now: Option<Instant>,
    /// The environment's next move.
    next: Option<Choice>,
}

// ---------------------------------------------------------------------------
// The carriers

struct Conn(Arc<Mutex<Shared>>);

impl Connection for Conn {
    fn poll_read(
        &mut self,
        _: &Cx,
        cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.0);
        let s = &mut shared.stream;
        if s.peer_reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if !s.unread.is_empty() {
            let n = buf.len().min(s.unread.len()).min(s.piece.max(1));
            for b in &mut buf[..n] {
                *b = s.unread.pop_front().expect("within the length");
            }
            return Poll::Ready(Ok(n));
        }
        if s.peer_ended {
            return Poll::Ready(Ok(0));
        }
        s.read_waker = Some(cx.waker().clone());
        Poll::Pending
    }

    fn poll_write(
        &mut self,
        _: &Cx,
        cx: &mut Context<'_>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = lock(&self.0);
        let s = &mut shared.stream;
        if s.peer_reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if s.room == 0 && !data.is_empty() {
            s.write_waker = Some(cx.waker().clone());
            return Poll::Pending;
        }
        let n = data.len().min(s.room);
        s.room -= n;
        s.taken.extend_from_slice(&data[..n]);
        Poll::Ready(Ok(n))
    }

    fn poll_shutdown(&mut self, _: &Cx, _: &mut Context<'_>) -> Poll<Result<(), ConnError>> {
        lock(&self.0).stream.shut = true;
        Poll::Ready(Ok(()))
    }
}

struct Socket(Arc<Mutex<Shared>>);

impl DatagramSocket for Socket {
    fn recv(
        &mut self,
        fcx: &Cx,
    ) -> impl Future<Output = Result<(Vec<u8>, SocketAddr), RecvError>> + Send {
        let shared = self.0.clone();
        let fcx = fcx.clone();
        poll_fn(move |cx| {
            let mut shared = lock(&shared);
            let g = &mut shared.grams;
            if let Some(d) = g.queue.pop_front() {
                return Poll::Ready(Ok((d, peer())));
            }
            if g.closed {
                return Poll::Ready(Err(RecvError::Closed));
            }
            if fcx.is_cancelled() {
                return Poll::Ready(Err(RecvError::Cancelled));
            }
            g.recv_waker = Some(cx.waker().clone());
            Poll::Pending
        })
    }

    fn send_to(&mut self, data: &[u8], _: SocketAddr) {
        let mut shared = lock(&self.0);
        if !shared.grams.closed {
            shared.grams.sent.push(data.to_vec());
        }
    }
}

// ---------------------------------------------------------------------------
// The layers

/// Echoes each byte it takes, arms a timer a millisecond after each input,
/// and ends its direction after its input ends.
struct Echo(Arc<Mutex<Shared>>);

impl Drop for Echo {
    fn drop(&mut self) {
        lock(&self.0).stream.layer_gone = true;
    }
}

impl Layer for Echo {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = std::convert::Infallible;

    fn is_terminal(&self) -> bool {
        let s = &lock(&self.0).stream;
        s.heard_reset || (s.end_given && s.heard_end)
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        let mut shared = lock(&self.0);
        let s = &mut shared.stream;
        s.waker.get_or_insert_with(|| env.waker());
        Ok(match event {
            StreamEvent::Data(chunk) if s.heard_end || s.heard_reset => {
                Admit::Closed(StreamEvent::Data(chunk))
            }
            StreamEvent::Data(chunk) => {
                s.took.extend_from_slice(&chunk);
                s.out.extend_from_slice(&chunk);
                s.timer.get_or_insert(env.now() + Duration::from_millis(1));
                Admit::Taken
            }
            StreamEvent::Ended => {
                s.heard_end = true;
                Admit::Taken
            }
            StreamEvent::Reset => {
                s.heard_reset = true;
                Admit::Taken
            }
            StreamEvent::Written(n) => {
                s.reported += n as u64;
                Admit::Taken
            }
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match never {},
        })
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: std::convert::Infallible,
    ) -> Result<Admit<std::convert::Infallible>, Self::Error> {
        match command {}
    }

    fn on_timer(&mut self, _: &mut Env<'_, ()>, (): ()) -> Result<bool, Self::Error> {
        lock(&self.0).stream.timer = None;
        Ok(true)
    }

    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<StreamCommand> {
        let mut shared = lock(&self.0);
        let s = &mut shared.stream;
        if s.heard_reset {
            return None;
        }
        if !s.out.is_empty() {
            let chunk = Chunk::copy_of(env.budget(), &s.out)?;
            let out = std::mem::take(&mut s.out);
            s.wrote.extend_from_slice(&out);
            return Some(StreamCommand::Write(chunk));
        }
        if s.heard_end && !s.end_given {
            s.end_given = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self) -> Option<std::convert::Infallible> {
        None
    }

    fn deadline(&self) -> Option<(Instant, ())> {
        lock(&self.0).stream.timer.map(|at| (at, ()))
    }
}

/// Answers each datagram with the same bytes, arms a timer a millisecond
/// after each one, and closes the socket after the socket closes.
struct Answer(Arc<Mutex<Shared>>);

impl Drop for Answer {
    fn drop(&mut self) {
        lock(&self.0).grams.layer_gone = true;
    }
}

impl Layer for Answer {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = std::convert::Infallible;

    fn is_terminal(&self) -> bool {
        lock(&self.0).grams.end_given
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Self::Error> {
        let mut shared = lock(&self.0);
        let g = &mut shared.grams;
        g.waker.get_or_insert_with(|| env.waker());
        Ok(match event {
            DatagramEvent::Datagram(d) if g.end_given => {
                Admit::Closed(DatagramEvent::Datagram(d))
            }
            DatagramEvent::Datagram(d) => {
                g.took.push(d.payload().to_vec());
                g.out.push_back(d.payload().to_vec());
                g.timer.get_or_insert(env.now() + Duration::from_millis(1));
                Admit::Taken
            }
            DatagramEvent::Sent(_) => Admit::Taken,
            DatagramEvent::Ended => {
                g.heard_end = true;
                Admit::Taken
            }
        })
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: std::convert::Infallible,
    ) -> Result<Admit<std::convert::Infallible>, Self::Error> {
        match command {}
    }

    fn on_timer(&mut self, _: &mut Env<'_, ()>, (): ()) -> Result<bool, Self::Error> {
        lock(&self.0).grams.timer = None;
        Ok(true)
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, ()>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        let mut shared = lock(&self.0);
        let g = &mut shared.grams;
        if g.end_given {
            return None;
        }
        if let Some(d) = g.out.front() {
            let chunk = Chunk::copy_of(env.budget(), d)?;
            let d = g.out.pop_front().expect("looked at");
            g.handed.push(d);
            return Some(DatagramCommand::Send(Datagram::new(chunk, peer())));
        }
        if g.heard_end {
            g.end_given = true;
            g.sent_at_end = Some(g.sent.len());
            return Some(DatagramCommand::End);
        }
        None
    }

    fn take_event(&mut self) -> Option<std::convert::Infallible> {
        None
    }

    fn deadline(&self) -> Option<(Instant, ())> {
        let g = &lock(&self.0).grams;
        if g.end_given {
            return None;
        }
        g.timer.map(|at| (at, ()))
    }
}

// ---------------------------------------------------------------------------
// The lab, a turn at a time

/// Whether the lab woke the environment's wait for every task to wait.
#[derive(Clone, Default)]
struct IdlePoint(Arc<AtomicBool>);

impl IdlePoint {
    async fn wait(&self, fcx: &Cx) -> Result<(), Cancelled> {
        let mut idle = pin!(fcx.idle());
        poll_fn(|cx| {
            let mark = Waker::from(Arc::new(Mark {
                reached: self.0.clone(),
                task: cx.waker().clone(),
            }));
            idle.as_mut().poll(&mut Context::from_waker(&mark))
        })
        .await
    }
}

struct Mark {
    reached: Arc<AtomicBool>,
    task: Waker,
}

impl Wake for Mark {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.reached.store(true, Ordering::Release);
        self.task.wake_by_ref();
    }
}

type Lab = Pin<Box<dyn Future<Output = fictionet::Result> + Send>>;

pub struct State {
    lab: Option<Lab>,
    shared: Arc<Mutex<Shared>>,
    idle: IdlePoint,
    trace: Vec<u8>,
    /// Lab milliseconds the input asked for.
    clock: u64,
    broken: Option<String>,
}

fn wake(waker: &mut Option<Waker>) {
    if let Some(w) = waker.take() {
        w.wake();
    }
}

/// The environment's move, done inside the lab.
fn act(shared: &Arc<Mutex<Shared>>, choice: &Choice) {
    let mut shared = lock(shared);
    match *choice {
        Choice::Send { bytes, piece } => {
            let s = &mut shared.stream;
            if !s.peer_ended && !s.peer_reset {
                for _ in 0..bytes {
                    if s.sent.len() < BYTES {
                        let b = s.sent.len() as u8;
                        s.sent.push(b);
                        s.unread.push_back(b);
                    }
                }
                s.piece = usize::from(piece.max(1));
                wake(&mut s.read_waker);
            }
        }
        Choice::Fin => {
            shared.stream.peer_ended = true;
            wake(&mut shared.stream.read_waker);
        }
        Choice::Reset => {
            let s = &mut shared.stream;
            s.peer_reset = true;
            wake(&mut s.read_waker);
            wake(&mut s.write_waker);
        }
        Choice::Read(n) => {
            let s = &mut shared.stream;
            s.room = s.room.saturating_add(usize::from(n));
            wake(&mut s.write_waker);
        }
        Choice::Gram(len) => {
            let g = &mut shared.grams;
            if !g.closed && g.arrived.len() < GRAMS {
                let d = vec![g.arrived.len() as u8; usize::from(len % 9)];
                g.arrived.push(d.clone());
                g.queue.push_back(d);
                wake(&mut g.recv_waker);
            }
        }
        Choice::Close => {
            shared.grams.closed = true;
            wake(&mut shared.grams.recv_waker);
        }
        Choice::CancelStream => {
            shared.stream.cancelled = true;
            if let Some(region) = &shared.stream.region {
                region.cancel();
            }
        }
        Choice::CancelGrams => {
            shared.grams.cancelled = true;
            if let Some(region) = &shared.grams.region {
                region.cancel();
            }
        }
        Choice::Wait(_) => {}
    }
}

fn ending<T>(result: Result<T, StackError<std::convert::Infallible>>, done: impl Fn(T) -> Ending) -> Ending {
    match result {
        Ok(end) => done(end),
        Err(StackError::Cancelled) => Ending::Cancelled,
        Err(_) => Ending::Other,
    }
}

impl State {
    fn fail(&mut self, why: String) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }

    /// Runs the lab until every task waits again, or it ends.
    fn run_to_idle(&mut self) {
        self.idle.0.store(false, Ordering::Release);
        for _ in 0..TURNS {
            let Some(lab) = &mut self.lab else {
                return;
            };
            let mut cx = Context::from_waker(Waker::noop());
            if lab.as_mut().poll(&mut cx).is_ready() {
                self.lab = None;
                return;
            }
            if self.idle.0.load(Ordering::Acquire) {
                return;
            }
        }
        self.fail(format!(
            "the lab took {TURNS} turns with its clock still and no point where every task waits"
        ));
    }

    /// The properties, checked where every task waits.
    fn check_now(&mut self) {
        let shared = lock(&self.shared);
        let s = &shared.stream;
        let g = &shared.grams;
        let mut broken = Vec::new();
        // Every byte once and in order: the layer takes the peer's bytes.
        // mutant: src/stdlib/services/stack/live.rs:444 `&self.held()[..n]` -> `&self.held()[1.min(n)..n]`
        // input: seed-1
        if !s.sent.starts_with(&s.took) {
            broken.push(format!("the layer took {:?} of {:?} sent", s.took, s.sent));
        }
        // The connection takes the bytes the layer wrote.
        // mutant: src/stdlib/services/stack/live.rs:312 `chunk.advance(n);` -> `chunk.advance(n - n / 2);`
        // input: seed-1
        if !s.wrote.starts_with(&s.taken) {
            broken.push(format!("the connection took {:?} of {:?} written", s.taken, s.wrote));
        }
        // Each byte the connection took is reported once, by the time
        // every task waits.
        // mutant: src/stdlib/services/stack/live.rs:263 `StreamEvent::Written(self.unreported)` -> `StreamEvent::Written(self.unreported + 1)`
        // input: seed-1
        if s.ending.is_none() && !s.heard_reset && s.reported != s.taken.len() as u64 {
            broken.push(format!(
                "{} bytes reported written of {} the connection took",
                s.reported,
                s.taken.len()
            ));
        }
        // The end comes after the writes.
        // mutant: src/stdlib/services/stack/live.rs:324 `Poll::Pending => Admit::Blocked(StreamCommand::Write(chunk)),` -> `Poll::Pending => Admit::Taken,`
        // input: seed-1
        if s.shut && s.taken.len() < s.wrote.len() + s.out.len() {
            broken.push(format!(
                "the connection shut with {} of {} bytes written",
                s.taken.len(),
                s.wrote.len() + s.out.len()
            ));
        }
        // Every datagram once and in order: the layer takes the socket's.
        // mutant: src/stdlib/services/stack/mod.rs:546 `Chunk::unpaid(bytes)` -> `Chunk::unpaid(bytes.iter().map(|b| b ^ 1).collect::<Vec<u8>>())`
        // input: seed-2
        if !g.arrived.starts_with(&g.took) {
            broken.push(format!("the layer took {:?} of {:?} received", g.took, g.arrived));
        }
        // The socket sends what the layer handed down, nothing after it
        // closed.
        // mutant: src/stdlib/services/stack/mod.rs:454 `socket.send_to(&payload, to);` -> `socket.send_to(&payload, to); socket.send_to(&payload, to);`
        // input: seed-2
        if !g.handed.starts_with(&g.sent) || g.sent_at_end.is_some_and(|n| g.sent.len() > n) {
            broken.push(format!("the socket sent {:?} of {:?} handed down", g.sent, g.handed));
        }
        if let Some(now) = shared.now {
            // A due timer fires: no timer is due when every task waits.
            // mutant: src/stdlib/services/stack/live.rs:401 `self.driver.deadline(),` -> `None,`
            // input: seed-1
            for (side, timer, gone) in [
                ("stream", s.timer, s.ending.is_some()),
                ("datagram", g.timer, g.ending.is_some() || g.end_given),
            ] {
                if !gone && timer.is_some_and(|at| at <= now) {
                    broken.push(format!("the {side} layer's timer is due and has not fired"));
                }
            }
        }
        // Cancellation reaches the layer.
        // mutant: src/stdlib/services/stack/mod.rs:292 `if cancelled.as_mut().poll(cx).is_ready() {` -> `if false && cancelled.as_mut().poll(cx).is_ready() {`
        // input: seed-3
        for (side, cancelled, ending, gone) in [
            ("stream", s.cancelled, s.ending, s.layer_gone),
            ("datagram", g.cancelled, g.ending, g.layer_gone),
        ] {
            let ended_otherwise = ending.is_some_and(|e| e != Ending::Cancelled);
            if cancelled && !ended_otherwise && (ending != Some(Ending::Cancelled) || !gone) {
                broken.push(format!(
                    "the {side} run's region was cancelled, and it returned {ending:?} with its layer gone: {gone}"
                ));
            }
        }
        drop(shared);
        if let Some(why) = broken.into_iter().next() {
            self.fail(why);
        }
    }
}

#[derive(Clone, Debug)]
pub enum Choice {
    /// The peer sends this many bytes, read in pieces of at most `piece`.
    Send { bytes: u8, piece: u8 },
    /// The peer ends its direction.
    Fin,
    /// The peer resets the connection.
    Reset,
    /// The peer reads this many bytes of what waits to be written.
    Read(u8),
    /// A datagram of this many bytes reaches the socket.
    Gram(u8),
    /// The socket closes.
    Close,
    /// A run's region is cancelled.
    CancelStream,
    CancelGrams,
    /// Nothing moves: the lab moves its clock to the next deadline, or by
    /// at most this many milliseconds.
    Wait(u8),
}

impl Choice {
    fn tag(&self) -> u8 {
        match self {
            Choice::Send { .. } => 0,
            Choice::Fin => 1,
            Choice::Reset => 2,
            Choice::Read(_) => 3,
            Choice::Gram(_) => 4,
            Choice::Close => 5,
            Choice::CancelStream => 6,
            Choice::CancelGrams => 7,
            Choice::Wait(_) => 8,
        }
    }
}

/// The specification.
pub struct Runners;

impl Spec for Runners {
    type State = State;
    type Choice = Choice;
    type Key = Vec<u8>;

    fn start(&self) -> State {
        let shared = Arc::new(Mutex::new(Shared::default()));
        let idle = IdlePoint::default();
        let world = {
            let (shared, idle) = (shared.clone(), idle.clone());
            move |fcx: Cx| async move {
                let runner = shared.clone();
                fcx.spawn(move |fcx| async move {
                    let _ = fcx
                        .region(|region| async move {
                            lock(&runner).stream.region = Some(region.clone());
                            let info = ConnInfo::new(1, "10.0.0.1:80".parse().expect("an address"), peer());
                            let result = stack::stream(
                                &region,
                                Conn(runner.clone()),
                                &info,
                                Echo(runner.clone()),
                                Budget::unlimited(),
                                StreamLimits {
                                    idle: None,
                                    write_timeout: None,
                                },
                                |()| {},
                            )
                            .await;
                            lock(&runner).stream.ending = Some(ending(result, |end| match end {
                                StreamEnd::Finished => Ending::Finished,
                                StreamEnd::Reset => Ending::Reset,
                                _ => Ending::Other,
                            }));
                            Ok(())
                        })
                        .await;
                    Ok(())
                });
                let runner = shared.clone();
                fcx.spawn(move |fcx| async move {
                    let _ = fcx
                        .region(|region| async move {
                            lock(&runner).grams.region = Some(region.clone());
                            let result = stack::datagrams(
                                &region,
                                Socket(runner.clone()),
                                "10.0.0.1:53".parse().expect("an address"),
                                Answer(runner.clone()),
                                Budget::unlimited(),
                                |_| {},
                            )
                            .await;
                            lock(&runner).grams.ending = Some(ending(result, |end| match end {
                                DatagramEnd::Finished => Ending::Finished,
                                _ => Ending::Other,
                            }));
                            Ok(())
                        })
                        .await;
                    Ok(())
                });
                loop {
                    idle.wait(&fcx).await?;
                    let next = {
                        let mut shared = lock(&shared);
                        shared.now = Some(fcx.now());
                        shared.next.take()
                    };
                    match next {
                        Some(Choice::Wait(ms)) if ms > 0 => {
                            fcx.sleep(Duration::from_millis(u64::from(ms))).await?;
                        }
                        // Nothing moves: waiting again with nothing done
                        // lets the lab move its clock to the next deadline.
                        Some(Choice::Wait(_)) | None => {}
                        Some(choice) => {
                            act(&shared, &choice);
                            // A move is work: the lab looks for the next
                            // point where every task waits before it moves
                            // its clock.
                            fcx.yield_now().await?;
                        }
                    }
                }
            }
        };
        let mut state = State {
            lab: Some(Box::pin(fictionet::lab(Entropy::from_u64(0), world))),
            shared,
            idle,
            trace: Vec::new(),
            clock: 0,
            broken: None,
        };
        state.run_to_idle();
        state.check_now();
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.lab.is_none() || state.trace.len() >= STEPS {
            return;
        }
        out.extend([
            Choice::Send { bytes: 2, piece: 1 },
            Choice::Fin,
            Choice::Reset,
            Choice::Read(1),
            Choice::Gram(1),
            Choice::Close,
            Choice::CancelStream,
            Choice::CancelGrams,
            Choice::Wait(0),
        ]);
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() || state.trace.len() >= STEPS {
            return None;
        }
        Some(match input.u8() % 9 {
            0 => Choice::Send {
                bytes: input.u8() % 9,
                piece: input.u8() % 9,
            },
            1 => Choice::Fin,
            2 => Choice::Reset,
            3 => Choice::Read(input.u8()),
            4 => Choice::Gram(input.u8()),
            5 => Choice::Close,
            6 => Choice::CancelStream,
            7 => Choice::CancelGrams,
            _ => Choice::Wait(input.u8() % 8),
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.trace.push(choice.tag());
        if let Choice::Wait(ms) = choice {
            state.clock += u64::from(ms);
        }
        lock(&state.shared).next = Some(choice);
        // The environment's task takes its move when the lab wakes it.
        state.run_to_idle();
        state.check_now();
    }

    fn check(&self, state: &State) -> Result<(), String> {
        match &state.broken {
            Some(why) => Err(why.clone()),
            None => Ok(()),
        }
    }

    fn finish(&self, state: &mut State) -> Result<(), String> {
        // The peer ends its direction, reads everything, and the socket
        // closes.
        for choice in [Choice::Fin, Choice::Read(255), Choice::Close] {
            lock(&state.shared).next = Some(choice);
            state.run_to_idle();
            state.check_now();
        }
        for _ in 0..ENDING {
            if state.lab.is_none() || state.broken.is_some() {
                break;
            }
            {
                let mut shared = lock(&state.shared);
                let room = BYTES * 2;
                shared.stream.room = shared.stream.room.max(room);
                wake(&mut shared.stream.write_waker);
                shared.next = Some(Choice::Wait(0));
            }
            state.run_to_idle();
            state.check_now();
            let shared = lock(&state.shared);
            if shared.stream.ending.is_some() && shared.grams.ending.is_some() {
                break;
            }
        }
        self.check(state)?;
        let shared = lock(&state.shared);
        let s = &shared.stream;
        let g = &shared.grams;
        // A run ends when its carrier is done, having echoed everything.
        // mutant: src/stdlib/services/stack/live.rs:234 `self.input = Some(StreamEvent::Ended);` -> `self.input = None;`
        // input: seed-1
        if !s.cancelled && !s.peer_reset && (s.ending != Some(Ending::Finished) || s.taken != s.sent) {
            return Err(format!(
                "the stream run returned {:?} with {} of {} bytes echoed",
                s.ending,
                s.taken.len(),
                s.sent.len()
            ));
        }
        // mutant: src/stdlib/services/stack/mod.rs:558 `input = Some(DatagramEvent::Ended);` -> `input = None;`
        // input: seed-2
        if !g.cancelled && (g.ending != Some(Ending::Finished) || g.sent != g.arrived) {
            return Err(format!(
                "the datagram run returned {:?} with {} of {} datagrams answered",
                g.ending,
                g.sent.len(),
                g.arrived.len()
            ));
        }
        Ok(())
    }

    fn key(&self, state: &State) -> Vec<u8> {
        state.trace.clone()
    }

    fn clock(&self, state: &State) -> u64 {
        state.clock
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = vec![Vec::new()];
    // seed-1: bytes in pieces, writes taken in part and whole, time for
    // the timers, the end.
    let mut s = Seed::new();
    s.u8(0).u8(5).u8(2);
    s.u8(3).u8(2);
    s.u8(8).u8(0);
    s.u8(8).u8(3);
    s.u8(0).u8(3).u8(8);
    s.u8(3).u8(10);
    s.u8(1);
    s.u8(8).u8(2);
    seeds.push(s.take());
    // seed-2: datagrams, time, more datagrams, and the close.
    let mut s = Seed::new();
    s.u8(4).u8(3);
    s.u8(4).u8(0);
    s.u8(8).u8(2);
    s.u8(4).u8(5);
    s.u8(5);
    s.u8(4).u8(1);
    seeds.push(s.take());
    // seed-3: both runs cancelled with work under way.
    let mut s = Seed::new();
    s.u8(0).u8(4).u8(1);
    s.u8(4).u8(2);
    s.u8(6);
    s.u8(7);
    s.u8(8).u8(1);
    seeds.push(s.take());
    // seed-4: the peer resets the connection.
    let mut s = Seed::new();
    s.u8(0).u8(3).u8(3);
    s.u8(2);
    s.u8(8).u8(1);
    seeds.push(s.take());
    seeds
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Runners, data);
}
