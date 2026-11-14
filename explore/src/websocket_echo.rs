//! Exhaustive schedules of the same asynchronous echo loops as the HTTP tests.
//!
//! Each receive supplies complete masked frames, including adversarial suffixes
//! after close. Every response can be written whole or one byte followed by its
//! remainder. The finite fair write schedules check that close obligations drain;
//! this history-keyed search makes no claim about arbitrary scheduler starvation.
//! As in the echo model, valid data inputs are text: the prefixed service
//! intentionally declines binary messages. Payload equality is covered by the
//! transport regressions; this exploration checks close ordering and completion.

use crate::lab::{IdlePoint, LabRun, LabState};
use crate::{Bounds, Model, Report, StateKey, explore};
use fictionet::stdlib::{
    codec::Wire,
    network::{ConnError, Connection},
    protocols::websocket::{Frame, Header, Message, Opcode},
};
use fictionet::world::Env;
use fictionet::{AsyncState, BoxedConnection, Cx, RunProc, Seed};
use std::{
    future::Future,
    sync::atomic::{AtomicBool, Ordering},
    sync::{Arc, Mutex},
    task::{Poll, Waker},
};

#[path = "../../tests/support/websocket_echo.rs"]
mod handler;
pub use handler::Style;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Input {
    Text,
    Ping,
    Pong,
    Close,
    CloseThenText,
    CloseThenClose,
    Malformed,
}
impl Input {
    fn bytes(self) -> Vec<u8> {
        let message = match self {
            Self::Text => Message::Text("hello".into()),
            Self::Ping => Message::Ping(vec![1, 2]),
            Self::Pong => Message::Pong(vec![3]),
            Self::Close => Message::Close(None),
            Self::Malformed => return vec![0x83, 0x80, 1, 2, 3, 4],
            Self::CloseThenText | Self::CloseThenClose => {
                let mut bytes = Self::Close.bytes();
                bytes.extend(
                    if self == Self::CloseThenText {
                        Self::Text
                    } else {
                        Self::Close
                    }
                    .bytes(),
                );
                return bytes;
            }
        };
        message
            .to_frame(Some([1, 2, 3, 4]))
            .unwrap()
            .to_bytes()
            .unwrap()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Receive(Input),
    Write(usize),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Io {
    incoming: Vec<u8>,
    output: Vec<u8>,
    credit: usize,
    pending_write: usize,
    dropped: bool,
    reads: usize,
}
/// The handler's connection: what the explorer feeds and allows, and the
/// waker of the handler's task while a read or write waits.
struct Pipe {
    io: Arc<Mutex<Io>>,
    waiter: Arc<Mutex<Option<Waker>>>,
}
impl Pipe {
    /// Waits for the explorer's next move.
    fn wait(&self, env: &mut Env<'_, AsyncState, RunProc>) {
        *self.waiter.lock().unwrap() = Some(env.task_waker());
    }
}
impl Drop for Pipe {
    fn drop(&mut self) {
        self.io.lock().unwrap().dropped = true;
    }
}
impl Connection<AsyncState, RunProc> for Pipe {
    fn poll_read(
        &mut self,
        env: &mut Env<'_, AsyncState, RunProc>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut io = self.io.lock().unwrap();
        if io.incoming.is_empty() {
            self.wait(env);
            return Poll::Pending;
        }
        let n = buf.len().min(io.incoming.len());
        buf[..n].copy_from_slice(&io.incoming[..n]);
        io.incoming.drain(..n);
        io.reads += 1;
        Poll::Ready(Ok(n))
    }
    fn poll_write(
        &mut self,
        env: &mut Env<'_, AsyncState, RunProc>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut io = self.io.lock().unwrap();
        io.pending_write = data.len();
        if io.credit == 0 {
            self.wait(env);
            return Poll::Pending;
        }
        let n = data.len().min(io.credit);
        io.credit = 0;
        io.output.extend_from_slice(&data[..n]);
        io.pending_write = data.len() - n;
        Poll::Ready(Ok(n))
    }
    fn poll_shutdown(
        &mut self,
        _: &mut Env<'_, AsyncState, RunProc>,
    ) -> Poll<Result<(), ConnError>> {
        Poll::Ready(Ok(()))
    }
}

/// The path identifies every opaque future state conservatively: no two
/// different schedules are merged. The observable connection is keyed too.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    path: Vec<Choice>,
    io: Io,
    ended: bool,
}
pub struct State {
    /// The lab the handler runs in, as a task of its own, since a
    /// connection is called with the `Env` of the task that steps it.
    lab: LabRun,
    /// Where the lab's other task waits, so that the lab does not end
    /// while the handler waits for the explorer.
    idle: IdlePoint,
    /// The handler returned.
    done: Arc<AtomicBool>,
    waiter: Arc<Mutex<Option<Waker>>>,
    io: Arc<Mutex<Io>>,
    path: Vec<Choice>,
    ended: bool,
}
impl State {
    /// A lab that runs `handler` on a pipe the explorer feeds, moved on
    /// until every task waits.
    fn start<F, Fut>(handler: F) -> State
    where
        F: FnOnce(Cx, BoxedConnection) -> Fut + Send + 'static,
        Fut: Future<Output = fictionet::Result> + Send + 'static,
    {
        let io = Arc::new(Mutex::new(Io::default()));
        let waiter = Arc::new(Mutex::new(None));
        let conn: BoxedConnection = Box::new(Pipe {
            io: io.clone(),
            waiter: waiter.clone(),
        });
        let (idle, done) = (IdlePoint::default(), Arc::new(AtomicBool::new(false)));
        let world = {
            let (idle, done) = (idle.clone(), done.clone());
            move |cx: Cx| async move {
                let returned = done.clone();
                let _handler = cx.spawn(move |cx| async move {
                    // Only that the handler returned is checked, as it was
                    // when the future was polled by hand: an error ends it
                    // like a return.
                    let _ = handler(cx, conn).await;
                    returned.store(true, Ordering::Release);
                    Ok(())
                });
                while !done.load(Ordering::Acquire) {
                    idle.wait(&cx).await?;
                }
                Ok(())
            }
        };
        let mut state = State {
            lab: LabRun::new(Seed::from_u64(0), world),
            idle,
            done,
            waiter,
            io,
            path: Vec::new(),
            ended: false,
        };
        state.poll();
        state
    }

    /// Wakes the handler if it waits on the pipe, and turns the lab until
    /// every task waits again or the lab has stopped. A handler that waits
    /// on something other than the pipe, such as a future that never
    /// ends, stalls the lab, and stays where it was.
    fn poll(&mut self) {
        if let Some(waker) = self.waiter.lock().unwrap().take() {
            waker.wake();
        }
        self.idle.clear();
        while !self.idle.reached() && self.lab.state() == LabState::Running {
            self.lab.turn();
        }
        self.ended = self.done.load(Ordering::Acquire);
    }
}
impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        Key {
            path: self.path.clone(),
            io: self.io.lock().unwrap().clone(),
            ended: self.ended,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    OneCloseEachWay,
    NoDataAfterClose,
    CloseIsAnswered,
    RfcTcpClosedAfterHandshake,
    RfcServerClosesTcp,
    RfcDiscardAfterClose,
    RfcSafety,
    FailCloses,
    StateOrder,
}

pub struct Echo {
    pub steps: u8,
    pub style: Style,
}

impl Model for Echo {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let style = self.style;
        State::start(move |cx, conn| async move { handler::echo(&cx, conn, style).await })
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.ended {
            return;
        }
        let io = state.io.lock().unwrap();
        if io.pending_write > 0 {
            out.push(Choice::Write(io.pending_write));
            if io.pending_write > 1 && matches!(state.path.last(), Some(Choice::Receive(_))) {
                out.push(Choice::Write(1));
            }
        } else if state
            .path
            .iter()
            .filter(|c| matches!(c, Choice::Receive(_)))
            .count()
            < usize::from(self.steps)
        {
            out.extend(
                [
                    Input::Text,
                    Input::Ping,
                    Input::Pong,
                    Input::Close,
                    Input::CloseThenText,
                    Input::CloseThenClose,
                    Input::Malformed,
                ]
                .map(Choice::Receive),
            );
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        {
            let mut io = state.io.lock().unwrap();
            match choice {
                Choice::Receive(input) => io.incoming.extend(input.bytes()),
                Choice::Write(n) => io.credit = n,
            }
        }
        state.path.push(choice);
        state.poll();
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        check(state, None)
    }
    fn settled(&self, state: &State) -> bool {
        state.ended
            || (!received_close(state)
                && !state.path.contains(&Choice::Receive(Input::Malformed))
                && state.io.lock().unwrap().pending_write == 0)
    }
}

fn received_close(state: &State) -> bool {
    state.path.iter().any(|choice| {
        matches!(
            choice,
            Choice::Receive(Input::Close | Input::CloseThenText | Input::CloseThenClose)
        )
    })
}

fn check(state: &State, property: Option<Violation>) -> Result<(), Violation> {
    let selected = |violation| property.is_none_or(|p| p == violation);
    let io = state.io.lock().unwrap();
    let mut close = 0;
    let mut bytes = io.output.as_slice();
    while let Some(header) = Header::parse(bytes).map_err(|_| Violation::RfcSafety)? {
        let n = header.header_len + header.len;
        if bytes.len() < n {
            break;
        }
        let reply = Frame::parse(&bytes[..n]).map_err(|_| Violation::RfcSafety)?;
        if close > 0 && selected(Violation::RfcDiscardAfterClose) {
            return Err(Violation::RfcDiscardAfterClose);
        }
        match reply.opcode {
            Opcode::Close => close += 1,
            Opcode::Text | Opcode::Binary if close > 0 && selected(Violation::NoDataAfterClose) => {
                return Err(Violation::NoDataAfterClose);
            }
            _ => {}
        }
        bytes = &bytes[n..];
    }
    if close > 1 && selected(Violation::OneCloseEachWay) {
        return Err(Violation::OneCloseEachWay);
    }
    let received = received_close(state);
    if let Some(index) = state
        .path
        .iter()
        .filter_map(|choice| match choice {
            Choice::Receive(input) => Some(input),
            _ => None,
        })
        .position(|input| {
            matches!(
                input,
                Input::Close | Input::CloseThenText | Input::CloseThenClose
            )
        })
        && io.reads > index + 1
        && selected(Violation::RfcDiscardAfterClose)
    {
        return Err(Violation::RfcDiscardAfterClose);
    }
    let failed = state.path.contains(&Choice::Receive(Input::Malformed));
    if received && close == 0 && io.pending_write == 0 && selected(Violation::CloseIsAnswered) {
        return Err(Violation::CloseIsAnswered);
    }
    if state.ended
        && !(received && close > 0 || failed)
        && selected(Violation::RfcTcpClosedAfterHandshake)
    {
        return Err(Violation::RfcTcpClosedAfterHandshake);
    }
    if close > 0 && !state.ended && io.pending_write == 0 && selected(Violation::RfcServerClosesTcp)
    {
        return Err(Violation::RfcServerClosesTcp);
    }
    if failed && !state.ended && selected(Violation::FailCloses) {
        return Err(Violation::FailCloses);
    }
    if state.ended != io.dropped && selected(Violation::StateOrder) {
        return Err(Violation::StateOrder);
    }
    Ok(())
}

pub fn run() -> Vec<(Style, Report<Choice, Violation>)> {
    [Style::Plain, Style::Prefixed]
        .into_iter()
        .map(|style| {
            (
                style,
                explore(
                    &Echo { steps: 4, style },
                    Bounds {
                        states: 500_000,
                        depth: 100,
                    },
                ),
            )
        })
        .collect()
}

pub mod controls {
    use super::*;
    use fictionet::stdlib::network::ConnectionExt;

    #[derive(Clone, Copy, Debug)]
    pub enum Wrong {
        OmitReply,
        ContinueAfterClose,
        LazyReply,
        LazyReturn,
    }

    // These handlers use the same connection contract as the real handlers.
    // They deliberately mishandle close, including forgetting decoder closure.
    async fn wrong(cx: &Cx, mut conn: BoxedConnection, part: Wrong) -> fictionet::Result {
        let mut buf = [0; 4096];
        loop {
            let n = cx.until_cancelled(conn.read(&mut buf)).await?;
            if n == 0 {
                return Ok(());
            }
            let mut bytes = &buf[..n];
            while let Some(header) = Header::parse(bytes)? {
                let n = header.header_len + header.len;
                let mut frame = Frame::parse(&bytes[..n])?;
                bytes = &bytes[n..];
                frame.mask = None;
                if frame.opcode == Opcode::Close {
                    match part {
                        Wrong::OmitReply => return Ok(()),
                        Wrong::LazyReply => std::future::pending::<()>().await,
                        _ => {}
                    }
                }
                if frame.opcode == Opcode::Pong {
                    continue;
                }
                if frame.opcode == Opcode::Ping {
                    frame.opcode = Opcode::Pong;
                }
                cx.until_cancelled(conn.write_all(&frame.to_bytes()?))
                    .await?;
                if frame.opcode == Opcode::Close {
                    match part {
                        Wrong::LazyReturn => std::future::pending::<()>().await,
                        Wrong::ContinueAfterClose => {}
                        _ => return Ok(()),
                    }
                }
            }
        }
    }

    pub struct Control {
        pub wrong: Wrong,
        pub property: Violation,
    }
    impl Model for Control {
        type State = State;
        type Choice = Choice;
        type Violation = Violation;
        fn start(&self) -> State {
            let wrong_part = self.wrong;
            State::start(move |cx, conn| async move { wrong(&cx, conn, wrong_part).await })
        }
        fn choices(&self, state: &State, out: &mut Vec<Choice>) {
            Echo {
                steps: 4,
                style: Style::Plain,
            }
            .choices(state, out);
        }
        fn apply(&self, state: &mut State, choice: Choice) {
            Echo {
                steps: 4,
                style: Style::Plain,
            }
            .apply(state, choice);
        }
        fn check(&self, state: &State) -> Result<(), Violation> {
            check(state, Some(self.property))
        }
        fn settled(&self, state: &State) -> bool {
            Echo {
                steps: 4,
                style: Style::Plain,
            }
            .settled(state)
        }
    }

    pub const EXPECTED: [(Wrong, Violation); 6] = [
        (Wrong::OmitReply, Violation::CloseIsAnswered),
        (Wrong::OmitReply, Violation::RfcTcpClosedAfterHandshake),
        (Wrong::ContinueAfterClose, Violation::OneCloseEachWay),
        (Wrong::ContinueAfterClose, Violation::NoDataAfterClose),
        (Wrong::LazyReply, Violation::CloseIsAnswered),
        (Wrong::LazyReturn, Violation::RfcServerClosesTcp),
    ];

    #[test]
    fn wrong_handlers_break_the_named_close_rule() {
        for (wrong, property) in EXPECTED {
            let model = Control { wrong, property };
            let report = explore(
                &model,
                Bounds {
                    states: 50_000,
                    depth: 100,
                },
            );
            let crate::Verdict::Violated { path, violation } = report.verdict else {
                panic!("{property:?}: {report:?}");
            };
            assert_eq!(violation, property);
            let state = crate::replay(&model, &path);
            assert_eq!(model.check(&state), Err(property));
        }
    }

    #[test]
    fn both_handlers_finish_every_close() {
        for (style, report) in run() {
            assert!(
                matches!(report.verdict, crate::Verdict::Holds),
                "{style:?}: {report:?}"
            );
        }
    }
}
