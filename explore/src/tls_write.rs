//! Writes through the production opened stream, `Opened::poll_write` and
//! `poll_flush`, as the old `Write.tla` checked them: a caller writes
//! strings of up to three bytes over two letters, retries after a Pending
//! or moves on to other bytes, and flushes, five calls in all, while the
//! connection below takes bytes as room comes.
//!
//! The stack is a layer that takes at most `admission` bytes of a write
//! (`Chunk` in the old model) and reports what the connection wrote. The
//! connection takes as much as it has room for and registers the caller's
//! waker when it has none, unless it is the control that loses wakes.
//!
//! The key is the state the code holds: the opened stream's snapshot (its
//! runner, what is outstanding, how it ended), the stack's fields, the
//! connection's room and waker, and the bytes taken and not yet confirmed
//! or not yet on the wire. [`check`] states the properties on every state.

use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, Env, Layer, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::stdlib::services::stack::{Opened, OpenedSnapshot, WriteMutation};
use fictionet::{Cx, Seed};

use crate::{Model, StateKey};

/// The most calls a caller makes (`MaxCalls`).
const CALLS: u8 = 5;
/// The most times the connection gets room.
const ROOMS: u8 = 3;

/// What the connection and the stack share with the explorer.
#[derive(Debug, Default)]
struct Wire {
    room: usize,
    waiter: Option<Waker>,
    /// Bytes the stack took that have not reached the connection, in order.
    taken: VecDeque<u8>,
    /// Bytes the stack took that no call has confirmed yet, in order.
    unconfirmed: VecDeque<u8>,
    /// The stack took a write while bytes of an earlier one were not yet
    /// on the connection, or the connection got bytes the stack never
    /// took.
    duplicate: bool,
}

/// The connection below, which takes what it has room for.
pub struct Carrier {
    wire: Arc<Mutex<Wire>>,
    wakes: bool,
}

impl Connection for Carrier {
    fn poll_read(
        &mut self,
        _: &Cx,
        _: &mut Context<'_>,
        _: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        Poll::Pending
    }
    fn poll_write(
        &mut self,
        _: &Cx,
        cx: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut wire = self.wire.lock().unwrap();
        if wire.room == 0 {
            if self.wakes {
                wire.waiter = Some(cx.waker().clone());
            }
            return Poll::Pending;
        }
        let n = wire.room.min(bytes.len());
        for byte in &bytes[..n] {
            if wire.taken.pop_front() != Some(*byte) {
                wire.duplicate = true;
            }
        }
        wire.room -= n;
        Poll::Ready(Ok(n))
    }
    fn poll_shutdown(&mut self, _: &Cx, _: &mut Context<'_>) -> Poll<Result<(), ConnError>> {
        Poll::Ready(Ok(()))
    }
}

/// A byte preserving layer that takes at most `limit` bytes of a write and
/// reports what went below written.
pub struct Transfer {
    limit: usize,
    command: Option<Chunk>,
    credit: u64,
    wire: Arc<Mutex<Wire>>,
}

impl Layer for Transfer {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = Infallible;
    type Error = ConnError;
    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, ConnError> {
        if let StreamEvent::Written(n) = event {
            self.credit += n;
        }
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, ConnError> {
        if self.command.is_some() {
            return Ok(Admit::Blocked(command));
        }
        let StreamCommand::Write(mut chunk) = command else {
            return Ok(Admit::Closed(command));
        };
        let n = chunk.len().min(self.limit);
        let prefix = chunk.split_to(n);
        let mut wire = self.wire.lock().unwrap();
        if !wire.taken.is_empty() {
            wire.duplicate = true;
        }
        wire.taken.extend(prefix.iter());
        wire.unconfirmed.extend(prefix.iter());
        drop(wire);
        self.command = Some(prefix);
        Ok(if chunk.is_empty() {
            Admit::Taken
        } else {
            Admit::Partial(StreamCommand::Write(chunk))
        })
    }
    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<StreamCommand> {
        self.command.take().map(StreamCommand::Write)
    }
    fn take_event(&mut self) -> Option<StreamEvent> {
        (self.credit > 0).then(|| StreamEvent::Written(std::mem::take(&mut self.credit)))
    }
}

/// What the caller and the connection do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// `poll_write` of these bytes.
    Write(Bytes),
    /// `poll_flush`.
    Flush,
    /// The connection gets room for this many bytes.
    Room(usize),
    /// The connection takes everything from now on, and the caller
    /// flushes.
    Drain,
}

/// A string of one to three bytes over two letters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bytes {
    len: u8,
    letters: [u8; 3],
}

impl Bytes {
    fn all() -> impl Iterator<Item = Bytes> {
        (1..=3u8).flat_map(|len| {
            (0..1u8 << len).map(move |bits| Bytes {
                len,
                letters: [0, 1, 2].map(|i| {
                    if i < len && bits >> i & 1 == 1 {
                        b'b'
                    } else {
                        b'a'
                    }
                }),
            })
        })
    }

    fn as_slice(&self) -> &[u8] {
        &self.letters[..usize::from(self.len)]
    }
}

/// The properties of the old `Write.tla`, and the flush rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// No byte is confirmed to a caller twice, and every byte the stack
    /// took is confirmed.
    ConfirmedOnce,
    /// `Ok(k)` only when the call's first `k` bytes are what the stack
    /// took.
    ConfirmedIsTheCallers,
    /// A new write is taken only once the one before is all on the
    /// connection, and the connection gets only what the stack took.
    NoDuplicate,
    /// `Pending` only with a waker registered for what can move next.
    NoHang,
    /// A flush returns only once every confirmed byte is on the
    /// connection.
    FlushFence,
}

pub struct State {
    opened: Opened<Transfer, Carrier>,
    cx: Cx,
    _lab: crate::lab::LabRun,
    wire: Arc<Mutex<Wire>>,
    calls: u8,
    rooms: u8,
    drained: bool,
    failure: Option<Violation>,
}

/// What two states must share to be one.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    opened: OpenedSnapshot,
    stack: (Option<Vec<u8>>, u64),
    room: usize,
    waiter: bool,
    taken: Vec<u8>,
    unconfirmed: Vec<u8>,
    duplicate: bool,
    calls: u8,
    rooms: u8,
    drained: bool,
    failure: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();
    fn key(&self) -> Key {
        let wire = self.wire.lock().unwrap();
        let stack = self.opened.stack();
        Key {
            opened: self.opened.snapshot(self.cx.now()),
            stack: (stack.command.as_ref().map(|c| c.to_vec()), stack.credit),
            room: wire.room,
            waiter: wire.waiter.is_some(),
            taken: wire.taken.iter().copied().collect(),
            unconfirmed: wire.unconfirmed.iter().copied().collect(),
            duplicate: wire.duplicate,
            calls: self.calls,
            rooms: self.rooms,
            drained: self.drained,
            failure: self.failure,
        }
    }
    fn clock(&self) {}
}

/// The opened stream over a stack that takes `admission` bytes at a time,
/// with one rule broken or none.
pub struct Writes {
    pub admission: usize,
    pub wakes: bool,
    pub mutation: WriteMutation,
}

fn context() -> (Cx, crate::lab::LabRun) {
    let saved = Arc::new(Mutex::new(None));
    let slot = saved.clone();
    let mut lab = crate::lab::LabRun::new(Seed::from_u64(0), move |cx| async move {
        *slot.lock().unwrap() = Some(cx.clone());
        cx.idle().await?;
        std::future::pending().await
    });
    lab.turn();
    let cx = saved.lock().unwrap().take().unwrap();
    assert!(!cx.is_cancelled());
    (cx, lab)
}

/// The safety properties, checked on every state.
pub fn check(state: &State) -> Result<(), Violation> {
    if let Some(failure) = state.failure {
        return Err(failure);
    }
    let wire = state.wire.lock().unwrap();
    if wire.duplicate {
        return Err(Violation::NoDuplicate);
    }
    // Between calls every byte the stack took has been confirmed.
    if !wire.unconfirmed.is_empty() {
        return Err(Violation::ConfirmedOnce);
    }
    if state.drained && !wire.taken.is_empty() {
        return Err(Violation::FlushFence);
    }
    Ok(())
}

impl State {
    fn write(&mut self, bytes: &[u8]) {
        let mut cx = Context::from_waker(Waker::noop());
        self.wire.lock().unwrap().waiter = None;
        match self.opened.poll_write(&self.cx, &mut cx, bytes) {
            Poll::Ready(Ok(n)) => {
                let mut wire = self.wire.lock().unwrap();
                if n > bytes.len() || n > wire.unconfirmed.len() {
                    self.failure = Some(Violation::ConfirmedIsTheCallers);
                    return;
                }
                for byte in &bytes[..n] {
                    if wire.unconfirmed.pop_front() != Some(*byte) {
                        self.failure = Some(Violation::ConfirmedIsTheCallers);
                    }
                }
            }
            Poll::Pending => {
                let wire = self.wire.lock().unwrap();
                if wire.waiter.is_none() {
                    self.failure = Some(Violation::NoHang);
                }
                if !wire.unconfirmed.is_empty() {
                    self.failure = Some(Violation::ConfirmedOnce);
                }
            }
            Poll::Ready(Err(_)) => self.failure = Some(Violation::ConfirmedIsTheCallers),
        }
    }

    fn flush(&mut self) {
        let mut cx = Context::from_waker(Waker::noop());
        self.wire.lock().unwrap().waiter = None;
        match self.opened.poll_flush(&self.cx, &mut cx) {
            Poll::Ready(Ok(())) => {
                if !self.wire.lock().unwrap().taken.is_empty() {
                    self.failure = Some(Violation::FlushFence);
                }
            }
            Poll::Pending => {
                if self.drained {
                    self.failure = Some(Violation::FlushFence);
                } else if self.wire.lock().unwrap().waiter.is_none() {
                    self.failure = Some(Violation::NoHang);
                }
            }
            Poll::Ready(Err(_)) => self.failure = Some(Violation::FlushFence),
        }
    }
}

impl Model for Writes {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let (cx, lab) = context();
        let wire = Arc::new(Mutex::new(Wire::default()));
        let layer = Transfer {
            limit: self.admission,
            command: None,
            credit: 0,
            wire: wire.clone(),
        };
        let mut opened = Opened::new(
            &cx,
            Carrier {
                wire: wire.clone(),
                wakes: self.wakes,
            },
            layer,
            Budget::new(1024 * 1024),
        );
        opened.mutate(self.mutation);
        State {
            opened,
            cx,
            _lab: lab,
            wire,
            calls: 0,
            rooms: 0,
            drained: false,
            failure: None,
        }
    }
    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.drained || s.failure.is_some() {
            return;
        }
        if s.calls < CALLS {
            out.extend(Bytes::all().map(Choice::Write));
            out.push(Choice::Flush);
        }
        if s.rooms < ROOMS {
            out.extend([Choice::Room(1), Choice::Room(2)]);
        }
        out.push(Choice::Drain);
    }
    fn apply(&self, s: &mut State, choice: Choice) {
        match choice {
            Choice::Write(bytes) => {
                s.calls += 1;
                s.write(bytes.as_slice());
            }
            Choice::Room(n) => {
                s.rooms += 1;
                let mut wire = s.wire.lock().unwrap();
                wire.room += n;
                if let Some(waker) = wire.waiter.take() {
                    waker.wake();
                }
            }
            Choice::Flush => {
                s.calls += 1;
                s.flush();
            }
            Choice::Drain => {
                s.wire.lock().unwrap().room = usize::MAX;
                s.drained = true;
                s.flush();
            }
        }
    }
    fn check(&self, s: &State) -> Result<(), Violation> {
        check(s)
    }
    fn settled(&self, s: &State) -> bool {
        s.drained || s.failure.is_some()
    }
}
