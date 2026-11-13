//! Cancellation and completion on the production opened stream.
//!
//! The caller may replace the bytes after any pending call. Every accepted
//! prefix must be confirmed by that call exactly once; flushing must wait
//! for the carrier. The complete call history distinguishes opaque runner
//! states. No clock moves and the layer has no timers.

use std::convert::Infallible;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chunk, Env, Layer, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::stdlib::services::stack::Opened;
use fictionet::{Cx, Seed};

use crate::{Model, StateKey};

#[derive(Default)]
struct Wire {
    room: usize,
    bytes: Vec<u8>,
    waiter: Option<Waker>,
}

pub struct Carrier(Arc<Mutex<Wire>>, bool);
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
        let mut wire = self.0.lock().unwrap();
        if wire.room == 0 {
            if self.1 {
                wire.waiter = Some(cx.waker().clone());
            }
            return Poll::Pending;
        }
        let n = wire.room.min(bytes.len());
        wire.bytes.extend_from_slice(&bytes[..n]);
        wire.room -= n;
        Poll::Ready(Ok(n))
    }
    fn poll_shutdown(&mut self, _: &Cx, _: &mut Context<'_>) -> Poll<Result<(), ConnError>> {
        Poll::Ready(Ok(()))
    }
}

/// A byte preserving layer with independently bounded admission.
pub struct Transfer {
    limit: usize,
    command: Option<Chunk>,
    credit: u64,
    accepted: Vec<u8>,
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
        self.accepted.extend_from_slice(&prefix);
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Write(u8, u8),
    Room(usize),
    Flush,
    Drain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    ConfirmedOnce,
    ConfirmedIsTheCallers,
    NoDuplicate,
    NoHang,
    FlushFence,
}

pub struct State {
    opened: Opened<Transfer, Carrier>,
    cx: Cx,
    _lab: crate::lab::LabRun,
    wire: Arc<Mutex<Wire>>,
    path: Vec<Choice>,
    confirmed: Vec<u8>,
    calls: u8,
    rooms: u8,
    drained: bool,
    failure: Option<Violation>,
}
impl StateKey for State {
    type Key = (Vec<Choice>, Vec<u8>, Vec<u8>, Option<Violation>);
    type Clock = ();
    fn key(&self) -> Self::Key {
        (
            self.path.clone(),
            self.confirmed.clone(),
            self.wire.lock().unwrap().bytes.clone(),
            self.failure,
        )
    }
    fn clock(&self) {}
}

pub struct Writes {
    pub admission: usize,
    pub wakes: bool,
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
            accepted: Vec::new(),
        };
        State {
            opened: Opened::new(
                &cx,
                Carrier(wire.clone(), self.wakes),
                layer,
                Budget::new(1024 * 1024),
            ),
            cx,
            _lab: lab,
            wire,
            path: Vec::new(),
            confirmed: Vec::new(),
            calls: 0,
            rooms: 0,
            drained: false,
            failure: None,
        }
    }
    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.drained {
            return;
        }
        if s.calls < 3 {
            out.extend([
                Choice::Write(1, 1),
                Choice::Write(2, 1),
                Choice::Write(1, 2),
                Choice::Write(2, 2),
                Choice::Flush,
            ]);
        }
        if s.rooms < 2 {
            out.extend([Choice::Room(1), Choice::Room(2)]);
        }
        out.push(Choice::Drain);
    }
    fn apply(&self, s: &mut State, choice: Choice) {
        s.path.push(choice);
        let mut cx = Context::from_waker(Waker::noop());
        match choice {
            Choice::Write(first, len) => {
                s.calls += 1;
                let bytes = [first, 3 - first];
                let before = s.opened.stack().accepted.len();
                match s
                    .opened
                    .poll_write(&s.cx, &mut cx, &bytes[..usize::from(len)])
                {
                    Poll::Ready(Ok(n)) => {
                        if n == 0
                            || n > usize::from(len)
                            || s.opened.stack().accepted[before..] != bytes[..n]
                        {
                            s.failure = Some(Violation::ConfirmedIsTheCallers);
                        } else {
                            s.confirmed.extend_from_slice(&bytes[..n]);
                        }
                    }
                    Poll::Pending => {
                        if s.opened.stack().accepted.len() != before {
                            s.failure = Some(Violation::NoDuplicate);
                        }
                        if s.wire.lock().unwrap().waiter.is_none() {
                            s.failure = Some(Violation::NoHang);
                        }
                    }
                    Poll::Ready(Err(_)) => s.failure = Some(Violation::ConfirmedIsTheCallers),
                }
            }
            Choice::Room(n) => {
                s.rooms += 1;
                let mut wire = s.wire.lock().unwrap();
                wire.room += n;
                if let Some(waker) = wire.waiter.take() {
                    waker.wake();
                }
            }
            Choice::Flush | Choice::Drain => {
                if choice == Choice::Drain {
                    s.wire.lock().unwrap().room = usize::MAX;
                    s.drained = true;
                } else {
                    s.calls += 1;
                }
                match s.opened.poll_flush(&s.cx, &mut cx) {
                    Poll::Ready(Ok(())) => {
                        if s.wire.lock().unwrap().bytes != s.confirmed {
                            s.failure = Some(Violation::FlushFence);
                        }
                    }
                    Poll::Pending => {
                        if s.drained {
                            s.failure = Some(Violation::FlushFence);
                        } else if s.wire.lock().unwrap().waiter.is_none() {
                            s.failure = Some(Violation::NoHang);
                        }
                    }
                    Poll::Ready(Err(_)) => s.failure = Some(Violation::FlushFence),
                }
            }
        }
    }
    fn check(&self, s: &State) -> Result<(), Violation> {
        if let Some(failure) = s.failure {
            return Err(failure);
        }
        if s.opened.stack().accepted != s.confirmed {
            return Err(Violation::ConfirmedOnce);
        }
        let wire = s.wire.lock().unwrap();
        if !s.confirmed.starts_with(&wire.bytes) {
            return Err(Violation::NoDuplicate);
        }
        if s.drained && wire.bytes != s.confirmed {
            return Err(Violation::FlushFence);
        }
        Ok(())
    }
    fn settled(&self, s: &State) -> bool {
        s.drained
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};
    #[test]
    fn cancelled_writes_keep_only_confirmed_prefixes() {
        for admission in [1, 2] {
            let report = explore(
                &Writes {
                    admission,
                    wakes: true,
                },
                Bounds {
                    states: 100_000,
                    depth: 20,
                },
            );
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }
    #[test]
    fn carrier_without_a_wake_breaks_progress() {
        let report = explore(
            &Writes {
                admission: 2,
                wakes: false,
            },
            Bounds {
                states: 100_000,
                depth: 20,
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: Violation::NoHang,
                    ..
                }
            ),
            "{report}"
        );
    }
}
