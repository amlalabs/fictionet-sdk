//! Directional TLS transport termination and the retained effect queue.

use fictionet_core::{Holds, Queue, Source};

pub enum ReadState<S> {
    Open(S),
    Closed(S),
    Failed,
}

pub enum Effect<E> {
    Protocol(E),
    TruncatedEnd,
    Failed(u8),
    CloseWrite,
}

/// Shared transport state for a single connection. `S` owns the live TLS
/// state, including traffic keys. Fatal termination drops it and replaces
/// the effect queue. A read end after close_notify keeps the write half live.
pub struct Transport<S, E, const N: usize> {
    read: ReadState<S>,
    now_ms: u64,
    output: Queue<Effect<E>, N>,
}

impl<S, E, const N: usize> Transport<S, E, N> {
    pub fn new(state: S, now_ms: u64) -> Option<Self> {
        if N < 6 {
            return None;
        }
        Some(Self {
            read: ReadState::Open(state),
            now_ms,
            output: Queue::new(),
        })
    }

    pub fn now_ms(&self) -> u64 {
        self.now_ms
    }

    pub fn read_state(&self) -> &ReadState<S> {
        &self.read
    }

    /// Commit the read-side closure after processing a peer close_notify.
    pub fn close_read(&mut self) {
        let prior = core::mem::replace(&mut self.read, ReadState::Failed);
        self.read = match prior {
            ReadState::Open(state) => ReadState::Closed(state),
            other => other,
        };
    }

    pub fn emit(&mut self, effect: E) -> Result<(), E> {
        if self.output.len() >= N {
            return Err(effect);
        }
        match self.output.push(Effect::Protocol(effect)) {
            Ok(()) => Ok(()),
            Err(Effect::Protocol(effect)) => Err(effect),
            Err(_) => unreachable!("queue returns the supplied effect"),
        }
    }

    /// Handle an orderly transport read end, which is unauthenticated until
    /// the peer has sent close_notify (RFC 8446 section 6.1).
    pub fn transport_end(&mut self) {
        if self.is_open() {
            self.fail(true);
        }
    }

    /// The transport can no longer carry a fatal alert. Preserve a previously
    /// authenticated read end and issue terminal effects only once.
    pub fn transport_failure(&mut self) {
        if !self.failed() {
            self.fail(self.is_open());
        }
    }

    fn is_open(&self) -> bool {
        matches!(self.read, ReadState::Open(_))
    }

    fn failed(&self) -> bool {
        matches!(self.read, ReadState::Failed)
    }

    fn fail(&mut self, truncated: bool) {
        let mut output = Queue::new();
        if truncated {
            self.push_terminal(&mut output, Effect::TruncatedEnd);
        }
        self.push_terminal(&mut output, Effect::Failed(80));
        self.push_terminal(&mut output, Effect::CloseWrite);
        self.output = output;
        self.read = ReadState::Failed;
    }

    fn push_terminal(&self, output: &mut Queue<Effect<E>, N>, effect: Effect<E>) {
        match output.push(effect) {
            Ok(()) => (),
            Err(_) => unreachable!("terminal effects fit in a fresh queue"),
        }
    }
}

impl<S, E, const N: usize> Source<Effect<E>> for Transport<S, E, N> {
    fn next(&mut self) -> Option<Effect<E>> {
        self.output.pop()
    }
}

impl<S, E, const N: usize> Holds<Effect<E>> for Transport<S, E, N> {
    fn holds(&self) -> bool {
        !self.output.is_empty()
    }
}
