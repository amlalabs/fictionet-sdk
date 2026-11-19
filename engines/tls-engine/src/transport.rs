//! Directional TLS transport termination and the retained effect queue.

use alloc::vec::Vec;

use crate::tickets::Tickets;
use fictionet_core::{Holds, Queue, Source, Time, Wake};

/// Retention of the TLS state after the read direction terminates.
pub enum ReadState<S> {
    /// Incoming records can still be processed.
    Open(S),
    /// The peer closed cleanly; write state remains live.
    Closed(S),
    /// Fatal termination discarded the live state.
    Failed,
}

/// Protocol output and directional transport termination.
pub enum Effect<E> {
    /// An effect produced by the TLS protocol.
    Protocol(E),
    /// The transport ended without an authenticated TLS close.
    TruncatedEnd,
    /// The connection failed with the supplied alert description.
    Failed(u8),
    /// The transport should close its write direction.
    CloseWrite,
}

/// Separates sealed records from notifications. Records leave in the order
/// they were sealed (RFC 8446 section 5.3), so a fatal alert can follow only
/// records the peer will receive first.
pub trait Sealed {
    /// Whether this effect is a sealed record on the wire.
    fn is_record(&self) -> bool;
}

impl<E: Sealed> Sealed for Effect<E> {
    fn is_record(&self) -> bool {
        match self {
            Self::Protocol(effect) => effect.is_record(),
            Self::TruncatedEnd | Self::Failed(_) | Self::CloseWrite => false,
        }
    }
}

/// Sealed effects held behind the fixed-capacity output queue.
pub(crate) struct SendCursor<E> {
    effects: Vec<Option<Effect<E>>>,
    next: usize,
}

impl<E> SendCursor<E> {
    pub(crate) const fn new() -> Self {
        Self {
            effects: Vec::new(),
            next: 0,
        }
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.next == self.effects.len()
    }

    fn take(&mut self) -> Effect<E> {
        let Some(effect) = self.effects[self.next].take() else {
            unreachable!("the cursor points to an unsent effect");
        };
        self.next += 1;
        if self.is_empty() {
            *self = Self::new();
        }
        effect
    }
}

impl<E: Sealed> SendCursor<E> {
    /// Whether a sealed record is still held. A fatal alert sealed now
    /// would reach the peer before it, so none is sent (RFC 8446 section 6.2).
    pub(crate) fn holds_record(&self) -> bool {
        let mut index = self.next;
        while index < self.effects.len() {
            if let Some(effect) = &self.effects[index] {
                if effect.is_record() {
                    return true;
                }
            }
            index += 1;
        }
        false
    }
}

/// Shared transport state for a single connection.
///
/// `S` owns the live TLS
/// state, including traffic keys. Fatal termination drops it and replaces
/// the effect queue. A read end after `close_notify` keeps the write half live.
pub struct Transport<S, E, const N: usize> {
    pub(crate) read: ReadState<S>,
    now_ms: u64,
    pub(crate) output: Queue<Effect<E>, N>,
    pub(crate) outgoing: SendCursor<E>,
}

impl<S, E, const N: usize> Transport<S, E, N> {
    /// Creates a transport when its queue can hold all terminal effects.
    pub fn new(state: S, now_ms: u64) -> Option<Self> {
        if N < 6 {
            return None;
        }
        Some(Self {
            read: ReadState::Open(state),
            now_ms,
            output: Queue::new(),
            outgoing: SendCursor::new(),
        })
    }

    /// Returns the local connection clock in milliseconds.
    pub const fn now_ms(&self) -> u64 {
        self.now_ms
    }

    /// Borrows the current read state and any retained TLS state.
    pub const fn read_state(&self) -> &ReadState<S> {
        &self.read
    }

    pub(crate) const fn live_mut(&mut self) -> Option<&mut S> {
        match &mut self.read {
            ReadState::Open(state) | ReadState::Closed(state) => Some(state),
            ReadState::Failed => None,
        }
    }

    /// Remaining queue capacity for a nonterminal transition. Fatal
    /// transitions replace the queue and do not use this limit.
    pub const fn output_room(&self, count: usize) -> bool {
        count <= N - self.output.len()
    }

    /// Commit the read-side closure after processing a peer `close_notify`.
    pub fn close_read(&mut self) {
        let prior = core::mem::replace(&mut self.read, ReadState::Failed);
        self.read = match prior {
            ReadState::Open(state) => ReadState::Closed(state),
            other => other,
        };
    }

    /// Enqueues one protocol effect while the connection is live.
    ///
    /// # Errors
    ///
    /// Returns the supplied effect when the transport failed or the queue is full.
    pub fn emit(&mut self, effect: E) -> Result<(), E> {
        if self.failed() | (self.output.len() >= N) {
            return Err(effect);
        }
        match self.output.push(Effect::Protocol(effect)) {
            Ok(()) => Ok(()),
            Err(Effect::Protocol(effect)) => Err(effect),
            Err(_) => unreachable!("queue returns the supplied effect"),
        }
    }

    /// Move one held handshake effect to the output FIFO. Refuse without
    /// mutation when writing is unavailable, no effect is held, or the FIFO is full.
    pub fn flush(&mut self) -> bool {
        if self.failed() {
            return false;
        }
        if self.outgoing.is_empty() {
            return false;
        }
        if !self.output_room(1) {
            return false;
        }
        let effect = self.outgoing.take();
        match self.output.push(effect) {
            Ok(()) => true,
            Err(_) => unreachable!("the output has room for one effect"),
        }
    }

    /// Handle an orderly transport read end, which is unauthenticated until
    /// the peer has sent `close_notify` (RFC 8446 section 6.1).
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

    const fn is_open(&self) -> bool {
        matches!(self.read, ReadState::Open(_))
    }

    const fn failed(&self) -> bool {
        matches!(self.read, ReadState::Failed)
    }

    fn fail(&mut self, truncated: bool) {
        let mut output = Queue::new();
        if truncated {
            push_terminal(&mut output, Effect::TruncatedEnd);
        }
        push_terminal(&mut output, Effect::Failed(80));
        push_terminal(&mut output, Effect::CloseWrite);
        self.output = output;
        self.outgoing = SendCursor::new();
        self.read = ReadState::Failed;
    }
}

impl<S, E: Sealed, const N: usize> Transport<S, E, N> {
    fn queued_records(&self) -> usize {
        let mut records = 0;
        let mut index = 0;
        while index < self.output.len() {
            if let Some(effect) = self.output.get(index) {
                if effect.is_record() {
                    records += 1;
                }
            }
            index += 1;
        }
        records
    }

    /// Whether a fatal alert and its three terminal effects fit behind the
    /// queued records, which stay ahead of it (RFC 8446 section 5.3). The
    /// count is needed only when the queue is nearly full.
    pub(crate) fn alert_room(&self) -> bool {
        if self.output.len() <= N - 4 {
            return true;
        }
        self.queued_records() <= N - 4
    }

    /// A fresh queue holding the queued records in order; the notifications
    /// are dropped.
    pub(crate) fn take_records(&mut self) -> Queue<Effect<E>, N> {
        let mut kept = Queue::new();
        let mut remaining = self.output.len();
        while remaining > 0 {
            if let Some(effect) = self.output.pop() {
                if effect.is_record() {
                    push_terminal(&mut kept, effect);
                }
            }
            remaining -= 1;
        }
        kept
    }
}

pub(crate) fn push_terminal<E, const N: usize>(
    output: &mut Queue<Effect<E>, N>,
    effect: Effect<E>,
) {
    match output.push(effect) {
        Ok(()) => (),
        Err(_) => unreachable!("terminal effects fit in a fresh queue"),
    }
}

/// Live state with its locally retained resumption tickets. The TLS state
/// and ticket storage have the same lifetime on fatal transport failure.
pub struct Session<S, P, const T: usize> {
    /// Live TLS protocol state.
    pub state: S,
    /// Locally retained resumption tickets.
    pub tickets: Tickets<P, T>,
}

impl<S, P, E, const T: usize, const N: usize> Transport<Session<S, P, T>, E, N> {
    /// Advances the millisecond clock and discards expired cached tickets.
    /// A clock overflow returns false with the transport unchanged.
    pub fn tick(&mut self, elapsed_ms: u64) -> bool {
        let Some(now) = self.now_ms.checked_add(elapsed_ms) else {
            return false;
        };
        self.now_ms = now;
        match &mut self.read {
            ReadState::Open(session) | ReadState::Closed(session) => {
                session.tickets.expire(Time(now));
            }
            ReadState::Failed => (),
        }
        true
    }
}

impl<S, P, E, const T: usize, const N: usize> Wake for Transport<Session<S, P, T>, E, N> {
    fn wake(&self) -> Option<Time> {
        match &self.read {
            ReadState::Open(session) | ReadState::Closed(session) => session.tickets.next_expiry(),
            ReadState::Failed => None,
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

#[cfg(test)]
mod tests {
    use super::{Effect, SendCursor, Transport};
    use alloc::vec;
    use fictionet_core::Source as _;

    #[test]
    fn flush_keeps_the_oldest_effect_when_the_output_queue_is_full() {
        let mut transport = Transport::<_, _, 6>::new((), 0).unwrap();
        transport.outgoing = SendCursor {
            effects: vec![Some(Effect::Protocol(6)), Some(Effect::Protocol(7))],
            next: 0,
        };
        for index in 0..6 {
            assert!(transport.emit(index).is_ok());
        }
        assert!(!transport.flush());
        for index in 0..2 {
            assert!(matches!(transport.next(), Some(Effect::Protocol(value)) if value == index));
            assert!(transport.flush());
        }
        for index in 2..8 {
            assert!(matches!(transport.next(), Some(Effect::Protocol(value)) if value == index));
        }
        assert!(transport.next().is_none());
        assert!(!transport.flush());
        assert!(transport.outgoing.effects.is_empty());
    }

    #[test]
    fn transport_failure_discards_held_effects() {
        let mut transport = Transport::<_, _, 6>::new((), 0).unwrap();
        transport.outgoing = SendCursor {
            effects: vec![Some(Effect::Protocol(1))],
            next: 0,
        };
        transport.transport_failure();
        assert!(transport.outgoing.effects.is_empty());
        assert!(!transport.flush());
        assert!(matches!(transport.next(), Some(Effect::TruncatedEnd)));
        assert!(matches!(transport.next(), Some(Effect::Failed(80))));
        assert!(matches!(transport.next(), Some(Effect::CloseWrite)));
        assert!(transport.next().is_none());
    }
}
