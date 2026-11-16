//! Bounded UDP address authority and single-lookup resolver.
//! The world supplies clocks, routing, unpredictable IDs and ports.
//! Authority decisions arrive as commands for retained, expiring questions.
//!
//! This file is the two engines over read messages. It holds no bytes and
//! calls no parser. `dns/wire.rs` reads and writes the UDP payloads.

mod state;
pub use crate::dns_wire::Datagram;
pub use state::{
    Address, AuthorityCommand, AuthorityEvent, Endpoint, Failure, Name, Query, Resolution,
    ResolverCommand, ResolverEvent,
};
use state::{Reply, Signal, Slot, State};

use crate::shape::{Gives, Takes, Timed, drive, each, earliest, offer, sweep};
use fictionet_core::{SM, Source, Time};

#[cfg(test)]
use crate::dns_wire::{encode, parse};
#[cfg(test)]
use fictionet_core::Piece;

/// The parts of a message these engines use, after syntax.
#[derive(Clone, Copy)]
pub(crate) struct Message {
    pub id: u16,
    pub flags: u16,
    pub name: Name,
    pub kind: u16,
    pub address: Option<Address>,
}

/// One arrival from the transport, after syntax.
pub(crate) enum Heard {
    Message {
        source: Endpoint,
        destination: Endpoint,
        message: Message,
    },
    /// A payload that is not a message these engines read.
    Junk,
}

/// One message for the transport, before syntax.
pub(crate) struct Said {
    pub source: Endpoint,
    pub destination: Endpoint,
    pub message: Message,
    pub ttl: u32,
}

/// An owned authority table. Capacity and question lifetime are explicit.
/// Answers are made only when the transport pulls them.
pub struct Authority<const N: usize> {
    local: Endpoint,
    timeout: u64,
    serial: Option<u64>,
    slots: [Slot; N],
    dropped: u64,
}

impl<const N: usize> Authority<N> {
    pub const fn new(local: Endpoint, timeout: u64) -> Self {
        Self {
            local,
            timeout,
            serial: Some(0),
            slots: [Slot::Empty; N],
            dropped: 0,
        }
    }

    pub const fn dropped(&self) -> u64 {
        self.dropped
    }

    pub(crate) fn drop_one(&mut self) {
        self.dropped = self.dropped.saturating_add(1);
    }

    /// Keeps a question in the first free row. False if it was not kept.
    fn ask(&mut self, now: Time, source: Endpoint, message: Message) -> bool {
        match (self.serial, now.0.checked_add(self.timeout)) {
            (Some(question), Some(deadline)) => {
                if deadline <= now.0 {
                    false
                } else {
                    let kept = offer(
                        &mut self.slots,
                        Signal::Ask {
                            question,
                            query: Query {
                                id: message.id,
                                name: message.name,
                                kind: message.kind,
                                local: source,
                                server: self.local,
                                deadline: Time(deadline),
                            },
                            recursion: message.flags & 0x0100 != 0,
                        },
                    );
                    if kept {
                        self.serial = question.checked_add(1);
                    }
                    kept
                }
            }
            _ => false,
        }
    }
}

impl<const N: usize> Timed for Authority<N> {
    fn tick(&mut self, now: Time) -> bool {
        let expired = each(&mut self.slots, Signal::Expire(now));
        self.dropped = self.dropped.saturating_add(expired as u64);
        false
    }

    fn wake(&self) -> Option<Time> {
        earliest(&self.slots)
    }
}

impl<const N: usize> Takes<Heard> for Authority<N> {
    fn room(&self) -> bool {
        true
    }

    fn take(&mut self, now: Time, item: Heard) {
        let kept = match item {
            Heard::Message {
                source,
                destination,
                message,
            } => {
                destination == self.local
                    && message.flags & 0x8200 == 0
                    && self.ask(now, source, message)
            }
            Heard::Junk => false,
        };
        if !kept {
            self.drop_one();
        }
    }
}

impl<const N: usize> Takes<AuthorityCommand> for Authority<N> {
    fn room(&self) -> bool {
        true
    }

    fn take(&mut self, _now: Time, item: AuthorityCommand) {
        match item {
            AuthorityCommand::Answer {
                question,
                address,
                ttl,
            } => {
                each(
                    &mut self.slots,
                    Signal::Answer {
                        question,
                        address,
                        ttl,
                    },
                );
            }
        }
    }
}

impl<const N: usize> SM<Heard> for Authority<N> {
    fn step<I: Source<Heard>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<const N: usize> SM<AuthorityCommand> for Authority<N> {
    fn step<I: Source<AuthorityCommand>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<const N: usize> Gives<AuthorityEvent> for Authority<N> {
    fn rows(&self) -> usize {
        self.slots.len()
    }

    fn give(&mut self, row: usize) -> Option<AuthorityEvent> {
        match self.slots.get_mut(row) {
            Some(place) => {
                let (next, event) = (*place).announce();
                *place = next;
                event
            }
            None => None,
        }
    }
}

impl<const N: usize> Gives<Said> for Authority<N> {
    fn rows(&self) -> usize {
        self.slots.len()
    }

    fn give(&mut self, row: usize) -> Option<Said> {
        let local = self.local;
        match self.slots.get_mut(row) {
            Some(place) => {
                let (next, reply) = (*place).reply(local);
                *place = next;
                reply
            }
            None => None,
        }
    }
}

impl<const N: usize> Source<AuthorityEvent> for Authority<N> {
    fn next(&mut self) -> Option<AuthorityEvent> {
        match sweep(self, 0) {
            Some((_, event)) => Some(event),
            None => None,
        }
    }
}

impl<const N: usize> Source<Said> for Authority<N> {
    fn next(&mut self) -> Option<Said> {
        match sweep(self, 0) {
            Some((_, said)) => Some(said),
            None => None,
        }
    }
}

/// One lookup. Plain pulling preserves application backpressure.
pub struct Resolver {
    state: State,
    sent: bool,
}

impl Default for Resolver {
    fn default() -> Self {
        Self::new()
    }
}

impl Resolver {
    pub const fn new() -> Self {
        Self {
            state: State::Idle,
            sent: false,
        }
    }

    /// Ends the lookup when its query cannot be written.
    pub(crate) fn fail(&mut self, error: Failure) {
        self.state = self.state.fail(error);
    }
}

impl Timed for Resolver {
    fn tick(&mut self, now: Time) -> bool {
        let waiting = matches!(self.state, State::Waiting(_));
        self.state = self.state.expire(now);
        waiting && matches!(self.state, State::Complete(_))
    }

    fn wake(&self) -> Option<Time> {
        match self.state {
            State::Waiting(query) => Some(query.deadline),
            _ => None,
        }
    }
}

impl Takes<ResolverCommand> for Resolver {
    fn room(&self) -> bool {
        matches!(self.state, State::Idle)
    }

    fn take(&mut self, now: Time, item: ResolverCommand) {
        match item {
            ResolverCommand::Query(query) => {
                self.sent = false;
                self.state = self.state.start(now, query);
            }
        }
    }
}

impl Takes<Heard> for Resolver {
    fn room(&self) -> bool {
        matches!(self.state, State::Waiting(_))
    }

    fn take(&mut self, now: Time, item: Heard) {
        match item {
            Heard::Message {
                source,
                destination,
                message,
            } => {
                if message.flags & 0xfa00 == 0x8000 {
                    let code = (message.flags & 15) as u8;
                    let result = if code != 0 {
                        Err(Failure::Response(code))
                    } else {
                        match message.address {
                            Some(address) => Ok(address),
                            None => Err(Failure::NoAddress),
                        }
                    };
                    self.state = self.state.receive(
                        now,
                        Reply {
                            id: message.id,
                            name: message.name,
                            kind: message.kind,
                            source,
                            destination,
                            result,
                        },
                    );
                }
            }
            Heard::Junk => {}
        }
    }
}

impl SM<ResolverCommand> for Resolver {
    fn step<I: Source<ResolverCommand>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl SM<Heard> for Resolver {
    fn step<I: Source<Heard>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl Source<Said> for Resolver {
    fn next(&mut self) -> Option<Said> {
        match self.state {
            State::Waiting(query) => {
                if self.sent {
                    None
                } else {
                    self.sent = true;
                    Some(Said {
                        source: query.local,
                        destination: query.server,
                        message: Message {
                            id: query.id,
                            flags: 0x0100,
                            name: query.name,
                            kind: query.kind,
                            address: None,
                        },
                        ttl: 0,
                    })
                }
            }
            _ => None,
        }
    }
}

impl Source<ResolverEvent> for Resolver {
    fn next(&mut self) -> Option<ResolverEvent> {
        match self.state {
            State::Complete(result) => {
                self.state = State::Idle;
                Some(ResolverEvent::Resolution(result))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
