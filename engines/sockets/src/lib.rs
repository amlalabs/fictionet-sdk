#![no_std]

//! The socket layer: a state machine between TCP and UDP below and the
//! user's code above. It does nothing until it is stepped.
//!
//! Above it takes the user's calls ([`Command`]) and gives the user what
//! follows ([`Event`]), the types of `fictionet-interface-sockets`. Below it
//! gives TCP many-streams commands and UDP calls ([`ToTransport`]) and takes
//! TCP's many-streams events and what UDP gives a binding
//! ([`FromTransport`]). The spec it is written against is `rfc/sockets`.
//!
//! All its records live in one pool the caller provides: bindings, TCP
//! connection records and UDP ports. A record's handle is the name the user
//! holds, and the slot it is known by below, so a name with a stale
//! generation names nothing. The buffers of a connection come from the user
//! with `bind`, `listen` and `open`, go down to TCP unchanged, and come back
//! up when TCP closes the connection.
//!
//! A binding keeps up to its backlog records, listening or opened and not
//! yet accepted. When TCP opens a listening record, the user is told
//! `NewConnection`; `accept` gives the connection's name. TCP keeps what it
//! has for a connection the user has not accepted: the layer has no room for
//! those items until the accept.

use fictionet_core::pool::{Id, Pool};
use fictionet_core::{Down, Holds, Queue, Room, SM, Source, Time, Up, Wake};
pub use fictionet_interface_byte_stream as byte_stream;
pub use fictionet_interface_sockets::{self as sockets, CallError, Name};
pub use fictionet_interface_streams as streams;

#[cfg(test)]
mod tests;

/// The user's call, `fictionet_interface_sockets::Command`.
pub type Command<E, F, B, R, U> = sockets::Command<E, F, B, R, U>;
/// What the user is told, `fictionet_interface_sockets::Event`.
pub type Event<E, P, F, B, R, U, X> = sockets::Event<E, P, F, B, R, U, X>;

/// What an OPEN names: the socket layer reads only whether a remote socket
/// is named (RFC 9293 3.10.1: "If active and the remote socket is
/// unspecified, return "error: remote socket unspecified"").
pub trait Endpoint {
    /// Whether the endpoint names a remote socket.
    fn remote_specified(&self) -> bool;
}

/// A call on one of UDP's bindings, each named by the port's name.
pub enum UdpCall<R, U> {
    /// Create the binding for a port.
    Bind {
        /// The port.
        slot: Id,
        /// The user's request, unchanged.
        request: R,
    },
    /// A call on the binding (a send, a query), unchanged.
    Call {
        /// The port.
        slot: Id,
        /// The call.
        call: U,
    },
    /// Close the binding.
    Close {
        /// The port.
        slot: Id,
    },
}

/// What UDP gives one of its bindings.
pub enum UdpGives<X> {
    /// Anything for the binding (a datagram, an ICMP error, an answer),
    /// unchanged.
    Event {
        /// The port.
        slot: Id,
        /// What UDP gives.
        event: X,
    },
    /// The binding is closed.
    Closed {
        /// The port.
        slot: Id,
    },
}

/// What the socket layer gives TCP and UDP.
pub enum ToTransport<E, F, B, R, U> {
    /// A many-streams command for TCP; the slot is the record's name.
    Tcp(streams::Command<Id, E, F, B>),
    /// A call for UDP.
    Udp(UdpCall<R, U>),
}

/// What TCP and UDP give the socket layer.
pub enum FromTransport<P, F, B, X> {
    /// A many-streams event from TCP.
    Tcp(streams::Event<Id, P, F, B>),
    /// What UDP gives a binding.
    Udp(UdpGives<X>),
}

/// How far the user has closed its side of a connection (`Sockets.Writing`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Writing {
    /// SEND is allowed.
    Open,
    /// CLOSE was called: "I have no more to send" (RFC 9293 3.9.1.4).
    Finished,
    /// The user closed the connection and will not use it again.
    Disposing,
    /// ABORT was called: "the TCB to be removed" (RFC 9293 3.9.1.6).
    Aborted,
}

/// A binding: a passive OPEN with a backlog.
pub struct Binding<E> {
    /// What its records listen on.
    endpoint: E,
    /// The most records it holds at once.
    backlog: u32,
    /// Its records: listening, or opened and not yet accepted.
    records: u32,
    /// `accept` calls waiting for a connection.
    accepts: u32,
    /// The first of its listening records.
    listening: Option<Id>,
    /// The oldest of its records TCP opened that wait for `accept`.
    waiting: Option<Id>,
    /// The newest of them.
    newest: Option<Id>,
}

/// One record of the socket layer.
pub enum Record<E, P> {
    /// A binding.
    Binding(Binding<E>),
    /// A LISTEN record of `binding`.
    Listening {
        /// The binding.
        binding: Id,
        /// The binding's next listening record.
        next: Option<Id>,
    },
    /// A record of `binding` that TCP opened, waiting for `accept`.
    Waiting {
        /// The binding.
        binding: Id,
        /// Its socket pair.
        peer: P,
        /// The binding's next waiting record.
        next: Option<Id>,
    },
    /// A connection the user holds.
    Connection {
        /// How far the user has closed it.
        writing: Writing,
    },
    /// A record of an unbound binding, being closed or aborted.
    Releasing {
        /// The binding.
        binding: Id,
    },
    /// A UDP port.
    Port {
        /// Whether the user closed it.
        closing: bool,
    },
}

/// What a call on a connection leaves of the user's side, or `None` when
/// it is answered "error: connection closing" (`Sockets.afterCommand`).
const fn after_command<B>(writing: Writing, command: &byte_stream::Command<B>) -> Option<Writing> {
    match (writing, command) {
        (Writing::Open, byte_stream::Command::Write { .. }) => Some(Writing::Open),
        (Writing::Open, byte_stream::Command::FinishWrite) => Some(Writing::Finished),
        (Writing::Open | Writing::Finished, byte_stream::Command::Close) => {
            Some(Writing::Disposing)
        }
        (Writing::Aborted, _) => None,
        (_, byte_stream::Command::Abort) => Some(Writing::Aborted),
        _ => None,
    }
}

/// The most items a step leaves for the user: a new connection and its
/// accept.
const UP_ROOM: usize = 2;
/// Room in each output queue.
const QUEUE: usize = 4;

/// The socket layer over the record pool `R`.
///
/// The other parameters are the interface's: `E` an OPEN's endpoint, `P` a socket pair, `F` a buffer,
/// `B` the owner of a span of octets, and UDP's `Q` (a bind request), `U`
/// (a call) and `X` (what it gives a binding).
pub struct Sockets<R, E, P, F, B, Q, U, X> {
    records: R,
    up: Queue<Event<E, P, F, B, Q, U, X>, QUEUE>,
    down: Queue<ToTransport<E, F, B, Q, U>, QUEUE>,
    /// The binding being unbound, whose records are still being closed.
    unbinding: Option<Id>,
    marker: core::marker::PhantomData<P>,
}

impl<R, E, P, F, B, Q, U, X> Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// The socket layer over the caller's record pool, with nothing bound.
    pub fn new(records: R) -> Self {
        Self {
            records,
            up: Queue::new(),
            down: Queue::new(),
            unbinding: None,
            marker: core::marker::PhantomData,
        }
    }

    /// Whether a step now has room for what one input makes.
    const fn output_room(&self) -> bool {
        self.up.len() + UP_ROOM <= QUEUE && self.down.len() < QUEUE
    }

    fn say(&mut self, event: Event<E, P, F, B, Q, U, X>) {
        // Room was checked before the input was taken (`output_room`).
        let _ = self.up.push(event);
    }

    fn tell(&mut self, item: ToTransport<E, F, B, Q, U>) {
        let _ = self.down.push(item);
    }

    fn refuse(&mut self, command: Command<E, F, B, Q, U>, error: CallError) {
        self.say(Event::Refused { command, error });
    }

    /// The binding named `name`, if it is one and is not being unbound.
    fn binding_mut(&mut self, name: Id) -> Option<&mut Binding<E>> {
        if let Some(unbinding) = self.unbinding
            && unbinding == name
        {
            return None;
        }
        match self.records.get_mut(&name) {
            Some(Record::Binding(binding)) => Some(binding),
            _ => None,
        }
    }

    /// The link after `record` in its binding's list.
    fn next_of(&self, record: Id) -> Option<Id> {
        match self.records.get(&record) {
            Some(Record::Listening { next, .. } | Record::Waiting { next, .. }) => *next,
            _ => None,
        }
    }

    /// Sets the link after `record` in its binding's list.
    fn set_next(&mut self, record: Id, link: Option<Id>) {
        if let Some(Record::Listening { next, .. } | Record::Waiting { next, .. }) =
            self.records.get_mut(&record)
        {
            *next = link;
        }
    }

    /// Takes `record` out of the listening list of `binding`.
    fn unlink_listening(&mut self, binding: Id, record: Id) {
        let after = self.next_of(record);
        let first = match self.records.get_mut(&binding) {
            Some(Record::Binding(found)) => found.listening,
            _ => return,
        };
        let Some(first) = first else {
            return;
        };
        if first == record {
            if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
                found.listening = after;
            }
            return;
        }
        let mut at = first;
        loop {
            let Some(next) = self.next_of(at) else {
                return;
            };
            if next == record {
                self.set_next(at, after);
                return;
            }
            at = next;
        }
    }

    /// Puts `record` last in the waiting list of `binding`.
    fn push_waiting(&mut self, binding: Id, record: Id) {
        let newest = match self.records.get_mut(&binding) {
            Some(Record::Binding(found)) => {
                let newest = found.newest;
                found.newest = Some(record);
                if newest.is_none() {
                    found.waiting = Some(record);
                }
                newest
            }
            _ => return,
        };
        if let Some(newest) = newest {
            self.set_next(newest, Some(record));
        }
    }

    /// The oldest record in the waiting list of `binding`.
    fn oldest_waiting(&self, binding: Id) -> Option<Id> {
        match self.records.get(&binding) {
            Some(Record::Binding(found)) => found.waiting,
            _ => None,
        }
    }

    /// Whether `binding` is a binding with an accept waiting.
    fn accept_waits(&self, binding: Id) -> bool {
        match self.records.get(&binding) {
            Some(Record::Binding(found)) => found.accepts > 0,
            _ => false,
        }
    }

    /// How far the user has closed the connection `connection`; a name that
    /// is no connection counts as aborted.
    fn writing_of(&self, connection: Id) -> Writing {
        match self.records.get(&connection) {
            Some(Record::Connection { writing }) => *writing,
            _ => Writing::Aborted,
        }
    }

    /// Takes the oldest record out of the waiting list of `binding`.
    fn pop_waiting(&mut self, binding: Id) -> Option<Id> {
        let Some(oldest) = self.oldest_waiting(binding) else {
            return None;
        };
        let after = self.next_of(oldest);
        if let Some(Record::Binding(found)) = self.records.get_mut(&binding) {
            found.waiting = after;
            if after.is_none() {
                found.newest = None;
            }
        }
        Some(oldest)
    }
}

mod calls;
mod transport;
mod unbind;

/// From above: the user's calls, one at a time while the outputs have room
/// and no binding is being unbound.
impl<R, E, P, F, B, Q, U, X> SM<Down<Command<E, F, B, Q, U>>> for Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn step<I: Source<Down<Command<E, F, B, Q, U>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = self.unbind_work();
        while self.unbinding.is_none() && self.output_room() {
            let Some(Down(command)) = inputs.next() else {
                break;
            };
            self.call(command);
            did = true;
            if self.unbind_work() {
                did = true;
            }
        }
        if did { Some(now) } else { self.wake() }
    }
}

/// From below: TCP's and UDP's items, one at a time while the outputs have
/// room.
impl<R, E, P, F, B, Q, U, X> SM<Up<FromTransport<P, F, B, X>>> for Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn step<I: Source<Up<FromTransport<P, F, B, X>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = self.unbind_work();
        loop {
            if !self.output_room() {
                break;
            }
            if let Some(Up(front)) = inputs.front()
                && !self.takes(front)
            {
                break;
            }
            let Some(Up(item)) = inputs.next() else {
                break;
            };
            self.below(item);
            did = true;
        }
        if did { Some(now) } else { self.wake() }
    }
}

impl<R, E, P, F, B, Q, U, X> Room<Down<Command<E, F, B, Q, U>>> for Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn room(&self) -> bool {
        self.unbinding.is_none() && self.output_room()
    }
}

impl<R, E, P, F, B, Q, U, X> Room<Up<FromTransport<P, F, B, X>>> for Sockets<R, E, P, F, B, Q, U, X>
where
    R: Pool<Record<E, P>, Handle = Id>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn room(&self) -> bool {
        self.output_room()
    }

    fn room_for(&self, item: &Up<FromTransport<P, F, B, X>>) -> bool {
        self.output_room() && self.takes(&item.0)
    }
}

/// Up: what the user is told, oldest first.
impl<R, E, P, F, B, Q, U, X> Source<Up<Event<E, P, F, B, Q, U, X>>>
    for Sockets<R, E, P, F, B, Q, U, X>
{
    fn next(&mut self) -> Option<Up<Event<E, P, F, B, Q, U, X>>> {
        match self.up.next() {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }
}

/// Down: what TCP and UDP are given, oldest first.
impl<R, E, P, F, B, Q, U, X> Source<Down<ToTransport<E, F, B, Q, U>>>
    for Sockets<R, E, P, F, B, Q, U, X>
{
    fn next(&mut self) -> Option<Down<ToTransport<E, F, B, Q, U>>> {
        match self.down.next() {
            Some(item) => Some(Down(item)),
            None => None,
        }
    }
}

impl<R, E, P, F, B, Q, U, X> Holds<Up<Event<E, P, F, B, Q, U, X>>>
    for Sockets<R, E, P, F, B, Q, U, X>
{
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl<R, E, P, F, B, Q, U, X> Holds<Down<ToTransport<E, F, B, Q, U>>>
    for Sockets<R, E, P, F, B, Q, U, X>
{
    fn holds(&self) -> bool {
        !self.down.is_empty()
    }
}

/// The layer keeps no timer. It has work of its own only while a binding is
/// being unbound and the outputs have room for the next of its records.
impl<R, E, P, F, B, Q, U, X> Wake for Sockets<R, E, P, F, B, Q, U, X> {
    fn wake(&self) -> Option<Time> {
        if self.unbinding.is_some() && self.up.len() < QUEUE && self.down.len() < QUEUE {
            Some(Time(0))
        } else {
            None
        }
    }
}
