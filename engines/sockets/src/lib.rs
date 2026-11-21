#![no_std]

//! The socket layer: a state machine between TCP and UDP below and the
//! user's code above. It does nothing until it is stepped.
//!
//! Above it takes the user's calls ([`Command`]) and gives the user what
//! follows ([`Event`]), the types of `fictionet-interface-sockets`. Below it
//! gives TCP many-streams commands and STATUS, and UDP's application calls
//! ([`ToTransport`]); it takes TCP's many-streams events, its STATUS answers
//! and its reports of room to write, and UDP's results ([`FromTransport`]).
//! The spec it is written against is `rfc/sockets`.
//!
//! All its records live in one pool the caller provides: bindings, TCP
//! connection records and UDP ports. A record's handle is the name the user
//! holds, so a name with a stale generation names nothing. TCP names its own
//! slots (RFC 9293 3.9.1.1, "OPEN (...) -> local connection name"): the
//! layer gives TCP an OPEN with no slot and learns the slot from TCP's
//! answer, the OPENs answered in order, and keeps the map between its
//! records and TCP's slots in a table the caller provides ([`Link`]). The
//! buffers of a connection come from the user with
//! `bind`, `listen` and `open`, go down to TCP unchanged, and come back up
//! when TCP closes the connection.
//!
//! A binding keeps up to its backlog records, listening or opened and not
//! yet accepted. When TCP opens a listening record, the user is told
//! `NewConnection`; `accept` gives the connection's name. What TCP tells of
//! a connection the user has not accepted is held in a second pool the
//! caller provides, so one connection waiting for `accept` never holds up
//! another; it goes up, in order, after the accept.
//!
//! UDP answers the calls it is given in order, so the layer keeps the ports
//! whose calls are not yet answered, oldest first; what UDP gives a receive
//! port goes to the port bound to it.

use fictionet_core::pool::{Id, Pool};
use fictionet_core::{Down, Holds, Queue, Room, SM, Source, Time, Up, Wake};
pub use fictionet_interface_byte_stream as byte_stream;
pub use fictionet_interface_sockets::{
    self as sockets, Address, CallError, Name, Query, UdpCall, udp,
};
pub use fictionet_interface_streams as streams;

#[cfg(test)]
mod tests;

mod calls;
mod holding;
mod names;
mod transport;
mod udp_ports;
mod unbind;

/// The user's call, `fictionet_interface_sockets::Command`.
pub type Command<E, F, B, D, X> = sockets::Command<E, F, B, D, X>;
/// What the user is told, `fictionet_interface_sockets::Event`.
pub type Event<E, P, F, B, D, M, I, X, G, C> = sockets::Event<E, P, F, B, D, M, I, X, G, C>;

/// What an OPEN names: the socket layer reads only whether a remote socket
/// is named (RFC 9293 3.10.1: "If active and the remote socket is
/// unspecified, return "error: remote socket unspecified"").
pub trait Endpoint {
    /// Whether the endpoint names a remote socket.
    fn remote_specified(&self) -> bool;
}

/// An application call for UDP (`rfc/udp`'s `bind`, `send`, `query` and
/// `close`). UDP answers each, in the order it is given them.
pub enum UdpDown<D> {
    /// Create a receive port.
    Bind(udp::BindRequest),
    /// Send a datagram.
    Send(udp::SendRequest<D>),
    /// A call of the IP/transport interface.
    Query(Query<Address>),
    /// Close a receive port.
    Close(udp::ReceivePort),
}

/// What the socket layer gives TCP and UDP.
pub enum ToTransport<E, F, B, D, X> {
    /// A many-streams command for TCP, STATUS among them; the slot is the
    /// record's name.
    Tcp(streams::Command<Id, E, F, B, X>),
    /// An application call for UDP.
    Udp(UdpDown<D>),
}

/// What TCP and UDP give the socket layer.
pub enum FromTransport<P, F, D, M, I, G, C> {
    /// A many-streams event from TCP, among them its answer to STATUS on
    /// a slot and its report that a slot has room to write again.
    Tcp(streams::Event<Id, P, F, I, G, C>),
    /// A result of UDP's (`Udp.Result`).
    Udp(udp::StepResult<D, M>),
}

/// How far the user has closed its side of a connection (`Sockets.Writing`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Writing {
    /// SEND is allowed.
    Open,
    /// CLOSE was called: "I have no more to send" (RFC 9293 3.9.1.4).
    Finished,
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

/// Where a port's receive port stands with UDP (`Sockets.PortBind`).
#[derive(Clone, Copy)]
pub enum PortBind {
    /// Its bind is not answered yet.
    Pending,
    /// Bound to this receive port.
    Bound(udp::ReceivePort),
    /// UDP refused the bind.
    Refused,
}

/// A UDP port (`Sockets.Port`).
#[derive(Clone, Copy)]
pub struct Port {
    /// Where its bind stands.
    bind: PortBind,
    /// Whether the user closed it.
    closing: bool,
    /// The next port in the layer's list of ports.
    next: Option<Id>,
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
        /// The oldest thing TCP told of it, held until the accept.
        held: Option<Id>,
        /// The newest.
        last: Option<Id>,
    },
    /// A connection the user holds.
    Connection {
        /// How far the user has closed it.
        writing: Writing,
        /// The oldest thing held for it from before the accept.
        held: Option<Id>,
    },
    /// A record of an unbound binding, being closed or aborted.
    Releasing {
        /// The binding.
        binding: Id,
    },
    /// An active OPEN to `endpoint` that TCP has not answered yet.
    Opening {
        /// Where it opens.
        endpoint: E,
    },
    /// A UDP port.
    Port(Port),
}

/// One entry of the table that maps the layer's records and TCP's slots.
///
/// The map goes both ways: the entry at a TCP slot's index names the record
/// on that slot, and the entry at a record's index names its slot and the
/// next OPEN TCP has yet to answer. The table must be as long as the longer
/// of the record pool and TCP's pool of slots.
#[derive(Clone, Copy, Debug)]
pub struct Link {
    /// At a TCP slot's index: the slot and the record on it.
    by_slot: Option<(Id, Id)>,
    /// At a record's index: the record and the TCP slot it is on.
    by_record: Option<(Id, Id)>,
    /// At a record's index: the record whose OPEN TCP is to answer next.
    next_awaiting: Option<Id>,
}

impl Link {
    /// An entry that maps nothing.
    pub const EMPTY: Self = Self {
        by_slot: None,
        by_record: None,
        next_awaiting: None,
    };
}

/// What TCP told of a connection before it was accepted.
pub enum Hold<G, C> {
    /// What TCP told of the stream.
    Notice(streams::Notice<G, C>),
    /// Room to write again, in octets.
    Writable(usize),
}

/// One thing held, in its connection's list.
pub struct Held<G, C> {
    /// What TCP told.
    item: Hold<G, C>,
    /// The next thing held for the same connection.
    next: Option<Id>,
}

/// What a call on a connection leaves of the user's side, or `None` when
/// it is answered "error: connection closing" (`Sockets.afterCommand`).
const fn after_command<B, X>(writing: Writing, call: &streams::Call<B, X>) -> Option<Writing> {
    match (writing, call) {
        (Writing::Open, streams::Call::Send { .. } | streams::Call::Receive { .. }) => {
            Some(Writing::Open)
        }
        (Writing::Finished, streams::Call::Receive { .. })
        | (Writing::Open, streams::Call::Close) => Some(Writing::Finished),
        (Writing::Aborted, _) => None,
        (_, streams::Call::Abort) => Some(Writing::Aborted),
        _ => None,
    }
}

/// The most items one input leaves for the user: a new connection and its
/// accept, or a UDP answer and the port's close.
const UP_ROOM: usize = 2;
/// Room in each output queue.
const QUEUE: usize = 4;
/// The most UDP calls not yet answered.
const PENDING: usize = 8;

/// The socket layer over the record pool `R` and the pool `H` of what is
/// held for connections not yet accepted, with the table `L` of links
/// between its records and TCP's slots.
///
/// The other parameters are the interface's: `E` an OPEN's endpoint, `P` a
/// socket pair, `F` a buffer, `B` the owner of a span of octets, `D` the
/// owner of a UDP datagram's octets, `M` an ICMP message type, `I` TCP's
/// answer to STATUS, `X` SEND's other parameters, `G` TCP's reports and `C`
/// the errors it answers a call with.
pub struct Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C> {
    records: R,
    held: H,
    /// The map between records and TCP's slots, and the list of OPENs TCP
    /// has yet to answer.
    links: L,
    /// The oldest OPEN TCP has yet to answer.
    awaiting: Option<Id>,
    /// The newest.
    awaiting_last: Option<Id>,
    #[allow(
        clippy::type_complexity,
        reason = "The interface's event names each of its ten types; an alias only moves them."
    )]
    up: Queue<Event<E, P, F, B, D, M, I, X, G, C>, QUEUE>,
    down: Queue<ToTransport<E, F, B, D, X>, QUEUE>,
    /// The ports whose UDP calls are not yet answered, oldest first.
    pending: Queue<Id, PENDING>,
    /// The first of the UDP ports.
    ports: Option<Id>,
    /// The binding being unbound, whose records are still being closed.
    unbinding: Option<Id>,
    /// The connection just accepted whose held items are still going up.
    draining: Option<Id>,
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// The socket layer over the caller's two pools and its table of links,
    /// with nothing bound.
    pub fn new(records: R, held: H, links: L) -> Self {
        Self {
            records,
            held,
            links,
            awaiting: None,
            awaiting_last: None,
            up: Queue::new(),
            down: Queue::new(),
            pending: Queue::new(),
            ports: None,
            unbinding: None,
            draining: None,
        }
    }

    /// Whether a step now has room for what one input makes.
    const fn output_room(&self) -> bool {
        self.up.len() + UP_ROOM <= QUEUE
            && self.down.len() < QUEUE
            && self.pending.len() < PENDING
            && self.draining.is_none()
    }

    /// Whether a step now takes a call of the user.
    const fn call_room(&self) -> bool {
        self.unbinding.is_none() && self.output_room()
    }

    fn say(&mut self, event: Event<E, P, F, B, D, M, I, X, G, C>) {
        // Room was checked before the input was taken (`output_room`).
        let _ = self.up.push(event);
    }

    fn tell(&mut self, item: ToTransport<E, F, B, D, X>) {
        let _ = self.down.push(item);
    }

    fn refuse(&mut self, command: Command<E, F, B, D, X>, error: CallError) {
        self.say(Event::Refused { command, error });
    }

    /// The layer's own work: an unbind, and what was held for a connection
    /// just accepted. Whether it did anything.
    fn work(&mut self) -> bool {
        let unbound = self.unbind_work();
        let drained = self.drain_work();
        unbound || drained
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
        let Some(first) = self.first_listening(binding) else {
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

    /// The first listening record of `binding`.
    fn first_listening(&self, binding: Id) -> Option<Id> {
        match self.records.get(&binding) {
            Some(Record::Binding(found)) => found.listening,
            _ => None,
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
            Some(Record::Connection { writing, .. }) => *writing,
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

    /// Replaces what the record `slot` holds.
    fn set_record(&mut self, slot: Id, record: Record<E, P>) {
        if let Some(found) = self.records.get_mut(&slot) {
            *found = record;
        }
    }
}

/// From above: the user's calls, one at a time while the outputs have room,
/// no binding is being unbound and nothing held is going up.
impl<R, H, L, E, P, F, B, D, M, I, X, G, C> SM<Down<Command<E, F, B, D, X>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn step<S: Source<Down<Command<E, F, B, D, X>>>>(
        &mut self,
        now: Time,
        inputs: &mut S,
    ) -> Option<Time> {
        let mut did = self.work();
        while self.call_room() {
            let Some(Down(command)) = inputs.next() else {
                break;
            };
            self.call(command);
            did = true;
            if self.work() {
                did = true;
            }
        }
        if did { Some(now) } else { self.wake() }
    }
}

/// From below: TCP's and UDP's items, one at a time while the outputs have
/// room.
impl<R, H, L, E, P, F, B, D, M, I, X, G, C> SM<Up<FromTransport<P, F, D, M, I, G, C>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn step<S: Source<Up<FromTransport<P, F, D, M, I, G, C>>>>(
        &mut self,
        now: Time,
        inputs: &mut S,
    ) -> Option<Time> {
        let mut did = self.work();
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
            if self.work() {
                did = true;
            }
        }
        if did { Some(now) } else { self.wake() }
    }
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Room<Down<Command<E, F, B, D, X>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn room(&self) -> bool {
        self.call_room()
    }
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Room<Up<FromTransport<P, F, D, M, I, G, C>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    fn room(&self) -> bool {
        self.output_room()
    }

    fn room_for(&self, item: &Up<FromTransport<P, F, D, M, I, G, C>>) -> bool {
        self.output_room() && self.takes(&item.0)
    }
}

/// Up: what the user is told, oldest first.
impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Source<Up<Event<E, P, F, B, D, M, I, X, G, C>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
{
    fn next(&mut self) -> Option<Up<Event<E, P, F, B, D, M, I, X, G, C>>> {
        match self.up.next() {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }
}

/// Down: what TCP and UDP are given, oldest first.
impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Source<Down<ToTransport<E, F, B, D, X>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
{
    fn next(&mut self) -> Option<Down<ToTransport<E, F, B, D, X>>> {
        match self.down.next() {
            Some(item) => Some(Down(item)),
            None => None,
        }
    }
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Holds<Up<Event<E, P, F, B, D, M, I, X, G, C>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
{
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Holds<Down<ToTransport<E, F, B, D, X>>>
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
{
    fn holds(&self) -> bool {
        !self.down.is_empty()
    }
}

/// The layer keeps no timer. It has work of its own only while a binding is
/// being unbound or held items are going up, and the outputs have room.
impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Wake
    for Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
{
    fn wake(&self) -> Option<Time> {
        let busy = self.unbinding.is_some() || self.draining.is_some();
        if busy && self.up.len() < QUEUE && self.down.len() < QUEUE {
            Some(Time(0))
        } else {
            None
        }
    }
}
