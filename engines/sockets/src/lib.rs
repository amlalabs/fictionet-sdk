#![no_std]

//! The socket layer: a state machine between TCP and UDP below and the
//! user's code above. It does nothing until it is stepped.
//!
//! Its sides are the shared interfaces, with nothing of its own between:
//! above, the user's calls and what the user is told
//! (`fictionet-interface-sockets`); below, TCP's many streams
//! (`fictionet-interface-streams`: its commands down, its events up) and
//! UDP's datagrams with ports (`fictionet-interface-datagrams-with-ports`:
//! `ToUdp` down, `FromUdp` up). The spec it is written against is
//! `rfc/sockets`.
//!
//! Its one type parameter is its [`Memory`]: the interface's types and the
//! pools the caller gives it. [`Fixed`] is memory sized in the type; the
//! heap's is `fictionet-heap`'s.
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
//! A UDP port's name is UDP's handle for it. UDP's calls go down unchanged
//! and what UDP gives comes up unchanged: each item of UDP's names the port
//! it is for by its handle, so the layer keeps nothing for UDP.

use core::marker::PhantomData;

use fictionet_core::pool::{FreeList, Id, Pool, Slot};
use fictionet_core::{Down, Holds, Queue, Room, SM, Source, Time, Up, Wake};
pub use fictionet_interface_byte_stream as byte_stream;
pub use fictionet_interface_sockets::{self as sockets, CallError, Name, udp};
pub use fictionet_interface_streams as streams;

#[cfg(test)]
mod tests;

mod calls;
mod holding;
mod in_place;
mod names;
mod told;
mod transport;
mod unbind;

/// The user's bind, listen or open (`fictionet_interface_sockets::Opening`)
/// in `M`'s types.
pub type Opening<M> = sockets::Opening<<M as Memory>::Endpoint, <M as Memory>::Buffer>;
/// The user's call (`fictionet_interface_sockets::Command`) in `M`'s types.
pub type Command<M> =
    sockets::Command<<M as Memory>::Datagram, <M as Memory>::Params, <M as Memory>::Settings>;
/// What the user is told (`fictionet_interface_sockets::Event`) in `M`'s
/// types.
pub type Event<M> = sockets::Event<
    <M as Memory>::Peer,
    <M as Memory>::Buffer,
    <M as Memory>::Datagram,
    <M as Memory>::Message,
    <M as Memory>::Info,
    <M as Memory>::Params,
    <M as Memory>::Settings,
    <M as Memory>::Report,
    <M as Memory>::Error,
>;
/// TCP's many-streams OPEN (`fictionet_interface_streams::Opening`) in
/// `M`'s types.
pub type TcpOpening<M> = streams::Opening<<M as Memory>::Endpoint, <M as Memory>::Buffer>;
/// TCP's many-streams command (`fictionet_interface_streams::Command`) in
/// `M`'s types.
pub type TcpCommand<M> = streams::Command<Id, <M as Memory>::Params, <M as Memory>::Settings>;
/// TCP's many-streams event (`fictionet_interface_streams::Event`) in `M`'s
/// types.
pub type TcpEvent<M> = streams::Event<
    Id,
    <M as Memory>::Peer,
    <M as Memory>::Buffer,
    <M as Memory>::Info,
    <M as Memory>::Report,
    <M as Memory>::Error,
>;
/// A call for UDP (`fictionet_interface_datagrams_with_ports::ToUdp`) in
/// `M`'s types.
pub type ToUdp<M> = udp::ToUdp<Id, <M as Memory>::Datagram>;
/// One record of the layer ([`Record`]) in `M`'s types.
///
/// A memory's pools name their records by these aliases; the records
/// themselves stay generic over the types they hold, as a pool's element
/// type cannot name the memory it is part of.
pub type RecordOf<M> = Record<<M as Memory>::Endpoint, <M as Memory>::Peer>;
/// One thing held for a connection not yet accepted ([`Held`]) in `M`'s
/// types.
pub type HeldOf<M> = Held<
    <M as Memory>::Peer,
    <M as Memory>::Buffer,
    <M as Memory>::Info,
    <M as Memory>::Report,
    <M as Memory>::Error,
>;
/// A call on a connection (`fictionet_interface_streams::Call`) in `M`'s
/// types.
pub type Call<M> = streams::Call<<M as Memory>::Params>;
/// What UDP gives (`fictionet_interface_datagrams_with_ports::FromUdp`) in
/// `M`'s types.
pub type FromUdp<M> = udp::FromUdp<Id, <M as Memory>::Datagram, <M as Memory>::Message>;

/// What an OPEN names, the many-streams interface's: the socket layer
/// reads only whether a remote socket is named.
pub use fictionet_interface_streams::Endpoint;
pub use told::{Told, ToldOf};

/// The socket layer's memory: the interfaces' types, and the pools and
/// table the caller gives it once, when it is built.
pub trait Memory {
    /// What an OPEN names (RFC 9293 3.9.1.1).
    type Endpoint: Endpoint + Copy;
    /// What an opened connection is: its socket pair.
    type Peer: Clone;
    /// A connection's receive or send buffer.
    type Buffer;
    /// SEND's other parameters.
    type Params;
    /// A connection's settings (the many-streams interface's `Set`).
    type Settings;
    /// TCP's answer to STATUS.
    type Info;
    /// TCP's reports.
    type Report;
    /// The errors TCP answers a call with.
    type Error;
    /// The owner of a UDP datagram's octets.
    type Datagram;
    /// The ICMP message type of an ICMP error UDP passes up.
    type Message;
    /// The pool of the layer's records.
    type Records: Pool<RecordOf<Self>, Handle = Id>;
    /// The pool of what TCP told of connections not yet accepted.
    type Held: Pool<HeldOf<Self>, Handle = Id>;
    /// The table of links between records and TCP's slots.
    type Links: AsRef<[Link]> + AsMut<[Link]>;
}

/// Memory sized in the type: `RECORDS` records, `HELD` things held, and a
/// table of `LINKS` links, as arrays. The other parameters are the
/// interface's types, as [`Memory`] names them.
#[allow(
    clippy::type_complexity,
    reason = "A marker of the interface's ten types; it holds no value of any."
)]
pub struct Fixed<
    E,
    P,
    F,
    X,
    T,
    I,
    G,
    C,
    D,
    N,
    const RECORDS: usize,
    const HELD: usize,
    const LINKS: usize,
>(PhantomData<(E, P, F, X, T, I, G, C, D, N)>);

impl<E, P, F, X, T, I, G, C, D, N, const RECORDS: usize, const HELD: usize, const LINKS: usize>
    Memory for Fixed<E, P, F, X, T, I, G, C, D, N, RECORDS, HELD, LINKS>
where
    E: Endpoint + Copy,
    P: Clone,
{
    type Endpoint = E;
    type Peer = P;
    type Buffer = F;
    type Params = X;
    type Settings = T;
    type Info = I;
    type Report = G;
    type Error = C;
    type Datagram = D;
    type Message = N;
    type Records = FreeList<RecordOf<Self>, [Slot<RecordOf<Self>>; RECORDS]>;
    type Held = FreeList<HeldOf<Self>, [Slot<HeldOf<Self>>; HELD]>;
    type Links = [Link; LINKS];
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
    /// An active OPEN that TCP has not answered yet.
    Opening,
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

/// One thing TCP told of a connection before it was accepted, in its
/// connection's list: TCP's own event, as it came.
pub struct Held<P, F, I, G, C> {
    /// What TCP told.
    item: streams::Event<Id, P, F, I, G, C>,
    /// The next thing held for the same connection.
    next: Option<Id>,
}

/// What a call on a connection leaves of the user's side, or `None` when
/// it is answered "error: connection closing" (`Sockets.afterCommand`).
const fn after_command<M: Memory>(writing: Writing, call: &Call<M>) -> Option<Writing> {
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
/// accept.
const UP_ROOM: usize = 2;
/// Room in each output queue.
const QUEUE: usize = 4;

/// The socket layer over the caller's memory `M`.
pub struct Sockets<M: Memory> {
    records: M::Records,
    held: M::Held,
    /// The map between records and TCP's slots, and the list of OPENs TCP
    /// has yet to answer.
    links: M::Links,
    /// The oldest OPEN TCP has yet to answer.
    awaiting: Option<Id>,
    /// The newest.
    awaiting_last: Option<Id>,
    /// What the user is owed, oldest first, each built when pulled.
    up: Queue<ToldOf<M>, QUEUE>,
    /// The commands of the refusals owed the user, in the same order.
    refusals: Queue<(Command<M>, CallError), QUEUE>,
    /// UDP's items owed the user, in their events, oldest first.
    from_udp: Queue<Event<M>, QUEUE>,
    /// Bit `i`: the `i`-th oldest thing owed the user is UDP's item.
    order: u8,
    /// The OPENs TCP is given, oldest first.
    tcp_open: Queue<TcpOpening<M>, QUEUE>,
    /// The commands TCP is given, oldest first.
    tcp: Queue<TcpCommand<M>, QUEUE>,
    /// What UDP is given, oldest first.
    udp: Queue<ToUdp<M>, QUEUE>,
    /// The binding being unbound, whose records are still being closed.
    unbinding: Option<Id>,
    /// The connection just accepted whose held items are still going up.
    draining: Option<Id>,
}

impl<M: Memory> Sockets<M> {
    /// The socket layer over the caller's two pools and its table of links,
    /// with nothing bound.
    pub fn new(records: M::Records, held: M::Held, links: M::Links) -> Self {
        Self {
            records,
            held,
            links,
            awaiting: None,
            awaiting_last: None,
            up: Queue::new(),
            refusals: Queue::new(),
            from_udp: Queue::new(),
            order: 0,
            tcp_open: Queue::new(),
            tcp: Queue::new(),
            udp: Queue::new(),
            unbinding: None,
            draining: None,
        }
    }

    /// Whether a step now has room for what one input makes.
    const fn output_room(&self) -> bool {
        self.owed_len() + UP_ROOM <= QUEUE
            && self.tcp.len() < QUEUE
            && self.udp.len() < QUEUE
            && self.draining.is_none()
    }

    /// Whether a step now takes a bind, listen or open of the user: as a
    /// call, with room for the OPEN it gives TCP. Only these give TCP an
    /// OPEN, so the other inputs' room does not ask about that queue.
    const fn opening_room(&self) -> bool {
        self.call_room() && self.tcp_open.len() < QUEUE
    }

    /// Whether a step now takes a call of the user.
    const fn call_room(&self) -> bool {
        self.unbinding.is_none() && self.output_room()
    }

    fn tell(&mut self, command: TcpCommand<M>) {
        let _ = self.tcp.push(command);
    }

    fn tell_opening(&mut self, opening: TcpOpening<M>) {
        let _ = self.tcp_open.push(opening);
    }

    fn refuse(&mut self, command: Command<M>, error: CallError) {
        self.say(sockets::Event::Refused { command, error });
    }

    fn refuse_opening(
        &mut self,
        asked: sockets::Asked,
        receive: M::Buffer,
        send: M::Buffer,
        error: CallError,
    ) {
        self.say(sockets::Event::RefusedOpening {
            asked,
            receive,
            send,
            error,
        });
    }

    /// The layer's own work: an unbind, and what was held for a connection
    /// just accepted. Whether it did anything.
    fn work(&mut self) -> bool {
        let unbound = self.unbind_work();
        let drained = self.drain_work();
        unbound || drained
    }

    /// The binding named `name`, if it is one and is not being unbound.
    fn binding_mut(&mut self, name: Id) -> Option<&mut Binding<M::Endpoint>> {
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
    fn set_record(&mut self, slot: Id, record: RecordOf<M>) {
        if let Some(found) = self.records.get_mut(&slot) {
            *found = record;
        }
    }
}

/// From above: one of the user's calls per step, when the outputs have
/// room, no binding is being unbound and nothing held is going up. A source
/// that holds more is stepped on again.
impl<M: Memory> SM<Down<Command<M>>> for Sockets<M> {
    fn step<S: Source<Down<Command<M>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let worked = self.work();
        let took = if self.call_room()
            && let Some(Down(command)) = inputs.next()
        {
            self.call(command);
            self.work();
            true
        } else {
            false
        };
        if worked | took {
            Some(now)
        } else {
            self.wake()
        }
    }
}

/// From above: the user's binds, listens and opens, taken as the calls are
/// and only with room for the OPEN each gives TCP.
impl<M: Memory> SM<Down<Opening<M>>> for Sockets<M> {
    fn step<S: Source<Down<Opening<M>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let mut did = self.work();
        while self.opening_room() {
            let Some(Down(opening)) = inputs.next() else {
                break;
            };
            self.opening(opening);
            did = true;
            if self.work() {
                did = true;
            }
        }
        if did { Some(now) } else { self.wake() }
    }
}

/// From TCP: one of its many-streams events per step, when the outputs have
/// room. A source that holds more is stepped on again.
impl<M: Memory> SM<Up<TcpEvent<M>>> for Sockets<M> {
    fn step<S: Source<Up<TcpEvent<M>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let worked = self.work();
        let took = if self.output_room() & !self.refuses_shown(inputs) {
            match inputs.next() {
                Some(Up(event)) => {
                    self.tcp_event(event);
                    self.work();
                    true
                }
                None => false,
            }
        } else {
            false
        };
        if worked | took {
            Some(now)
        } else {
            self.wake()
        }
    }
}

impl<M: Memory> Sockets<M> {
    /// Whether `inputs` shows an event of TCP's the layer does not take now.
    fn refuses_shown<S: Source<Up<TcpEvent<M>>>>(&self, inputs: &S) -> bool {
        if let Some(Up(front)) = inputs.front() {
            return !self.takes(front);
        }
        false
    }
}

/// From UDP: one item it gives per step, when the user has room. A source
/// that holds more is stepped on again.
impl<M: Memory> SM<Up<FromUdp<M>>> for Sockets<M> {
    fn step<S: Source<Up<FromUdp<M>>>>(&mut self, now: Time, inputs: &mut S) -> Option<Time> {
        let worked = self.work();
        let took = if self.output_room()
            && let Some(Up(item)) = inputs.next()
        {
            self.say_udp(item);
            true
        } else {
            false
        };
        if worked | took {
            Some(now)
        } else {
            self.wake()
        }
    }
}

impl<M: Memory> Room<Down<Command<M>>> for Sockets<M> {
    fn room(&self) -> bool {
        self.call_room()
    }
}

impl<M: Memory> Room<Down<Opening<M>>> for Sockets<M> {
    fn room(&self) -> bool {
        self.opening_room()
    }
}

impl<M: Memory> Room<Up<TcpEvent<M>>> for Sockets<M> {
    fn room(&self) -> bool {
        self.output_room()
    }

    fn room_for(&self, item: &Up<TcpEvent<M>>) -> bool {
        self.output_room() && self.takes(&item.0)
    }
}

impl<M: Memory> Room<Up<FromUdp<M>>> for Sockets<M> {
    fn room(&self) -> bool {
        self.output_room()
    }
}
/// Up: what the user is told, oldest first, built from what is owed.
/// Up: what the user is told, oldest first.
impl<M: Memory> Source<Up<Event<M>>> for Sockets<M> {
    fn next(&mut self) -> Option<Up<Event<M>>> {
        let event = if self.udp_next() {
            self.from_udp.pop()
        } else {
            self.told()
        };
        match event {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }
}

/// OPENs down to TCP, oldest first.
impl<M: Memory> Source<Down<TcpOpening<M>>> for Sockets<M> {
    fn next(&mut self) -> Option<Down<TcpOpening<M>>> {
        match self.tcp_open.next() {
            Some(opening) => Some(Down(opening)),
            None => None,
        }
    }
}

/// Commands down to TCP, oldest first.
impl<M: Memory> Source<Down<TcpCommand<M>>> for Sockets<M> {
    fn next(&mut self) -> Option<Down<TcpCommand<M>>> {
        match self.tcp.next() {
            Some(command) => Some(Down(command)),
            None => None,
        }
    }
}

/// Down to UDP, oldest first.
impl<M: Memory> Source<Down<ToUdp<M>>> for Sockets<M> {
    fn next(&mut self) -> Option<Down<ToUdp<M>>> {
        match self.udp.next() {
            Some(call) => Some(Down(call)),
            None => None,
        }
    }
}

impl<M: Memory> Holds<Up<Event<M>>> for Sockets<M> {
    fn holds(&self) -> bool {
        !self.up.is_empty() | !self.from_udp.is_empty()
    }
}

impl<M: Memory> Holds<Down<TcpOpening<M>>> for Sockets<M> {
    fn holds(&self) -> bool {
        !self.tcp_open.is_empty()
    }
}

impl<M: Memory> Holds<Down<TcpCommand<M>>> for Sockets<M> {
    fn holds(&self) -> bool {
        !self.tcp.is_empty()
    }
}

impl<M: Memory> Holds<Down<ToUdp<M>>> for Sockets<M> {
    fn holds(&self) -> bool {
        !self.udp.is_empty()
    }
}

/// The layer keeps no timer. It has work of its own only while a binding is
/// being unbound or held items are going up, and the outputs have room.
impl<M: Memory> Wake for Sockets<M> {
    fn wake(&self) -> Option<Time> {
        let busy = self.unbinding.is_some() || self.draining.is_some();
        if busy && self.owed_len() < QUEUE && self.tcp.len() < QUEUE {
            Some(Time(0))
        } else {
            None
        }
    }
}
