//! The engine as one machine of a stack (`fictionet_core::Stack`): IP below,
//! the applications above, each side made of the stack's shared records.
//! From below it takes what IP passes up and the results of its SENDs; it
//! gives IP its SENDs, its advice, and datagrams handed back for a Port
//! Unreachable. From above it takes requests; it gives up each request's
//! answer, the results of the SENDs, and the deliveries of each receive
//! port.

use fictionet_core::pool::{Id, Packet, Packets, Pool};
use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};

use crate::{
    Address, Answer, BindRequest, Datagram, Entry, IcmpError, Ip, IpSend, PortUnreachable, Query,
    ReceivePort, Row, SendRequest, SendResult, Udp, Upward,
};
use fictionet_interface_datagrams_with_ports::Held;

/// What IP hands UDP: what it passes up toward its transports (a datagram
/// or an ICMP error, `StackBoundary.Upward`), or the result of a SEND
/// (`StackBoundary.SendResult`, one per SEND, in order).
pub enum FromIp<B, L> {
    /// A datagram or an ICMP error.
    Up(Upward<Datagram<B, L>, IcmpError<B>>),
    /// The result of the oldest SEND without one.
    Result(SendResult),
}

/// What UDP hands IP.
pub enum ToIp<B, L> {
    /// A SEND (`StackBoundary.IpSend`): the UDP datagram is the payload.
    Send(IpSend<B>),
    /// Delivery advice from an application (`StackBoundary.Query.advise`).
    Advise(Query<Address>),
    /// A datagram IP passed up that no receive port takes, handed back for
    /// IP to answer with an ICMP Port Unreachable
    /// (`StackBoundary.PortUnreachable`; RFC 1122 4.1.3.1).
    PortUnreachable(PortUnreachable<Datagram<B, L>>),
}

/// An application's request (`Udp.Event`'s requests).
pub enum Command<B> {
    /// Create a receive port (`Udp.BindRequest`). Port 0 asks for an
    /// ephemeral port (RFC 6056).
    Bind(BindRequest),
    /// Close a receive port, discarding what it holds.
    Close(ReceivePort),
    /// Send a datagram (`Udp.SendRequest`).
    Send(SendRequest<B>),
    /// `GET_SRCADDR`, `GET_MAXSIZES` or `ADVISE_DELIVPROB` (RFC 1122 4.1.4).
    Query(Query<Address>),
}

/// What the engine gives the applications.
pub enum HostUp<B> {
    /// The answer to the last request.
    Answer(Answer),
    /// IP's result of the oldest SEND whose result has not gone up.
    Result(SendResult),
    /// A datagram held for a receive port (`Udp.Held`).
    Held(Held<B>),
    /// An ICMP error for a receive port (`Udp.IcmpResult.passedUp`).
    Icmp {
        /// The receive port it is for.
        port: ReceivePort,
        /// The error.
        e: IcmpError<B>,
    },
}

/// From below. Everything is always taken. What the engine cannot keep of
/// a datagram or an ICMP error it drops by its own rule and counts; a SEND
/// result goes in the place taken for it when the SEND was.
impl<P, B, L, R, D, X, K> SM<Up<FromIp<B, L>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn step<I: Source<Up<FromIp<B, L>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut took = false;
        while let Some(Up(input)) = inputs.next() {
            self.take_from_ip(input);
            took = true;
        }
        if took { Some(now) } else { None }
    }
}

/// From above: requests, one at a time. A request is taken only when no
/// request and no answer waits.
impl<P, B, L, R, D, X, K> SM<Down<Command<B>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn step<I: Source<Down<Command<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if !self.user_room() {
            return None;
        }
        match inputs.next() {
            Some(Down(command)) => {
                self.command(command);
                Some(now)
            }
            None => None,
        }
    }
}

/// Upward: the answer to the last request first, then the SEND results in
/// order, then the oldest delivery of one receive port. The receive ports
/// take turns.
impl<P, B, L, R, D, X, K> Source<Up<HostUp<B>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn next(&mut self) -> Option<Up<HostUp<B>>> {
        self.take_up()
    }

    fn front(&self) -> Option<&Up<HostUp<B>>> {
        self.up_front()
    }

    fn discard(&mut self) {
        self.drop_up();
    }
}

/// Downward: what goes to IP. A handed-back datagram and a waiting request
/// take turns, so neither starves the other.
impl<P, B, L, R, D, X, K> Source<Down<ToIp<B, L>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn next(&mut self) -> Option<Down<ToIp<B, L>>> {
        let unreachable_first = self.verdict_turn | self.pending.is_none();
        if unreachable_first && let Some(d) = self.unreachable.take() {
            self.verdict_turn = false;
            return Some(Down(ToIp::PortUnreachable(PortUnreachable { datagram: d })));
        }
        match self.pending.take() {
            Some(request) => {
                self.verdict_turn = true;
                Some(Down(request))
            }
            None => None,
        }
    }
}

/// Room from below: always.
impl<P, B, L, R, D, X, K> Room<Up<FromIp<B, L>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn room(&self) -> bool {
        true
    }
}

/// Room from above: no request and no answer waits, and an entry is free.
impl<P, B, L, R, D, X, K> Room<Down<Command<B>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn room(&self) -> bool {
        self.user_room()
    }
}

impl<P, B, L, R, D, X, K> Holds<Up<HostUp<B>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn holds(&self) -> bool {
        self.up_front().is_some()
    }
}

impl<P, B, L, R, D, X, K> Holds<Down<ToIp<B, L>>> for Udp<P, B, L, R, D, X, K>
where
    P: Ip,
    B: Packet,
    R: Pool<Row, Handle = Id>,
    D: Pool<Entry<B>, Handle = Id>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    K: Packets<Packet = B>,
{
    fn holds(&self) -> bool {
        if self.unreachable.is_some() {
            return true;
        }
        self.pending.is_some()
    }
}

/// UDP keeps no timer: a step does something only on an input.
impl<P, B, L, R, D, X, K> Wake for Udp<P, B, L, R, D, X, K> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
