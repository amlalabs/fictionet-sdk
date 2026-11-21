//! The engine as one machine of a stack (`fictionet_core::Stack`): IP below,
//! the applications above, each side made of the stack's shared records.
//! From below it takes what IP passes up and the results of its SENDs; it
//! gives IP its SENDs, its advice, and datagrams handed back for a Port
//! Unreachable. From above it takes requests; it gives up each request's
//! answer, the results of the SENDs, and the deliveries of each receive
//! port.

use fictionet_core::pool::Id;
use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};

use crate::{FromUdp, IcmpMessage, IpRequest, IpUp, Memory, ToUdp, Udp};

/// An application's request: the shared record, with receive ports named
/// by the pool handle UDP gives on bind.
pub type Command<B> = ToUdp<Id, B>;

/// What the engine gives the applications: the shared record, with
/// receive ports named by their pool handles.
pub type HostUp<B> = FromUdp<Id, B, IcmpMessage>;

/// From below. Everything is always taken. What the engine cannot keep of
/// a datagram or an ICMP error it drops by its own rule and counts; a SEND
/// result goes in the place taken for it when the SEND was.
impl<M: Memory> SM<Up<IpUp<M::Packet, M::Link>>> for Udp<M> {
    fn step<I: Source<Up<IpUp<M::Packet, M::Link>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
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
impl<M: Memory> SM<Down<Command<M::Packet>>> for Udp<M> {
    fn step<I: Source<Down<Command<M::Packet>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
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
/// take turns. Each item is built from what is owed as it is pulled.
impl<M: Memory> Source<Up<HostUp<M::Packet>>> for Udp<M> {
    fn next(&mut self) -> Option<Up<HostUp<M::Packet>>> {
        self.take_up()
    }
}

/// Downward: what goes to IP, built as IP pulls it. A handed-back datagram
/// and a waiting request take turns, so neither starves the other.
impl<M: Memory> Source<Down<IpRequest<M::Packet, M::Link>>> for Udp<M> {
    fn next(&mut self) -> Option<Down<IpRequest<M::Packet, M::Link>>> {
        self.take_to_ip()
    }
}

/// Room from below: always.
impl<M: Memory> Room<Up<IpUp<M::Packet, M::Link>>> for Udp<M> {
    fn room(&self) -> bool {
        true
    }
}

/// Room from above: no request and no answer waits, and an entry is free.
impl<M: Memory> Room<Down<Command<M::Packet>>> for Udp<M> {
    fn room(&self) -> bool {
        self.user_room()
    }
}

impl<M: Memory> Holds<Up<HostUp<M::Packet>>> for Udp<M> {
    fn holds(&self) -> bool {
        self.up_holds()
    }
}

impl<M: Memory> Holds<Down<IpRequest<M::Packet, M::Link>>> for Udp<M> {
    fn holds(&self) -> bool {
        if self.unreachable.is_some() {
            return true;
        }
        self.pending.is_some()
    }
}

/// UDP keeps no timer: a step does something only on an input.
impl<M: Memory> Wake for Udp<M> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
