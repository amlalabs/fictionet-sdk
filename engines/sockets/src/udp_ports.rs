//! UDP ports (`rfc/sockets`, the `Step` rules on `udp`).

use fictionet_core::pool::{Id, Pool};

use fictionet_core::Source;

use crate::Link;
use crate::{
    Address, CallError, Command, Endpoint, Event, Held, Port, PortBind, Record, Sockets,
    ToTransport, UdpCall, UdpDown, udp,
};

/// What a result of UDP's is to the layer (`Sockets.UdpKind`).
enum Kind {
    ForPort(udp::ReceivePort),
    Bound(udp::ReceivePort),
    BindRefused,
    Closed,
    Answer,
    Other,
}

/// What a result of UDP's is (`Config.udpKind`).
const fn kind_of<D, M>(result: &udp::StepResult<D, M>) -> Kind {
    match result {
        udp::StepResult::Arrival(
            udp::ArrivalResult::Deliver { port, .. } | udp::ArrivalResult::Lost { port, .. },
        )
        | udp::StepResult::Icmp(udp::IcmpResult::PassedUp { port, .. }) => Kind::ForPort(*port),
        udp::StepResult::Arrival(
            udp::ArrivalResult::Reject { .. } | udp::ArrivalResult::Unclaimed { .. },
        )
        | udp::StepResult::Icmp(udp::IcmpResult::Discarded { .. }) => Kind::Other,
        udp::StepResult::Bind(udp::BindOutcome::Bound(port)) => Kind::Bound(*port),
        udp::StepResult::Bind(udp::BindOutcome::Refused(_)) => Kind::BindRefused,
        udp::StepResult::Closed => Kind::Closed,
        udp::StepResult::Send(_) | udp::StepResult::Reply(_) | udp::StepResult::Received(_) => {
            Kind::Answer
        }
    }
}

/// Whether two addresses are the same.
const fn same_address(a: Address, b: Address) -> bool {
    match (a, b) {
        (Address::V4(x), Address::V4(y)) => x == y,
        (Address::V6(x), Address::V6(y)) => x == y,
        _ => false,
    }
}

/// Whether two optional addresses are the same.
const fn same_local(a: Option<Address>, b: Option<Address>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => same_address(x, y),
        (None, None) => true,
        _ => false,
    }
}

/// Whether two optional remotes are the same.
const fn same_remote(a: Option<(Address, u16)>, b: Option<(Address, u16)>) -> bool {
    match (a, b) {
        (Some((left, left_port)), Some((right, right_port))) => {
            left_port == right_port && same_address(left, right)
        }
        (None, None) => true,
        _ => false,
    }
}

/// Whether two receive ports are the same.
const fn same_port(a: &udp::ReceivePort, b: &udp::ReceivePort) -> bool {
    a.port == b.port && same_local(a.address, b.address) && same_remote(a.remote, b.remote)
}

impl<R, H, L, E, P, F, B, D, M, I, X, G, C> Sockets<R, H, L, E, P, F, B, D, M, I, X, G, C>
where
    R: Pool<Record<E, P>, Handle = Id>,
    H: Pool<Held<G, C>, Handle = Id>,
    L: AsRef<[Link]> + AsMut<[Link]>,
    E: Endpoint + Copy,
    P: Copy,
{
    /// The port named `port`, if it is one.
    fn port_of(&self, port: Id) -> Option<Port> {
        match self.records.get(&port) {
            Some(Record::Port(found)) => Some(*found),
            _ => None,
        }
    }

    /// Sets where the bind of `port` stands.
    fn set_bind(&mut self, port: Id, bind: PortBind) {
        if let Some(Record::Port(found)) = self.records.get_mut(&port) {
            found.bind = bind;
        }
    }

    /// Sets the link after `port` in the list of ports.
    fn set_port_next(&mut self, port: Id, next: Option<Id>) {
        if let Some(Record::Port(found)) = self.records.get_mut(&port) {
            found.next = next;
        }
    }

    /// The port bound to the receive port `wanted`.
    fn find_port(&self, wanted: &udp::ReceivePort) -> Option<Id> {
        let mut at = self.ports;
        while let Some(port) = at {
            let Some(found) = self.port_of(port) else {
                return None;
            };
            if let PortBind::Bound(bound) = found.bind
                && same_port(&bound, wanted)
            {
                return Some(port);
            }
            at = found.next;
        }
        None
    }

    /// Takes `port` out of the list of ports and frees its record.
    fn remove_port(&mut self, port: Id) {
        let Some(found) = self.port_of(port) else {
            return;
        };
        let after = found.next;
        if let Some(first) = self.ports
            && first == port
        {
            self.ports = after;
        } else {
            let mut at = self.ports;
            while let Some(previous) = at {
                let next = match self.port_of(previous) {
                    Some(earlier) => earlier.next,
                    None => None,
                };
                if let Some(next) = next
                    && next == port
                {
                    self.set_port_next(previous, after);
                    break;
                }
                at = next;
            }
        }
        let _ = self.records.give(port);
    }

    /// `udpBind`: a new port; its request goes to UDP (`Step.udpBindOk`,
    /// `Step.udpBindFull`).
    pub(crate) fn udp_bind(&mut self, request: udp::BindRequest) {
        let made = Port {
            bind: PortBind::Pending,
            closing: false,
            next: self.ports,
        };
        let Ok(port) = self.records.take(Record::Port(made)) else {
            self.refuse(
                Command::UdpBind { request },
                CallError::InsufficientResources,
            );
            return;
        };
        self.ports = Some(port);
        let _ = self.pending.push(port);
        self.say(Event::UdpBound { port });
        self.tell(ToTransport::Udp(UdpDown::Bind(request)));
    }

    /// A UDP call on a port the user holds, unchanged (`Step.udpOk`,
    /// `Step.udpGone`).
    pub(crate) fn udp(&mut self, port: Id, call: UdpCall<D>) {
        let open = match self.port_of(port) {
            Some(found) => !found.closing,
            None => false,
        };
        if !open {
            self.refuse(
                Command::Udp { port, call },
                CallError::ConnectionDoesNotExist,
            );
            return;
        }
        let _ = self.pending.push(port);
        let down = match call {
            UdpCall::Send(request) => UdpDown::Send(request),
            UdpCall::Query(query) => UdpDown::Query(query),
        };
        self.tell(ToTransport::Udp(down));
    }

    /// `udpClose` (`Step.udpCloseBound`, `Step.udpClosePending`,
    /// `Step.udpCloseRefused`, `Step.udpCloseGone`).
    pub(crate) fn udp_close(&mut self, port: Id) {
        let found = match self.port_of(port) {
            Some(found) => {
                if found.closing {
                    None
                } else {
                    Some(found.bind)
                }
            }
            None => None,
        };
        let Some(standing) = found else {
            self.refuse(
                Command::UdpClose { port },
                CallError::ConnectionDoesNotExist,
            );
            return;
        };
        match standing {
            PortBind::Bound(receive_port) => {
                self.mark_closing(port);
                let _ = self.pending.push(port);
                self.tell(ToTransport::Udp(UdpDown::Close(receive_port)));
            }
            PortBind::Pending => self.mark_closing(port),
            PortBind::Refused => {
                self.remove_port(port);
                self.say(Event::UdpClosed { port });
            }
        }
    }

    /// The user closed `port`.
    fn mark_closing(&mut self, port: Id) {
        if let Some(Record::Port(found)) = self.records.get_mut(&port) {
            found.closing = true;
        }
    }

    /// Whether the user closed `port`.
    fn closing(&self, port: Id) -> bool {
        match self.port_of(port) {
            Some(found) => found.closing,
            None => false,
        }
    }

    /// A result of UDP's: to the port its receive port is bound to, or the
    /// answer to the oldest call not yet answered (`Step.udpForPort`,
    /// `Step.udpForNone`, `Step.udpOther`, `Step.udpAnswer`, `Step.udpBound`,
    /// `Step.udpBoundClosing`, `Step.udpBindRefused`,
    /// `Step.udpBindRefusedClosing`, `Step.udpClosedAnswer`).
    pub(crate) fn udp_result(&mut self, result: udp::StepResult<D, M>) {
        match kind_of(&result) {
            Kind::ForPort(receive_port) => {
                if let Some(port) = self.find_port(&receive_port) {
                    self.say(Event::Udp { port, result });
                }
            }
            Kind::Other => {}
            Kind::Bound(receive_port) => self.udp_bound(receive_port, result),
            Kind::BindRefused => {
                let Some(port) = self.pending.next() else {
                    return;
                };
                let closing = self.closing(port);
                self.say(Event::Udp { port, result });
                if closing {
                    self.remove_port(port);
                    self.say(Event::UdpClosed { port });
                } else {
                    self.set_bind(port, PortBind::Refused);
                }
            }
            Kind::Closed => {
                let Some(port) = self.pending.next() else {
                    return;
                };
                self.remove_port(port);
                self.say(Event::UdpClosed { port });
            }
            Kind::Answer => {
                let Some(port) = self.pending.next() else {
                    return;
                };
                self.say(Event::Udp { port, result });
            }
        }
    }

    /// UDP bound the receive port of the oldest port waiting for an
    /// answer; a port the user closed meanwhile is closed in turn.
    fn udp_bound(&mut self, receive_port: udp::ReceivePort, result: udp::StepResult<D, M>) {
        let Some(port) = self.pending.next() else {
            return;
        };
        self.set_bind(port, PortBind::Bound(receive_port));
        self.say(Event::Udp { port, result });
        if self.closing(port) {
            let _ = self.pending.push(port);
            self.tell(ToTransport::Udp(UdpDown::Close(receive_port)));
        }
    }
}
