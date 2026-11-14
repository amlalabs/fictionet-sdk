//! Construction runs under the connection owner, after storage admission.

use super::*;
use crate::stdlib::network::tcp::{
    Build, Options,
    accept::{Accept, Keys, Prepared},
};
use std::ops::{Deref, DerefMut};

#[derive(PartialEq, Eq, Hash)]
enum Kind {
    Incoming { keys: Keys, lease: ProcId },
    Outgoing { timestamp_secret: [u8; 32] },
}

impl Fork for Kind {
    fn fork(&self) -> Self {
        match self {
            Self::Incoming { keys, lease } => Self::Incoming {
                keys: keys.fork(),
                lease: *lease,
            },
            Self::Outgoing { timestamp_secret } => Self::Outgoing {
                timestamp_secret: *timestamp_secret,
            },
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
pub(super) struct Start<F> {
    factory: F,
    kind: Kind,
    options: Options,
    deadline: Instant,
}

impl<F: Fork> Fork for Start<F> {
    fn fork(&self) -> Self {
        Self {
            factory: self.factory.fork(),
            kind: self.kind.fork(),
            options: self.options,
            deadline: self.deadline,
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
pub(super) enum Transport<T, F> {
    Opening(Start<F>),
    Refused(ConnError),
    Live(T),
}

impl<T, F> Deref for Transport<T, F> {
    type Target = T;
    fn deref(&self) -> &T {
        match self {
            Self::Live(tcp) => tcp,
            _ => panic!("transport has not opened"),
        }
    }
}
impl<T, F> DerefMut for Transport<T, F> {
    fn deref_mut(&mut self) -> &mut T {
        match self {
            Self::Live(tcp) => tcp,
            _ => panic!("transport has not opened"),
        }
    }
}
impl<T: Fork, F: Fork> Fork for Transport<T, F> {
    fn fork(&self) -> Self {
        self.fork_into(&Budget::unlimited())
    }
    fn fork_into(&self, budget: &Budget) -> Self {
        match self {
            Self::Opening(start) => Self::Opening(start.fork()),
            Self::Refused(error) => Self::Refused(*error),
            Self::Live(tcp) => Self::Live(tcp.fork_into(budget)),
        }
    }
}
#[cfg(feature = "explore")]
impl<T: crate::world::Rebase, F> crate::world::Rebase for Transport<T, F> {
    fn rebase(&mut self, basis: &mut crate::world::Basis) {
        match self {
            Self::Opening(start) => {
                start.deadline.rebase(basis);
                if let Kind::Incoming { lease, .. } = &mut start.kind {
                    lease.rebase(basis);
                }
            }
            Self::Live(tcp) => tcp.rebase(basis),
            Self::Refused(_) => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn open_start<
    S: Network,
    P,
    C: Layer,
    O: crate::stdlib::network::tcp::ConnectionOptions,
    W,
    T: Layer,
    F,
>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    flow: Flow,
    to_net: LinkEnd,
    stack: C,
    wake: W,
    entropy: Stream,
    start: Start<F>,
) -> Result<ProcId, InUse>
where
    P: From<ConnectionProc<C, O, W, T, F>>,
{
    open_with(env, node, room, flow, |from_net, post, _| {
        ConnectionProc(Box::new(Connection {
            transport: Transport::Opening(start),
            transport_timers: Timetable::new(),
            transport_works: Works::new(),
            incoming: None,
            outgoing: None,
            flow,
            parent: None,
            wire_closed: false,
            from_net,
            post,
            to_net,
            stack,
            timers: Timetable::new(),
            works: Works::new(),
            up: None,
            urgent: None,
            down: None,
            entropy,
            budget: Budget::unlimited(),
            charges: Charges::default(),
            wake,
            opening: true,
            established: false,
            gone: false,
            closed: false,
            broken: false,
            marker: std::marker::PhantomData,
            #[cfg(feature = "explore")]
            mutation: None,
        }))
    })
}

pub(crate) fn accept_in<
    S: Network,
    P,
    C: Layer,
    O: crate::stdlib::network::tcp::ConnectionOptions,
    W,
    T: Layer,
    F,
>(
    env: &mut Env<'_, S, P>,
    keys: Keys,
    flow: Flow,
    syn: Packet,
    into: Accept<C, W>,
    factory: F,
) -> Result<ProcId, InUse>
where
    P: From<ConnectionProc<C, O, W, T, F>>,
{
    let Accept {
        to_net,
        node,
        room,
        stack,
        wake,
        lease,
        settings,
        wire,
        entropy,
    } = into;
    let start = Start {
        factory,
        kind: Kind::Incoming { keys, lease },
        options: Options {
            buffer: room,
            settings,
            wire,
            ..Options::default()
        },
        deadline: env.now() + settings.handshake_timeout,
    };
    let id = open_start(env, node, room, flow, to_net, stack, wake, entropy, start)?;
    let post = env
        .state()
        .network()
        .connection(&flow)
        .expect("the new connection owns its inbox");
    if env.send(post, syn).is_err() {
        env.state().network().abort(id);
        env.ring(id);
    }
    Ok(id)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn connect_in<
    S: Network,
    P,
    C: Layer,
    O: crate::stdlib::network::tcp::ConnectionOptions,
    W,
    T: Layer,
    F,
>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    flow: Flow,
    to_net: LinkEnd,
    stack: C,
    wake: W,
    settings: Settings,
    wire: super::super::Wire,
    entropy: Stream,
    timestamp_secret: [u8; 32],
    factory: F,
) -> Result<ProcId, ConnError>
where
    P: From<ConnectionProc<C, O, W, T, F>>,
{
    if flow.local.is_ipv4() != flow.remote.is_ipv4() || flow.remote.ip().is_unspecified() {
        return Err(ConnError::Refused);
    }
    let start = Start {
        factory,
        kind: Kind::Outgoing { timestamp_secret },
        options: Options {
            buffer: room,
            settings,
            wire,
            ..Options::default()
        },
        deadline: env.now() + settings.handshake_timeout,
    };
    open_start(env, node, room, flow, to_net, stack, wake, entropy, start)
        .map_err(|_| ConnError::Refused)
}

impl<C: Layer, O, W, T: Layer, F> Connection<C, O, W, T, F> {
    pub(super) fn prepare<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
    ) -> Poll<Result<(), ConnError>>
    where
        O: SegmentsIn<S>,
        F: Build<O, Transport = T>,
    {
        let owner = env.id();
        let start = match &self.transport {
            Transport::Live(_) => return Poll::Ready(Ok(())),
            Transport::Refused(error) => return self.refusal(env, *error),
            Transport::Opening(start) => start,
        };
        if env.now() >= start.deadline {
            return Poll::Ready(Err(ConnError::TimedOut));
        }
        if env.state().network().take_abort(owner).is_some() {
            if let Ok(Some((packet, paid))) = env.recv_paid(self.from_net) {
                self.charges.absorb(env, paid);
                self.outgoing = super::super::accept::refuse(env, self.flow.port.machine, &packet);
            }
            self.transport = Transport::Refused(ConnError::Reset);
            return self.refusal(env, ConnError::Reset);
        }
        if !env.state().network().handshake_paid(&self.flow) {
            let _ = env.wake_at(start.deadline);
            return Poll::Pending;
        }
        if !self.charges.cover(env, stcp::PLACES + self.holds()) {
            let _ = env.wake_at(start.deadline);
            return Poll::Pending;
        }
        if matches!(start.kind, Kind::Incoming { .. }) && self.incoming.is_none() {
            match env.recv_paid(self.from_net) {
                Ok(Some((packet, paid))) => {
                    self.charges.absorb(env, paid);
                    let Ok(packet) = CheckedIpPacket::from_packet(packet) else {
                        return Poll::Ready(Err(ConnError::Refused));
                    };
                    self.incoming = Some(PacketEvent::Packet(packet));
                }
                Ok(None) => {
                    let _ = env.wake_at(start.deadline);
                    return Poll::Pending;
                }
                Err(Closed) => return Poll::Ready(Err(ConnError::Closed)),
            }
        }
        let Transport::Opening(mut start) =
            std::mem::replace(&mut self.transport, Transport::Refused(ConnError::Refused))
        else {
            unreachable!()
        };
        let mut tcp = match start.kind {
            Kind::Outgoing { timestamp_secret } => {
                let offset = start.options.settings.timestamp_offset.take();
                let mut tcp = match TcpLayer::connect(
                    self.flow,
                    start.options,
                    &mut self.entropy,
                    env.now(),
                    self.budget.clone(),
                ) {
                    Ok(tcp) => tcp,
                    Err(error) => return Poll::Ready(Err(error)),
                };
                if let Some(offset) = offset {
                    tcp.socket.set_timestamp_offset(offset(
                        &timestamp_secret,
                        self.flow.local,
                        self.flow.remote.ip(),
                    ));
                }
                tcp
            }
            Kind::Incoming { keys, lease } => {
                let Some(PacketEvent::Packet(packet)) = self.incoming.take() else {
                    unreachable!()
                };
                match super::super::accept::prepare(
                    env,
                    &keys,
                    self.flow,
                    packet.into_packet(),
                    start.options.buffer,
                    lease,
                    start.options.settings,
                    start.options.wire,
                    &mut self.entropy,
                    &self.budget,
                ) {
                    Prepared::Ready(tcp, ack) => {
                        self.incoming = ack.map(|packet| {
                            PacketEvent::Packet(
                                CheckedIpPacket::from_packet(packet).expect("validated cookie ACK"),
                            )
                        });
                        tcp
                    }
                    Prepared::Refused(packet) => {
                        self.outgoing = Some(packet);
                        return self.refusal(env, ConnError::Refused);
                    }
                    Prepared::Dropped => return Poll::Ready(Err(ConnError::Refused)),
                }
            }
        };
        tcp.opening_until(start.deadline);
        self.transport = Transport::Live(start.factory.build(self.flow, tcp));
        Poll::Ready(Ok(()))
    }

    fn refusal<S, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        why: ConnError,
    ) -> Poll<Result<(), ConnError>> {
        if let Some(packet) = self.outgoing.take() {
            if let Err(error) = env.send(self.to_net, packet) {
                self.outgoing = Some(error);
                return Poll::Pending;
            }
        }
        Poll::Ready(Err(why))
    }
}
