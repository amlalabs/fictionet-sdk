//! One connection proc carries a replaceable TCP layer and its application.

use super::{Handshake, SegmentsIn, Settings, TcpLayer};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Discard, Env as LayerEnv, Layer, LayerWork, PacketCommand,
    PacketEvent, StreamCommand, StreamEvent, Timetable, Top, Works,
};
use fictionet::stdlib::network::charges::Charges;
use fictionet::stdlib::network::packet::CheckedIpPacket;
use fictionet::stdlib::network::{ConnError, Flow, InUse, Network};
use fictionet::time::Instant;
use fictionet::world::{BudgetId, Closed, Env, LinkEnd, ProcId, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::{self as stcp, State as TcpState};
use std::net::SocketAddr;
use std::task::Poll;


/// A transport and its application, stepped under one connection owner.
pub struct ConnectionProc<
    C: Layer,
    O: super::ConnectionOptions,
    W = (),
    T = TcpLayer<O>,
    F = super::Native,
>(Box<Connection<C, O, W, T, F>>)
where
    T: Layer;

/// A connection lifecycle transition reported by its carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum ConnectionChange {
    /// The handshake finished.
    Connected,
    /// The transport failed.
    Failed(ConnError),
    /// The application has gone; recovery may still be running.
    Gone,
    /// The transport has released its flow and recovery state.
    Retired,
}

struct Connection<C: Layer, O, W, T: Layer, F> {
    transport: opening::Transport<T, F>,
    transport_timers: Timetable<T::Timer>,
    transport_works: Works<T::Work>,
    incoming: Option<PacketEvent<CheckedIpPacket>>,
    outgoing: Option<Packet>,
    flow: Flow,
    parent: Option<ProcId>,
    wire_closed: bool,
    from_net: LinkEnd,
    post: LinkEnd,
    to_net: LinkEnd,
    stack: C,
    timers: Timetable<C::Timer>,
    works: Works<C::Work>,
    up: Option<StreamEvent>,
    urgent: Option<StreamEvent>,
    down: Option<StreamCommand>,
    entropy: Stream,
    budget: Budget,
    charges: Charges,
    wake: W,
    opening: bool,
    established: bool,
    gone: bool,
    closed: bool,
    broken: bool,
    marker: std::marker::PhantomData<O>,
}


use crate::world::TURN;
struct Broken;




mod opening;
pub(super) use opening::accept_in;
pub(crate) use opening::connect_in;

fn open_with<S, P, C, O, W, T, F>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    flow: Flow,
    make: impl FnOnce(LinkEnd, LinkEnd, Instant) -> ConnectionProc<C, O, W, T, F>,
) -> Result<ProcId, InUse>
where
    O: super::ConnectionOptions,
    S: Network,
    P: From<ConnectionProc<C, O, W, T, F>>,
    C: Layer,
    T: Layer,
{
    let (read, post) = env.inbox_in(node, Some(room));
    if let Err(taken) = env.state().network().take(flow, post) {
        env.close(read);
        return Err(taken);
    }
    let now = env.now();
    let mut proc = make(read, post, now);
    proc.0.parent = Some(env.id());
    let id = env.spawn_in(node, proc);
    env.state().network().own_connection(flow, id);
    env.give(read, id);
    Ok(id)
}

impl<C: Layer, O: super::ConnectionOptions, W> ConnectionProc<C, O, W> {
    /// The TCP state.
    pub fn state(&self) -> TcpState {
        self.0.transport.state()
    }
    /// The listener's handshake.
    pub fn handshake(&self) -> Option<&Handshake> {
        self.0.transport.handshake()
    }
}
impl<C: Layer, O: super::ConnectionOptions, W, T: Layer, F> ConnectionProc<C, O, W, T, F> {
    /// The application above the transport.
    pub fn stack(&self) -> &C {
        &self.0.stack
    }
    /// Local and remote addresses.
    pub fn ends(&self) -> (SocketAddr, SocketAddr) {
        (
            SocketAddr::new(self.0.flow.local, self.0.flow.port.number),
            self.0.flow.remote,
        )
    }
}

impl<C: Layer, O, W, T: Layer, F> Connection<C, O, W, T, F> {
    fn call<S, P, R>(
        &mut self,
        world: &mut Env<'_, S, P>,
        body: impl FnOnce(&mut C, &mut LayerEnv<'_, C::Report, C::Timer>) -> R,
    ) -> R
    where
        W: ConnectionWake<S, P>,
    {
        let mut discard = Discard;
        let env = LayerEnv::new(
            world.now(),
            &mut self.entropy,
            &self.budget,
            &mut discard,
            &mut self.timers,
            world.room(),
        );
        let mut env = match self.wake.stack() {
            Some(wake) => env.waking(wake),
            None => env,
        };
        let result = body(&mut self.stack, &mut env);
        let moved = env.take_moved();
        drop(env);
        if moved {
            world.again();
        }
        result
    }
    fn transport_call<S, P, R>(
        &mut self,
        world: &mut Env<'_, S, P>,
        body: impl FnOnce(&mut T, &mut LayerEnv<'_, T::Report, T::Timer>) -> R,
    ) -> R
    where
        W: ConnectionWake<S, P>,
    {
        let mut discard = Discard;
        let env = LayerEnv::new(
            world.now(),
            &mut self.entropy,
            &self.budget,
            &mut discard,
            &mut self.transport_timers,
            world.room(),
        );
        let mut env = match self.wake.stack() {
            Some(wake) => env.waking(wake),
            None => env,
        };
        let result = body(&mut self.transport, &mut env);
        let moved = env.take_moved();
        drop(env);
        if moved {
            world.again();
        }
        result
    }
    fn holds(&self) -> usize {
        self.budget.used()
            + self.outgoing.as_ref().map_or(0, |p| p.chunk().capacity())
            + self.incoming.as_ref().map_or(0, |event| match event {
                PacketEvent::Packet(packet) => packet.retained_bytes(),
                PacketEvent::Ended => 0,
            })
    }
    fn charges_first(&self) -> bool {
        true
    }
}

impl<C, O, W, T, F> Connection<C, O, W, T, F>
where
    C: Layer<Lower = ByteStream, Upper = Top>,
    T: super::Transport,
{
    fn post<S: Network, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        W: ConnectionWake<S, P>,
    {
        let mut moved = false;
        for _ in 0..TURN {
            let mut packet = match self.outgoing.take() {
                Some(packet) => packet,
                None => match self.transport_call(env, |tcp, env| tcp.take_command(env)) {
                    Some(PacketCommand::Send(packet)) => packet,
                    Some(PacketCommand::End) | None => return Ok(moved),
                },
            };
            if self.wire_closed {
                drop(packet);
                moved = true;
                continue;
            }
            env.state().network().blocks().repay(&mut packet);
            if let Err(packet) = env.send(self.to_net, packet) {
                self.outgoing = Some(packet);
                return Ok(moved);
            }
            moved = true;
        }
        Ok(moved)
    }
    fn drive<S, P>(&mut self, env: &mut Env<'_, S, P>) -> Result<bool, Broken>
    where
        S: Network,
        C::Work: LayerWork<S, P, Output = C::Done>,
        T::Work: LayerWork<S, P, Output = T::Done>,
        W: ConnectionWake<S, P>,
    {
        for _ in 0..TURN {
            let mut moved = false;
            if let Some(event) = self.incoming.take() {
                match self
                    .transport_call(env, |tcp, env| tcp.on_event(env, event))
                    .map_err(|_| Broken)?
                {
                    Admit::Taken | Admit::Closed(_) => moved = true,
                    Admit::Partial(rest) => {
                        self.incoming = Some(rest);
                        moved = true
                    }
                    Admit::Blocked(rest) => self.incoming = Some(rest),
                }
            }
            let due = self.transport_timers.take_due(env.now());
            moved |= self
                .transport_call(env, |tcp, env| {
                    if let Some(timer) = due {
                        tcp.on_timer(env, timer)?
                    }
                    tcp.advance(env)
                })
                .map_err(|_| Broken)?
                || due.is_some();
            moved |= self.post(env)?;
            let mut works = std::mem::take(&mut self.transport_works);
            moved |= works.take(env, |env| {
                self.transport_call(env, |tcp, env| tcp.take_work(env))
            });
            moved |= works
                .step(env, |env, done| {
                    self.transport_call(env, |tcp, env| tcp.on_done(env, done))
                })
                .map_err(|_| Broken)?;
            self.transport_works = works;
            let state = self.transport.state();
            let hidden = self.flow.remote.port() == 0
                && self.transport.handshake().is_some()
                && env
                    .state()
                    .tcp_settings(self.flow.port.machine)
                    .source_port_zero
                    == super::SourcePortZero::CloseAfterHandshake;
            let id = env.id();
            if self.opening
                && !matches!(
                    state,
                    TcpState::Listen | TcpState::SynSent | TcpState::SynReceived
                )
            {
                self.opening = false;
                self.established = state != TcpState::Closed;
                let change = if state == TcpState::Closed {
                    ConnectionChange::Failed(self.transport.failure().unwrap_or(ConnError::Closed))
                } else {
                    ConnectionChange::Connected
                };
                if !hidden || state == TcpState::Closed {
                    env.state().connection_changed(
                        self.flow,
                        id,
                        change,
                        self.transport.handshake(),
                    );
                }
                moved = true;
            }
            if !self.gone && matches!(state, TcpState::Closed | TcpState::TimeWait) {
                self.gone = true;
                if state == TcpState::Closed
                    && let Some(error) = self.transport.failure()
                {
                    env.state().connection_changed(
                        self.flow,
                        id,
                        ConnectionChange::Failed(error),
                        self.transport.handshake(),
                    );
                }
                env.state().connection_changed(
                    self.flow,
                    id,
                    ConnectionChange::Gone,
                    self.transport.handshake(),
                );
                moved = true;
            }
            if self.broken
                && let Some(event) = self.transport_call(env, |tcp, env| tcp.take_event(env))
            {
                drop(event);
                moved = true;
            }
            if hidden && let Some(event) = self.transport_call(env, |tcp, env| tcp.take_event(env))
            {
                if matches!(event, StreamEvent::Data(_)) {
                    self.broken = true;
                }
                moved = true;
            }
            if !self.broken && !hidden {
                let mut up = self.up.take();
                let mut urgent = self.urgent.take();
                let sent = crate::stdlib::layer::send_events(
                    &mut up,
                    &mut urgent,
                    &mut (&mut *self, &mut *env),
                    |(c, env)| {
                        if c.broken {
                            None
                        } else {
                            c.transport_call(env, |tcp, env| tcp.take_event(env))
                        }
                    },
                    |(c, env)| {
                        if c.broken {
                            None
                        } else {
                            c.transport_call(env, |tcp, env| tcp.take_urgent(env))
                        }
                    },
                    |(c, env), event| {
                        let admitted = c
                            .call(env, |stack, env| stack.on_event(env, event))
                            .map_err(|_| Broken)?;
                        if matches!(admitted, Admit::Closed(StreamEvent::Data(_))) {
                            c.broken = true;
                            // A peer sending into a closed application also
                            // aborts a transport whose send side already ended.
                            c.closed = false;
                        }
                        Ok(admitted)
                    },
                );
                self.up = up;
                self.urgent = urgent;
                moved |= sent?;
                let due = self.timers.take_due(env.now());
                moved |= self
                    .call(env, |stack, env| {
                        if let Some(timer) = due {
                            stack.on_timer(env, timer)?
                        }
                        stack.advance(env)
                    })
                    .map_err(|_| Broken)?
                    || due.is_some();
                let mut works = std::mem::take(&mut self.works);
                moved |= works.take(env, |env| self.call(env, |stack, env| stack.take_work(env)));
                moved |= works
                    .step(env, |env, done| {
                        self.call(env, |stack, env| stack.on_done(env, done))
                    })
                    .map_err(|_| Broken)?;
                self.works = works;
                if let Some(mut command) = self
                    .down
                    .take()
                    .or_else(|| self.call(env, |stack, env| stack.take_command(env)))
                {
                    if let StreamCommand::Write(chunk) = &mut command {
                        assert!(chunk.repay(&self.budget));
                    }
                    if self.charges_first() && !self.charges.cover(env, self.holds()) {
                        self.down = Some(command);
                        return Ok(false);
                    }
                    match self
                        .transport_call(env, |tcp, env| tcp.on_command(env, command))
                        .map_err(|_| Broken)?
                    {
                        Admit::Taken | Admit::Closed(_) => moved = true,
                        Admit::Partial(rest) => {
                            self.down = Some(rest);
                            moved = true
                        }
                        Admit::Blocked(rest) => self.down = Some(rest),
                    }
                }
            }
            if !self.closed && (self.broken || self.stack.is_terminal() || hidden && !self.opening)
            {
                let command = if self.broken || matches!(self.up, Some(StreamEvent::Data(_))) {
                    StreamCommand::Reset
                } else {
                    StreamCommand::End
                };
                let taken = self
                    .transport_call(env, |tcp, env| tcp.on_command(env, command))
                    .map_err(|_| Broken)?;
                if matches!(taken, Admit::Taken | Admit::Closed(_)) {
                    self.closed = true;
                    moved = true;
                    self.works.cancel(env);
                    self.timers.clear();
                }
            }
            moved |= self.post(env)?;
            if self.transport_timers.take_refused().is_some()
                || self.timers.take_refused().is_some()
            {
                return Err(Broken);
            }
            if !moved {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl<S, P, C, O, W, T, F> Step<S, P> for ConnectionProc<C, O, W, T, F>
where
    S: Network,
    O: SegmentsIn<S>,
    F: super::Build<O, Transport = T>,
    C: Layer<Lower = ByteStream, Upper = Top>,
    C::Work: LayerWork<S, P, Output = C::Done>,
    T: super::Transport,
    T::Work: LayerWork<S, P, Output = T::Done>,
    W: ConnectionWake<S, P>,
{
    type Output = ();
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let c = &mut *self.0;
        let id = env.id();
        if let Some(wake) = c.wake.stack() {
            wake.clear()
        }
        c.wake.arm(env);
        match c.prepare(env) {
            Poll::Pending => return Poll::Pending,
            Poll::Ready(Ok(())) => {}
            Poll::Ready(Err(error)) => {
                let _ = c.call(env, |stack, env| stack.on_event(env, StreamEvent::Reset));
                c.wake.forget(env);
                c.charges.release(env, 0);
                env.state()
                    .connection_changed(c.flow, id, ConnectionChange::Failed(error), None);
                if let Some(owner) = env.state().network().give_back(&c.flow, c.post) {
                    env.ring(owner);
                }
                env.state()
                    .connection_changed(c.flow, id, ConnectionChange::Retired, None);
                if let Some(parent) = c.parent {
                    env.ring(parent);
                }
                return Poll::Ready(());
            }
        }
        if let Some(interval) = env.state().network().take_keep_alive(id) {
            c.transport.keep_alive(interval)
        }
        match env.state().network().take_abort(id) {
            Some(crate::stdlib::network::state::Terminate::Retire) => {
                c.works.cancel(env);
                c.transport_works.cancel(env);
                c.wake.forget(env);
                c.charges.release(env, 0);
                if let Some(owner) = env.state().network().give_back(&c.flow, c.post) {
                    env.ring(owner);
                }
                env.state()
                    .connection_changed(c.flow, id, ConnectionChange::Retired, None);
                if let Some(parent) = c.parent {
                    env.ring(parent);
                }
                return Poll::Ready(());
            }
            Some(crate::stdlib::network::state::Terminate::Reset) => {
                c.broken = true;
                let _ = c.transport_call(env, |tcp, env| tcp.on_command(env, StreamCommand::Reset));
                c.closed = true;
            }
            None => {}
        }
        if c.broken {
            let _ = c.call(env, |stack, env| stack.on_event(env, StreamEvent::Reset));
            c.up = None;
            c.urgent = None;
            c.down = None;
        }
        if !c.broken && !env.state().network().handshake_paid(&c.flow) {
            return Poll::Pending;
        }
        let covered = !c.charges_first() || c.charges.cover(env, c.holds());
        let mut busy = false;
        if covered {
            for _ in 0..crate::world::TURN {
                let mut received = false;
                if c.incoming.is_none() && !c.wire_closed {
                    match env.recv_paid(c.from_net) {
                        Ok(Some((packet, charge))) => {
                            c.charges.absorb(env, charge);
                            received = true;
                            if let Ok(packet) = CheckedIpPacket::from_packet(packet) {
                                c.incoming = Some(PacketEvent::Packet(packet))
                            }
                        }
                        Ok(None) => {
                            if env.state().network().connection_ingress_ended(&c.flow) {
                                env.close(c.from_net);
                                c.wire_closed = true;
                                c.incoming = Some(PacketEvent::Ended);
                            }
                        }
                        Err(Closed) => {
                            c.wire_closed = true;
                            c.incoming = Some(PacketEvent::Ended);
                        }
                    }
                }
                match c.drive(env) {
                    Ok(more) => busy |= more,
                    Err(_) => {
                        c.broken = true;
                        let _ = c.transport_call(env, |tcp, env| {
                            tcp.on_command(env, StreamCommand::Reset)
                        });
                        break;
                    }
                }
                if c.transport.is_terminal() || c.incoming.is_some() || !received {
                    break;
                }
            }
        }
        if c.closed
            && c.outgoing.is_none()
            && c.transport.state() == TcpState::TimeWait
            && let Some(oldest) = env.state().network().time_wait(c.flow)
        {
            env.ring(oldest);
        }
        let held = c.holds();
        c.charges.release(env, held);
        let _ = c.charges.cover(env, held);
        let unclaimed_reset =
            c.transport.failure().is_some() && env.state().network().awaiting_accept(&c.flow, id);
        if c.transport.is_terminal()
            && c.outgoing.is_none()
            && (!c.established || c.closed || unclaimed_reset)
        {
            c.works.cancel(env);
            c.transport_works.cancel(env);
            c.wake.forget(env);
            c.charges.release(env, 0);
            let returned = !c.wire_closed && env.waiting(c.from_net) != 0 && c.parent.is_some();
            if let Some(owner) = env.state().network().give_back(&c.flow, c.post) {
                env.ring(owner)
            }
            if returned {
                env.state()
                    .network()
                    .take(c.flow, c.post)
                    .expect("retiring flow was released");
                env.state().network().return_connection(&c.flow, c.post);
                env.give(c.from_net, c.parent.expect("returned to parent"));
            }
            env.state()
                .connection_changed(c.flow, id, ConnectionChange::Retired, None);
            if let Some(parent) = c.parent {
                env.ring(parent);
            }
            return Poll::Ready(());
        }
        if let Some(at) = [c.timers.next(), c.transport_timers.next()]
            .into_iter()
            .flatten()
            .filter(|at| *at > env.now())
            .min()
        {
            let _ = env.wake_at(at);
        }
        if busy {
            env.again()
        }
        Poll::Pending
    }
    fn cancel(self, env: &mut Env<'_, S, P>) {
        let mut c = self.0;
        let id = env.id();
        env.state().connection_changed(
            c.flow,
            id,
            ConnectionChange::Failed(ConnError::Cancelled),
            None,
        );
        let _ = c.call(env, |stack, env| stack.on_event(env, StreamEvent::Reset));
        c.up = None;
        c.down = None;
        c.works.cancel(env);
        c.transport_works.cancel(env);
        c.wake.forget(env);
        if matches!(c.transport, opening::Transport::Live(_)) {
            let _ = c.transport_call(env, |tcp, env| tcp.on_command(env, StreamCommand::Reset));
            let _ = c.post(env);
        }
        c.charges.release(env, 0);
        if let Some(owner) = env.state().network().give_back(&c.flow, c.post) {
            env.ring(owner)
        }
        env.state()
            .connection_changed(c.flow, id, ConnectionChange::Retired, None);
        if let Some(parent) = c.parent {
            env.ring(parent);
        }
    }
}

fn fork_event(event: &StreamEvent, budget: &Budget) -> StreamEvent {
    match event {
        StreamEvent::Data(chunk) => StreamEvent::Data(copy(chunk, budget)),
        StreamEvent::Written(n) => StreamEvent::Written(*n),
        StreamEvent::Ended => StreamEvent::Ended,
        StreamEvent::Reset => StreamEvent::Reset,
        StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
    }
}

/// A command for a fork of a connection, as [`fork_event`] makes an event.
fn fork_command(command: &StreamCommand, budget: &Budget) -> StreamCommand {
    match command {
        StreamCommand::Write(chunk) => StreamCommand::Write(copy(chunk, budget)),
        StreamCommand::End => StreamCommand::End,
        StreamCommand::Reset => StreamCommand::Reset,
        StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
    }
}

/// A copy of `chunk` charged to `budget`, a fork's own, which has no limit.
fn copy(
    chunk: &fictionet::stdlib::layer::Chunk,
    budget: &Budget,
) -> fictionet::stdlib::layer::Chunk {
    fictionet::stdlib::layer::Chunk::copy_of(budget, chunk)
        .expect("a fork's own budget has no limit")
}

impl<C, O, W, T, F> Fork for ConnectionProc<C, O, W, T, F>
where
    O: super::ConnectionOptions,
    C: Layer + Fork,
    C::Timer: Fork,
    C::Work: Fork,
    T: Layer + Fork,
    T::Timer: Fork,
    T::Work: Fork,
    W: Fork,
    F: Fork,
{
    fn fork(&self) -> Self {
        let c = &*self.0;
        let budget = Budget::unlimited();
        Self(Box::new(Connection {
            transport: c.transport.fork_into(&budget),
            transport_timers: c.transport_timers.fork(),
            transport_works: c.transport_works.fork_into(&budget),
            incoming: c.incoming.as_ref().map(|event| match event {
                PacketEvent::Ended => PacketEvent::Ended,
                PacketEvent::Packet(packet) => {
                    let mut bytes = Vec::with_capacity(packet.retained_bytes());
                    bytes.extend_from_slice(packet.bytes());
                    PacketEvent::Packet(
                        CheckedIpPacket::from_packet(Packet::verified(
                            fictionet::Chunk::unpaid(bytes),
                            packet.checksums(),
                        ))
                        .expect("a checked packet stays checked"),
                    )
                }
            }),
            outgoing: c.outgoing.fork(),
            flow: c.flow,
            parent: c.parent,
            wire_closed: c.wire_closed,
            from_net: c.from_net,
            post: c.post,
            to_net: c.to_net,
            stack: c.stack.fork_into(&budget),
            timers: c.timers.fork(),
            works: c.works.fork_into(&budget),
            up: c.up.as_ref().map(|e| fork_event(e, &budget)),
            urgent: c.urgent.as_ref().map(|e| fork_event(e, &budget)),
            down: c.down.as_ref().map(|c| fork_command(c, &budget)),
            entropy: c.entropy.fork(),
            budget,
            charges: c.charges.fork(),
            wake: c.wake.fork(),
            opening: c.opening,
            established: c.established,
            gone: c.gone,
            closed: c.closed,
            broken: c.broken,
            marker: std::marker::PhantomData,
        }))
    }
}


