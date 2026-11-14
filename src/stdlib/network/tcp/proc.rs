//! One connection proc carries a replaceable TCP layer and its application.

#[cfg(any(test, feature = "explore"))]
use super::EGRESS_PACKETS;
#[cfg(any(test, feature = "explore"))]
use super::accept::Handshaking;
#[cfg(any(test, feature = "explore"))]
use super::socket::{PACKET_SLOT, Sequences};
use super::{Handshake, SegmentsIn, Settings, TcpLayer};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Discard, Env as LayerEnv, Layer, LayerWork, PacketCommand,
    PacketEvent, StreamCommand, StreamEvent, Timetable, Top, Works,
};
use fictionet::stdlib::network::charges::Charges;
use fictionet::stdlib::network::packet::CheckedIpPacket;
use fictionet::stdlib::network::{ConnError, ConnectionWake, Flow, InUse, Network};
#[cfg(test)]
use fictionet::time::Duration;
use fictionet::time::Instant;
use fictionet::world::{BudgetId, Closed, Env, LinkEnd, ProcId, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::{self as stcp, State as TcpState};
use std::net::SocketAddr;
use std::task::Poll;

#[cfg(feature = "explore")]
pub mod exploration;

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
    #[cfg(feature = "explore")]
    mutation: Option<ConnectionMutation>,
}

/// Deliberate accounting faults exercised by the TCP exploration.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum ConnectionMutation {
    /// Delay charging retained bytes until after input is consumed.
    ChargesAfter,
    /// Retain input storage on its sender's budget.
    NoRepay,
}

use crate::world::TURN;
struct Broken;

#[cfg(any(test, feature = "explore"))]
pub(super) fn own_blocks() -> (Budget, fictionet::stdlib::layer::Pool) {
    let budget = Budget::unlimited();
    let pool = fictionet::stdlib::layer::Pool::new(&budget, PACKET_SLOT, EGRESS_PACKETS);
    (budget, pool)
}
#[cfg(any(test, feature = "explore"))]
pub(super) struct Parts<C, O> {
    /// The connection's socket, established or further on, whose stores
    /// take their blocks from `budget` and a pool drawn from it.
    pub(super) socket: stcp::Socket<O>,
    /// The machine's key for initial sequence numbers.
    pub(super) sequences: Sequences,
    pub(super) flow: Flow,
    pub(super) to_net: LinkEnd,
    /// ECN was offered in the SYN.
    pub(super) ecn: bool,
    pub(super) settings: Settings,
    pub(super) wire: super::Wire,
    pub(super) stack: C,
    pub(super) entropy: Stream,
    /// The connection's own budget, with no limit.
    pub(super) budget: Budget,
    /// Its handshake and its listener's answer, when the listener has one.
    pub(super) handshaking: Option<Box<Handshaking>>,
}

#[cfg(test)]
pub(super) fn open<S, P, C, O, W>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    parts: Parts<C, O>,
    wake: W,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<ConnectionProc<C, O, W>>,
    C: Layer,
    O: super::ConnectionOptions,
{
    open_mapped::<S, P, C, O, W, TcpLayer<O>, super::Native>(
        env,
        node,
        room,
        parts,
        wake,
        |_, tcp| tcp,
    )
}

#[cfg(test)]
pub(super) fn open_mapped<S, P, C, O, W, T, F>(
    env: &mut Env<'_, S, P>,
    node: BudgetId,
    room: usize,
    parts: Parts<C, O>,
    wake: W,
    make: impl FnOnce(&mut S, TcpLayer<O>) -> T,
) -> Result<ProcId, InUse>
where
    S: Network,
    P: From<ConnectionProc<C, O, W, T, F>>,
    C: Layer,
    O: super::ConnectionOptions,
    T: Layer,
{
    let now = env.now();
    let parent = Some(env.id());
    let Parts {
        socket,
        sequences,
        flow,
        to_net,
        ecn,
        settings,
        wire,
        stack,
        entropy,
        budget,
        handshaking,
        ..
    } = parts;
    let tcp = TcpLayer::from_socket(
        socket,
        sequences,
        flow,
        settings,
        wire,
        budget.clone(),
        handshaking,
        now,
        ecn,
    );
    let transport = make(env.state(), tcp);
    if env.state().network().connection(&flow).is_some() {
        return Err(InUse::Flow(flow));
    }
    open_with(env, node, room, flow, |from_net, post, _| {
        ConnectionProc(Box::new(Connection {
            transport: opening::Transport::Live(transport),
            transport_timers: Timetable::new(),
            transport_works: Works::new(),
            incoming: None,
            outgoing: None,
            flow,
            parent,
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
            budget,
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
    #[cfg(any(test, feature = "explore"))]
    fn new(parts: Parts<C, O>, wake: W, from_net: LinkEnd, post: LinkEnd, now: Instant) -> Self {
        let Parts {
            socket,
            sequences,
            flow,
            to_net,
            ecn,
            settings,
            wire,
            stack,
            entropy,
            budget,
            handshaking,
            ..
        } = parts;
        Self(Box::new(Connection {
            transport: opening::Transport::Live(TcpLayer::from_socket(
                socket,
                sequences,
                flow,
                settings,
                wire,
                budget.clone(),
                handshaking,
                now,
                ecn,
            )),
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
            budget,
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
    }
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
        #[cfg(feature = "explore")]
        if self.mutation == Some(ConnectionMutation::ChargesAfter) {
            return false;
        }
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
            #[cfg(feature = "explore")]
            mutation: c.mutation,
        }))
    }
}
/// What decides how an event held for the stack goes on: its kind, its
/// bytes and its count.
#[cfg(feature = "explore")]
fn event_key(event: &Option<StreamEvent>) -> Option<(u8, &[u8], u64)> {
    event.as_ref().map(|event| match event {
        StreamEvent::Data(chunk) => (0, &chunk[..], 0),
        StreamEvent::Written(n) => (1, &[][..], *n),
        StreamEvent::Ended => (2, &[][..], 0),
        StreamEvent::Reset => (3, &[][..], 0),
        StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
    })
}

/// What decides how a command waiting for the socket goes on: its kind
/// and its bytes.
#[cfg(feature = "explore")]
fn command_key(command: &Option<StreamCommand>) -> Option<(u8, &[u8])> {
    command.as_ref().map(|command| match command {
        StreamCommand::Write(chunk) => (0, &chunk[..]),
        StreamCommand::End => (1, &[][..]),
        StreamCommand::Reset => (2, &[][..]),
        StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
    })
}

#[cfg(feature = "explore")]
impl<C, O, W, T, F> PartialEq for ConnectionProc<C, O, W, T, F>
where
    O: super::ConnectionOptions,
    C: Layer + PartialEq,
    C::Work: PartialEq,
    T: Layer + PartialEq,
    T::Work: PartialEq,
    F: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (&*self.0, &*other.0);
        a.transport == b.transport
            && a.transport_timers == b.transport_timers
            && a.transport_works == b.transport_works
            && packet_key(&a.incoming) == packet_key(&b.incoming)
            && a.outgoing == b.outgoing
            && a.flow == b.flow
            && a.parent == b.parent
            && a.wire_closed == b.wire_closed
            && a.from_net == b.from_net
            && a.post == b.post
            && a.to_net == b.to_net
            && a.stack == b.stack
            && a.timers == b.timers
            && a.works == b.works
            && event_key(&a.up) == event_key(&b.up)
            && event_key(&a.urgent) == event_key(&b.urgent)
            && command_key(&a.down) == command_key(&b.down)
            && a.entropy == b.entropy
            && a.budget.used() == b.budget.used()
            && a.charges == b.charges
            && (
                a.opening,
                a.established,
                a.gone,
                a.closed,
                a.broken,
                a.mutation,
            ) == (
                b.opening,
                b.established,
                b.gone,
                b.closed,
                b.broken,
                b.mutation,
            )
    }
}
#[cfg(feature = "explore")]
impl<C, O, W, T, F> Eq for ConnectionProc<C, O, W, T, F>
where
    O: super::ConnectionOptions,
    C: Layer + Eq,
    C::Work: Eq,
    T: Layer + Eq,
    T::Work: Eq,
    F: Eq,
{
}
#[cfg(feature = "explore")]
impl<C, O, W, T, F> std::hash::Hash for ConnectionProc<C, O, W, T, F>
where
    O: super::ConnectionOptions,
    C: Layer + std::hash::Hash,
    C::Timer: std::hash::Hash,
    C::Work: std::hash::Hash,
    T: Layer + std::hash::Hash,
    T::Timer: std::hash::Hash,
    T::Work: std::hash::Hash,
    F: std::hash::Hash,
{
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        use std::hash::Hash;
        let c = &*self.0;
        c.transport.hash(h);
        c.transport_timers.hash(h);
        c.transport_works.hash(h);
        packet_key(&c.incoming).hash(h);
        c.outgoing.hash(h);
        c.flow.hash(h);
        c.from_net.hash(h);
        c.post.hash(h);
        c.to_net.hash(h);
        c.parent.hash(h);
        c.wire_closed.hash(h);
        c.stack.hash(h);
        c.timers.hash(h);
        c.works.hash(h);
        event_key(&c.up).hash(h);
        event_key(&c.urgent).hash(h);
        command_key(&c.down).hash(h);
        c.entropy.hash(h);
        c.budget.used().hash(h);
        c.charges.hash(h);
        (
            c.opening,
            c.established,
            c.gone,
            c.closed,
            c.broken,
            c.mutation,
        )
            .hash(h);
    }
}
#[cfg(feature = "explore")]
fn packet_key(event: &Option<PacketEvent<CheckedIpPacket>>) -> Option<(bool, &[u8], bool, bool)> {
    event.as_ref().map(|e| match e {
        PacketEvent::Ended => (true, &[][..], false, false),
        PacketEvent::Packet(p) => (
            false,
            p.bytes(),
            p.checksums().ip_header,
            p.checksums().transport,
        ),
    })
}
#[cfg(feature = "explore")]
impl<C, O, W, T, F> fictionet::world::Rebase for ConnectionProc<C, O, W, T, F>
where
    O: super::ConnectionOptions,
    C: Layer + fictionet::world::Rebase,
    C::Work: fictionet::world::Rebase,
    T: Layer + fictionet::world::Rebase,
    T::Work: fictionet::world::Rebase,
{
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        let c = &mut *self.0;
        c.parent.rebase(basis);
        c.transport.rebase(basis);
        c.transport_timers.rebase(basis);
        c.transport_works.rebase(basis);
        c.from_net.rebase(basis);
        c.post.rebase(basis);
        c.to_net.rebase(basis);
        c.stack.rebase(basis);
        c.timers.rebase(basis);
        c.works.rebase(basis);
        c.charges.rebase(basis);
    }
}
#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use std::convert::Infallible;
    use std::net::{IpAddr, Ipv4Addr};

    use fictionet::Seed;
    use fictionet::stdlib::layer::{Audit, Chunk};
    use fictionet::stdlib::network::ip::Header;
    use fictionet::stdlib::network::tcp::{Answered, NoSegments, Wire};
    use fictionet::stdlib::network::{MachineId, NetState, Port, Protocol};
    use fictionet::stdlib::{Proc, Procs};
    use fictionet::world::World;

    use super::super::socket::new_socket;
    use super::*;

    /// The clients' address, and the servers'.
    const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
    const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
    /// The port of the server whose echo the tests read.
    const ECHO_PORT: u16 = 7;
    /// What a talking client says, one message after the echo of the last.
    const SAID: [&[u8]; 2] = [b"one", b"two"];
    /// Each socket's receive and send buffer, and each inbox's room.
    const BUFFER: usize = 64 * 1024;
    /// What a node with no limit to speak of holds.
    const UNLIMITED: usize = usize::MAX / 4;

    /// What one side of a test connection does.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Audit, Fork)]
    enum Role {
        /// Says each of [`SAID`] once the echo of the one before is back,
        /// then ends its side.
        Talk,
        /// Echoes every byte, and ends its side when the peer does.
        Echo,
        /// Writes this many bytes, and never ends.
        Flood(usize),
        /// Writes this many bytes, ends its side, and reads what the peer
        /// sends until the peer ends.
        Send(usize),
        /// Takes no byte the peer sends.
        Hoard,
        /// Takes every byte the peer sends, and keeps it.
        Keep,
        /// Makes a kilobyte of its own every millisecond, and keeps it,
        /// whatever the peer sends.
        Grow,
    }

    /// The stack above a test connection. It is done once it has ended
    /// its side and heard the peer's end, or a reset.
    #[derive(Audit, Fork)]
    struct Peer {
        role: Role,
        /// Every byte heard, in order.
        heard: Vec<u8>,
        /// Bytes to send.
        out: Vec<u8>,
        /// A talker's next message, and whether it waits for an echo.
        next: usize,
        waiting: bool,
        ended_out: bool,
        ended_in: bool,
        reset: bool,
        /// What a keeper read, in the chunks it came in: charged to the
        /// connection's own budget for as long as it keeps them.
        kept: Vec<Chunk>,
        /// A grower armed its timer.
        armed: bool,
    }

    impl Peer {
        fn new(role: Role) -> Peer {
            Peer {
                role,
                heard: Vec::new(),
                out: Vec::new(),
                next: 0,
                waiting: false,
                ended_out: false,
                ended_in: false,
                reset: false,
                kept: Vec::new(),
                armed: false,
            }
        }
    }

    impl Layer for Peer {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(bytes) if self.role == Role::Keep => {
                    self.kept.push(bytes);
                    return Ok(Admit::Taken);
                }
                StreamEvent::Data(_) if self.role == Role::Hoard => {
                    return Ok(Admit::Blocked(event));
                }
                StreamEvent::Data(bytes) => {
                    self.heard.extend_from_slice(&bytes);
                    match self.role {
                        Role::Echo => self.out.extend_from_slice(&bytes),
                        Role::Talk if self.heard.len() == SAID[..=self.next].concat().len() => {
                            self.next += 1;
                            self.waiting = false;
                        }
                        _ => {}
                    }
                }
                StreamEvent::Ended => self.ended_in = true,
                StreamEvent::Reset => self.reset = true,
                StreamEvent::Written(_) => {}
                StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => {
                    match never {}
                }
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<StreamCommand> {
            match self.role {
                Role::Talk if !self.waiting && self.next < SAID.len() => {
                    self.waiting = true;
                    self.out.extend_from_slice(SAID[self.next]);
                }
                Role::Flood(bytes) if !self.ended_out => {
                    // Its one write, after which it says nothing more.
                    self.ended_out = true;
                    self.out = vec![0; bytes];
                }
                Role::Send(bytes) if self.next == 0 => {
                    self.next = 1;
                    self.out = (0..bytes).map(|i| i as u8).collect();
                }
                _ => {}
            }
            if !self.out.is_empty() {
                let bytes = std::mem::take(&mut self.out);
                return Some(StreamCommand::Write(Chunk::unpaid(bytes)));
            }
            let said_all = match self.role {
                Role::Talk => self.next == SAID.len(),
                Role::Echo => self.ended_in,
                Role::Send(_) => self.next == 1,
                Role::Flood(_) | Role::Hoard | Role::Keep | Role::Grow => false,
            };
            if said_all && !self.ended_out && !self.reset {
                self.ended_out = true;
                return Some(StreamCommand::End);
            }
            None
        }

        /// A grower arms its timer the first time it is advanced.
        fn advance(&mut self, env: &mut LayerEnv<'_, Infallible>) -> Result<bool, Infallible> {
            if self.role != Role::Grow || self.armed {
                return Ok(false);
            }
            self.armed = true;
            let _ = env.arm((), env.now() + Duration::from_millis(1));
            // Arming is no change.
            Ok(false)
        }

        /// A grower makes a kilobyte of its own, charged to its stack's
        /// budget, and arms its timer again.
        fn on_timer(
            &mut self,
            env: &mut LayerEnv<'_, Infallible>,
            (): (),
        ) -> Result<(), Infallible> {
            let grown = Chunk::copy_of(env.budget(), &[0; 1024])
                .expect("a connection's own budget has no limit");
            self.kept.push(grown);
            let _ = env.arm((), env.now() + Duration::from_millis(1));
            Ok(())
        }

        fn take_event(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<Infallible> {
            None
        }

        fn is_terminal(&self) -> bool {
            match self.role {
                Role::Talk | Role::Echo | Role::Send(_) => {
                    self.reset || (self.ended_out && self.ended_in)
                }
                Role::Flood(_) | Role::Hoard | Role::Keep | Role::Grow => self.reset,
            }
        }
    }

    /// Hands the segment `from` has to send, if any, to `to`, during a
    /// handshake, where no segment has a reply sent at once.
    fn hand_over<O: super::ConnectionOptions>(
        from: &mut stcp::Socket<O>,
        from_cx: &mut smoltcp::iface::Context,
        to: &mut stcp::Socket<O>,
        to_cx: &mut smoltcp::iface::Context,
    ) {
        let _ = from.dispatch(from_cx, stcp::DispatchMode::All, |_, (ip, tcp, _)| {
            assert!(to.accepts(to_cx, &ip, &tcp));
            assert!(
                to.process(to_cx, &ip, &tcp, &[], &Chunk::default())
                    .is_none()
            );
            Ok::<_, ()>(())
        });
    }

    /// One side of a connection whose handshake is done: its socket, with
    /// the budget its stores take blocks from.
    struct Side<O = NoSegments> {
        socket: stcp::Socket<O>,
        budget: Budget,
    }

    /// The client's and the server's side of a connection from `client`
    /// to `server` whose handshake is done, at `now`.
    fn established<O: super::ConnectionOptions>(
        sequences: &Sequences,
        client: SocketAddr,
        server: SocketAddr,
        now: Instant,
    ) -> (Side<O>, Side<O>) {
        let side = || {
            let (budget, pool) = own_blocks();
            let socket = new_socket(BUFFER, &budget, &pool)
                .unwrap()
                .with_options::<O>(None);
            Side { socket, budget }
        };
        let (mut c, mut s) = (side(), side());
        let mut client_cx = sequences.context(client.ip(), now);
        let mut server_cx = sequences.context(server.ip(), now);
        s.socket.listen(server.port()).unwrap();
        c.socket.connect(&mut client_cx, server, client).unwrap();
        // SYN, SYN-ACK, ACK.
        for _ in 0..3 {
            hand_over(&mut c.socket, &mut client_cx, &mut s.socket, &mut server_cx);
            hand_over(&mut s.socket, &mut server_cx, &mut c.socket, &mut client_cx);
        }
        assert_eq!(c.socket.state(), TcpState::Established);
        assert_eq!(s.socket.state(), TcpState::Established);
        (c, s)
    }

    /// The flow of a connection from `local` to `remote` on `machine`.
    fn flow(machine: MachineId, local: SocketAddr, remote: SocketAddr) -> Flow {
        Flow {
            port: Port {
                machine,
                protocol: Protocol::Tcp,
                number: local.port(),
            },
            local: local.ip(),
            remote,
        }
    }

    /// The parts of the proc of `side`, from `local` to `remote` on
    /// `machine`, posting its segments to `to_net`.
    fn parts<C, O>(
        side: Side<O>,
        (local, remote): (SocketAddr, SocketAddr),
        machine: MachineId,
        to_net: LinkEnd,
        sequences: &Sequences,
        stack: C,
    ) -> Parts<C, O> {
        Parts {
            socket: side.socket,
            sequences: sequences.clone(),

            flow: flow(machine, local, remote),
            to_net,
            ecn: false,
            settings: Settings::default(),
            wire: Wire::default(),
            stack,
            entropy: Stream::new(Seed::from_u64(u64::from(local.port()))),
            budget: side.budget,
            handshaking: None,
        }
    }

    /// The flow a segment belongs to, by its destination, on the machine
    /// with that address.
    fn flow_of(packet: &Packet, machines: &[(IpAddr, MachineId)]) -> Option<Flow> {
        let ip = Header::parse_whole(packet)?;
        let (_, machine) = machines.iter().find(|(addr, _)| *addr == ip.dst)?;
        let t = &packet[ip.payload];
        let local = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
        let remote = SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]]));
        Some(flow(*machine, local, remote))
    }

    /// The source port and payload of a TCP segment.
    fn payload(packet: &Packet) -> (u16, &[u8]) {
        let ip = Header::parse_whole(packet).expect("a whole packet");
        let t = &packet[ip.payload];
        let from = u16::from_be_bytes([t[0], t[1]]);
        (from, &t[usize::from(t[12] >> 4) * 4..])
    }

    /// A world that forks, with two machines on one cable.
    #[derive(Fork)]
    struct Lan {
        network: NetState,
        machines: [(IpAddr, MachineId); 2],
        /// The post end of the cable's inbox, once the cable made it.
        to_net: Option<LinkEnd>,
        /// The cable drops every packet.
        cut: bool,
        /// The payload of every segment the echo server sent, in order.
        from_echo: Vec<u8>,
        /// Every side the opener opened, and the opens refused.
        opened: Vec<Opened>,
        refused: Vec<InUse>,
        /// What the cable does to the first segments that carry bytes.
        hostile: Option<Hostile>,
        /// The segment the cable holds back to send after the next.
        held: Option<Packet>,
    }

    /// One side of a connection the opener opened.
    #[derive(Clone, Copy, Debug, Fork)]
    struct Opened {
        flow: Flow,
        proc: ProcId,
        node: BudgetId,
    }

    /// A move of a cable that misbehaves, made once, on the first segments
    /// that carry bytes.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
    enum Hostile {
        /// Delivers the first such segment after the second.
        Reorder,
        /// Answers the first such segment with a RST forged in its
        /// receiver's name, then delivers it.
        ForgeReset,
    }

    impl Lan {
        fn new() -> Lan {
            let mut network = NetState::default();
            let machines = [
                (CLIENT, network.add_machine()),
                (SERVER, network.add_machine()),
            ];
            Lan {
                network,
                machines,
                to_net: None,
                cut: false,
                from_echo: Vec::new(),
                opened: Vec::new(),
                refused: Vec::new(),
                hostile: None,
                held: None,
            }
        }

        /// The machine with `addr`.
        fn machine(&self, addr: IpAddr) -> MachineId {
            let (_, machine) = self.machines.iter().find(|(a, _)| *a == addr).unwrap();
            *machine
        }

        /// The side the opener opened on `port` of the machine at `addr`.
        fn side(&self, addr: IpAddr, port: u16) -> Option<Opened> {
            let machine = self.machine(addr);
            (self.opened.iter())
                .find(|side| side.flow.port.machine == machine && side.flow.port.number == port)
                .copied()
        }
    }

    impl Network for Lan {
        type Connection = ();
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// One test connection: its ports and what each side does.
    #[derive(Clone, Copy, Debug, Fork)]
    struct Pair {
        client_port: u16,
        server_port: u16,
        client: Role,
        server: Role,
    }

    impl Pair {
        /// A client that talks to an echo server.
        const ECHO: Pair = Pair {
            client_port: 40_000,
            server_port: ECHO_PORT,
            client: Role::Talk,
            server: Role::Echo,
        };
    }

    /// Hands `packet` to the connection it is for, if one holds its flow.
    /// A segment the connection has no room for is dropped, and its peer
    /// sends it again.
    fn deliver(env: &mut Env<'_, Lan, Proc<OnCable>>, packet: Packet) {
        let lan = env.state();
        if let Some(flow) = flow_of(&packet, &lan.machines)
            && let Some(post) = lan.network.connection(&flow)
        {
            let _ = env.send(post, packet);
        }
    }

    /// The test world's own procs.
    #[derive(Fork)]
    enum Host {
        /// The cable between the two machines: it hands each segment
        /// posted to its inbox to the connection it is for.
        Cable(Option<LinkEnd>),
        /// Opens each of `pairs`, both sides with handshakes done, each
        /// side's proc in a node of its own under this one's, of `each`
        /// bytes for a server and of no limit to speak of for a client.
        /// With `twice`, it opens each server a second time on its flow.
        Open {
            pairs: Vec<Pair>,
            each: usize,
            twice: bool,
        },
        /// Builds and drives the established fixture in its own proc's
        /// environment, so its initial socket storage has an owner.
        Connection {
            pair: Pair,
            server: bool,
            node: BudgetId,
            inner: Option<ConnectionProc<Peer, NoSegments>>,
        },
        /// Dials through production construction under a bounded node.
        Dial { limit: Option<usize> },
        /// Makes a node of `limit` bytes, and an opener of `pairs` in it.
        Under {
            limit: usize,
            pairs: Vec<Pair>,
            each: usize,
        },
    }

    impl Step<Lan, Proc<OnCable>> for Host {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Lan, Proc<OnCable>>) -> Poll<()> {
            match self {
                Host::Connection {
                    pair,
                    server,
                    node,
                    inner,
                } => {
                    if inner.is_none() {
                        let client = SocketAddr::new(CLIENT, pair.client_port);
                        let remote = SocketAddr::new(SERVER, pair.server_port);
                        let (local, remote, role) = if *server {
                            (remote, client, pair.server)
                        } else {
                            (client, remote, pair.client)
                        };
                        let machine = env.state().machine(local.ip());
                        let flow = flow(machine, local, remote);
                        let (read, post) = env.inbox(Some(BUFFER));
                        if let Err(taken) = env.state().network.take(flow, post) {
                            env.close(read);
                            env.state().refused.push(taken);
                            return Poll::Ready(());
                        }
                        let mut charges = Charges::default();
                        assert!(charges.cover(env, stcp::PLACES));
                        let sequences = Sequences::new(&mut Stream::new(Seed::from_u64(7)));
                        let (client_side, server_side) = established(
                            &sequences,
                            SocketAddr::new(CLIENT, pair.client_port),
                            SocketAddr::new(SERVER, pair.server_port),
                            env.now(),
                        );
                        let side = if *server { server_side } else { client_side };
                        let to_net = env.state().to_net.expect("the cable made its inbox");
                        let parts = parts(
                            side,
                            (local, remote),
                            machine,
                            to_net,
                            &sequences,
                            Peer::new(role),
                        );
                        let mut connection = ConnectionProc::new(parts, (), read, post, env.now());
                        connection.0.charges = charges;
                        let proc = env.id();
                        env.state().network.own_connection(flow, proc);
                        env.state().opened.push(Opened {
                            flow,
                            proc,
                            node: *node,
                        });
                        *inner = Some(connection);
                    }
                    inner.as_mut().expect("constructed in this proc").step(env)
                }
                Host::Cable(read) => {
                    let read = *read.get_or_insert_with(|| {
                        let (read, post) = env.inbox(None);
                        env.state().to_net = Some(post);
                        read
                    });
                    while let Ok(Some(packet)) = env.recv(read) {
                        let lan = env.state();
                        if lan.cut {
                            continue;
                        }
                        let (from, bytes) = payload(&packet);
                        if from == ECHO_PORT {
                            lan.from_echo.extend_from_slice(bytes);
                        }
                        if bytes.is_empty() {
                            deliver(env, packet);
                            continue;
                        }
                        match lan.hostile {
                            None => deliver(env, packet),
                            Some(Hostile::Reorder) => match lan.held.take() {
                                None => lan.held = Some(packet),
                                Some(first) => {
                                    lan.hostile = None;
                                    deliver(env, packet);
                                    deliver(env, first);
                                }
                            },
                            Some(Hostile::ForgeReset) => {
                                lan.hostile = None;
                                let ip = Header::parse_whole(&packet).expect("a whole packet");
                                let receiver = lan.machine(ip.dst);
                                let forged = super::super::refuse(env, receiver, &packet)
                                    .expect("a segment with bytes is not a RST");
                                deliver(env, forged);
                                deliver(env, packet);
                            }
                        }
                    }
                    Poll::Pending
                }
                Host::Dial { limit } => {
                    if let Some(limit) = limit.take() {
                        let machine = env.state().machine(CLIENT);
                        let to_net = env.state().to_net.expect("the cable made its inbox");
                        let flow = flow(
                            machine,
                            SocketAddr::new(CLIENT, 40000),
                            SocketAddr::new(SERVER, 80),
                        );
                        let node = env.child_budget(limit);
                        let proc = connect_in(
                            env,
                            node,
                            BUFFER,
                            flow,
                            to_net,
                            Peer::new(Role::Hoard),
                            (),
                            Settings {
                                handshake_timeout: Duration::from_secs(1),
                                ..Settings::default()
                            },
                            Wire::default(),
                            Stream::new(Seed::from_u64(4)),
                            [0; 32],
                            super::super::Native,
                        )
                        .expect("the dialing tuple is free");
                        env.state().opened.push(Opened { flow, proc, node });
                    }
                    Poll::Pending
                }
                Host::Open { pairs, each, twice } => {
                    for pair in std::mem::take(pairs) {
                        for server in [false, true].into_iter().chain(twice.then_some(true)) {
                            let node = env.child_budget(if server { *each } else { UNLIMITED });
                            env.spawn_in(
                                node,
                                Proc::Own(Host::Connection {
                                    pair,
                                    server,
                                    node,
                                    inner: None,
                                }),
                            );
                        }
                    }
                    Poll::Pending
                }
                Host::Under { limit, pairs, each } => {
                    let node = env.child_budget(*limit);
                    let opener = Host::Open {
                        pairs: std::mem::take(pairs),
                        each: *each,
                        twice: false,
                    };
                    env.spawn_in(node, Proc::Own(opener));
                    Poll::Pending
                }
            }
        }

        fn cancel(self, env: &mut Env<'_, Lan, Proc<OnCable>>) {
            if let Host::Connection {
                inner: Some(connection),
                ..
            } = self
            {
                connection.cancel(env);
            }
        }
    }

    /// The procs of a world of connections on a cable.
    struct OnCable;

    impl Procs for OnCable {
        type Own = Host;
        type Stack = Peer;
        type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
        type Factory = fictionet::stdlib::network::tcp::Native;
        type Segments = NoSegments;
        type Wake = ();
        type Socket = fictionet::stdlib::NoStack<fictionet::stdlib::layer::Datagrams<SocketAddr>>;
        type Element = fictionet::stdlib::network::net::Elem;
        type Machine = fictionet::stdlib::network::net::NoMachine;
    }

    /// A world with its cable, then the opener `opener`, each stepped once.
    fn lan(opener: Host) -> World<Lan, Proc<OnCable>> {
        let mut world: World<Lan, Proc<OnCable>> = World::new(Lan::new());
        world.spawn(None, Proc::Own(Host::Cable(None)));
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        world.spawn(None, Proc::Own(opener));
        world
    }

    /// Steps `world` to each time it asks for, until no proc waits for a
    /// time or the next time is past `until`.
    fn run_until(world: &mut World<Lan, Proc<OnCable>>, until: Instant) {
        while let Some(at) = world.deadline().filter(|&at| at <= until) {
            assert_eq!(world.step(at), Ok(Turn::Settled));
        }
    }

    #[test]
    fn construction_waits_without_allocating_a_socket_and_forks_its_deadline() {
        let mut world = lan(Host::Dial {
            limit: Some(stcp::PLACES - 1),
        });
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let opened = world.state().opened[0];
        let Some(Proc::Connection(connection)) = world.part(opened.proc) else {
            panic!("the opening remains live");
        };
        assert!(matches!(
            connection.0.transport,
            opening::Transport::Opening(_)
        ));
        assert_eq!(
            connection.0.budget.used(),
            0,
            "no socket storage exists before admission"
        );
        assert_eq!(connection.0.charges.bytes(), 0);
        let mut fork = world.fork();
        for world in [&mut world, &mut fork] {
            let until = world.now() + Duration::from_secs(1);
            run_until(world, until);
            assert!(
                world.part(opened.proc).is_none(),
                "the original handshake deadline retires an unadmitted opening"
            );
            assert_eq!(world.state().network.connection(&opened.flow), None);
            assert_eq!(node_used(world, opened.node), 0);
        }
    }

    /// The server side the opener opened on `port`.
    fn served(world: &World<Lan, Proc<OnCable>>, port: u16) -> Opened {
        (world.state().side(SERVER, port)).expect("the opener opened a server there")
    }

    /// Whether the server of the connection on `port` is live.
    fn live(world: &World<Lan, Proc<OnCable>>, port: u16) -> bool {
        world.part(served(world, port).proc).is_some()
    }

    /// What `node` holds: nothing once it is gone.
    fn node_used(world: &World<Lan, Proc<OnCable>>, node: BudgetId) -> usize {
        (world.view().nodes())
            .find(|n| n.id == node)
            .map_or(0, |n| n.used)
    }

    /// What the node of the server on `port` holds.
    fn used(world: &World<Lan, Proc<OnCable>>, port: u16) -> usize {
        node_used(world, served(world, port).node)
    }

    /// A fork of a connection whose stack keeps what it read pays for what
    /// its stack keeps with its own budget, as the original does.
    #[test]
    fn a_fork_pays_for_what_its_stack_keeps() {
        const PORT: u16 = 16;
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: 40_005,
                server_port: PORT,
                client: Role::Flood(8 * 1024),
                server: Role::Keep,
            }],
            each: UNLIMITED,
            twice: false,
        });
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let fork = world.fork();
        let keeper = |world: &World<Lan, Proc<OnCable>>| {
            let c = native(world.part(world.state().side(SERVER, PORT)?.proc)?)?;
            Some((c.0.stack.kept.len(), c.0.budget.used()))
        };
        let (kept, used) = keeper(&world).expect("the keeper lives");
        assert!(kept > 0, "the keeper kept what it read");
        assert_eq!(keeper(&fork), Some((kept, used)));
    }

    #[test]
    fn a_fork_carries_both_live_connections_and_each_world_goes_its_own_way() {
        let echo = || {
            lan(Host::Open {
                pairs: vec![Pair::ECHO],
                each: UNLIMITED,
                twice: false,
            })
        };
        // The world, and a twin that no fork is made of.
        let (mut world, mut twin) = (echo(), echo());
        // The first message goes and comes back, one proc step at a time,
        // since a cable with no delay finishes the talk in one world step.
        for w in [&mut world, &mut twin] {
            w.advance(w.now()).unwrap();
            while w.state().from_echo != SAID[0] {
                let stepped = w.step_one().expect("a proc moves the talk on");
                assert_eq!(stepped.misstep, None);
            }
        }
        let mut fork = world.fork();

        // The fork's cable is cut: its talk stops with the second message
        // unanswered, and its connections stay, charging their own nodes.
        fork.state_mut().cut = true;
        while fork.step_one().is_some() {}
        let end = fork.now() + Duration::from_secs(600);
        run_until(&mut fork, end);
        assert_eq!(fork.state().from_echo, SAID[0]);
        assert!(live(&fork, ECHO_PORT));
        assert!(used(&fork, ECHO_PORT) > 0);

        // The original goes on as its twin does, step for step: nothing the
        // fork did changed it. It finishes, past TIME-WAIT, and gives both
        // flows back.
        for w in [&mut world, &mut twin] {
            while w.step_one().is_some() {}
        }
        let nodes = |w: &World<Lan, Proc<OnCable>>| w.view().nodes().collect::<Vec<_>>();
        assert_eq!(nodes(&world), nodes(&twin));
        run_until(&mut world, end);
        run_until(&mut twin, end);
        assert_eq!(nodes(&world), nodes(&twin));
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
        let (client, server) = (
            SocketAddr::new(CLIENT, Pair::ECHO.client_port),
            SocketAddr::new(SERVER, ECHO_PORT),
        );
        let lan = world.state();
        let flows = [
            flow(lan.machine(CLIENT), client, server),
            flow(lan.machine(SERVER), server, client),
        ];
        for flow in flows {
            assert_eq!(world.state().network.connection(&flow), None);
        }
    }

    #[test]
    fn a_second_proc_on_a_held_flow_is_refused_and_the_first_still_answers() {
        let mut world = lan(Host::Open {
            pairs: vec![Pair::ECHO],
            each: UNLIMITED,
            twice: true,
        });
        let end = world.now() + Duration::from_secs(600);
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert_eq!(world.state().refused.len(), 1);
        run_until(&mut world, end);
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
    }

    /// The proc of the server on `port`.
    fn server(world: &World<Lan, Proc<OnCable>>, port: u16) -> &ConnectionProc<Peer, NoSegments> {
        world
            .part(served(world, port).proc)
            .and_then(native)
            .expect("the server is a live connection proc")
    }

    fn native(part: &Proc<OnCable>) -> Option<&ConnectionProc<Peer, NoSegments>> {
        match part {
            Proc::Connection(connection)
            | Proc::Own(Host::Connection {
                inner: Some(connection),
                ..
            }) => Some(connection),
            _ => None,
        }
    }

    #[test]
    fn a_connection_that_fills_its_node_waits_alone() {
        const HOARD_PORT: u16 = 9;
        const KEEP_PORT: u16 = 11;
        const DYNAMIC: usize = 16 * 1024;
        const EACH: usize = stcp::PLACES + DYNAMIC;
        let flood = |client_port, server_port, server| Pair {
            client_port,
            server_port,
            client: Role::Flood(BUFFER),
            server,
        };
        let mut world = lan(Host::Under {
            limit: 1 << 20,
            pairs: vec![
                flood(40_001, HOARD_PORT, Role::Hoard),
                flood(40_002, KEEP_PORT, Role::Keep),
                Pair::ECHO,
            ],
            each: EACH,
        });
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        // A server that leaves what it is sent in its socket, and one that
        // reads it and keeps it, each hold what their node has room for and
        // wait for more, every byte they keep charged there.
        for port in [HOARD_PORT, KEEP_PORT] {
            assert!(live(&world, port));
            let held = used(&world, port);
            assert!(
                held > stcp::PLACES && held <= EACH,
                "port {port} holds {held} of {EACH}"
            );
            let server = server(&world, port);
            assert!(server.0.holds() <= server.0.charges.bytes());
        }
        // The keeper's bytes are its stack's, not its socket's: the node
        // stops it from reading all that was sent.
        let kept: usize = server(&world, KEEP_PORT)
            .stack()
            .kept
            .iter()
            .map(Chunk::len)
            .sum();
        assert!(kept > 0 && kept < BUFFER, "it kept {kept} of {BUFFER}");
        // The echo beside them under the same parent talks, closes and is
        // gone.
        assert_eq!(world.state().from_echo, SAID.concat());
        assert!(!live(&world, ECHO_PORT));
    }

    #[test]
    fn a_stack_that_grows_past_its_node_holds_past_its_charges_at_most_one_step() {
        const GROW_PORT: u16 = 13;
        const DYNAMIC: usize = 16 * 1024;
        const EACH: usize = stcp::PLACES + DYNAMIC;
        /// What the grower makes in one step: one kilobyte, on one timer.
        const ONE_STEP: usize = 1024;
        let grow = Pair {
            client_port: 40_003,
            server_port: GROW_PORT,
            client: Role::Hoard,
            server: Role::Grow,
        };
        let mut world = lan(Host::Under {
            limit: 1 << 20,
            pairs: vec![grow],
            each: EACH,
        });
        // A second of the grower's timer, after every proc's step.
        let end = world.now() + Duration::from_secs(1);
        while let Some(at) = world.deadline().filter(|&at| at <= end) {
            world.advance(at).unwrap();
            while world.step_one().is_some() {
                if let Some(opened) = world.state().side(SERVER, GROW_PORT)
                    && let Some(grower) = world.part(opened.proc).and_then(native)
                {
                    let past = grower.0.holds().saturating_sub(grower.0.charges.bytes());
                    assert!(past <= ONE_STEP, "it holds {past} bytes past its charges");
                }
            }
        }
        // Its node stopped it: it waits for room, having made no more than
        // its node holds and one step.
        let grower = server(&world, GROW_PORT);
        assert!(grower.0.charges.bytes() <= EACH);
        let grown = grower.stack().kept.len() * 1024;
        assert!(
            grown > 0 && grown <= DYNAMIC + ONE_STEP,
            "it made {grown} bytes"
        );
    }

    /// A write the socket has no room for waits in the proc, counted on the
    /// proc's own budget and charged to its node while it waits, whoever
    /// paid for its bytes before the stack handed it over: this stack's
    /// writes are paid by nothing.
    #[test]
    fn a_write_that_waits_for_room_is_charged_to_its_node() {
        const FLOOD_PORT: u16 = 15;
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: 40_004,
                server_port: FLOOD_PORT,
                client: Role::Hoard,
                server: Role::Flood(4 * BUFFER),
            }],
            each: UNLIMITED,
            twice: false,
        });
        let end = world.now() + Duration::from_secs(10);
        run_until(&mut world, end);
        let flooder = server(&world, FLOOD_PORT);
        let waiting = match &flooder.0.down {
            Some(StreamCommand::Write(chunk)) => chunk.len(),
            _ => 0,
        };
        // The hoarder reads nothing, so once its receive buffer and the
        // flooder's send buffer are full, the rest of the one write waits.
        assert!(waiting > 0, "the rest of the write waits in the proc");
        // What the proc counts as held is its own budget's: the waiting
        // bytes are on it beside the queued ones, and its node's charges
        // cover all of it.
        let queued = flooder.0.transport.socket.send_queue();
        let counted = flooder.0.budget.used();
        assert!(
            counted >= queued + waiting,
            "its budget counts {counted} bytes for {queued} queued and {waiting} waiting"
        );
        let holds = flooder.0.holds();
        let charged = flooder.0.charges.bytes();
        assert!(
            charged >= holds,
            "its node is charged {charged} bytes for the {holds} it holds"
        );
        assert!(used(&world, FLOOD_PORT) >= charged);
    }

    /// What the client of the hostile tests sends the echo server, and its
    /// port.
    const SENT: usize = 8 * 1024;
    const SENDER_PORT: u16 = 40_006;

    /// The side of the hostile tests' connection on the machine at `addr`.
    fn ends(world: &World<Lan, Proc<OnCable>>, addr: IpAddr) -> Opened {
        let port = if addr == CLIENT {
            SENDER_PORT
        } else {
            ECHO_PORT
        };
        (world.state().side(addr, port)).expect("the opener opened both sides")
    }

    /// A world whose client sends [`SENT`] bytes to the echo server over a
    /// cable that makes `hostile`'s move, if any.
    fn hostile(hostile: Option<Hostile>) -> World<Lan, Proc<OnCable>> {
        let mut world = lan(Host::Open {
            pairs: vec![Pair {
                client_port: SENDER_PORT,
                server_port: ECHO_PORT,
                client: Role::Send(SENT),
                server: Role::Echo,
            }],
            each: UNLIMITED,
            twice: false,
        });
        world.state_mut().hostile = hostile;
        world
    }

    /// Checks that `side` is over: its proc gone, its flow given back, and
    /// nothing left charged to its node.
    fn assert_over(world: &World<Lan, Proc<OnCable>>, side: Opened) {
        assert!(world.part(side.proc).is_none(), "{side:?} still lives");
        assert_eq!(world.state().network.connection(&side.flow), None);
        let left = node_used(world, side.node);
        assert_eq!(left, 0, "{side:?} left {left} bytes charged");
    }

    #[test]
    fn a_connection_whose_first_segments_come_reordered_finishes_and_gives_everything_back() {
        let mut world = hostile(Some(Hostile::Reorder));
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        assert_eq!(world.state().hostile, None, "the cable reordered");
        assert!(world.state().from_echo.len() >= SENT, "the echo came back");
        for addr in [CLIENT, SERVER] {
            assert_over(&world, ends(&world, addr));
        }
    }

    #[test]
    fn a_connection_reset_by_a_forged_rst_gives_everything_back() {
        let mut world = hostile(Some(Hostile::ForgeReset));
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        assert_eq!(world.state().hostile, None, "the cable forged a RST");
        // The forged RST answered the client's first bytes in the
        // server's name, so the client's side is reset and over, and the
        // server never hears the client end its side.
        assert_over(&world, ends(&world, CLIENT));
        assert!(!server(&world, ECHO_PORT).stack().ended_in);
    }

    #[test]
    fn a_connection_cancelled_mid_transfer_gives_everything_back_on_both_sides() {
        let mut world = hostile(None);
        world.advance(world.now()).unwrap();
        while world.state().from_echo.is_empty() {
            let stepped = world.step_one().expect("the transfer moves on");
            assert_eq!(stepped.misstep, None);
        }
        let server = served(&world, ECHO_PORT);
        assert!(world.part(server.proc).is_some());
        world.cancel(server.proc);
        let end = world.now() + Duration::from_secs(600);
        run_until(&mut world, end);
        // The server's RST reaches the client, which is reset too.
        for addr in [CLIENT, SERVER] {
            assert_over(&world, ends(&world, addr));
        }
    }

    /// What each live connection proc of `world` holds, by its id.
    fn holdings(world: &World<Lan, Proc<OnCable>>) -> Vec<(ProcId, usize)> {
        let ids: Vec<ProcId> = world.view().procs().map(|p| p.id).collect();
        ids.into_iter()
            .filter_map(|id| {
                let c = native(world.part(id)?)?;
                Some((id, c.0.holds()))
            })
            .collect()
    }

    #[test]
    fn what_a_connection_holds_changes_only_in_its_own_step() {
        let mut world = lan(Host::Open {
            pairs: vec![
                Pair {
                    client_port: 40_001,
                    server_port: 11,
                    client: Role::Flood(BUFFER),
                    server: Role::Keep,
                },
                Pair::ECHO,
            ],
            each: UNLIMITED,
            twice: false,
        });
        // The segments a connection posts go to the cable and on to the
        // other side, which takes their bytes and drops them, each in its
        // own step: none of that is the poster's to count.
        let end = world.now() + Duration::from_secs(10);
        let mut steps = 0;
        while let Some(at) = world.deadline().filter(|&at| at <= end) {
            world.advance(at).unwrap();
            loop {
                let before = holdings(&world);
                let Some(stepped) = world.step_one() else {
                    break;
                };
                assert_eq!(stepped.misstep, None);
                steps += 1;
                let after = holdings(&world);
                for (id, held) in before.into_iter().filter(|(id, _)| *id != stepped.id) {
                    if let Some(&(_, now)) = after.iter().find(|(other, _)| *other == id) {
                        assert_eq!(
                            now, held,
                            "{id:?} went from {held} to {now} bytes in the step of {:?}",
                            stepped.id
                        );
                    }
                }
            }
        }
        assert!(steps > 0);
        assert_eq!(world.state().from_echo, SAID.concat());
    }

    /// Names two machines in the network's state.
    struct Machines;

    impl<S: Network, P> Step<S, P> for Machines {
        type Output = [MachineId; 2];

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<[MachineId; 2]> {
            let network = env.state().network();
            Poll::Ready([network.add_machine(), network.add_machine()])
        }
    }

    /// Makes an inbox whose read end is the caller's.
    struct Inbox;

    impl<S, P> Step<S, P> for Inbox {
        type Output = (LinkEnd, LinkEnd);

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<(LinkEnd, LinkEnd)> {
            Poll::Ready(env.inbox(None))
        }
    }

    /// Opens a connection proc of its parts in a node of its own, woken by
    /// `W`.
    struct Start<C, O, W>(Option<Parts<C, O>>, std::marker::PhantomData<W>);

    impl<S: Network, P, C: Layer, W: Default> Step<S, P> for Start<C, Answered, W>
    where
        P: From<ConnectionProc<C, Answered, W, super::super::Stack, super::super::Factory>>,
    {
        type Output = Result<ProcId, InUse>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<ProcId, InUse>> {
            let parts = self.0.take().expect("a start is stepped once");
            let node = env.child_budget(UNLIMITED);
            let flow = parts.flow;
            Poll::Ready(open_mapped::<
                S,
                P,
                C,
                Answered,
                W,
                super::super::Stack,
                super::super::Factory,
            >(
                env,
                node,
                BUFFER,
                parts,
                W::default(),
                |_, tcp| {
                    super::super::Factory::default().build(super::super::Opening { tcp, flow })
                },
            ))
        }
    }

    /// Hands each segment posted to the inbox it reads to the connection
    /// it is for, until `until`, and ends with the payload of what the
    /// echo server sent.
    struct Carry {
        read: LinkEnd,
        machines: [(IpAddr, MachineId); 2],
        until: Instant,
        from_echo: Vec<u8>,
    }

    impl<S: Network, P> Step<S, P> for Carry {
        type Output = Vec<u8>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Vec<u8>> {
            if env.now() >= self.until {
                return Poll::Ready(std::mem::take(&mut self.from_echo));
            }
            while let Ok(Some(packet)) = env.recv(self.read) {
                let (from, bytes) = payload(&packet);
                if from == ECHO_PORT {
                    self.from_echo.extend_from_slice(bytes);
                }
                if let Some(flow) = flow_of(&packet, &self.machines)
                    && let Some(post) = env.state().network().connection(&flow)
                {
                    let _ = env.send(post, packet);
                }
            }
            env.wake_at(self.until).expect("the end is later than now");
            Poll::Pending
        }
    }

    /// How many of its flows the network's connection table holds.
    struct Held([Flow; 2]);

    impl<S: Network, P> Step<S, P> for Held {
        type Output = usize;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<usize> {
            let network = env.state().network();
            Poll::Ready(
                self.0
                    .iter()
                    .filter(|f| network.connection(f).is_some())
                    .count(),
            )
        }
    }

    #[test]
    fn two_connection_procs_in_a_run_hold_a_conversation_and_give_their_flows_back() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(3), |fcx| async move {
            let sequences = Sequences::new(&mut Stream::new(Seed::from_u64(7)));
            let client = SocketAddr::new(CLIENT, Pair::ECHO.client_port);
            let server = SocketAddr::new(SERVER, ECHO_PORT);
            let (c, s) = established::<Answered>(&sequences, client, server, fcx.now());
            let [client_machine, server_machine] = fcx.run(Machines).await;
            let (read, to_net) = fcx.run(Inbox).await;
            let stack = |role| -> fictionet::RunBoxed { fictionet::RunBoxed::new(Peer::new(role)) };
            for (side, ends, machine, role) in [
                (c, (client, server), client_machine, Role::Talk),
                (s, (server, client), server_machine, Role::Echo),
            ] {
                let parts = parts(side, ends, machine, to_net, &sequences, stack(role));
                fcx.run(Start::<_, _, fictionet::RunWake>(
                    Some(parts),
                    std::marker::PhantomData,
                ))
                .await
                .expect("the flow is free");
            }
            let machines = [(CLIENT, client_machine), (SERVER, server_machine)];
            let from_echo = fcx
                .run(Carry {
                    read,
                    machines,
                    until: fcx.now() + Duration::from_secs(600),
                    from_echo: Vec::new(),
                })
                .await;
            assert_eq!(from_echo, SAID.concat());
            let flows = [
                flow(client_machine, client, server),
                flow(server_machine, server, client),
            ];
            assert_eq!(fcx.run(Held(flows)).await, 0);
            Ok(())
        }))
        .unwrap();
    }

    /// What a [`Poked`] stack shares with a task: the bytes the task has
    /// it write, and the waker it got from its environment.
    #[derive(Default)]
    struct Poke {
        write: Vec<u8>,
        waker: Option<std::task::Waker>,
    }

    /// A stack that writes only what a task outside the proc hands it, as
    /// a stack whose other side is async code does, and keeps its waker.
    struct Poked(std::sync::Arc<std::sync::Mutex<Poke>>);

    impl Audit for Poked {
        fn audit(&self, _: &mut fictionet_buf::Held) {}
    }

    impl Layer for Poked {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            _: StreamEvent,
        ) -> Result<fictionet::stdlib::layer::Admit<StreamEvent>, Infallible> {
            Ok(fictionet::stdlib::layer::Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut LayerEnv<'_, Infallible>,
            command: Infallible,
        ) -> Result<fictionet::stdlib::layer::Admit<Infallible>, Infallible> {
            match command {}
        }

        fn advance(&mut self, env: &mut LayerEnv<'_, Infallible>) -> Result<bool, Infallible> {
            let mut poke = self.0.lock().unwrap();
            poke.waker.get_or_insert_with(|| env.waker());
            Ok(false)
        }

        fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<StreamCommand> {
            let bytes = std::mem::take(&mut self.0.lock().unwrap().write);
            (!bytes.is_empty()).then(|| StreamCommand::Write(Chunk::unpaid(bytes)))
        }

        fn take_event(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<Infallible> {
            None
        }

        fn is_terminal(&self) -> bool {
            false
        }
    }

    /// A task outside a run's connection proc hands its stack bytes and
    /// wakes the waker the stack got. The wake alone steps the proc: the
    /// connection is idle, with no timer due for far longer than the bytes
    /// take to go out, be echoed and come back.
    #[test]
    fn a_layers_waker_steps_its_connection_proc_in_a_run() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(4), |fcx| async move {
            let sequences = Sequences::new(&mut Stream::new(Seed::from_u64(8)));
            let client = SocketAddr::new(CLIENT, Pair::ECHO.client_port);
            let server = SocketAddr::new(SERVER, ECHO_PORT);
            let (c, s) = established::<Answered>(&sequences, client, server, fcx.now());
            let [client_machine, server_machine] = fcx.run(Machines).await;
            let (read, to_net) = fcx.run(Inbox).await;
            let poke = std::sync::Arc::new(std::sync::Mutex::new(Poke::default()));
            let stacks: [fictionet::RunBoxed; 2] = [
                fictionet::RunBoxed::new(Poked(poke.clone())),
                fictionet::RunBoxed::new(Peer::new(Role::Echo)),
            ];
            for ((side, ends, machine), stack) in [
                (c, (client, server), client_machine),
                (s, (server, client), server_machine),
            ]
            .into_iter()
            .zip(stacks)
            {
                let parts = parts(side, ends, machine, to_net, &sequences, stack);
                fcx.run(Start::<_, _, fictionet::RunWake>(
                    Some(parts),
                    std::marker::PhantomData,
                ))
                .await
                .expect("the flow is free");
            }
            fcx.sleep(Duration::from_millis(1)).await?;
            let waker = {
                let mut poke = poke.lock().unwrap();
                poke.write = b"poke".to_vec();
                poke.waker.clone().expect("the stack kept its waker")
            };
            waker.wake();
            let machines = [(CLIENT, client_machine), (SERVER, server_machine)];
            let from_echo = fcx
                .run(Carry {
                    read,
                    machines,
                    until: fcx.now() + Duration::from_millis(5),
                    from_echo: Vec::new(),
                })
                .await;
            assert_eq!(from_echo, b"poke");
            Ok(())
        }))
        .unwrap();
    }
}
