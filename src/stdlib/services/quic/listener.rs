use super::*;
use crate::stdlib::layer::{Budgets, Charge, ChargedVec, Child, CommandOf, Credited, EventOf, Top};
use crate::stdlib::network::{ConnInfo, Transport};
use fictionet_buf::Audit;

/// Connections accepted on one datagram carrier. Each child is a complete
/// QUIC mux, opened with its [`Accepted`] connection, suitable for
/// `Children` with an HTTP/3 application per connection.
pub type Connections = Mux<Quic, Top, Accepted>;
type ListenerEvent = EventOf<Connections>;
type ListenerCommand = CommandOf<Connections>;

/// One connection a [`Listener`] accepted, as its child opens.
#[derive(Audit, Clone, Debug)]
pub struct Accepted {
    /// Its addresses, and the name and protocol TLS settled.
    #[audit(skip)]
    pub info: ConnInfo,
    /// What the connection holds is charged to: its stream slots, the
    /// datagrams routed to it after the first, reassembly, sends, and the
    /// application above it, when `Children::budgets` hands it this one.
    pub budget: Budget,
}

/// Makes an admitted connection's TLS run state from the run's entropy
/// and the world's instant when the listener admits the connection.
pub type MakeRunState = Arc<dyn Fn(&dyn crate::Entropy, Instant) -> rustls::RunState + Send + Sync>;

/// Limits and configuration shared by connections on a listener.
#[derive(Clone)]
pub struct ListenerConfig {
    /// Makes each admitted connection's TLS run state: its randomness, its
    /// time, and the session store the listener's connections share.
    pub run_state: MakeRunState,
    /// Packet protection, connection identifiers and wire admission.
    pub endpoint: Arc<quinn_proto::EndpointConfig>,
    /// TLS and transport settings for new connections.
    pub server: Arc<quinn_proto::ServerConfig>,
    /// Maximum live connections, including handshakes, draining connections
    /// and closed ones whose storage is not yet all freed.
    pub connections: usize,
    /// Adapter stream slots per connection.
    pub streams: usize,
    /// Bytes each connection may hold ([`Accepted::budget`]). The listener's
    /// budget pays this much when it admits the connection, and gets it back
    /// once everything charged to the connection is freed.
    pub connection_budget: usize,
    /// Whether a client proves its address with a Retry before the listener
    /// keeps any state for it.
    pub validation: AddressValidation,
    /// Application error policy for generic child closure.
    pub cancel: fn(Closing) -> VarInt,
}

#[derive(Audit)]
struct Session {
    layer: QuicLayer,
    share: Share,
    announced: bool,
    opening: Option<Child>,
    closing: bool,
    routing: bool,
}

/// A session's timer, named by the session's id, generation included.
type SessionTimer = (ChildId, <QuicLayer as Layer>::Timer);

/// The listener's environment: its sessions' timers.
type ListenerEnv<'e> = Env<'e, (), SessionTimer>;

impl Session {
    /// Calls the connection's engine in the connection's own budget, with
    /// its timers named by `id`, its own.
    fn call<R>(
        &mut self,
        env: &mut ListenerEnv<'_>,
        id: ChildId,
        call: impl FnOnce(&mut QuicLayer, &mut Env<'_, ()>) -> R,
    ) -> R {
        let Self { layer, share, .. } = self;
        env.scoped_in(&share.budget, layer, |report| report, id, call)
    }
}

/// One connection's share of the listener's budget: the budget everything
/// the connection holds is charged to, and the listener's charge that
/// pays for it.
#[derive(Audit)]
struct Share {
    budget: Budget,
    _paid: Charge,
}

impl Share {
    /// Whether everything charged to the connection is freed.
    fn freed(&self) -> bool {
        self.budget.used() == 0
    }
}

/// One tracked UDP send, either from the endpoint or from a connection.
/// Keeping the owner until completion also prevents recycling its slot early.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Transmission<T> {
    Idle,
    Endpoint,
    Connection(T),
}

impl<T: Copy> Transmission<T> {
    fn complete(&mut self, count: u64) -> Result<Option<T>, Error> {
        if count == 0 {
            return Ok(None);
        }
        if count != 1 || matches!(self, Self::Idle) {
            return Err(Error::Completion);
        }
        Ok(match std::mem::replace(self, Self::Idle) {
            Self::Connection(id) => Some(id),
            _ => None,
        })
    }
}

/// A QUIC server listener over one `Datagrams<SocketAddr>` carrier.
///
/// Compose with `Children` to serve a fresh application on each connection,
/// and attach that stack with `Host::udp_stack` or the datagram socket runner.
/// Construction allocates no connection storage; the first step reserves it
/// through `Env`. `local`
/// supplies socket metadata that the datagram carrier itself does not carry.
///
/// The endpoint routes by connection ID, including rotated identifiers and
/// peer address changes. No early data is exposed. Metadata is captured
/// after the TLS handshake. This carrier has no ECN or local destination
/// data.
///
/// The listener's budget pays, on the first step, for the connection and
/// release slots and for the endpoint's routing tables sized for
/// [`connections`](ListenerConfig::connections), so they never grow. Each
/// admitted connection then gets a budget of its own,
/// [`connection_budget`](ListenerConfig::connection_budget) bytes carved
/// from the listener's and made by the listener's [`Budgets`]: its stream slots, the datagrams routed to it after
/// the first, its reassembly and send storage, and the application above
/// it are charged there, so a connection that fills its budget slows only
/// itself. Its first datagram stays on the listener's budget. A new
/// connection is refused with `CONNECTION_REFUSED` when the listener holds
/// [`connections`](ListenerConfig::connections) already, or when its budget
/// cannot pay for one more; existing connections go on. With
/// [`AddressValidation::Retry`] the first Initial from an address gets a
/// Retry, which keeps no state.
///
/// HTTP/3 uses the same handler factory on every accepted connection;
/// [`Responder::http3_listener`](crate::stdlib::web::httpd::Responder::http3_listener)
/// composes it, with each connection's application charged to the
/// connection's budget:
///
/// ```
/// use fictionet::stdlib::{
///     layer::{Budgets, Chain, Children, ScopeSource},
///     services::quic::{Accepted, Listener, ListenerConfig},
///     web::httpd::Responder,
/// };
/// # fn build(scopes: &ScopeSource, budgets: &Budgets, config: ListenerConfig,
/// #          local: Option<std::net::SocketAddr>,
/// #          responder: Responder) {
/// let listener = Listener::new(scopes, budgets, config.clone(), local);
/// let scopes = scopes.clone();
/// let applications = Children::new(config.connections, 0, move |_, accepted: Accepted, _| {
///     Some(responder.clone().conn(accepted.info).http3(&scopes))
/// })
/// .budgets(|_, accepted: &Accepted, _| accepted.budget.clone());
/// let stack = Chain::new(listener, applications);
/// # let _ = stack;
/// # }
/// ```
///
/// Build this stack in a `Host::udp_stack` factory, passing its socket's
/// `ConnInfo::local`. Configure the TLS server to negotiate `h3`.
pub struct Listener {
    scopes: ScopeSource,
    /// What makes each connection's budget.
    budgets: Budgets,
    config: ListenerConfig,
    local: Option<SocketAddr>,
    endpoint: Option<Endpoint>,
    sessions: Slots<Session>,
    /// The shares of retired connections whose storage the application
    /// above still holds, with a place for every connection, made with
    /// the endpoint.
    released: Option<ChargedVec<Share>>,
    initialized: bool,
    up: Option<ListenerEvent>,
    down: Option<Datagram<SocketAddr>>,
    wire: Option<ChargedBytes>,
    flight: Transmission<ChildId>,
    send_cursor: Option<ChildId>,
    event_cursor: Option<ChildId>,
    ended: bool,
}

/// The listener's own queues and sessions are visited. quinn-proto keeps
/// the endpoint's charges in state of its own, which the audit cannot
/// visit yet: it names it instead.
impl Audit for Listener {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        if self.endpoint.is_some() {
            held.unseen::<Endpoint>();
        }
        self.sessions.audit(held);
        self.released.audit(held);
        self.up.audit(held);
        self.down.audit(held);
        self.wire.audit(held);
    }
}

impl Listener {
    /// Make a listener for the supplied server configuration and socket,
    /// with each connection's budget made by `budgets`: in a world,
    /// [`Cx::budgets`](crate::Cx::budgets).
    pub fn new(
        scopes: &ScopeSource,
        budgets: &Budgets,
        config: ListenerConfig,
        local: Option<SocketAddr>,
    ) -> Self {
        Self {
            scopes: scopes.clone(),
            budgets: budgets.clone(),
            sessions: Slots::new(scopes, config.connections),
            released: None,
            config,
            local,
            endpoint: None,
            initialized: false,
            up: None,
            down: None,
            wire: None,
            flight: Transmission::Idle,
            send_cursor: None,
            event_cursor: None,
            ended: false,
        }
    }

    /// The most connections it holds at once.
    pub fn connections(&self) -> usize {
        self.config.connections
    }

    /// The QUIC version of each connection it holds whose handshake has
    /// settled it, in slot order.
    pub fn versions(&self) -> impl Iterator<Item = u32> + '_ {
        self.sessions
            .ids()
            .map(|id| &self.sessions.get(id).unwrap().layer)
            .filter(|layer| layer.connected)
            .filter_map(QuicLayer::version)
    }

    fn init(&mut self, env: &mut ListenerEnv<'_>) -> bool {
        if self.initialized {
            return true;
        }
        let connections = self.config.connections;
        let Some(sessions) = Slots::with_budget(&self.scopes, connections, env.budget()) else {
            return false;
        };
        let Some(released) = ChargedVec::with_places(env.budget(), connections, connections) else {
            return false;
        };
        let mut seed = [0; 32];
        env.entropy().fill_random(&mut seed);
        let mut endpoint = Endpoint::new(
            self.config.endpoint.clone(),
            Some(self.config.server.clone()),
            false,
            Some(seed),
        );
        if !endpoint.reserve(connections, env.budget()) {
            return false;
        }
        self.sessions = sessions;
        self.released = Some(released);
        self.endpoint = Some(endpoint);
        self.initialized = true;
        true
    }

    fn now(&self, env: &ListenerEnv<'_>) -> EngineInstant {
        EngineInstant::from_duration(env.now().since_start())
    }

    fn routed(&self, handle: ConnectionHandle) -> Option<ChildId> {
        self.sessions.ids().find(|id| {
            let session = self.sessions.get(*id).unwrap();
            session.routing && session.layer.connection.as_ref().unwrap().0 == handle
        })
    }

    fn after(&self, cursor: Option<ChildId>) -> Option<ChildId> {
        self.sessions
            .ids()
            .find(|id| cursor.is_none_or(|cursor| *id > cursor))
    }

    fn next(&self, cursor: Option<ChildId>) -> Option<ChildId> {
        self.sessions
            .ids()
            .find(|id| cursor.is_none_or(|cursor| *id > cursor))
            .or_else(|| self.sessions.ids().next())
    }

    /// Removes connection `id`, whose timers go with it.
    fn retire(&mut self, env: &mut ListenerEnv<'_>, id: ChildId) {
        let Session {
            layer,
            share,
            announced,
            ..
        } = self.sessions.remove(id).unwrap();
        env.disarm_where(|(session, _)| *session == id);
        // The session's end is taken in, and told above once it was
        // announced.
        env.took_input();
        if announced {
            self.up = Some(MuxEvent::Closed(id));
        }
        // The engine's storage goes now; what the application above holds
        // goes when it closes the child.
        drop(layer);
        if !share.freed() {
            self.released
                .as_mut()
                .expect("connections come after the endpoint")
                .push(share)
                .unwrap_or_else(|_| unreachable!("a place for every connection"));
        }
    }

    /// A share of the listener's budget and the stream slots for one more
    /// connection, or `None` when the listener has no room for it. Shares
    /// whose storage is all freed come back first.
    fn admit(&mut self, env: &ListenerEnv<'_>) -> Option<(Share, Slots<Channel>)> {
        let released = self.released.as_mut()?;
        released.retain(|share| !share.freed());
        if self.sessions.len() + released.len() >= self.config.connections {
            return None;
        }
        let paid = env.budget().charge(self.config.connection_budget)?;
        let budget = self.budgets.budget(self.config.connection_budget);
        let channels = Slots::with_budget(&self.scopes, self.config.streams, &budget)?;
        Some((
            Share {
                budget,
                _paid: paid,
            },
            channels,
        ))
    }
}

impl Layer for Listener {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Connections;
    type Report = ();
    /// Each connection's timers are its own, named by its id.
    type Timer = SessionTimer;
    type Work = ();
    type Done = ();
    type Error = Error;

    fn on_event(
        &mut self,
        env: &mut ListenerEnv<'_>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Error> {
        match event {
            DatagramEvent::Sent(count) => {
                if let Some(id) = self.flight.complete(count)? {
                    let session = self.sessions.get_mut(id).expect("send owner retained");
                    let _ = session.call(env, id, |layer, env| {
                        layer.on_event(env, DatagramEvent::Sent(1))
                    })?;
                }
            }
            DatagramEvent::Ended => {
                self.ended = true;
                self.down = None;
                self.wire = None;
                self.flight = Transmission::Idle;
                self.endpoint = None;
                // The socket is gone, and with it every connection's use
                // for time: the connections are only retired from here on.
                env.disarm_where(|_| true);
            }
            DatagramEvent::Datagram(datagram) => {
                if self.ended {
                    return Ok(Admit::Closed(DatagramEvent::Datagram(datagram)));
                }
                if datagram.payload().len() as u64 > self.config.endpoint.get_max_udp_payload_size()
                {
                    return Ok(Admit::Taken);
                }
                if self.down.is_some() || !self.init(env) {
                    return Ok(Admit::Blocked(DatagramEvent::Datagram(datagram)));
                }
                let Some(mut response) = self
                    .wire
                    .take()
                    .or_else(|| ChargedBytes::with_capacity(env.budget(), WIRE))
                else {
                    return Ok(Admit::Blocked(DatagramEvent::Datagram(datagram)));
                };
                response.clear();
                // The endpoint moves the copy to its connection's budget
                // once it reads whose it is.
                let Some(input) =
                    quinn_proto::PacketBuffer::copy_from(env.budget(), datagram.payload())
                else {
                    self.wire = Some(response);
                    // Unreliable input can be dropped before packet processing. Do not
                    // block the shared carrier on storage held by unread streams.
                    return Ok(Admit::Taken);
                };
                let now = self.now(env);
                let event = response
                    .fill(|buf| {
                        Ok::<_, ()>(self.endpoint.as_mut().unwrap().handle_buffer(
                            now,
                            *datagram.meta(),
                            None,
                            None,
                            input,
                            buf,
                        ))
                    })
                    .expect("endpoint response fits a UDP payload");
                let transmit = match event {
                    Some(quinn_proto::DatagramEvent::ConnectionEvent(handle, event)) => {
                        if let Some(id) = self.routed(handle) {
                            let session = self.sessions.get_mut(id).unwrap();
                            session.call(env, id, |layer, env| {
                                layer.connection_event(env, now, event)
                            });
                        }
                        None
                    }
                    Some(quinn_proto::DatagramEvent::NewConnection(incoming)) => {
                        if self.config.validation == AddressValidation::Retry
                            && !incoming.remote_address_validated()
                            && incoming.may_retry()
                        {
                            let endpoint = self.endpoint.as_mut().unwrap();
                            response
                                .fill(|buf| Ok::<_, ()>(endpoint.retry(incoming, buf)))
                                .expect("a Retry fits a UDP payload")
                                .map_err(|refused| endpoint.ignore(refused.into_incoming()))
                                .ok()
                        } else if let Some((share, channels)) = self.admit(env) {
                            let mut layer = QuicLayer::with_channels(
                                None,
                                channels,
                                self.config.cancel,
                                (self.config.run_state)(env.entropy(), env.now()),
                            );
                            layer.clock.tick(&mut layer.tls, env.now());
                            match response
                                .fill(|buf| {
                                    Ok::<_, ()>(self.endpoint.as_mut().unwrap().accept(
                                        incoming,
                                        now,
                                        buf,
                                        None,
                                        Some(&share.budget),
                                        &mut layer.tls,
                                    ))
                                })
                                .expect("accept response fits a UDP payload")
                            {
                                Ok(connection) => {
                                    layer.connection = Some(connection);
                                    let child = self
                                        .sessions
                                        .insert(Session {
                                            layer,
                                            share,
                                            announced: false,
                                            opening: None,
                                            closing: false,
                                            routing: true,
                                        })
                                        .unwrap_or_else(|_| {
                                            unreachable!("connection slot admitted")
                                        });
                                    let id = child.id();
                                    let session = self.sessions.get_mut(id).unwrap();
                                    session.opening = Some(child);
                                    session.call(env, id, |layer, env| layer.schedule(env, now));
                                    None
                                }
                                Err(error) => error.response,
                            }
                        } else {
                            let endpoint = self.endpoint.as_mut().unwrap();
                            Some(
                                response
                                    .fill(|buf| Ok::<_, ()>(endpoint.refuse(incoming, buf)))
                                    .expect("a refusal fits a UDP payload"),
                            )
                        }
                    }
                    Some(quinn_proto::DatagramEvent::Response(transmit)) => Some(transmit),
                    None => None,
                };
                if let Some(transmit) = transmit {
                    self.down = Some(
                        Datagram::new(response.into_chunk(), transmit.destination)
                            .with_completion(),
                    );
                } else {
                    self.wire = Some(response);
                }
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut ListenerEnv<'_>,
        command: ListenerCommand,
    ) -> Result<Admit<ListenerCommand>, Error> {
        if self.ended {
            return Ok(Admit::Closed(command));
        }
        match command.into_op() {
            MuxOp::Control(never) => match never {},
            MuxOp::Credit(..) | MuxOp::Window(..) => {}
            MuxOp::Child(id, command) => {
                let Some(session) = self.sessions.get_mut(id) else {
                    return Ok(Admit::Taken);
                };
                let admitted =
                    session.call(env, id, |layer, env| layer.on_command(env, command))?;
                return Ok(match admitted {
                    Admit::Taken => Admit::Taken,
                    Admit::Blocked(command) => {
                        Admit::Blocked(MuxCommand::from_op(MuxOp::Child(id, command)))
                    }
                    Admit::Closed(command) => {
                        Admit::Closed(MuxCommand::from_op(MuxOp::Child(id, command)))
                    }
                    Admit::Partial(_) => unreachable!("QUIC commands are atomic"),
                });
            }
            MuxOp::Close(id, why) => {
                if let Some(session) = self.sessions.get_mut(id) {
                    session.closing = true;
                    let close =
                        MuxCommand::control(ControlCommand::Close((self.config.cancel)(why)));
                    let _ = session.call(env, id, |layer, env| layer.on_command(env, close))?;
                }
            }
        }
        Ok(Admit::Taken)
    }

    fn advance(&mut self, env: &mut ListenerEnv<'_>) -> Result<bool, Error> {
        if self.ended {
            if self.up.is_none()
                && let Some(id) = self.after(None)
            {
                self.retire(env, id);
                return Ok(true);
            }
            return Ok(false);
        }
        if !self.init(env) {
            return Ok(false);
        }
        let mut moved = false;
        // Service every engine even while one application holds its event.
        // Slots bound this scan; no per-packet work queue is allocated.
        let mut cursor = None;
        while let Some(id) = self.after(cursor) {
            cursor = Some(id);
            let session = self.sessions.get_mut(id).unwrap();
            let (handle, connection) = session.layer.connection.as_mut().unwrap();
            if session.routing
                && let Some(event) = connection.poll_endpoint_events()
            {
                if event.is_drained() {
                    session.routing = false;
                }
                if let Some(event) = self.endpoint.as_mut().unwrap().handle_event(*handle, event) {
                    session.layer.deliver(event, env.now());
                }
                env.took_input();
                moved = true;
            }
            moved |= session.call(env, id, |layer, env| layer.advance(env))?;
            if session.closing || (!session.announced && session.layer.ending) {
                // What a closing session still had for above is dropped.
                if session.layer.take_event().is_some() {
                    env.took_input();
                    moved = true;
                }
            }
        }
        if self.up.is_none() {
            for _ in 0..self.sessions.len() {
                let id = self.next(self.event_cursor).unwrap();
                self.event_cursor = Some(id);
                let session = self.sessions.get_mut(id).unwrap();
                if !session.routing && session.layer.is_terminal() {
                    self.retire(env, id);
                    return Ok(true);
                }
                if !session.announced && session.layer.connected && !session.layer.ending {
                    let connection = &session.layer.connection.as_ref().unwrap().1;
                    let handshake = connection.crypto_session().handshake_data();
                    let info = ConnInfo {
                        local: self.local,
                        peer: Some(connection.remote_address()),
                        transport: Transport::Udp,
                        tls: true,
                        alpn: handshake
                            .as_ref()
                            .and_then(|h| h.protocol.as_deref())
                            .map(Arc::from),
                        sni: handshake
                            .as_ref()
                            .and_then(|h| h.server_name.as_deref())
                            .map(Arc::from),
                        ..ConnInfo::default()
                    };
                    session.announced = true;
                    self.up = Some(MuxEvent::Opened(
                        session.opening.take().expect("unannounced connection"),
                        Accepted {
                            info,
                            budget: session.share.budget.clone(),
                        },
                        0,
                    ));
                    env.made_output();
                    return Ok(true);
                }
                if session.announced
                    && !session.closing
                    && let Some(event) = session.layer.take_event()
                {
                    self.up = Some(MuxEvent::Child(id, event));
                    env.made_output();
                    return Ok(true);
                }
            }
        }
        Ok(moved)
    }

    fn take_command(&mut self, env: &mut ListenerEnv<'_>) -> Option<DatagramCommand<SocketAddr>> {
        if self.ended || !matches!(self.flight, Transmission::Idle) {
            return None;
        }
        if let Some(datagram) = self.down.take() {
            self.flight = Transmission::Endpoint;
            return Some(DatagramCommand::Send(datagram));
        }
        for _ in 0..self.sessions.len() {
            let id = self.next(self.send_cursor)?;
            self.send_cursor = Some(id);
            let session = self.sessions.get_mut(id).unwrap();
            match session.call(env, id, |layer, env| layer.take_command(env)) {
                Some(DatagramCommand::Send(datagram)) => {
                    self.flight = Transmission::Connection(id);
                    return Some(DatagramCommand::Send(datagram));
                }
                Some(DatagramCommand::End) => env.waker().wake_by_ref(),
                None => {}
            }
        }
        None
    }

    fn take_event(&mut self) -> Option<ListenerEvent> {
        self.up.take()
    }

    fn take_urgent(&mut self) -> Option<ListenerEvent> {
        if self.ended {
            return None;
        }
        for _ in 0..self.sessions.len() {
            let id = self.next(self.event_cursor)?;
            self.event_cursor = Some(id);
            let session = self.sessions.get_mut(id).unwrap();
            if session.announced
                && !session.closing
                && !matches!(&self.up, Some(MuxEvent::Opened(child, ..)) if child.id() == id)
                && let Some(event) = session.layer.take_urgent()
            {
                return Some(MuxEvent::Child(id, event));
            }
        }
        None
    }

    /// A connection's timer is due: the connection serves it. One retired
    /// since has no timers, and an ended listener serves none.
    fn on_timer(
        &mut self,
        env: &mut ListenerEnv<'_>,
        (id, timer): SessionTimer,
    ) -> Result<(), Error> {
        if self.ended {
            return Ok(());
        }
        let Some(session) = self.sessions.get_mut(id) else {
            return Ok(());
        };
        session.call(env, id, |layer, env| layer.on_timer(env, timer))
    }

    fn is_terminal(&self) -> bool {
        self.ended && self.sessions.is_empty() && self.up.is_none()
    }
}

// Nested QUIC traffic already has independent stream and datagram credit.
// The connection envelope consumes no additional credit. Children still
// bounds its event descriptors, and payload admission repays owned storage.
impl Credited for Up {
    fn credit(&self) -> u64 {
        0
    }
    fn reserve(&mut self, budget: &Budget) -> bool {
        match self {
            MuxEvent::Child(_, event) => event.reserve(budget),
            MuxEvent::Control(ControlEvent::Datagram(event)) => event.reserve(budget),
            _ => true,
        }
    }
}
impl Credited for Command {
    fn credit(&self) -> u64 {
        0
    }
    fn reserve(&mut self, budget: &Budget) -> bool {
        match self.op_mut() {
            MuxOp::Child(_, command) => command.reserve(budget),
            MuxOp::Control(ControlCommand::Datagram(command)) => command.reserve(budget),
            _ => true,
        }
    }
}

#[cfg(kani)]
#[path = "../../../../verification/quic/kani/listener.rs"]
mod proofs;

#[cfg(test)]
#[path = "listener_tests.rs"]
mod tests;
