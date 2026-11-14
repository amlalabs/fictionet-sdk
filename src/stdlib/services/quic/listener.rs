use super::*;
use crate::stdlib::layer::{
    Budgets, Chain, Charge, ChargedVec, Credited, Driver, LayerWork, Lower, Side, Top, Waiter,
    WakeTarget, Works,
};
use crate::stdlib::network::{ConnInfo, ConnectionWake, DatagramSocket, Transport};
use crate::sync::Mutex;
use crate::world::{BudgetId, Env as WorldEnv, ProcId, Step, TURN};
use fictionet_buf::Audit;
use std::convert::Infallible;
use std::task::Poll;

/// One connection a [`Listener`] accepted, as its child opens.
#[derive(Audit, Clone, Debug)]
pub struct Accepted {
    /// Its addresses, and the name and protocol TLS settled.
    #[audit(skip)]
    pub info: ConnInfo,
    /// What the connection holds is charged to: its stream slots, the
    /// datagrams routed to it after the first, reassembly, sends, and the
    /// application above it.
    pub budget: Budget,
}

/// Makes an admitted connection's TLS run state from the run's entropy
/// and the world's instant when the listener admits the connection.
pub type MakeRunState =
    Arc<dyn Fn(&mut fictionet::Stream, Instant) -> rustls::RunState + Send + Sync>;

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

/// Places each accepted connection in its own proc and budget node.
/// A world chooses its proc enum here; an async run also retains the job
/// region in which the listener was opened.
pub trait QuicWorld<P, A: Layer<Lower = Quic, Upper = Top>, W>: Sized {
    /// Spawns the complete connection under its admitted budget node.
    fn open_quic(
        env: &mut WorldEnv<'_, Self, P>,
        node: BudgetId,
        connection: ConnectionProc<A, W>,
    ) -> ProcId;
}

/// Configuration for one QUIC endpoint. Serving it creates an endpoint
/// proc and a separate proc for each accepted connection and application.
pub struct Listener {
    scopes: ScopeSource,
    budgets: Budgets,
    config: ListenerConfig,
    local: Option<SocketAddr>,
}

impl Listener {
    /// Configures an endpoint before its routing storage is admitted.
    pub fn new(
        scopes: &ScopeSource,
        budgets: &Budgets,
        config: ListenerConfig,
        local: Option<SocketAddr>,
    ) -> Self {
        Self {
            scopes: scopes.clone(),
            budgets: budgets.clone(),
            config,
            local,
        }
    }

    /// Runs this endpoint over `socket`. Applications are made only after
    /// TLS completes, with the negotiated connection metadata.
    pub fn serve<D, A, W>(
        self,
        socket: D,
        entropy: fictionet::Stream,
        budget: Budget,
        make: impl Fn(Accepted) -> A + Send + Sync + 'static,
    ) -> Listening<D, A, W>
    where
        A: Layer<Lower = Quic, Upper = Top>,
        W: Default,
    {
        Listening {
            listener: self,
            socket,
            entropy,
            budget,
            make: Arc::new(make),
            endpoint: None,
            sessions: None,
            released: None,
            wire: None,
            next_send: 0,
            wake: W::default(),
            waiter: None,
        }
    }
}

/// One endpoint's routing proc. It owns no connection engine or application.
pub struct Listening<D, A: Layer<Lower = Quic, Upper = Top>, W = ()> {
    listener: Listener,
    socket: D,
    entropy: fictionet::Stream,
    budget: Budget,
    make: Arc<dyn Fn(Accepted) -> A + Send + Sync>,
    endpoint: Option<Endpoint>,
    sessions: Option<ChargedVec<Session>>,
    released: Option<ChargedVec<Share>>,
    wire: Option<ChargedBytes>,
    next_send: usize,
    wake: W,
    waiter: Option<Waiter>,
}

#[derive(Audit)]
struct Session {
    #[audit(skip)]
    handle: ConnectionHandle,
    #[audit(skip)]
    proc: ProcId,
    route: Arc<Mutex<Route>>,
    share: Share,
}
#[derive(Audit)]
struct Share {
    budget: Budget,
    _paid: Charge,
}
impl Share {
    fn freed(&self) -> bool {
        self.budget.used() == 0
    }
}

/// Inline, bounded delivery in each direction. The endpoint waits for a
/// connection to consume its input before reading the next datagram.
struct Route {
    input: Option<quinn_proto::ConnectionEvent>,
    feedback: Option<quinn_proto::EndpointEvent>,
    output: Option<Datagram<SocketAddr>>,
    completed: bool,
    done: bool,
    routing: bool,
    _paid: Charge,
}

impl<D, A: Layer<Lower = Quic, Upper = Top>, W> Listening<D, A, W> {
    /// The connection procs this endpoint still owns, including draining
    /// connections whose final datagram has not been handed off.
    pub fn connections(&self) -> impl Iterator<Item = ProcId> + '_ {
        self.sessions
            .iter()
            .flat_map(|sessions| sessions.iter().map(|session| session.proc))
    }
    fn init(&mut self) -> bool {
        if self.endpoint.is_some() {
            return true;
        }
        let count = self.listener.config.connections;
        let Some(sessions) = ChargedVec::with_places(&self.budget, count, count) else {
            return false;
        };
        let Some(released) = ChargedVec::with_places(&self.budget, count, count) else {
            return false;
        };
        let mut seed = [0; 32];
        self.entropy
            .child(fictionet::Label::Named("quic endpoint"))
            .fill(&mut seed);
        let mut endpoint = Endpoint::new(
            self.listener.config.endpoint.clone(),
            Some(self.listener.config.server.clone()),
            false,
            Some(seed),
        );
        if !endpoint.reserve(count, &self.budget) {
            return false;
        }
        self.endpoint = Some(endpoint);
        self.sessions = Some(sessions);
        self.released = Some(released);
        true
    }

    fn stop<S, P>(&mut self, env: &mut WorldEnv<'_, S, P>) {
        if let Some(sessions) = &mut self.sessions {
            for session in sessions.drain(..) {
                env.cancel(session.proc);
            }
        }
    }

    fn collect<S, P>(&mut self, env: &mut WorldEnv<'_, S, P>) -> bool {
        let sessions = self.sessions.as_mut().unwrap();
        let released = self.released.as_mut().unwrap();
        released.retain(|share| !share.freed());
        let mut moved = false;
        for session in sessions.iter_mut() {
            let mut route = session.route.lock();
            if route
                .feedback
                .as_ref()
                .is_some_and(|event| event.is_drained())
            {
                route.input = None;
            }
            if route.input.is_none() {
                if let Some(event) = route.feedback.take() {
                    route.routing &= !event.is_drained();
                    route.input = self
                        .endpoint
                        .as_mut()
                        .unwrap()
                        .handle_event(session.handle, event);
                    env.ring(session.proc);
                    moved = true;
                }
            }
            if route.done && route.routing {
                self.endpoint
                    .as_mut()
                    .unwrap()
                    .handle_event(session.handle, quinn_proto::EndpointEvent::drained());
                route.routing = false;
                moved = true;
            }
        }
        let mut index = 0;
        while index < sessions.len() {
            if sessions[index].route.lock().done {
                let session = sessions.remove(index).unwrap();
                drop(session.route);
                if !session.share.freed() {
                    released
                        .push(session.share)
                        .unwrap_or_else(|_| unreachable!("one release place per connection"));
                }
                moved = true;
            } else {
                index += 1;
            }
        }
        moved
    }

    fn accept<S, P>(
        &mut self,
        env: &mut WorldEnv<'_, S, P>,
        incoming: quinn_proto::Incoming,
        response: &mut ChargedBytes,
    ) -> Option<quinn_proto::Transmit>
    where
        S: QuicWorld<P, A, W>,
        W: Default,
    {
        let now = EngineInstant::from_duration(env.now().since_start());
        let config = &self.listener.config;
        let endpoint = self.endpoint.as_mut().unwrap();
        if config.validation == AddressValidation::Retry
            && !incoming.remote_address_validated()
            && incoming.may_retry()
        {
            return response
                .fill(|buf| Ok::<_, ()>(endpoint.retry(incoming, buf)))
                .unwrap()
                .map_err(|refused| endpoint.ignore(refused.into_incoming()))
                .ok();
        }
        let admission = (|| {
            if self.sessions.as_ref().unwrap().len() + self.released.as_ref().unwrap().len()
                >= config.connections
            {
                return None;
            }
            let paid = self.budget.charge(config.connection_budget)?;
            let budget = self.listener.budgets.budget(config.connection_budget);
            let channels = Slots::with_budget(&self.listener.scopes, config.streams, &budget)?;
            let route_paid =
                budget.charge(std::mem::size_of::<Route>() + 2 * std::mem::size_of::<usize>())?;
            Some((
                Share {
                    budget,
                    _paid: paid,
                },
                channels,
                route_paid,
            ))
        })();
        let Some((share, channels, route_paid)) = admission else {
            return Some(
                response
                    .fill(|buf| Ok::<_, ()>(endpoint.refuse(incoming, buf)))
                    .unwrap(),
            );
        };
        let mut entropy = self
            .entropy
            .child(fictionet::Label::Quic(incoming.orig_dst_cid()));
        let mut layer = QuicLayer::with_channels(
            None,
            channels,
            config.cancel,
            (config.run_state)(&mut entropy, env.now()),
        );
        layer.clock.tick(&mut layer.tls, env.now());
        match response
            .fill(|buf| {
                Ok::<_, ()>(endpoint.accept(
                    incoming,
                    now,
                    buf,
                    None,
                    Some(&share.budget),
                    &mut layer.tls,
                ))
            })
            .unwrap()
        {
            Err(error) => error.response,
            Ok((handle, connection)) => {
                layer.connection = Some((handle, connection));
                let route = Arc::new(Mutex::new(Route {
                    input: None,
                    feedback: None,
                    output: None,
                    completed: false,
                    done: false,
                    routing: true,
                    _paid: route_paid,
                }));
                let connection = ConnectionProc {
                    driver: Driver::new(
                        Chain::new(layer, Deferred(None, false)),
                        entropy,
                        share.budget.clone(),
                        env.now(),
                    ),
                    works: Works::new(),
                    wake: W::default(),
                    route: route.clone(),
                    listener: env.id(),
                    local: self.listener.local,
                    make: self.make.clone(),
                    ended: false,
                };
                let node = env.child_budget(config.connection_budget);
                let proc = S::open_quic(env, node, connection);
                self.sessions
                    .as_mut()
                    .unwrap()
                    .push(Session {
                        handle,
                        proc,
                        route,
                        share,
                    })
                    .unwrap_or_else(|_| unreachable!("connection slot admitted"));
                None
            }
        }
    }
}

impl<S, P, D, A, W> Step<S, P> for Listening<D, A, W>
where
    S: QuicWorld<P, A, W>,
    D: DatagramSocket<S, P>,
    A: Layer<Lower = Quic, Upper = Top>,
    W: Default + ConnectionWake<S, P>,
{
    type Output = crate::Result;
    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Self::Output> {
        self.wake.arm(env);
        if self.waiter.is_none() {
            self.waiter = self
                .wake
                .stack()
                .map(|stack| Waiter::new(WakeTarget::Stack(stack.clone())));
        }
        let refusals = self.budget.refusals();
        if !self.init() {
            if let Some(waiter) = &self.waiter {
                self.budget.wake_when_freed(waiter, refusals);
            }
            return Poll::Pending;
        }
        for _ in 0..TURN {
            let mut moved = self.collect(env);
            let sessions = self.sessions.as_mut().unwrap();
            let count = sessions.len();
            for _ in 0..count {
                self.next_send = (self.next_send + 1) % count;
                let session = &sessions[self.next_send];
                let mut route = session.route.lock();
                if let Some(datagram) = route.output.take() {
                    let tracked = datagram.wants_completion();
                    self.socket
                        .send_to(env, datagram.payload(), *datagram.meta());
                    route.completed |= tracked;
                    env.ring(session.proc);
                    moved = true;
                }
            }
            if sessions
                .iter()
                .any(|session| session.route.lock().input.is_some())
            {
                return Poll::Pending;
            }
            match self.socket.poll_recv(env) {
                Poll::Ready(Ok((bytes, peer))) => {
                    moved = true;
                    if bytes.len() as u64 > self.listener.config.endpoint.get_max_udp_payload_size()
                    {
                        continue;
                    }
                    let Some(mut response) = self
                        .wire
                        .take()
                        .or_else(|| ChargedBytes::with_capacity(&self.budget, WIRE))
                    else {
                        continue;
                    };
                    response.clear();
                    let Some(input) = quinn_proto::PacketBuffer::copy_from(&self.budget, &bytes)
                    else {
                        self.wire = Some(response);
                        continue;
                    };
                    let event = response
                        .fill(|buf| {
                            Ok::<_, ()>(self.endpoint.as_mut().unwrap().handle_buffer(
                                EngineInstant::from_duration(env.now().since_start()),
                                peer,
                                None,
                                None,
                                input,
                                buf,
                            ))
                        })
                        .unwrap();
                    let transmit = match event {
                        Some(quinn_proto::DatagramEvent::ConnectionEvent(handle, event)) => {
                            if let Some(session) =
                                self.sessions.as_ref().unwrap().iter().find(|session| {
                                    session.handle == handle && session.route.lock().routing
                                })
                            {
                                let mut route = session.route.lock();
                                debug_assert!(route.input.is_none());
                                route.input = Some(event);
                                env.ring(session.proc);
                            }
                            None
                        }
                        Some(quinn_proto::DatagramEvent::NewConnection(incoming)) => {
                            self.accept(env, incoming, &mut response)
                        }
                        Some(quinn_proto::DatagramEvent::Response(transmit)) => Some(transmit),
                        None => None,
                    };
                    if let Some(transmit) = transmit {
                        self.socket.send_to(env, &response, transmit.destination);
                    }
                    self.wire = Some(response);
                }
                Poll::Ready(Err(crate::RecvError::Cancelled)) => {
                    self.stop(env);
                    return Poll::Ready(Err(crate::Cancelled.into()));
                }
                Poll::Ready(Err(crate::RecvError::Closed)) => {
                    self.stop(env);
                    return Poll::Ready(Ok(()));
                }
                Poll::Pending => {}
            }
            if !moved {
                return Poll::Pending;
            }
        }
        env.again();
        Poll::Pending
    }
    fn cancel(mut self, env: &mut WorldEnv<'_, S, P>) {
        self.stop(env);
    }
}

#[derive(Audit)]
struct Deferred<A>(Option<A>, bool);
impl<A: Layer<Lower = Quic, Upper = Top>> Layer for Deferred<A> {
    type Lower = Quic;
    type Upper = Top;
    type Report = A::Report;
    type Timer = A::Timer;
    type Work = A::Work;
    type Done = A::Done;
    type Error = A::Error;
    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: Up,
    ) -> Result<Admit<Up>, Self::Error> {
        if self.1 {
            return Ok(Admit::Taken);
        }
        match &mut self.0 {
            Some(app) => app.on_event(env, event),
            None => Ok(Admit::Blocked(event)),
        }
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Self::Report, Self::Timer>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Self::Error> {
        match command {}
    }
    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        match &mut self.0 {
            Some(app) => app.advance(env),
            None => Ok(false),
        }
    }
    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        if let Some(app) = &mut self.0 { app.cancel(env); }
    }
    fn take_command(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Command> {
        self.0.as_mut()?.take_command(env)
    }
    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        self.0.as_mut()?.take_work(_env)
    }
    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        self.0
            .as_mut()
            .expect("only an admitted application makes work")
            .on_done(env, done)
    }
    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        self.0
            .as_mut()
            .expect("only an admitted application arms a timer")
            .on_timer(env, timer)
    }
    fn is_terminal(&self) -> bool {
        self.1 || self.0.as_ref().is_some_and(Layer::is_terminal)
    }
}

impl Audit for Route {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        if self.input.is_some() {
            held.unseen::<quinn_proto::ConnectionEvent>();
        }
        if self.feedback.is_some() {
            held.unseen::<quinn_proto::EndpointEvent>();
        }
        self.output.audit(held);
    }
}

impl<D, A: Layer<Lower = Quic, Upper = Top>, W> Audit for Listening<D, A, W> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.sessions.audit(held);
        self.released.audit(held);
        self.wire.audit(held);
        if self.endpoint.is_some() {
            held.unseen::<Endpoint>();
        }
        held.unseen::<D>();
        held.unseen::<W>();
        held.unseen::<dyn Fn(Accepted) -> A + Send + Sync>();
    }
}

/// One accepted connection and its complete application stack, with its
/// own timers, work and budget node. Endpoint feedback crosses one inline
/// slot and is processed only by the listener's proc.
pub struct ConnectionProc<A: Layer<Lower = Quic, Upper = Top>, W = ()> {
    driver: Driver<Chain<QuicLayer, Deferred<A>>>,
    works: Works<<Chain<QuicLayer, Deferred<A>> as Layer>::Work>,
    wake: W,
    route: Arc<Mutex<Route>>,
    listener: ProcId,
    local: Option<SocketAddr>,
    make: Arc<dyn Fn(Accepted) -> A + Send + Sync>,
    ended: bool,
}

impl<A: Layer<Lower = Quic, Upper = Top>, W> Audit for ConnectionProc<A, W>
where
    Driver<Chain<QuicLayer, Deferred<A>>>: Audit,
    <Chain<QuicLayer, Deferred<A>> as Layer>::Work: Audit,
{
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.driver.audit(held);
        self.works.audit(held);
        if held.first(Arc::as_ptr(&self.route)) {
            self.route.lock().audit(held);
        }
        held.unseen::<W>();
        held.unseen::<dyn Fn(Accepted) -> A + Send + Sync>();
    }
}

impl<A: Layer<Lower = Quic, Upper = Top>, W> ConnectionProc<A, W> {
    /// The version negotiated by this connection, once it is known.
    pub fn version(&self) -> Option<u32> {
        self.driver.layer().lower().version()
    }
    fn finish<S, P>(&mut self, env: &mut WorldEnv<'_, S, P>)
    where
        W: ConnectionWake<S, P>,
        <Chain<QuicLayer, Deferred<A>> as Layer>::Work: LayerWork<S, P>,
    {
        self.works.cancel(env);
        self.wake.forget(env);
        self.route.lock().done = true;
        env.ring(self.listener);
    }

    fn drive<S, P>(&mut self, env: &mut WorldEnv<'_, S, P>) -> Result<bool, ()>
    where
        W: ConnectionWake<S, P>,
        <Chain<QuicLayer, Deferred<A>> as Layer>::Work:
            LayerWork<S, P, Output = <Chain<QuicLayer, Deferred<A>> as Layer>::Done>,
    {
        let mut moved = false;
        let (input, completed) = {
            let mut route = self.route.lock();
            (route.input.take(), std::mem::take(&mut route.completed))
        };
        if let Some(event) = input {
            let now = EngineInstant::from_duration(env.now().since_start());
            self.driver
                .with_layer(env.room(), |chain, layer_env| {
                    layer_env.scoped(chain.lower_mut(), Side::Lower, Lower, |layer, env| {
                        layer.connection_event(env, now, event)
                    });
                });
            env.ring(self.listener);
            moved = true;
        }
        if completed {
            let admitted = self
                .driver
                .deliver(env.room(), DatagramEvent::Sent(1))
                .map_err(|_| ())?;
            if !matches!(admitted, Admit::Taken) {
                return Err(());
            }
            moved = true;
        }
        if !self.driver.layer().upper().1
            && (self.driver.layer().lower().ending || self.driver.layer().upper().is_terminal())
        {
            self.works.cancel(env);
            self.driver.with_layer(env.room(), |chain, env| {
                env.scoped(chain.upper_mut(), Side::Upper, crate::stdlib::layer::Upper, |upper, env| upper.cancel(env));
                chain.upper_mut().0 = None;
                chain.upper_mut().1 = true;
                chain.retain_events(|_| false);
            });
            self.driver
                .with_layer(env.room(), |chain, layer_env| {
                    layer_env.scoped(chain.lower_mut(), Side::Lower, Lower, |layer, env| {
                        if !layer.ending {
                            let code = (layer.cancel)(Closing::Done);
                            let _ = layer
                                .on_command(env, MuxCommand::control(ControlCommand::Close(code)));
                        }
                    });
                });
            moved = true;
        }
        moved |= self.driver.run(env.room()).map_err(|_| ())?;
        if self.driver.layer().upper().0.is_none()
            && self.driver.layer().lower().connected
            && !self.driver.layer().lower().ending
        {
            let connection = &self.driver.layer().lower().connection.as_ref().unwrap().1;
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
            let app = (self.make)(Accepted {
                info,
                budget: self.driver.budget().clone(),
            });
            self.driver.with_layer(env.room(), |chain, _| chain.upper_mut().0 = Some(app));
            moved = true;
        }
        let driver = &mut self.driver;
        moved |= self.works.take(env, |env| driver.take_work(env.room()));
        moved |= self
            .works
            .step(env, |env, done| driver.complete(env.room(), done))
            .map_err(|_| ())?;
        let mut route = self.route.lock();
        let feedback = self.driver.with_layer(env.room(), |chain, _| {
            let connection = &mut chain.lower_mut().connection.as_mut().unwrap().1;
            if route.routing && connection.is_drained() {
                if !route.feedback.as_ref().is_some_and(|event| event.is_drained()) {
                    return Some(quinn_proto::EndpointEvent::drained());
                }
            } else if route.routing && route.feedback.is_none() {
                return connection.poll_endpoint_events();
            }
            None
        });
        if let Some(event) = feedback {
            route.feedback = Some(event);
            env.ring(self.listener);
            moved = true;
        }
        if route.output.is_none() && !route.completed {
            let (command, changed) = self.driver.with_layer(env.room(), |chain, env| {
                let command = chain.take_command(env);
                (command, env.take_moved())
            });
            moved |= changed;
            match command {
                Some(DatagramCommand::Send(datagram)) => {
                    route.output = Some(datagram);
                    env.ring(self.listener);
                    moved = true;
                }
                Some(DatagramCommand::End) => {
                    let admitted = self
                        .driver
                        .deliver(env.room(), DatagramEvent::Ended)
                        .map_err(|_| ())?;
                    if !matches!(admitted, Admit::Taken) {
                        return Err(());
                    }
                    self.ended = true;
                    moved = true;
                }
                None => {}
            }
        }
        Ok(moved)
    }
}

impl<S, P, A, W> Step<S, P> for ConnectionProc<A, W>
where
    A: Layer<Lower = Quic, Upper = Top>,
    W: ConnectionWake<S, P>,
    <Chain<QuicLayer, Deferred<A>> as Layer>::Work:
        LayerWork<S, P, Output = <Chain<QuicLayer, Deferred<A>> as Layer>::Done>,
{
    type Output = ();
    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        self.wake.arm(env);
        if let Some(stack) = self.wake.stack() {
            self.driver
                .set_waker(&std::task::Waker::from(stack.clone()));
        }
        self.driver.set_now(env.now());
        let refusals = self.driver.refusals();
        for _ in 0..TURN {
            match self.drive(env) {
                Err(()) => {
                    self.finish(env);
                    return Poll::Ready(());
                }
                Ok(moved) => {
                    if self.ended && self.driver.layer().lower().is_terminal() {
                        self.finish(env);
                        return Poll::Ready(());
                    }
                    if !moved {
                        self.driver.wake_when_freed(refusals);
                        if let Some(at) = self.driver.deadline() {
                            if at > env.now() {
                                let _ = env.wake_at(at);
                            }
                        }
                        return Poll::Pending;
                    }
                }
            }
        }
        env.again();
        Poll::Pending
    }
    fn cancel(mut self, env: &mut WorldEnv<'_, S, P>) {
        self.finish(env);
    }
}

// Nested QUIC traffic already has independent stream and datagram credit.
// The connection envelope consumes no additional credit. Each connection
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
