use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::task::Poll;

use fictionet::run::fabric::{
    AcceptedConnection, AcceptedKind, MachineHandle, RunListener, WeakMachine,
};
use fictionet::stdlib::layer::{Audit, Held};
use fictionet::stdlib::network::TaskWaker;
use fictionet::stdlib::network::{Flow, Listen, Listeners, Port, Protocol, TakeAccepted};
use fictionet::stdlib::services::stack::Tunnel;
use fictionet::sync::Mutex;
use fictionet::world::{Env, LinkEnd, ProcId, Step};
use fictionet::{Cx, End, Error, RunBoxed};

use super::application::Deferred;
use super::connection::{Ready, WeakRecord};
use super::{Application, ConnError, ConnectionRecord, DynAnswer, Factory, Options, TcpConnection};

pub use super::super::endpoint::Prepared;

/// Starts a machine with default TCP settings on `inner`.
pub fn endpoint(fcx: &Cx, inner: impl Into<End>, addr: IpAddr) -> Endpoint {
    endpoint_with(fcx, inner, addr, Options::default())
}

/// Starts a machine with the selected TCP settings on `inner`.
pub fn endpoint_with(fcx: &Cx, inner: impl Into<End>, addr: IpAddr, options: Options) -> Endpoint {
    let (endpoint, prepared) = prepare_endpoint(fcx, inner, addr, options);
    prepared.start(fcx);
    endpoint
}

/// Stages a TCP machine and its wire until the returned preparation starts.
pub fn prepare_endpoint(
    fcx: &Cx,
    inner: impl Into<End>,
    addr: IpAddr,
    options: Options,
) -> (Endpoint, Prepared) {
    let machine = MachineHandle::new(fcx, addr);
    let endpoint = Endpoint::staged(fcx, machine.clone(), options, &Factory::default());
    (
        endpoint,
        Prepared {
            machine,
            inner: Some(inner.into()),
        },
    )
}

/// A staged machine's TCP ports. Each connection runs in its own proc.
#[derive(Clone)]
pub struct Endpoint {
    machine: MachineHandle,
    options: Options,
    factory: Factory,
    records: Arc<Mutex<Vec<WeakRecord>>>,
}

impl Audit for Endpoint {
    fn audit(&self, held: &mut Held) {
        held.unseen::<MachineHandle>();
        held.unseen::<Factory>();
        // The record index is weak; each connection audits its own record.
    }
}

/// The allocator's current owners, observed without driving a connection.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bindings {
    /// Literal listener reservations.
    pub listeners: Vec<u16>,
    /// Reserved outgoing endpoints and their peers.
    pub clients: Vec<(SocketAddr, SocketAddr)>,
    /// Each reserved port and its owner count.
    pub reservations: Vec<(u16, usize)>,
    /// The next ephemeral candidate.
    pub next_port: u16,
}

impl Endpoint {
    /// Current ownership and the next production allocator candidate.
    #[cfg(feature = "explore")]
    pub fn bindings(&self) -> Bindings {
        let (listeners, reservations, next_port) = self.machine.bindings(Protocol::Tcp);
        let mut clients: Vec<_> = self
            .records
            .lock()
            .iter()
            .filter_map(WeakRecord::upgrade)
            .filter_map(|record| record.client())
            .collect();
        clients.sort_unstable();
        Bindings {
            listeners,
            clients,
            reservations,
            next_port,
        }
    }
    /// Starts the allocator at a chosen point in its complete ephemeral range.
    #[cfg(feature = "explore")]
    pub fn ephemeral_from(&self, port: u16) {
        self.machine.ephemeral_from(port);
    }

    pub(crate) fn staged(
        _fcx: &Cx,
        machine: MachineHandle,
        options: Options,
        factory: &Factory,
    ) -> Self {
        machine.tcp_settings(options.settings);
        Self {
            machine,
            options,
            factory: factory.clone(),
            records: Arc::default(),
        }
    }
    /// The machine's address.
    pub fn addr(&self) -> IpAddr {
        self.machine.addr()
    }
    pub(crate) fn on_refused(&self, observe: Arc<dyn Fn(SocketAddr, SocketAddr) + Send + Sync>) {
        self.machine.on_refused(Protocol::Tcp, observe);
    }
    pub(crate) fn limit_isolated_peers(
        &self,
        isolated: impl Fn(IpAddr) -> bool + Send + Sync + 'static,
    ) {
        self.machine.isolated_peers(isolated);
    }
    /// Resets active connections whose peer address matches `which`.
    pub fn abort_peers(&self, which: impl Fn(IpAddr) -> bool) {
        let records = {
            let mut kept = self.records.lock();
            let records: Vec<_> = kept.iter().filter_map(WeakRecord::upgrade).collect();
            kept.retain(|record| record.upgrade().is_some_and(|record| !record.gone()));
            records
        };
        for record in records {
            if which(record.remote().ip()) {
                super::GoneWatch { record }.reset();
            }
        }
    }
    /// Reserves a literal listening port, including port zero.
    pub fn listen(&self, port: u16) -> Result<Listener, Error> {
        self.machine.reserve(Protocol::Tcp, Some(port))?;
        let state = Arc::new(Mutex::new(Listening {
            live: true,
            port: None,
            lease: None,
            owner: None,
            application: None,
            answer: None,
            backlog: self.options.backlog,
            asked: false,
            result: None,
        }));
        let ready: Ready = Arc::default();
        let closing = Arc::downgrade(&state);
        let closing_ready = ready.clone();
        self.machine.on_release(Protocol::Tcp, port, move || {
            if let Some(state) = closing.upgrade() {
                let retired = {
                    let mut state = state.lock();
                    state.live = false;
                    let result = state.result.replace(Err(ConnError::Closed));
                    (state.application.take(), state.answer.take(), result)
                };
                drop(retired);
            }
            let waker = closing_ready.lock().take();
            if let Some(waker) = waker {
                waker.wake();
            }
        });
        let pending = Arc::downgrade(&state);
        let weak_machine = self.machine.downgrade();
        let ready_make = ready.clone();
        let options = self.options;
        let factory = self.factory.clone();
        let records = self.records.clone();
        let declaration = ListenerDeclaration {
            state: pending.clone(),
            machine: weak_machine.clone(),
            number: port,
        };
        self.machine.submit(move |env, machine, _, _, _| {
            let _declaration = declaration;
            let Some(state) = pending.upgrade() else {
                return;
            };
            let mut held = state.lock();
            if !held.live {
                return;
            }
            let port = Port {
                machine,
                protocol: Protocol::Tcp,
                number: port,
            };
            let current = Arc::downgrade(&state);
            let make = Box::new(move |flow: &Flow| {
                let application = current.upgrade()?.lock().application.clone();
                let local = SocketAddr::new(flow.local, flow.port.number);
                let record = ConnectionRecord::new(
                    weak_machine.clone(),
                    Some(ready_make.clone()),
                    flow.remote,
                    None,
                );
                keep_record(&records, &record);
                if let Some(application) = &application {
                    Some((
                        RunBoxed::new(Deferred::new(
                            local,
                            flow.remote,
                            application.clone(),
                            record.clone(),
                        )),
                        Some(AcceptedConnection(AcceptedKind::Application(record))),
                    ))
                } else {
                    let (tunnel, stream) = Tunnel::bridge();
                    let connection = TcpConnection {
                        _machine: weak_machine.upgrade()?,
                        stream,
                        record,
                        local,
                        remote: flow.remote,
                        handshake: None,
                    };
                    Some((
                        RunBoxed::new(tunnel),
                        Some(AcceptedConnection(AcceptedKind::Tcp(connection))),
                    ))
                }
            });
            let listener = RunListener {
                make,
                factory,
                backlog: held.backlog,
                syn_backlog: held.backlog,
                settings: options.settings,
                wire: options.wire,
                room: options.buffer,
                answer: held.answer.take(),
            };
            let Poll::Ready(result) = Listen::new(port, listener).step(env) else {
                unreachable!("a listen completes immediately")
            };
            match result {
                Ok(lease) => {
                    held.port = Some(port);
                    held.lease = Some(lease);
                    held.owner = env
                        .state()
                        .listeners()
                        .get(&port)
                        .map(|entry| entry.lease());
                }
                Err(_) => {
                    held.result = Some(Err(ConnError::Closed));
                }
            }
        });
        Ok(Listener {
            machine: self.machine.clone(),
            number: port,
            state,
            ready,
        })
    }
    /// Starts an outgoing connection when the returned step is run.
    pub fn connect(&self, fcx: &Cx, to: SocketAddr) -> Connect {
        Connect {
            endpoint: self.clone(),
            fcx: fcx.clone(),
            to,
            pending: None,
        }
    }
}

struct ListenerDeclaration {
    state: std::sync::Weak<Mutex<Listening>>,
    machine: WeakMachine,
    number: u16,
}
impl Drop for ListenerDeclaration {
    fn drop(&mut self) {
        let unopened = self
            .state
            .upgrade()
            .is_some_and(|state| state.lock().owner.is_none());
        if unopened && let Some(machine) = self.machine.upgrade() {
            machine.release(Protocol::Tcp, self.number);
        }
    }
}

struct ConnectionDeclaration(ConnectionRecord);
impl Drop for ConnectionDeclaration {
    fn drop(&mut self) {
        if self.0.machine().is_none() && !self.0.gone() {
            self.0
                .changed(super::ConnectionChange::Failed(ConnError::Closed), None);
        }
    }
}

struct Listening {
    live: bool,
    port: Option<Port>,
    lease: Option<LinkEnd>,
    owner: Option<ProcId>,
    application: Option<Arc<Application>>,
    answer: Option<Box<DynAnswer>>,
    backlog: usize,
    asked: bool,
    result: Option<Result<TcpConnection, ConnError>>,
}

/// One reserved listener and its next accepted connection.
pub struct Listener {
    machine: MachineHandle,
    number: u16,
    state: Arc<Mutex<Listening>>,
    ready: Ready,
}

impl Audit for Listener {
    fn audit(&self, held: &mut Held) {
        held.unseen::<MachineHandle>();
        if held.first(Arc::as_ptr(&self.state)) {
            let state = self.state.lock();
            if let Some(Ok(connection)) = &state.result {
                connection.audit(held);
            }
            if state.answer.is_some() {
                held.unseen::<DynAnswer>();
            }
            if state.application.is_some() {
                held.unseen::<Application>();
            }
        }
        if self.ready.lock().is_some() {
            held.unseen::<std::task::Waker>();
        }
    }
}

impl Listener {
    pub(crate) fn attach(&mut self, application: Application) {
        self.state.lock().application = Some(Arc::new(application));
    }
    /// Sets the maximum number of connections waiting to be accepted.
    pub fn backlog(&mut self, connections: usize) {
        let connections = connections.clamp(1, super::MAX_BACKLOG);
        self.state.lock().backlog = connections;
        let state = Arc::downgrade(&self.state);
        self.machine.submit(move |env, _, _, _, _| {
            if let Some(state) = state.upgrade()
                && let Some(port) = state.lock().port
                && let Some(listener) = env.state().listening(&port)
            {
                listener.backlog = connections;
                listener.syn_backlog = connections;
            }
        });
    }
    /// Supplies the listener's handshake policy.
    pub fn answer(&mut self, answer: Box<DynAnswer>) {
        self.state.lock().answer = Some(answer);
        let state = Arc::downgrade(&self.state);
        self.machine.submit(move |env, _, _, _, _| {
            if let Some(state) = state.upgrade() {
                let mut state = state.lock();
                if let Some(port) = state.port
                    && let Some(listener) = env.state().listening(&port)
                {
                    if let Some(answer) = state.answer.take() {
                        listener.answer = Some(answer);
                    }
                }
            }
        });
    }
    /// Waits for the next completed incoming connection.
    pub fn accept(&mut self, fcx: &Cx) -> Accept<'_> {
        Accept {
            listener: self,
            fcx: fcx.clone(),
        }
    }
    /// Polls acceptance with the current proc's wakeup and cancellation state.
    pub fn poll_accept<S: TaskWaker<P>, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        fcx: &Cx,
    ) -> Poll<Result<TcpConnection, ConnError>> {
        if fcx.is_cancelled() {
            return Poll::Ready(Err(ConnError::Cancelled));
        }
        let waker = env.state().task_waker();
        *self.ready.lock() = Some(waker);
        let mut state = self.state.lock();
        if let Some(result) = state.result.take() {
            return Poll::Ready(result.map(TcpConnection::accepted));
        }
        if state.asked {
            return Poll::Pending;
        }
        state.asked = true;
        drop(state);
        let pending = Arc::downgrade(&self.state);
        let ready = self.ready.clone();
        self.machine.submit(move |env, _, _, _, _| {
            let Some(state) = pending.upgrade() else {
                return;
            };
            let mut state = state.lock();
            state.asked = false;
            if let Some(port) = state.port {
                match TakeAccepted::new(port).step(env) {
                    Poll::Ready(Some((
                        _,
                        Some(AcceptedConnection(AcceptedKind::Tcp(connection))),
                    ))) => state.result = Some(Ok(connection)),
                    Poll::Ready(None) => state.result = Some(Err(ConnError::Closed)),
                    _ => {}
                }
            }
            let completed = state.result.is_some();
            drop(state);
            let waker = if completed { ready.lock().take() } else { None };
            if let Some(waker) = waker {
                waker.wake();
            }
        });
        Poll::Pending
    }
}

impl Drop for Listener {
    fn drop(&mut self) {
        self.machine.release(Protocol::Tcp, self.number);
        let mut state = self.state.lock();
        state.live = false;
        let (port, lease, owner) = (state.port, state.lease.take(), state.owner);
        state.result = None;
        drop(state);
        if let Some(lease) = lease {
            self.machine.close_lease(lease);
        }
        self.machine.submit(move |env, _, _, _, _| {
            if let Some(port) = port
                && env
                    .state()
                    .listeners()
                    .get(&port)
                    .map(|entry| entry.lease())
                    == owner
            {
                env.state().listeners().remove(&port);
                if let Some(owner) = owner {
                    env.cancel(owner);
                }
            }
            if let Some(lease) = lease {
                env.close(lease);
            }
        });
    }
}

/// A step waiting for a listener's next accepted connection.
pub struct Accept<'a> {
    listener: &'a mut Listener,
    fcx: Cx,
}
impl<S: TaskWaker<P>, P> Step<S, P> for Accept<'_> {
    type Output = Result<TcpConnection, ConnError>;
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        self.listener.poll_accept(env, &self.fcx)
    }
}

/// A pending connection; cancelling or dropping it resets its transport.
pub struct Connect {
    endpoint: Endpoint,
    fcx: Cx,
    to: SocketAddr,
    pending: Option<TcpConnection>,
}

impl Audit for Connect {
    fn audit(&self, held: &mut Held) {
        self.endpoint.audit(held);
        self.pending.audit(held);
    }
}

impl<S: TaskWaker<P>, P> Step<S, P> for Connect {
    type Output = Result<TcpConnection, ConnError>;
    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        if self.fcx.is_cancelled() {
            return Poll::Ready(Err(ConnError::Cancelled));
        }
        if self.pending.is_none() {
            let port = match self.endpoint.machine.reserve(Protocol::Tcp, None) {
                Ok(port) => port,
                Err(_) => return Poll::Ready(Err(ConnError::Refused)),
            };
            let local = SocketAddr::new(self.endpoint.addr(), port);
            let (tunnel, stream) = Tunnel::bridge();
            let record =
                ConnectionRecord::new(self.endpoint.machine.downgrade(), None, self.to, Some(port));
            keep_record(&self.endpoint.records, &record);
            let closing = record.downgrade();
            self.endpoint
                .machine
                .on_release(Protocol::Tcp, port, move || {
                    if let Some(record) = closing.upgrade()
                        && !record.gone()
                    {
                        record.changed(super::ConnectionChange::Failed(ConnError::Closed), None);
                    }
                });
            self.pending = Some(TcpConnection {
                _machine: self.endpoint.machine.clone(),
                stream,
                record: record.clone(),
                local,
                remote: self.to,
                handshake: None,
            });
            let options = self.endpoint.options;
            let to = self.to;
            let factory = self.endpoint.factory.clone();
            let declaration = ConnectionDeclaration(record.clone());
            self.endpoint
                .machine
                .submit(move |env, machine, node, post, entropy| {
                    let _declaration = declaration;
                    if record.gone() {
                        return;
                    }
                    let flow = Flow {
                        port: Port {
                            machine,
                            protocol: Protocol::Tcp,
                            number: port,
                        },
                        local: local.ip(),
                        remote: to,
                    };
                    let child = entropy.child(fictionet::Label::Tcp {
                        local,
                        remote: to,
                        nth: 0,
                    });
                    match super::connect_in(
                        env,
                        node,
                        options.buffer,
                        flow,
                        post,
                        RunBoxed::new(tunnel),
                        fictionet::run::RunWake::default(),
                        options.settings,
                        options.wire,
                        child,
                        super::accept::timestamp_secret(entropy),
                        factory,
                    ) {
                        Ok(proc) => {
                            record.registered(proc, machine);
                            env.state().transport_connections.insert(proc, record);
                        }
                        Err(error) => record.changed(super::ConnectionChange::Failed(error), None),
                    }
                });
        }
        let connection = self.pending.as_ref().unwrap();
        match std::task::ready!(connection.record.opened(&env.state().task_waker())) {
            Ok(()) => Poll::Ready(Ok(self.pending.take().unwrap())),
            Err(error) => {
                self.pending.take();
                Poll::Ready(Err(error))
            }
        }
    }
    fn cancel(mut self, _: &mut Env<'_, S, P>) {
        if let Some(connection) = self.pending.take() {
            connection.reset();
        }
    }
}
impl Drop for Connect {
    fn drop(&mut self) {
        if let Some(connection) = self.pending.take() {
            connection.reset();
        }
    }
}

fn keep_record(records: &Mutex<Vec<WeakRecord>>, record: &ConnectionRecord) {
    let mut records = records.lock();
    records.retain(|record| record.upgrade().is_some_and(|record| !record.gone()));
    records.push(record.downgrade());
}

#[cfg(test)]
#[path = "facade_tests.rs"]
mod tests;
