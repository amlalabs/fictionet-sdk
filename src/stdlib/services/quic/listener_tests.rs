use super::*;
use crate::Seed;
use crate::stdlib::layer::{Observations, Timetable};
use crate::stdlib::services::quic::tests::{configs, run_state, run_state_at};
use crate::world::{Turn, World};
use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

#[derive(Default)]
struct Wire {
    incoming: VecDeque<(Vec<u8>, SocketAddr)>,
    outgoing: VecDeque<(Vec<u8>, SocketAddr)>,
    paused: BTreeSet<ProcId>,
    close: Option<ProcId>,
    closed: bool,
    result: Option<crate::Result>,
}
struct Socket;
impl DatagramSocket<Wire, Part> for Socket {
    fn poll_recv(
        &mut self,
        env: &mut WorldEnv<'_, Wire, Part>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), crate::RecvError>> {
        if let Some(packet) = env.state().incoming.pop_front() {
            return Poll::Ready(Ok(packet));
        }
        if env.state().closed {
            Poll::Ready(Err(crate::RecvError::Closed))
        } else {
            Poll::Pending
        }
    }
    fn send_to(&mut self, env: &mut WorldEnv<'_, Wire, Part>, bytes: &[u8], peer: SocketAddr) {
        env.state().outgoing.push_back((bytes.to_vec(), peer));
    }
}
struct Application(Arc<AtomicBool>, Arc<AtomicBool>);
impl Layer for Application {
    type Lower = Quic;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;
    fn on_event(&mut self, _: &mut Env<'_, ()>, event: Up) -> Result<Admit<Up>, Infallible> {
        Ok(if self.0.load(Ordering::Relaxed) {
            self.1.store(true, Ordering::Relaxed);
            Admit::Blocked(event)
        } else {
            Admit::Taken
        })
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Command> {
        None
    }
    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
}
enum Part {
    Listener(Listening<Socket, Application>),
    Connection(ConnectionProc<Application>),
}
impl QuicWorld<Part, Application, ()> for Wire {
    fn open_quic(
        env: &mut WorldEnv<'_, Self, Part>,
        node: BudgetId,
        connection: ConnectionProc<Application>,
    ) -> ProcId {
        env.spawn_in(node, Part::Connection(connection))
    }
}
impl Step<Wire, Part> for Part {
    type Output = ();
    fn step(&mut self, env: &mut WorldEnv<'_, Wire, Part>) -> Poll<()> {
        let id = env.id();
        if env.state().paused.contains(&id) {
            return Poll::Pending;
        }
        match self {
            Self::Listener(listener) => match listener.step(env) {
                Poll::Ready(result) => {
                    env.state().result = Some(result);
                    Poll::Ready(())
                }
                Poll::Pending => Poll::Pending,
            },
            Self::Connection(connection) => {
                if env.state().close == Some(id) {
                    env.state().close = None;
                    connection.client_world.enter(driver.now(), |room| {
                        driver.with_layer(room, env.room(), |chain, env| {
                            env.scoped(chain.lower_mut(), Side::Lower, Lower, |layer, env| {
                                assert!(matches!(
                                    layer.on_command(
                                        env,
                                        MuxCommand::control(ControlCommand::Close(0u32.into()))
                                    ),
                                    Ok(Admit::Taken)
                                ));
                            });
                        })
                    });
                }
                connection.step(env)
            }
        }
    }
    fn cancel(self, env: &mut WorldEnv<'_, Wire, Part>) {
        match self {
            Self::Listener(listener) => listener.cancel(env),
            Self::Connection(connection) => connection.cancel(env),
        }
    }
}
struct Lab {
    world: World<Wire, Part>,
    listener: ProcId,
    client: Driver<QuicLayer>,
    client_world: crate::stdlib::layer::LayerWorld,
    scopes: ScopeSource,
    endpoint: Arc<quinn_proto::EndpointConfig>,
    client_config: quinn_proto::ClientConfig,
    entropy: fictionet::Stream,
    clients: u64,
    budget: Budget,
    blocked: Arc<AtomicBool>,
    refused: Arc<AtomicBool>,
}
impl Lab {
    fn new(limit: usize) -> Self {
        Self::configured(limit, Budget::new(8 << 20), AddressValidation::Accept)
    }
    fn configured(limit: usize, budget: Budget, validation: AddressValidation) -> Self {
        let scopes = ScopeSource::default();
        let entropy = fictionet::Stream::new(Seed::from_u64(85));
        let (client_config, server, endpoint) = configs(true);
        let listener = Listener::new(
            &scopes,
            &Budgets::default(),
            ListenerConfig {
                run_state: Arc::new(run_state_at),
                endpoint: endpoint.clone(),
                server: Arc::new(server),
                connections: limit,
                streams: 16,
                connection_budget: 1 << 20,
                validation,
                cancel: |_| 0u32.into(),
            },
            Some("127.0.0.1:4433".parse().unwrap()),
        );
        let blocked = Arc::new(AtomicBool::new(false));
        let block = blocked.clone();
        let refused = Arc::new(AtomicBool::new(false));
        let refused_app = refused.clone();
        let listener = listener.serve(
            Socket,
            fictionet_buf::Fork::fork(&entropy),
            budget.clone(),
            move |_| Application(block.clone(), refused_app.clone()),
        );
        let mut world = World::new(Wire::default());
        let listener = world.spawn(None, Part::Listener(listener));
        let (client, client_world) = connecting(
            &scopes,
            &mut entropy.child(fictionet::Label::Child(0)),
            endpoint.clone(),
            &client_config,
        );
        Self {
            world,
            listener,
            client,
            client_world,
            scopes,
            endpoint,
            client_config,
            entropy,
            clients: 1,
            budget,
            blocked,
            refused,
        }
    }
    fn serving(&self) -> &Listening<Socket, Application> {
        match self.world.part(self.listener).unwrap() {
            Part::Listener(listener) => listener,
            _ => unreachable!(),
        }
    }
    fn session(&self) -> &Session {
        &self.serving().sessions.as_ref().unwrap()[0]
    }
    fn connection(&self, id: ProcId) -> &ConnectionProc<Application> {
        match self.world.part(id).unwrap() {
            Part::Connection(connection) => connection,
            _ => unreachable!(),
        }
    }
    fn settle(&mut self) {
        assert!(matches!(
            self.world.step(self.world.now()).unwrap(),
            Turn::Settled
        ));
    }
    fn input(&mut self, bytes: Vec<u8>, peer: SocketAddr) {
        self.world.state_mut().incoming.push_back((bytes, peer));
        self.world.ring(self.listener);
    }
    fn initial(&mut self) -> ProcId {
        let bytes = take_initial(&mut self.client, &mut self.client_world);
        self.input(bytes, "127.0.0.1:4444".parse().unwrap());
        self.settle();
        self.session().proc
    }
    fn held_initial(&mut self) -> ProcId {
        let bytes = take_initial(&mut self.client, &mut self.client_world);
        self.input(bytes, "127.0.0.1:4444".parse().unwrap());
        let stepped = self.world.step_one().unwrap();
        assert_eq!(stepped.id, self.listener);
        assert!(stepped.misstep.is_none());
        self.world.state_mut().paused.insert(self.listener);
        self.settle();
        let id = self.session().proc;
        assert!(self.session().route.lock().output.is_some());
        id
    }
    fn close(&mut self, id: ProcId) {
        self.world.state_mut().close = Some(id);
        self.world.ring(id);
        self.settle();
    }
    fn fire(&mut self) -> Instant {
        let at = self.world.deadline().expect("connection timer");
        assert!(matches!(self.world.step(at).unwrap(), Turn::Settled));
        self.client.set_now(at);
        at
    }
    fn resume(&mut self, id: ProcId) {
        self.world.state_mut().paused.remove(&id);
        self.world.ring(id);
        self.settle();
    }
    fn newcomer(&mut self) -> (Driver<QuicLayer>, crate::stdlib::layer::LayerWorld) {
        let mut entropy = self.entropy.child(fictionet::Label::Child(self.clients));
        self.clients += 1;
        let (mut client, mut client_world) = connecting(
            &self.scopes,
            &mut entropy,
            self.endpoint.clone(),
            &self.client_config,
        );
        let bytes = take_initial(&mut client, &mut client_world);
        self.input(bytes, "127.0.0.1:4445".parse().unwrap());
        self.settle();
        (client, client_world)
    }
    fn retire(&mut self, id: ProcId) {
        self.close(id);
        self.fire();
        assert!(self.world.part(id).is_none());
        assert!(self.serving().sessions.as_ref().unwrap().is_empty());
    }
    fn handshake(&mut self) {
        for _ in 0..32 {
            self.client_world
                .enter(self.client.now(), |room| self.client.run(room))
                .unwrap();
            while let Some(DatagramCommand::Send(datagram)) = self
                .client_world
                .enter(self.client.now(), |room| self.client.take_command(room))
            {
                let tracked = datagram.wants_completion();
                self.input(
                    datagram.payload().to_vec(),
                    "127.0.0.1:4444".parse().unwrap(),
                );
                if tracked {
                    assert!(matches!(
                        self.client_world
                            .enter(self.client.now(), |room| self
                                .client
                                .deliver(room, DatagramEvent::Sent(1)))
                            .unwrap(),
                        Admit::Taken
                    ));
                }
            }
            self.settle();
            while let Some((bytes, _)) = self.world.state_mut().outgoing.pop_front() {
                assert!(matches!(
                    self.client_world
                        .enter(self.client.now(), |room| self.client.deliver(
                            room,
                            DatagramEvent::Datagram(Datagram::new(
                                Chunk::unpaid(bytes),
                                "127.0.0.1:4433".parse().unwrap(),
                            ))
                        ))
                        .unwrap(),
                    Admit::Taken
                ));
            }
            while self
                .client_world
                .enter(self.client.now(), |room| {
                    self.client
                        .with_layer(room, |layer, env| layer.take_event(env))
                })
                .is_some()
            {}
            if self.client.layer().connected
                && self
                    .connection(self.session().proc)
                    .driver
                    .layer()
                    .upper()
                    .0
                    .is_some()
            {
                return;
            }
        }
        panic!("the handshake completes");
    }
}
fn take_initial(
    client: &mut Driver<QuicLayer>,
    client_world: &mut crate::stdlib::layer::LayerWorld,
) -> Vec<u8> {
    let Some(DatagramCommand::Send(initial)) =
        client_world.enter(client.now(), |room| client.take_command(room))
    else {
        panic!("client Initial")
    };
    let bytes = initial.payload().to_vec();
    assert!(matches!(
        client_world
            .enter(client.now(), |room| client
                .deliver(room, DatagramEvent::Sent(1)))
            .unwrap(),
        Admit::Taken
    ));
    bytes
}
fn connecting(
    scopes: &ScopeSource,
    entropy: &mut fictionet::Stream,
    endpoint: Arc<quinn_proto::EndpointConfig>,
    config: &quinn_proto::ClientConfig,
) -> (Driver<QuicLayer>, crate::stdlib::layer::LayerWorld) {
    let budget = Budget::new(8 << 20);
    let mut reports = Observations::new(0);
    let mut timers = Timetable::new();
    let mut client_world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    let layer = client_world.enter(Instant::ZERO, |room| {
        let mut env = Env::new(
            Instant::ZERO,
            entropy,
            &budget,
            &mut reports,
            &mut timers,
            room,
        );
        let shared = run_state(&mut env);
        QuicLayer::new(
            scopes,
            &mut env,
            endpoint,
            None,
            16,
            |_| 0u32.into(),
            shared,
        )
        .unwrap()
    });
    let mut driver = Driver::new(
        layer,
        fictionet_buf::Fork::fork(entropy),
        budget,
        Instant::ZERO,
    );
    client_world
        .enter(driver.now(), |room| {
            driver.with_layer(room, |layer, env| {
                layer.connect(
                    env,
                    config.clone(),
                    "127.0.0.1:4433".parse().unwrap(),
                    "localhost",
                )
            })
        })
        .unwrap();
    (driver, client_world)
}

#[test]
fn draining_send_owner_survives_until_its_completion() {
    let mut lab = Lab::new(1);
    let id = lab.held_initial();
    let route = lab.session().route.clone();
    lab.close(id);
    lab.fire();
    assert!(lab.world.part(id).is_some());
    assert!(lab.connection(id).driver.layer().lower().flight.0);
    assert!(route.lock().output.is_some());
    assert!(!route.lock().done);
    lab.resume(lab.listener);
    assert!(lab.world.part(id).is_none());
    assert!(route.lock().done);
    assert_eq!(
        lab.serving().endpoint.as_ref().unwrap().open_connections(),
        0
    );
}

#[test]
fn a_drained_connection_wakes_the_listener_to_retire_it() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    lab.close(id);
    let at = lab.fire();
    assert!(lab.world.part(id).is_none());
    assert!(lab.serving().sessions.as_ref().unwrap().is_empty());
    assert!(lab.world.part(lab.listener).is_some());
    assert_eq!(lab.world.now(), at);
    assert!(lab.world.deadline().is_none());
}

#[test]
fn recycled_engine_handle_routes_only_to_the_new_generation() {
    let mut lab = Lab::new(2);
    let old = lab.held_initial();
    let old_handle = lab.session().handle;
    let old_route = lab.session().route.clone();
    lab.close(old);
    lab.fire();
    lab.world.state_mut().paused.insert(old);
    lab.resume(lab.listener);
    assert!(!old_route.lock().routing);
    let _newcomer = lab.newcomer();
    let sessions = lab.serving().sessions.as_ref().unwrap();
    assert_eq!(sessions.len(), 2);
    let new = sessions.iter().find(|session| session.proc != old).unwrap();
    assert_eq!(new.handle, old_handle);
    assert!(!Arc::ptr_eq(&new.route, &old_route));
    assert!(new.route.lock().routing);
    assert!(old_route.lock().completed);
    assert!(!new.route.lock().completed);
    lab.resume(old);
    assert!(lab.world.part(old).is_none());
    assert_eq!(lab.serving().sessions.as_ref().unwrap().len(), 1);
}

#[test]
fn refused_listener_storage_keeps_input_before_endpoint_creation() {
    let mut lab = Lab::configured(2, Budget::new(0), AddressValidation::Accept);
    let payload = vec![7; 1200];
    lab.input(payload.clone(), "127.0.0.1:4444".parse().unwrap());
    lab.settle();
    assert_eq!(lab.world.state().incoming.front().unwrap().0, payload);
    assert!(lab.serving().endpoint.is_none());
    assert_eq!(lab.budget.used(), 0);
}

#[test]
fn full_listener_refuses_new_initials_and_keeps_the_existing_connection() {
    let mut lab = Lab::new(1);
    let existing = lab.initial();
    let (mut client, mut client_world) = lab.newcomer();
    assert_eq!(lab.serving().sessions.as_ref().unwrap().len(), 1);
    assert_eq!(lab.session().proc, existing);
    assert_eq!(
        lab.serving().endpoint.as_ref().unwrap().open_connections(),
        1
    );
    let outgoing = &mut lab.world.state_mut().outgoing;
    let refusal = outgoing
        .iter()
        .position(|(_, peer)| peer.port() == 4445)
        .unwrap();
    let (bytes, _) = outgoing.remove(refusal).unwrap();
    assert!(outgoing.iter().any(|(_, peer)| peer.port() == 4444));
    assert!(matches!(
        client_world
            .enter(client.now(), |room| client.deliver(
                room,
                DatagramEvent::Datagram(Datagram::new(
                    Chunk::unpaid(bytes),
                    "127.0.0.1:4433".parse().unwrap(),
                ))
            ))
            .unwrap(),
        Admit::Taken
    ));
    client_world
        .enter(client.now(), |room| client.run(room))
        .unwrap();
    assert!(
        matches!(client_world.enter(client.now(), |room| client.with_layer(room, |layer, env| layer.take_event(env))), Some(MuxEvent::Control(ControlEvent::Lost(quinn_proto::ConnectionError::ConnectionClosed(close)))) if close.error_code == quinn_proto::TransportErrorCode::CONNECTION_REFUSED)
    );
    lab.world.state_mut().closed = true;
    lab.world.ring(lab.listener);
    lab.settle();
    assert!(lab.world.part(existing).is_none());
    assert!(lab.world.part(lab.listener).is_none());
}

#[test]
fn closing_the_socket_cancels_pending_application_datagram_completions() {
    let mut lab = Lab::new(1);
    let id = lab.held_initial();
    let route = lab.session().route.clone();
    assert!(lab.world.deadline().is_some());
    lab.world.state_mut().closed = true;
    lab.resume(lab.listener);
    assert!(lab.world.part(id).is_none());
    assert!(lab.world.part(lab.listener).is_none());
    assert!(lab.world.deadline().is_none());
    assert!(route.lock().done);
}

#[test]
fn unpaid_wire_input_is_dropped_before_listener_routing() {
    let mut lab = Lab::new(1);
    lab.settle();
    let payload = take_initial(&mut lab.client, &mut lab.client_world);
    let held = lab
        .budget
        .charge(lab.budget.limit() - lab.budget.used())
        .unwrap();
    lab.input(payload.clone(), "127.0.0.1:4444".parse().unwrap());
    lab.settle();
    assert!(lab.serving().sessions.as_ref().unwrap().is_empty());
    assert_eq!(lab.budget.used(), lab.budget.limit());
    drop(held);
    lab.input(payload, "127.0.0.1:4444".parse().unwrap());
    lab.settle();
    assert_eq!(lab.serving().sessions.as_ref().unwrap().len(), 1);
}

#[test]
fn a_connection_pays_from_its_own_share_and_returns_it_once_freed() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    assert!(lab.session().share.budget.used() > 0);
    assert!(lab.budget.used() >= 1 << 20);
    let held = lab.session().share.budget.charge(1).unwrap();
    lab.retire(id);
    assert_eq!(lab.serving().released.as_ref().unwrap().len(), 1);
    assert!(lab.budget.used() >= 1 << 20);
    let _refused = lab.newcomer();
    assert!(lab.serving().sessions.as_ref().unwrap().is_empty());
    drop(held);
    let _admitted = lab.newcomer();
    assert_eq!(lab.serving().sessions.as_ref().unwrap().len(), 1);
    assert!(lab.serving().released.as_ref().unwrap().is_empty());
}

#[test]
fn a_retry_listener_admits_only_a_client_that_returns_its_token() {
    let mut lab = Lab::configured(1, Budget::new(8 << 20), AddressValidation::Retry);
    let payload = take_initial(&mut lab.client, &mut lab.client_world);
    lab.input(payload, "127.0.0.1:4444".parse().unwrap());
    lab.settle();
    assert!(lab.serving().sessions.as_ref().unwrap().is_empty());
    assert!(lab.budget.used() < 1 << 20);
    let (retry, _) = lab.world.state_mut().outgoing.pop_front().expect("Retry");
    assert!(matches!(
        lab.client_world
            .enter(lab.client.now(), |room| lab.client.deliver(
                room,
                DatagramEvent::Datagram(Datagram::new(
                    Chunk::unpaid(retry),
                    "127.0.0.1:4433".parse().unwrap(),
                ))
            ))
            .unwrap(),
        Admit::Taken
    ));
    lab.client_world
        .enter(lab.client.now(), |room| lab.client.run(room))
        .unwrap();
    let payload = take_initial(&mut lab.client, &mut lab.client_world);
    lab.input(payload, "127.0.0.1:4444".parse().unwrap());
    lab.settle();
    assert_eq!(lab.serving().sessions.as_ref().unwrap().len(), 1);
    assert!(lab.budget.used() >= 1 << 20);
}

#[test]
fn a_drained_connection_held_by_a_full_event_slot_leaves_no_due_deadline() {
    let mut lab = Lab::new(1);
    lab.blocked.store(true, Ordering::Relaxed);
    lab.handshake();
    let id = lab.session().proc;
    assert!(lab.refused.load(Ordering::Relaxed));
    lab.close(id);
    lab.world.state_mut().outgoing.clear();
    let later = lab.world.now() + Duration::from_millis(1);
    lab.client.set_now(later);
    lab.client_world.enter(lab.client.now(), |room| {
        lab.client.with_layer(room, |layer, _| {
            let connection = &mut layer.connection.as_mut().unwrap().1;
            connection.force_key_update();
            connection.ping();
        })
    });
    lab.client_world
        .enter(lab.client.now(), |room| lab.client.run(room))
        .unwrap();
    assert!(matches!(lab.world.step(later).unwrap(), Turn::Settled));
    while let Some(DatagramCommand::Send(datagram)) = lab
        .client_world
        .enter(lab.client.now(), |room| lab.client.take_command(room))
    {
        let tracked = datagram.wants_completion();
        lab.input(
            datagram.payload().to_vec(),
            "127.0.0.1:4444".parse().unwrap(),
        );
        if tracked {
            assert!(matches!(
                lab.client_world
                    .enter(lab.client.now(), |room| lab
                        .client
                        .deliver(room, DatagramEvent::Sent(1)))
                    .unwrap(),
                Admit::Taken
            ));
        }
    }
    lab.settle();
    for _ in 0..64 {
        if lab.world.deadline().is_none() {
            break;
        }
        lab.fire();
        lab.world.state_mut().outgoing.clear();
    }
    assert!(lab.world.deadline().is_none());
    assert!(lab.world.part(id).is_none());
    assert!(lab.world.part(lab.listener).is_some());
}
