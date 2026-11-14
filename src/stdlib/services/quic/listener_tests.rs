use super::*;
use crate::stdlib::layer::{Driver, Observations, Timetable};
use crate::stdlib::services::quic::layer::tests::hop;
use crate::stdlib::services::quic::tests::{configs, run_state, run_state_at};
use crate::{Entropy, Seed, SeededEntropy};
use fictionet::stdlib::layer::ScopeSource;
use std::time::Duration;

/// A listener and a client, each run by its driver.
struct Lab {
    scopes: ScopeSource,
    listener: Driver<Listener>,
    client: Driver<QuicLayer>,
    client_config: quinn_proto::ClientConfig,
    entropy: Arc<dyn Entropy>,
    /// The listener's budget.
    budget: Budget,
}

impl Lab {
    fn new(limit: usize) -> Self {
        Self::with_budget(limit, Budget::new(8 << 20))
    }

    /// A lab whose listener is charged to `budget`.
    fn with_budget(limit: usize, budget: Budget) -> Self {
        let scopes = ScopeSource::default();
        let entropy: Arc<dyn Entropy> = Arc::new(SeededEntropy::new(Seed::from_u64(85)));
        let (client_config, server, endpoint) = configs(true);
        let epoch = EngineInstant::now();
        let listener = Listener::new(
            &scopes,
            &fictionet::stdlib::layer::Budgets::default(),
            ListenerConfig {
                run_state: Arc::new(run_state_at),
                endpoint,
                server: Arc::new(server),
                connections: limit,
                streams: 16,
                connection_budget: 1 << 20,
                validation: AddressValidation::Accept,
                cancel: |_| 0u32.into(),
            },
            epoch,
            None,
        );
        let listener = Driver::new(listener, entropy.clone(), budget.clone(), Instant::ZERO);
        Self {
            client: connecting(&scopes, &entropy, &listener, &client_config),
            scopes,
            listener,
            client_config,
            entropy,
            budget,
        }
    }

    /// Another client of the listener that has started its connection.
    fn connecting(&self) -> Driver<QuicLayer> {
        connecting(
            &self.scopes,
            &self.entropy,
            &self.listener,
            &self.client_config,
        )
    }

    fn initial(&mut self) -> ChildId {
        let Some(DatagramCommand::Send(datagram)) = self.client.take_command() else {
            panic!("client Initial")
        };
        let event = DatagramEvent::Datagram(Datagram::new(
            datagram.into_parts().0,
            "127.0.0.1:4444".parse().unwrap(),
        ));
        assert!(matches!(
            self.listener.deliver(event).unwrap(),
            Admit::Taken
        ));
        self.listener
            .layer()
            .sessions
            .ids()
            .next()
            .expect("accepted connection")
    }

    /// Moves both drivers to the listener's next timer and fires it.
    fn fire_next_timer(&mut self) -> Instant {
        let deadline = self.listener.deadline().expect("a connection timer");
        self.listener.set_now(deadline);
        self.client.set_now(deadline);
        self.listener.run().unwrap();
        deadline
    }
}

/// A client of `listener`, with the listener's endpoint configuration and
/// epoch, in a budget of its own, that has started its connection.
fn connecting(
    scopes: &ScopeSource,
    entropy: &Arc<dyn Entropy>,
    listener: &Driver<Listener>,
    config: &quinn_proto::ClientConfig,
) -> Driver<QuicLayer> {
    let budget = Budget::new(8 << 20);
    let mut observe = Observations::new(0);
    let mut timers = Timetable::<()>::new();
    let mut env = Env::new(
        Instant::ZERO,
        entropy.as_ref(),
        &budget,
        &mut observe,
        &mut timers,
    );
    let shared = run_state(&env);
    let listener = listener.layer();
    let layer = QuicLayer::new(
        scopes,
        &mut env,
        listener.config.endpoint.clone(),
        None,
        listener.epoch,
        16,
        |_| 0u32.into(),
        shared,
    )
    .unwrap();
    let mut driver = Driver::new(layer, entropy.clone(), budget, Instant::ZERO);
    let config = config.clone();
    driver
        .with_layer(|layer, env| {
            layer.connect(env, config, "127.0.0.1:4433".parse().unwrap(), "localhost")
        })
        .unwrap();
    driver
}

#[test]
fn draining_send_owner_survives_until_its_completion() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    assert!(matches!(
        lab.listener.take_command(),
        Some(DatagramCommand::Send(_))
    ));
    assert_eq!(lab.listener.layer().flight, Transmission::Connection(id));
    assert!(matches!(
        lab.listener
            .command(MuxCommand::from_op(MuxOp::Close(id, Closing::Done)))
            .unwrap(),
        Admit::Taken
    ));
    lab.fire_next_timer();
    for _ in 0..20 {
        lab.listener.run().unwrap();
        assert!(lab.listener.take_command().is_none());
        lab.listener.layer_mut().take_event();
    }
    assert!(lab.listener.layer().sessions.get(id).is_some());
    assert!(!lab.listener.layer().sessions.get(id).unwrap().routing);
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(2)),
        Err(Error::Completion)
    ));
    assert_eq!(lab.listener.layer().flight, Transmission::Connection(id));
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    for _ in 0..20 {
        lab.listener.run().unwrap();
        if let Some(DatagramCommand::Send(_)) = lab.listener.take_command() {
            assert!(matches!(
                lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
                Admit::Taken
            ));
        }
        lab.listener.layer_mut().take_event();
    }
    assert!(lab.listener.layer().sessions.get(id).is_none());
    assert_eq!(
        lab.listener
            .layer()
            .endpoint
            .as_ref()
            .unwrap()
            .open_connections(),
        0
    );
}

#[test]
fn a_drained_connection_wakes_the_listener_to_retire_it() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    assert!(matches!(
        lab.listener
            .command(MuxCommand::from_op(MuxOp::Close(id, Closing::Done)))
            .unwrap(),
        Admit::Taken
    ));
    lab.listener.run().unwrap();
    assert!(matches!(
        lab.listener.take_command(),
        Some(DatagramCommand::Send(_))
    ));
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    let drained_at = lab.fire_next_timer();
    assert!(!lab.listener.woken());
    assert!(lab.listener.layer().sessions.get(id).is_some());
    assert_eq!(lab.listener.deadline(), None);

    // The connection ends its own carrier without ending the shared socket.
    // That consumed command must wake the listener to retire the connection.
    assert!(lab.listener.take_command().is_none());
    assert!(lab.listener.woken());
    assert!(lab.listener.run().unwrap());
    assert!(lab.listener.layer().sessions.get(id).is_none());
    assert_eq!(lab.listener.now(), drained_at);
    assert_eq!(lab.listener.deadline(), None);
    assert!(!lab.listener.layer().ended);
}

#[test]
fn recycled_engine_handle_routes_only_to_the_new_generation() {
    let mut lab = Lab::new(2);
    let old = lab.initial();
    assert!(matches!(
        lab.listener.take_command(),
        Some(DatagramCommand::Send(_))
    ));
    assert!(matches!(
        lab.listener
            .command(MuxCommand::from_op(MuxOp::Close(old, Closing::Done)))
            .unwrap(),
        Admit::Taken
    ));
    let deadline = lab.fire_next_timer();
    for _ in 0..20 {
        lab.listener.run().unwrap();
    }
    let listener = lab.listener.layer_mut();
    let old_handle = listener
        .sessions
        .get(old)
        .unwrap()
        .layer
        .connection
        .as_ref()
        .unwrap()
        .0;
    assert_eq!(listener.routed(old_handle), None);
    // The endpoint reuses its numeric handle while the old adapter still
    // owns a UDP send. Its generation remains different at the mux boundary.
    let epoch = listener.epoch;
    let mut shared = run_state_at(lab.entropy.as_ref(), Instant::ZERO);
    let connection = listener
        .endpoint
        .as_mut()
        .unwrap()
        .connect(
            epoch + deadline.since_start(),
            lab.client_config,
            "127.0.0.1:5555".parse().unwrap(),
            "localhost",
            &mut shared,
        )
        .unwrap();
    assert_eq!(connection.0, old_handle);
    let mut layer = QuicLayer::with_channels(
        None,
        epoch,
        Slots::with_budget(&lab.scopes, 16, &lab.budget).unwrap(),
        |_| 0u32.into(),
        shared,
    );
    layer.connection = Some(connection);
    let budget = Budget::new(1 << 20);
    let child = listener
        .sessions
        .insert(Session {
            layer,
            share: Share {
                budget,
                _paid: lab.budget.charge(1 << 20).unwrap(),
            },
            announced: false,
            opening: None,
            closing: false,
            routing: true,
        })
        .unwrap_or_else(|_| panic!("free adapter slot"));
    assert_ne!(old, child.id());
    assert_eq!(listener.routed(old_handle), Some(child.id()));
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    assert!(
        !lab.listener
            .layer()
            .sessions
            .get(old)
            .unwrap()
            .layer
            .flight
            .0
    );
}

#[test]
fn refused_listener_storage_keeps_input_before_endpoint_creation() {
    let mut lab = Lab::with_budget(2, Budget::new(0));
    let input = DatagramEvent::Datagram(Datagram::new(
        Chunk::unpaid(vec![7; 1200]),
        "127.0.0.1:4444".parse().unwrap(),
    ));
    let Admit::Blocked(DatagramEvent::Datagram(datagram)) = lab.listener.deliver(input).unwrap()
    else {
        panic!("unpaid listener")
    };
    assert_eq!(datagram.payload(), &[7; 1200]);
    assert!(lab.listener.layer().endpoint.is_none());
    assert!(!lab.listener.layer().initialized);
    assert_eq!(lab.budget.used(), 0);
}

#[test]
fn full_listener_refuses_new_initials_and_keeps_the_existing_connection() {
    let mut lab = Lab::new(1);
    let existing = lab.initial();
    let mut client = lab.connecting();
    let Some(DatagramCommand::Send(datagram)) = client.take_command() else {
        panic!("client Initial")
    };
    assert!(matches!(
        lab.listener
            .deliver(DatagramEvent::Datagram(Datagram::new(
                datagram.into_parts().0,
                "127.0.0.1:4445".parse().unwrap(),
            )))
            .unwrap(),
        Admit::Taken
    ));
    assert_eq!(lab.listener.layer().sessions.len(), 1);
    assert!(lab.listener.layer().sessions.get(existing).is_some());
    assert_eq!(
        lab.listener
            .layer()
            .endpoint
            .as_ref()
            .unwrap()
            .open_connections(),
        1
    );
    // The newcomer hears CONNECTION_REFUSED at once instead of waiting
    // out its handshake timer.
    let Some(DatagramCommand::Send(refusal)) = lab.listener.take_command() else {
        panic!("refusal")
    };
    assert_eq!(
        *refusal.meta(),
        "127.0.0.1:4445".parse::<SocketAddr>().unwrap()
    );
    assert!(matches!(
        client
            .deliver(DatagramEvent::Datagram(Datagram::new(
                refusal.into_parts().0,
                "127.0.0.1:4433".parse().unwrap(),
            )))
            .unwrap(),
        Admit::Taken
    ));
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    client.run().unwrap();
    assert!(matches!(
        client.layer_mut().take_event(),
        Some(MuxEvent::Control(ControlEvent::Lost(
            quinn_proto::ConnectionError::ConnectionClosed(close)
        ))) if close.error_code == quinn_proto::TransportErrorCode::CONNECTION_REFUSED
    ));
    let Some(DatagramCommand::Send(response)) = lab.listener.take_command() else {
        panic!("existing connection progresses")
    };
    assert_eq!(
        *response.meta(),
        "127.0.0.1:4444".parse::<SocketAddr>().unwrap()
    );
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Ended).unwrap(),
        Admit::Taken
    ));
    while lab
        .listener
        .with_layer(|listener, env| listener.advance(env))
        .unwrap()
    {
        lab.listener.layer_mut().take_event();
    }
    assert!(lab.listener.layer().is_terminal());
    assert!(lab.listener.take_command().is_none());
}

#[test]
fn closing_the_socket_cancels_pending_application_datagram_completions() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    assert!(lab.listener.deadline().is_some());
    let session = lab.listener.layer_mut().sessions.get_mut(id).unwrap();
    session.announced = true;
    session.layer.datagram_send = DatagramSend::Ready;
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Ended).unwrap(),
        Admit::Taken
    ));
    assert!(lab.listener.layer_mut().take_urgent().is_none());
    // The connection's timers went with the socket.
    assert_eq!(lab.listener.deadline(), None);
    assert!(
        lab.listener
            .with_layer(|listener, env| listener.advance(env))
            .unwrap()
    );
    assert!(
        matches!(lab.listener.layer_mut().take_event(), Some(MuxEvent::Closed(closed)) if closed == id)
    );
    assert!(lab.listener.layer().is_terminal());
}

#[test]
fn unpaid_wire_input_is_dropped_before_listener_routing() {
    let mut lab = Lab::new(1);
    let remote = "127.0.0.1:4444".parse().unwrap();
    assert!(matches!(
        lab.listener
            .deliver(DatagramEvent::Datagram(Datagram::new(
                Chunk::default(),
                remote
            )))
            .unwrap(),
        Admit::Taken
    ));
    let Some(DatagramCommand::Send(initial)) = lab.client.take_command() else {
        panic!("client Initial");
    };
    let (payload, _) = initial.into_parts();
    let held = lab
        .budget
        .charge(lab.budget.limit() - lab.budget.used())
        .unwrap();
    assert!(matches!(
        lab.listener
            .deliver(DatagramEvent::Datagram(Datagram::new(
                payload.clone(),
                remote
            )))
            .unwrap(),
        Admit::Taken
    ));
    assert_eq!(lab.listener.layer().sessions.len(), 0);
    assert_eq!(lab.budget.used(), lab.budget.limit());
    drop(held);
    assert!(matches!(
        lab.listener
            .deliver(DatagramEvent::Datagram(Datagram::new(payload, remote)))
            .unwrap(),
        Admit::Taken
    ));
    assert_eq!(lab.listener.layer().sessions.len(), 1);
}

impl Lab {
    /// A second client's first Initial, from another address.
    fn newcomer(&mut self) -> Admit<DatagramEvent<SocketAddr>> {
        let mut client = self.connecting();
        let Some(DatagramCommand::Send(initial)) = client.take_command() else {
            panic!("client Initial")
        };
        self.listener
            .deliver(DatagramEvent::Datagram(Datagram::new(
                initial.into_parts().0,
                "127.0.0.1:4445".parse().unwrap(),
            )))
            .unwrap()
    }

    /// Closes connection `id` and runs it through draining until the
    /// listener retires it.
    fn retire(&mut self, id: ChildId) {
        let _ = self
            .listener
            .command(MuxCommand::from_op(MuxOp::Close(id, Closing::Done)));
        self.fire_next_timer();
        for _ in 0..40 {
            self.listener.run().unwrap();
            if let Some(DatagramCommand::Send(_)) = self.listener.take_command() {
                assert!(matches!(
                    self.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
                    Admit::Taken
                ));
            }
            self.listener.layer_mut().take_event();
        }
        assert!(self.listener.layer().sessions.get(id).is_none());
    }
}

#[test]
fn a_connection_pays_from_its_own_share_and_returns_it_once_freed() {
    let mut lab = Lab::new(1);
    let id = lab.initial();
    let share = &lab.listener.layer().sessions.get(id).unwrap().share;
    // The connection's stream slots and the state of its first flight are
    // charged to its own budget, which the listener's budget pays for.
    assert!(share.budget.used() > 0);
    assert!(lab.budget.used() >= 1 << 20);
    // Storage the application above still holds when the connection goes.
    let held = share.budget.charge(1).unwrap();
    lab.retire(id);
    assert_eq!(lab.listener.layer().released.as_ref().unwrap().len(), 1);
    let paid = lab.budget.used();
    assert!(paid >= 1 << 20);

    // Its share still counts: the newcomer is refused.
    assert!(matches!(lab.newcomer(), Admit::Taken));
    assert!(lab.listener.layer().sessions.is_empty());
    assert!(matches!(
        lab.listener.take_command(),
        Some(DatagramCommand::Send(_))
    ));
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    // Once the last of it is freed, the next newcomer gets the share.
    drop(held);
    assert!(matches!(lab.newcomer(), Admit::Taken));
    assert_eq!(lab.listener.layer().sessions.len(), 1);
    assert!(lab.listener.layer().released.as_ref().unwrap().is_empty());
}

#[test]
fn a_retry_listener_admits_only_a_client_that_returns_its_token() {
    let mut lab = Lab::new(1);
    lab.listener.layer_mut().config.validation = AddressValidation::Retry;
    let remote: SocketAddr = "127.0.0.1:4444".parse().unwrap();
    let Some(DatagramCommand::Send(initial)) = lab.client.take_command() else {
        panic!("client Initial")
    };
    let event = DatagramEvent::Datagram(Datagram::new(initial.into_parts().0, remote));
    assert!(matches!(
        lab.client.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    assert!(matches!(lab.listener.deliver(event).unwrap(), Admit::Taken));
    // A Retry, and no connection or share for the unproven address.
    assert!(lab.listener.layer().sessions.is_empty());
    assert!(lab.budget.used() < 1 << 20);
    let Some(DatagramCommand::Send(retry)) = lab.listener.take_command() else {
        panic!("Retry")
    };
    assert!(matches!(
        lab.listener.deliver(DatagramEvent::Sent(1)).unwrap(),
        Admit::Taken
    ));
    let retry = DatagramEvent::Datagram(Datagram::new(
        retry.into_parts().0,
        "127.0.0.1:4433".parse().unwrap(),
    ));
    assert!(matches!(lab.client.deliver(retry).unwrap(), Admit::Taken));
    // The client starts again with the token, and is admitted.
    lab.client.run().unwrap();
    let Some(DatagramCommand::Send(initial)) = lab.client.take_command() else {
        panic!("Initial with the token")
    };
    let event = DatagramEvent::Datagram(Datagram::new(initial.into_parts().0, remote));
    assert!(matches!(lab.listener.deliver(event).unwrap(), Admit::Taken));
    assert_eq!(lab.listener.layer().sessions.len(), 1);
    assert!(lab.budget.used() >= 1 << 20);
}

/// The listener closes a connection and its close is lost. A millisecond
/// later the client, which never heard it, sends a packet in a new key
/// phase. The listener's one event slot holds the connection's `Opened`,
/// which nothing takes, so the listener keeps the connection after its
/// drain ends. Every timer the listener arms is one it acts on, and once
/// the drain is over it has none.
#[test]
fn a_drained_connection_held_by_a_full_event_slot_leaves_no_due_deadline() {
    let Lab {
        listener: mut server,
        mut client,
        ..
    } = Lab::new(1);
    let client_at: SocketAddr = "127.0.0.1:4444".parse().unwrap();
    let server_at: SocketAddr = "127.0.0.1:4433".parse().unwrap();
    for _ in 0..32 {
        client.run().unwrap();
        while hop(&mut client, &mut server, client_at, false) {}
        server.run().unwrap();
        while hop(&mut server, &mut client, server_at, false) {}
        while client.layer_mut().take_event().is_some() {}
        if client.layer().connected && server.layer().up.is_some() {
            break;
        }
    }
    assert!(client.layer().connected);
    assert!(matches!(server.layer().up, Some(MuxEvent::Opened(..))));
    let id = server.layer().sessions.ids().next().unwrap();

    let close = MuxCommand::from_op(MuxOp::Close(id, Closing::Done));
    assert!(matches!(server.command(close).unwrap(), Admit::Taken));
    server.run().unwrap();
    while hop(&mut server, &mut client, server_at, true) {}

    let later = server.now() + Duration::from_millis(1);
    client.set_now(later);
    server.set_now(later);
    let (_, connection) = client.layer_mut().connection.as_mut().unwrap();
    connection.force_key_update();
    connection.ping();
    client.run().unwrap();
    assert!(hop(&mut client, &mut server, client_at, false));

    for _ in 0..64 {
        server.run().expect("the listener keeps the timer rule");
        while hop(&mut server, &mut client, server_at, true) {}
        let Some(at) = server.deadline() else {
            break;
        };
        server.set_now(at);
    }
    assert_eq!(server.deadline(), None);
    let session = server.layer().sessions.get(id).expect("the slot holds it");
    assert!(session.layer.is_terminal(), "the drain ended");
    assert!(server.layer().up.is_some(), "the Opened is still not taken");
}
