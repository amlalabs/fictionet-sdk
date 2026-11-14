//! Tests that reach the layer's connection. The independent-peer crate
//! reuses `tests.rs` through the public API, so these live here.

use std::time::Duration;

use super::*;
use crate::stdlib::layer::{CommandOf, Driver, EventOf, LayerWorld, Lower, Side, Timetable};
use crate::stdlib::services::quic::tests::Pair;

#[test]
fn a_stuck_engine_timeout_refuses_an_already_armed_timer() {
    let mut entropy = fictionet::Stream::new(crate::Seed::from_u64(7));
    let (mut config, _, endpoint) = crate::stdlib::services::quic::tests::configs(false);
    let mut transport = quinn_proto::TransportConfig::default();
    transport.max_idle_timeout(None);
    config.transport_config(Arc::new(transport));
    let budget = Budget::new(8 << 20);
    let mut observer = crate::stdlib::layer::Discard;
    let mut timers = Timetable::new();
    let mut driver_world = LayerWorld::new(budget.limit());
    let layer = driver_world.enter(Instant::ZERO, |room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observer,
            &mut timers,
            room,
        );
        let shared = crate::stdlib::services::quic::tests::run_state(&mut env);
        QuicLayer::new(
            &ScopeSource::default(),
            &mut env,
            endpoint,
            None,
            1,
            |_| 0u32.into(),
            shared,
        )
        .unwrap()
    });
    let mut driver = Driver::new(layer, entropy, budget, Instant::ZERO);
    driver_world
        .enter(driver.now(), |room| {
            driver.with_layer(room, |layer, env| {
                layer.connect(env, config, "127.0.0.1:4433".parse().unwrap(), "localhost")
            })
        })
        .unwrap();
    assert!(matches!(
        driver_world.enter(driver.now(), |room| driver.take_command(room)),
        Some(DatagramCommand::Send(_))
    ));
    // The carrier holds its send completion. With no idle timeout, PTO
    // backoff eventually reaches its cap without another packet leaving.
    // Service time through another layer call while its timer remains armed.
    for _ in 0..64 {
        let Some(at) = driver.deadline() else {
            break;
        };
        assert!(at > driver.now());
        driver.set_now(at);
        driver_world.enter(driver.now(), |room| {
            driver.with_layer(room, |layer, env| {
                let now = layer.now(env);
                assert!(layer.schedule(env, now));
            })
        });
    }
    assert_eq!(driver.deadline(), None);
    assert!(matches!(
        driver_world.enter(driver.now(), |room| driver.run(room)),
        Err(crate::stdlib::layer::DriverError::Timer { .. })
    ));
}

#[test]
fn a_layer_that_ended_its_carrier_reports_no_deadline() {
    let mut pair = Pair::new();
    pair.handshake();
    pair.client
        .command(MuxCommand::control(ControlCommand::Close(
            VarInt::from_u32(0),
        )));
    pair.client
        .with_driver(|driver, room| driver.run(room))
        .unwrap();
    // A packet the server sent in a new key phase, before it heard the
    // close, reaches the closed client a millisecond later.
    let later = pair.client.driver.now() + Duration::from_millis(1);
    pair.client.driver.set_now(later);
    pair.server.driver.set_now(later);
    pair.server.with_driver(|driver, room| {
        driver.with_layer(room, |layer, _| {
            let (_, connection) = layer.connection.as_mut().unwrap();
            connection.force_key_update();
            connection.ping();
        })
    });
    pair.server
        .with_driver(|driver, room| driver.run(room))
        .unwrap();
    assert!(Pair::transfer(&mut pair.server, &mut pair.client, false));
    for _ in 0..20 {
        pair.client
            .with_driver(|driver, room| driver.run(room))
            .unwrap();
        while pair
            .client
            .with_driver(|driver, room| driver.with_layer(room, |layer, env| layer.take_event(env)))
            .is_some()
        {}
        while let Some(command) = pair
            .client
            .with_driver(|driver, room| driver.take_command(room))
        {
            match command {
                DatagramCommand::Send(_) => assert!(matches!(
                    pair.client
                        .with_driver(|driver, room| driver.deliver(room, DatagramEvent::Sent(1)))
                        .unwrap(),
                    Admit::Taken
                )),
                // The layer that ends its carrier keeps no timer, though
                // the engine still has the key update's.
                DatagramCommand::End => {
                    assert!(pair.client.with_driver(|driver, room| driver.with_layer(
                        room,
                        |layer, _| {
                            layer
                                .connection
                                .as_mut()
                                .unwrap()
                                .1
                                .poll_timeout()
                                .is_some()
                        }
                    )));
                    assert_eq!(pair.client.driver.deadline(), None);
                }
            }
        }
        if pair.client.driver.layer().is_terminal() {
            break;
        }
        let deadline = pair.client.driver.deadline().expect("drain timer");
        pair.client.driver.set_now(deadline);
    }
    assert!(pair.client.driver.layer().is_terminal());
    // Every deadline a layer reports is one its driver can work off.
    while let Some(deadline) = pair.client.driver.deadline() {
        pair.client.driver.set_now(deadline);
        let moved = pair
            .client
            .with_driver(|driver, room| driver.run(room))
            .unwrap();
        let next = pair.client.driver.deadline();
        assert!(moved || next.is_none_or(|next| next > deadline));
    }
}

/// Moves one datagram `from` sent to `to`, completing its send, as from
/// `source`. A `lost` one never arrives. Returns whether one was sent.
pub(super) fn hop<A, B>(
    from: &mut Driver<A>,
    from_world: &mut LayerWorld,
    to: &mut Driver<B>,
    to_world: &mut LayerWorld,
    source: SocketAddr,
    lost: bool,
) -> bool
where
    A: Layer<Lower = Datagrams<SocketAddr>>,
    B: Layer<Lower = Datagrams<SocketAddr>>,
    A::Error: core::fmt::Debug,
    B::Error: core::fmt::Debug,
{
    let Some(DatagramCommand::Send(datagram)) =
        from_world.enter(from.now(), |room| from.take_command(room))
    else {
        return false;
    };
    if datagram.wants_completion() {
        assert!(matches!(
            from_world
                .enter(from.now(), |room| from
                    .deliver(room, DatagramEvent::Sent(1)))
                .unwrap(),
            Admit::Taken
        ));
    }
    if !lost {
        let event = DatagramEvent::Datagram(Datagram::new(datagram.into_parts().0, source));
        assert!(matches!(
            to_world
                .enter(to.now(), |room| to.deliver(room, event))
                .unwrap(),
            Admit::Taken
        ));
    }
    true
}

/// An application on a QUIC connection that closes it once it is
/// connected, and is then done.
#[derive(Default)]
struct Closer {
    connected: bool,
    closed: bool,
}

impl Layer for Closer {
    type Lower = Quic;
    type Upper = crate::stdlib::layer::Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = core::convert::Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        event: EventOf<Quic>,
    ) -> Result<Admit<EventOf<Quic>>, Self::Error> {
        self.connected |= matches!(event, MuxEvent::Control(ControlEvent::Connected));
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: core::convert::Infallible,
    ) -> Result<Admit<core::convert::Infallible>, Self::Error> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<CommandOf<Quic>> {
        if !self.connected || self.closed {
            return None;
        }
        self.closed = true;
        Some(MuxCommand::control(ControlCommand::Close(
            VarInt::from_u32(0),
        )))
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<core::convert::Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.closed
    }
}

/// A chain whose application closed its QUIC connection lives while the
/// connection drains, with the drain's timers, and ends when the drain
/// does.
#[test]
fn a_chain_over_a_draining_connection_ends_with_the_drain() {
    let mut entropy = fictionet::Stream::new(crate::Seed::from_u64(7));
    let (client_config, server_config, endpoint) =
        crate::stdlib::services::quic::tests::configs(false);
    let scopes = ScopeSource::default();
    let client_at: SocketAddr = "127.0.0.1:4444".parse().unwrap();
    let server_at: SocketAddr = "127.0.0.1:4433".parse().unwrap();
    let layer = |entropy: &mut fictionet::Stream,
                 server: Option<Arc<quinn_proto::ServerConfig>>| {
        let budget = Budget::new(8 << 20);
        let mut observe = crate::stdlib::layer::Observations::new(0);
        let mut timers = Timetable::<()>::new();
        let mut world = LayerWorld::new(budget.limit());
        let layer = world.enter(Instant::ZERO, |room| {
            let mut env = Env::new(
                Instant::ZERO,
                entropy,
                &budget,
                &mut observe,
                &mut timers,
                room,
            );
            let shared = crate::stdlib::services::quic::tests::run_state(&mut env);
            QuicLayer::new(
                &scopes,
                &mut env,
                endpoint.clone(),
                server,
                16,
                |_| 0u32.into(),
                shared,
            )
            .unwrap()
        });
        (layer, budget, world)
    };
    let (quic, budget, mut client_world) = layer(&mut entropy, None);
    let mut client = Driver::new(
        crate::stdlib::layer::Chain::new(quic, Closer::default()),
        fictionet_buf::Fork::fork(&entropy),
        budget,
        Instant::ZERO,
    );
    client_world
        .enter(client.now(), |room| {
            client.with_layer(room, |chain, env| {
                env.scoped(chain.lower_mut(), Side::Lower, Lower, |quic, env| {
                    quic.connect(env, client_config.clone(), server_at, "localhost")
                })
            })
        })
        .unwrap();
    let mut server_entropy = entropy.child(fictionet::Label::Udp(server_at));
    let (quic, budget, mut server_world) =
        layer(&mut server_entropy, Some(Arc::new(server_config)));
    let mut server = Driver::new(
        quic,
        fictionet_buf::Fork::fork(&entropy),
        budget,
        Instant::ZERO,
    );

    let mut drained_alive = false;
    for _ in 0..1000 {
        let mut moved = client_world
            .enter(client.now(), |room| client.run(room))
            .expect("the chain keeps the deadline rule");
        moved |= server_world
            .enter(server.now(), |room| server.run(room))
            .unwrap();
        while server_world
            .enter(server.now(), |room| {
                server.with_layer(room, |layer, env| layer.take_event(env))
            })
            .is_some()
        {
            moved = true;
        }
        while hop(
            &mut client,
            &mut client_world,
            &mut server,
            &mut server_world,
            client_at,
            false,
        ) {
            moved = true;
        }
        while hop(
            &mut server,
            &mut server_world,
            &mut client,
            &mut client_world,
            server_at,
            false,
        ) {
            moved = true;
        }
        let chain = client.layer();
        if chain.upper().is_terminal() && !chain.lower().is_terminal() {
            assert!(!chain.is_terminal(), "the drain keeps the chain alive");
            drained_alive |= client.deadline().is_some();
        }
        if chain.is_terminal() {
            break;
        }
        if !moved {
            let next = [client.deadline(), server.deadline()]
                .into_iter()
                .flatten()
                .min()
                .expect("a drain timer");
            client.set_now(next);
            server.set_now(next);
        }
    }
    assert!(drained_alive, "the chain kept its timers while draining");
    assert!(client.layer().is_terminal(), "the drain ended");
    assert_eq!(client.deadline(), None);
}

/// How many resources a page has, and how large each is.
const RESOURCES: usize = 8;
const RESOURCE: usize = 32 * 1024;
/// Each way of a 20 ms round trip.
const ONE_WAY: Duration = Duration::from_millis(10);

/// The body of resource `index`.
fn resource(index: usize) -> Vec<u8> {
    (0..RESOURCE)
        .map(|i| (index as u64 * 7 + i as u64).wrapping_mul(37) as u8)
        .collect()
}

/// Serves `/<index>` with resource `index`.
struct Resources;

impl crate::stdlib::web::httpd::Handler for Resources {
    fn call(
        &self,
        request: crate::stdlib::web::Request,
        _: &mut crate::stdlib::web::httpd::Exchange<'_>,
    ) -> crate::stdlib::web::httpd::Reply {
        let index = request.head.path().trim_start_matches('/').parse().unwrap();
        crate::stdlib::web::httpd::Reply::Now(crate::stdlib::web::Response::new(
            resource(index).into(),
        ))
    }
}

/// The datagrams in flight one way, each with when it arrives, oldest
/// first: every one takes the same time.
#[derive(Default)]
struct Way(std::collections::VecDeque<(Instant, Chunk)>);

impl Way {
    /// Takes what `from` sends, completing each send, and notes whether it
    /// ended its carrier. Returns whether anything moved.
    fn take<L: Layer<Lower = Datagrams<SocketAddr>>>(
        &mut self,
        from: &mut Driver<L>,
        from_world: &mut LayerWorld,
        ended: &mut bool,
    ) -> bool
    where
        L::Error: core::fmt::Debug,
    {
        let mut moved = false;
        while let Some(command) = from_world.enter(from.now(), |room| from.take_command(room)) {
            moved = true;
            match command {
                DatagramCommand::Send(datagram) => {
                    let tracked = datagram.wants_completion();
                    self.0
                        .push_back((from.now() + ONE_WAY, datagram.into_parts().0));
                    if tracked {
                        assert!(matches!(
                            from_world
                                .enter(from.now(), |room| from
                                    .deliver(room, DatagramEvent::Sent(1)))
                                .unwrap(),
                            Admit::Taken
                        ));
                    }
                }
                DatagramCommand::End => *ended = true,
            }
        }
        moved
    }

    /// Delivers to `to`, as from `source`, what has arrived by `to`'s time.
    /// Returns whether anything moved.
    fn deliver<L: Layer<Lower = Datagrams<SocketAddr>>>(
        &mut self,
        to: &mut Driver<L>,
        to_world: &mut LayerWorld,
        source: SocketAddr,
    ) -> bool
    where
        L::Error: core::fmt::Debug,
    {
        let mut moved = false;
        while self.0.front().is_some_and(|(at, _)| *at <= to.now()) {
            let (at, payload) = self.0.pop_front().unwrap();
            let event = DatagramEvent::Datagram(Datagram::new(payload, source));
            match to_world
                .enter(to.now(), |room| to.deliver(room, event))
                .unwrap()
            {
                Admit::Taken => moved = true,
                Admit::Blocked(DatagramEvent::Datagram(datagram)) => {
                    // It waits for the layer to send what it holds.
                    self.0.push_front((at, datagram.into_parts().0));
                    break;
                }
                _ => panic!("the carrier refused a datagram"),
            }
        }
        moved
    }

    /// When the next datagram arrives.
    fn next(&self) -> Option<Instant> {
        self.0.front().map(|(at, _)| *at)
    }
}

/// A client fetching a page over HTTP/3, written against the QUIC layer.
struct Browser {
    /// The commands that open its streams, in order.
    openings: std::collections::VecDeque<Command>,
    /// Every stream it has, by id.
    children: std::collections::BTreeMap<ChildId, crate::stdlib::layer::Child>,
    /// What each stream has to send once it has the credit, and the
    /// credit it has.
    unsent: std::collections::BTreeMap<ChildId, (Chunk, u64)>,
    /// Each request stream's resource, and the response bytes so far.
    requests: std::collections::BTreeMap<ChildId, (usize, Vec<u8>)>,
    /// How many request streams it has opened.
    opened: usize,
    /// The resources it has whole.
    received: [bool; RESOURCES],
    encoder: crate::stdlib::protocols::qpack::Encoder,
}

impl Browser {
    fn new() -> Self {
        Self {
            openings: Default::default(),
            children: Default::default(),
            unsent: Default::default(),
            requests: Default::default(),
            opened: 0,
            received: [false; RESOURCES],
            encoder: crate::stdlib::protocols::qpack::Encoder::new(
                0,
                crate::stdlib::protocols::http3::MAX_FIELD_SECTION_SIZE,
            ),
        }
    }

    fn command(driver: &mut Driver<QuicLayer>, driver_world: &mut LayerWorld, command: Command) {
        assert!(matches!(
            driver_world
                .enter(driver.now(), |room| driver.command(room, command))
                .unwrap(),
            Admit::Taken
        ));
    }

    /// Handles what the connection reports. Returns whether anything moved.
    fn events(
        &mut self,
        seed: u64,
        driver: &mut Driver<QuicLayer>,
        driver_world: &mut LayerWorld,
    ) -> bool {
        use crate::stdlib::codec::Wire;
        use crate::stdlib::protocols::{http3, qpack};
        let mut moved = false;
        while let Some(event) = driver_world.enter(driver.now(), |room| {
            driver.with_layer(room, |layer, env| layer.take_event(env))
        }) {
            moved = true;
            match event {
                MuxEvent::Control(ControlEvent::Connected) => {
                    self.openings
                        .push_back(MuxCommand::control(ControlCommand::Open(Dir::Uni)));
                    for _ in 0..RESOURCES {
                        self.openings
                            .push_back(MuxCommand::control(ControlCommand::Open(Dir::Bi)));
                    }
                }
                MuxEvent::Control(ControlEvent::Lost(reason)) => {
                    panic!("seed {seed}: the connection was lost: {reason}")
                }
                MuxEvent::Opened(child, stream, _) => {
                    let id = child.id();
                    let mut bytes = Vec::new();
                    if stream.local && stream.id.dir() == Dir::Uni {
                        // The control stream, with its SETTINGS.
                        bytes.push(0);
                        http3::Frame::Settings(http3::Settings::default())
                            .write(&mut bytes)
                            .unwrap();
                    } else if stream.local {
                        let index = self.opened;
                        self.opened += 1;
                        let fields = [
                            qpack::Field::new(":method", "GET"),
                            qpack::Field::new(":scheme", "https"),
                            qpack::Field::new(":authority", "localhost"),
                            qpack::Field::new(":path", format!("/{index}")),
                        ];
                        let section = self.encoder.section(stream.id.into(), &fields).unwrap();
                        bytes = http3::Frame::headers(&section).unwrap().to_bytes().unwrap();
                        self.requests.insert(id, (index, Vec::new()));
                    }
                    Self::command(driver, driver_world, child.grant(1 << 16));
                    if !bytes.is_empty() {
                        let bytes = Chunk::copy_of(driver.budget(), &bytes).unwrap();
                        self.unsent.insert(id, (bytes, 0));
                    }
                    self.children.insert(id, child);
                }
                MuxEvent::Credit(id, credit) => {
                    let ready = self.unsent.get_mut(&id).is_some_and(|(bytes, have)| {
                        *have += credit;
                        *have >= bytes.len() as u64
                    });
                    if ready {
                        let (bytes, _) = self.unsent.remove(&id).unwrap();
                        let child = &self.children[&id];
                        Self::command(
                            driver,
                            driver_world,
                            child.send(StreamCommand::Write(bytes)),
                        );
                        if self.requests.contains_key(&id) {
                            Self::command(driver, driver_world, child.send(StreamCommand::End));
                        }
                    }
                }
                MuxEvent::Child(id, StreamEvent::Data(bytes)) => {
                    if let Some((_, response)) = self.requests.get_mut(&id) {
                        response.extend_from_slice(&bytes);
                    }
                    Self::command(
                        driver,
                        driver_world,
                        self.children[&id].grant(bytes.len() as u64),
                    );
                }
                MuxEvent::Child(id, StreamEvent::Ended) => {
                    if let Some((index, response)) = self.requests.remove(&id) {
                        self.received[index] = Self::whole(seed, index, &response);
                    }
                }
                _ => {}
            }
        }
        if let Some(command) = self.openings.pop_front() {
            match driver_world
                .enter(driver.now(), |room| driver.command(room, command))
                .unwrap()
            {
                Admit::Taken => moved = true,
                Admit::Blocked(command) => self.openings.push_front(command),
                _ => panic!("seed {seed}: the connection refused to open a stream"),
            }
        }
        moved
    }

    /// Whether `response`, a whole response stream, is a 200 with
    /// resource `index` as its body.
    fn whole(seed: u64, index: usize, mut response: &[u8]) -> bool {
        use crate::stdlib::codec::Prefixed;
        use crate::stdlib::protocols::{http3, qpack};
        let mut status = None;
        let mut body = Vec::new();
        while !response.is_empty() {
            let (frame, length) = http3::Frame::parse_prefix(response, &())
                .unwrap()
                .unwrap_or_else(|| panic!("seed {seed}: a response ends inside a frame"));
            response = &response[length..];
            match frame.unwrap() {
                http3::Frame::Headers(section) => {
                    let qpack::SectionResult::Fields { fields, .. } =
                        qpack::decode_section(&qpack::Table::new(0), 0, &section).unwrap()
                    else {
                        panic!("seed {seed}: the response head uses the dynamic table");
                    };
                    status = fields
                        .into_iter()
                        .find(|field| field.name == b":status")
                        .map(|field| field.value);
                }
                http3::Frame::Data(data) => body.extend(data),
                _ => {}
            }
        }
        status.as_deref() == Some(&b"200"[..]) && body == resource(index)
    }

    fn done(&self) -> bool {
        self.received.iter().all(|whole| *whole)
    }
}

/// One page over QUIC and HTTP/3 between a client and a server, each run
/// by its driver, with time moved from one deadline or arrival to the
/// next. Returns when both ends have ended their carriers. Panics, naming
/// the seed, when nothing is due and the exchange is not over, or when it
/// takes more rounds than any exchange of a page needs. Reports whether
/// the client ended its carrier with an engine timeout still armed.
fn page(seed: u64) -> bool {
    const ROUNDS: usize = 100_000;
    let entropy = fictionet::Stream::new(crate::Seed::from_u64(seed));
    let (mut client_config, mut server_config, endpoint) =
        crate::stdlib::services::quic::tests::configs_with_protocol(false, b"h3");
    // The engine's own windows, as a browser and a web server have them.
    let mut transport = quinn_proto::TransportConfig::default();
    transport
        .max_concurrent_bidi_streams(32u32.into())
        .max_concurrent_uni_streams(8u32.into());
    let transport = Arc::new(transport);
    client_config.transport_config(transport.clone());
    server_config.transport_config(transport);
    let scopes = ScopeSource::default();
    let client_at: SocketAddr = "127.0.0.1:4444".parse().unwrap();
    let server_at: SocketAddr = "127.0.0.1:4433".parse().unwrap();
    let layer = |entropy: &mut fictionet::Stream,
                 server: Option<Arc<quinn_proto::ServerConfig>>| {
        let budget = Budget::new(32 << 20);
        let mut observe = crate::stdlib::layer::Observations::new(0);
        let mut timers = Timetable::<()>::new();
        let mut world = LayerWorld::new(budget.limit());
        let layer = world.enter(Instant::ZERO, |room| {
            let mut env = Env::new(
                Instant::ZERO,
                entropy,
                &budget,
                &mut observe,
                &mut timers,
                room,
            );
            let shared = crate::stdlib::services::quic::tests::run_state(&mut env);
            QuicLayer::new(
                &scopes,
                &mut env,
                endpoint.clone(),
                server,
                64,
                |_| 0x100u32.into(),
                shared,
            )
            .unwrap()
        });
        (layer, budget, world)
    };
    let mut client_entropy = entropy.child(fictionet::Label::Udp(client_at));
    let (quic, budget, mut client_world) = layer(&mut client_entropy, None);
    let mut client = Driver::new(quic, client_entropy, budget, Instant::ZERO);
    client_world
        .enter(client.now(), |room| {
            client.with_layer(room, |quic, env| {
                quic.connect(env, client_config, server_at, "localhost")
            })
        })
        .unwrap();
    let mut server_entropy = entropy.child(fictionet::Label::Udp(server_at));
    let (quic, budget, mut server_world) =
        layer(&mut server_entropy, Some(Arc::new(server_config)));
    let http3 = crate::stdlib::web::httpd::Responder::new(Resources).http3(&scopes);
    let mut server = Driver::new(
        crate::stdlib::layer::Chain::new(quic, http3),
        server_entropy,
        budget,
        Instant::ZERO,
    );
    let mut browser = Browser::new();
    let (mut up, mut down) = (Way::default(), Way::default());
    let (mut client_ended, mut server_ended) = (false, false);
    let mut closing = false;
    let mut ended_with_timeout = false;
    for _ in 0..ROUNDS {
        let was_ended = client_ended;
        let mut moved = up.deliver(&mut server, &mut server_world, client_at)
            | down.deliver(&mut client, &mut client_world, server_at)
            | client_world
                .enter(client.now(), |room| client.run(room))
                .unwrap()
            | server_world
                .enter(server.now(), |room| server.run(room))
                .unwrap()
            | browser.events(seed, &mut client, &mut client_world)
            | up.take(&mut client, &mut client_world, &mut client_ended)
            | down.take(&mut server, &mut server_world, &mut server_ended);
        if browser.done() && !closing {
            closing = true;
            moved = true;
            server_world.enter(server.now(), |room| {
                server.with_layer(room, |layer, _| {
                    let (_, connection) = layer.lower_mut().connection.as_mut().unwrap();
                    connection.force_key_update();
                    connection.ping();
                })
            });
            Browser::command(
                &mut client,
                &mut client_world,
                MuxCommand::control(ControlCommand::Close(0x100u32.into())),
            );
        }
        if client_ended && !was_ended {
            ended_with_timeout = client_world.enter(client.now(), |room| {
                client.with_layer(room, |layer, _| {
                    layer
                        .connection
                        .as_mut()
                        .is_some_and(|(_, c)| c.poll_timeout().is_some())
                })
            });
            assert_eq!(client.deadline(), None, "seed {seed}: the carrier ended");
        }
        if client_ended && server_ended {
            assert!(browser.done(), "seed {seed}: the page is incomplete");
            return ended_with_timeout;
        }
        if moved || client.woken() || server.woken() {
            continue;
        }
        let now = client.now();
        let next = [client.deadline(), server.deadline(), up.next(), down.next()]
            .into_iter()
            .flatten()
            .min()
            .unwrap_or_else(|| panic!("seed {seed}: nothing is due and the page is not over"));
        assert!(next > now, "seed {seed}: time does not move from {now:?}");
        client.set_now(next);
        server.set_now(next);
    }
    panic!("seed {seed}: the page took more than {ROUNDS} rounds");
}

/// A page and its resources over QUIC and HTTP/3, with a 20 ms round trip
/// and no loss, ends with both carriers ended for every seed from 0 to 99.
/// The peer updates keys as the client closes: its packet in flight leaves
/// a timer the closed layer would not serve. The test checks that at least one seed still
/// ends its carrier with the engine's timeout armed, so it keeps covering
/// that case.
#[test]
fn a_page_over_http3_completes_for_every_seed() {
    let ended_with_timeout = (0..100).filter(|&seed| page(seed)).count();
    assert!(
        ended_with_timeout > 0,
        "no seed ended its carrier with an engine timeout still armed"
    );
    eprintln!("{ended_with_timeout} seeds ended their carriers with an engine timeout still armed");
}
