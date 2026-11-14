use super::*;
use crate::stdlib::codec::HeapBound;
use crate::stdlib::layer::{ChildReport, Observations, Timetable};
use crate::stdlib::protocols::ssh::transport::PublicKey;
use fictionet::stdlib::layer::ScopeSource;

// A packet boundary with completed negotiation, for connection-layer tests.
struct Packets {
    negotiated: transport::Negotiated,
    rekeying: bool,
    events: std::collections::VecDeque<transport::Event>,
}
impl Audit for Packets {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.events.audit(held);
    }
}

/// Algorithms a stand-in transport reports.
fn negotiated() -> transport::Negotiated {
    use crate::stdlib::protocols::ssh::transport::{Cipher, Compression, HostAlgorithm, Kex};
    transport::Negotiated {
        kex: Kex::Curve25519,
        host: HostAlgorithm::Ed25519,
        incoming: Cipher::Chacha20Poly1305,
        outgoing: Cipher::Chacha20Poly1305,
        incoming_mac: None,
        outgoing_mac: None,
        incoming_compression: Compression::None,
        outgoing_compression: Compression::None,
    }
}

/// The blob of the Ed25519 host key from `seed`.
fn host_blob(seed: u8) -> Vec<u8> {
    HostKey::ed25519_from_seed([seed; 32])
        .unwrap()
        .public_key()
        .to_vec()
}

/// The host key the stand-in transport's exchange was signed with: the
/// tests' host key, from seed 7.
static HOST: std::sync::LazyLock<Vec<u8>> = std::sync::LazyLock::new(|| host_blob(7));

impl PacketTransport for Packets {
    fn start(&mut self, _: [u8; 32], _: &mut Vec<u8>) -> Result<(), TransportError> {
        Ok(())
    }
    fn push(&mut self, _: &Budget, bytes: &[u8]) -> usize {
        bytes.len()
    }
    fn end(&mut self) {}
    fn poll_ready(&self) -> bool {
        !self.events.is_empty()
    }
    fn poll(
        &mut self,
        _: &Budget,
        _: &mut Vec<u8>,
        _: &mut dyn FnMut(transport::Observation),
    ) -> Result<Option<transport::Event>, transport::Failure> {
        let event = self.events.pop_front();
        if matches!(event, Some(transport::Event::Established { .. })) {
            self.rekeying = false;
        }
        Ok(event)
    }
    fn state(&self) -> TransportState<'_> {
        if self.rekeying {
            return TransportState::Rekeying {
                session_id: b"session",
                host_key: &HOST,
            };
        }
        TransportState::Established {
            session_id: b"session",
            host_key: &HOST,
            negotiated: &self.negotiated,
        }
    }
    fn needs_rekey(&self) -> bool {
        false
    }
    fn rekey(&mut self, _: &mut Vec<u8>) -> Result<(), TransportError> {
        Ok(())
    }
    fn write_packet(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        out.extend_from_slice(payload);
        Ok(())
    }
    fn authentication_requested(&mut self, _: &mut Vec<u8>) -> Result<(), TransportError> {
        Ok(())
    }
    fn proof_cost(
        &self,
        _: &[u8],
        _: &dyn Fn(&[u8]) -> Option<PublicKey<'_>>,
    ) -> transport::ProofCost {
        transport::ProofCost {
            scratch: 0,
            packet: 0,
        }
    }
    fn prove_host_keys(
        &mut self,
        _: &[u8],
        _: &dyn Fn(&[u8]) -> Option<PublicKey<'_>>,
        _: &mut Vec<u8>,
    ) -> Result<bool, TransportError> {
        Ok(false)
    }
    fn disconnect(
        &mut self,
        _: ssh::DisconnectReason,
        _: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        out.push(1);
        Ok(())
    }
}

fn layer() -> Ssh<tests::Observed, Packets> {
    Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(Config::new(
            Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
            ssh::Identification::new("2.0", "test", None).unwrap(),
        )),
        Arc::new(tests::Observed(std::sync::Mutex::new(Vec::new()))),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    )
}

/// Processes `payload` as the layer does, with room in the budget for it.
fn paid(
    layer: &mut Ssh<tests::Observed, Packets>,
    sequence: u32,
    payload: &[u8],
    env: &mut SshEnv<'_>,
) -> Result<(), Error> {
    match layer.packet(sequence, payload, env)? {
        Handled::Done => Ok(()),
        Handled::Waiting => panic!("the budget has room for the packet"),
    }
}

/// Takes `message` as if it had just been parsed, charged what it holds.
fn take(
    layer: &mut Ssh<tests::Observed, Packets>,
    message: wire::Message,
    env: &mut SshEnv<'_>,
) -> Result<(), Error> {
    let parsed = env.budget().charge(message.heap()).unwrap();
    match layer.connection_message(Owned::new(message, parsed), env)? {
        Handled::Done => Ok(()),
        Handled::Waiting => panic!("the budget has room for the message"),
    }
}

/// An authenticated account name, charged on `budget`.
fn guest(budget: &Budget) -> Owned<Vec<u8>> {
    Owned::new(b"guest".to_vec(), budget.charge("guest".len()).unwrap())
}

#[test]
fn local_close_retires_the_child_before_peer_acknowledgment() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
    let mut env = Env::new(
        Instant::ZERO,
        &mut entropy,
        &budget,
        &mut observations,
        &mut timers, room.reborrow());
    layer.user = Some(guest(&budget));
    take(
        &mut layer,
        wire::Message::ChannelOpen {
            sender: 3,
            window: 1024,
            max_packet: 1024,
            kind: wire::OpenKind::Session,
        },
        &mut env,
    )
    .unwrap();
    let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
        panic!("opening missing")
    };
    layer.channels.get_mut(child.id()).unwrap().confirmed = true;
    assert!(
        layer
            .on_command(&mut env, child.send(ChannelCommand::Close))
            .unwrap()
            .moved()
    );
    assert!(
        matches!(layer.take_urgent(&mut env), Some(MuxEvent::Child(id, ChannelEvent::Stream(StreamEvent::Reset))) if id == child.id())
    );
    assert!(layer.channels.contains(child.id()));
    layer.take_command(&mut env);
    assert!(
        layer
            .on_command(&mut env, child.send(ChannelCommand::Reply(true)))
            .unwrap()
            .moved()
    );
    assert!(layer.take_command(&mut env).is_none());
    take(&mut layer, wire::Message::Close(0), &mut env).unwrap();
    assert!(!layer.channels.contains(child.id()));
    assert!(layer.take_command(&mut env).is_none());
    });
}

#[test]
fn local_eof_is_sent_once() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        layer.user = Some(guest(&budget));
        take(
            &mut layer,
            wire::Message::ChannelOpen {
                sender: 3,
                window: 1024,
                max_packet: 1024,
                kind: wire::OpenKind::Session,
            },
            &mut env,
        )
        .unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        assert!(
            layer
                .on_command(
                    &mut env,
                    child.send(ChannelCommand::Stream(StreamCommand::End))
                )
                .unwrap()
                .moved()
        );
        layer.take_command(&mut env);
        assert!(
            layer
                .on_command(
                    &mut env,
                    child.send(ChannelCommand::Stream(StreamCommand::End))
                )
                .is_err()
        );
        assert!(layer.take_command(&mut env).is_none());
    });
}

#[test]
fn authentication_and_reserved_capacity_precede_confirmation() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        let open = wire::Message::ChannelOpen {
            sender: 3,
            window: 1024,
            max_packet: 1024,
            kind: wire::OpenKind::Session,
        }
        .to_bytes()
        .unwrap();
        paid(&mut layer, 0, &open, &mut env).unwrap();
        assert!(layer.take_event(&mut env).is_none());
        assert!(layer.channels.is_empty());
        layer.take_command(&mut env);
        assert!(layer.room(&budget));
        layer.user = Some(guest(&budget));
        paid(&mut layer, 1, &open, &mut env).unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        assert!(
            layer
                .on_command(&mut env, child.send(ChannelCommand::Accept(true)))
                .unwrap()
                .moved()
        );
        assert!(!layer.advance(&mut env).unwrap());
        assert!(layer.take_command(&mut env).is_none());
        assert!(
            layer
                .on_command(&mut env, child.grant(1024))
                .unwrap()
                .moved()
        );
        assert!(layer.advance(&mut env).unwrap());
        let Some(StreamCommand::Write(data)) = layer.take_command(&mut env) else {
            panic!("confirmation missing")
        };
        let wire::Message::ChannelOpenConfirmation { window, .. } =
            wire::Message::parse(&data).unwrap()
        else {
            panic!("unexpected response")
        };
        assert!(u64::from(window) <= layer.channels.get(child.id()).unwrap().receive);
    });
}

#[test]
fn partial_wire_completions_credit_each_child_write_once() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
    let mut env = Env::new(
        Instant::ZERO,
        &mut entropy,
        &budget,
        &mut observations,
        &mut timers, room.reborrow());
    layer.user = Some(guest(&budget));
    take(
        &mut layer,
        wire::Message::ChannelOpen {
            sender: 3,
            window: 1024,
            max_packet: 1024,
            kind: wire::OpenKind::Session,
        },
        &mut env,
    )
    .unwrap();
    let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
        panic!("opening missing")
    };
    assert!(
        layer
            .flights
            .push_back(Flight {
                bytes: 2,
                child: None,
            })
            .is_ok()
    );
    assert!(
        layer
            .flights
            .push_back(Flight {
                bytes: 5,
                child: Some((child.id(), 3)),
            })
            .is_ok()
    );
    for n in [2, 4] {
        assert!(
            layer
                .on_event(&mut env, StreamEvent::Written(n))
                .unwrap()
                .moved()
        );
        assert!(layer.take_event(&mut env).is_none());
    }
    assert!(
        layer
            .on_event(&mut env, StreamEvent::Written(1))
            .unwrap()
            .moved()
    );
    assert!(
        matches!(layer.take_event(&mut env), Some(MuxEvent::Child(id, ChannelEvent::Stream(StreamEvent::Written(3)))) if id == child.id())
    );
    assert!(layer.take_event(&mut env).is_none());
    assert!(layer.on_event(&mut env, StreamEvent::Written(1)).is_err());
    assert!(layer.take_event(&mut env).is_none());
    });
}

#[test]
fn control_disconnects_while_channel_commands_wait() {
    let mut layer = layer();
    let control = layer.control();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        layer.user = Some(guest(&budget));
        take(
            &mut layer,
            wire::Message::ChannelOpen {
                sender: 3,
                window: 1024,
                max_packet: 1024,
                kind: wire::OpenKind::Session,
            },
            &mut env,
        )
        .unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        layer.channels.get_mut(child.id()).unwrap().confirmed = true;
        // Output not yet handed to the byte stream holds back channel commands.
        assert!(layer.room(&budget));
        seal(&mut layer.out, &mut layer.transport, b"pending").unwrap();
        let write = child.send(ChannelCommand::Stream(StreamCommand::Write(Bytes::unpaid(
            b"data".to_vec(),
        ))));
        assert!(!layer.on_command(&mut env, write).unwrap().moved());
        control.disconnect();
        assert!(layer.advance(&mut env).unwrap());
        assert!(layer.is_terminal());
        assert!(matches!(
            layer.take_command(&mut env),
            Some(StreamCommand::Write(_))
        ));
        assert!(matches!(
            layer.take_command(&mut env),
            Some(StreamCommand::End)
        ));
    });
}

#[test]
fn control_drain_reads_only_window_adjustments_and_closes() {
    let mut layer = layer();
    let control = layer.control();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        layer.user = Some(guest(&budget));
        let open = |sender| {
            wire::Message::ChannelOpen {
                sender,
                window: 1024,
                max_packet: 1024,
                kind: wire::OpenKind::Session,
            }
            .to_bytes()
            .unwrap()
        };
        paid(&mut layer, 0, &open(3), &mut env).unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        let channel = layer.channels.get_mut(child.id()).unwrap();
        channel.confirmed = true;
        channel.receive = 1024;
        channel.advertised = 1024;
        let (number, window) = (channel.wire, channel.window);

        control.drain();
        paid(&mut layer, 1, &open(4), &mut env).unwrap();
        assert!(layer.take_event(&mut env).is_none());
        assert_eq!(layer.channels.ids().count(), 1);
        let data = wire::Message::Data {
            recipient: number,
            data: b"after hangup".to_vec(),
        };
        paid(&mut layer, 2, &data.to_bytes().unwrap(), &mut env).unwrap();
        assert!(layer.take_event(&mut env).is_none());
        let adjust = wire::Message::WindowAdjust {
            recipient: number,
            bytes: 10,
        };
        paid(&mut layer, 3, &adjust.to_bytes().unwrap(), &mut env).unwrap();
        assert!(layer.channels.get(child.id()).unwrap().window > window);
        assert!(!layer.is_terminal());
        let close = wire::Message::Close(number).to_bytes().unwrap();
        paid(&mut layer, 4, &close, &mut env).unwrap();
        assert!(layer.is_terminal());
    });
}

fn open(sender: u32) -> Vec<u8> {
    wire::Message::ChannelOpen {
        sender,
        window: 1024,
        max_packet: 1024,
        kind: wire::OpenKind::Session,
    }
    .to_bytes()
    .unwrap()
}

/// A channel the budget cannot hold now is refused for resource shortage,
/// without taking a channel number: the packet's parse fits, but not the
/// opening's copy of a long account name. The connection goes on and
/// opens the next channel once memory frees. A channel the children above
/// refuse gets the cause they give: resource shortage for memory,
/// prohibited for their limit on channels.
#[test]
fn a_channel_without_memory_is_refused_and_the_connection_goes_on() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        let user = b"u".repeat(1000);
        let name = budget.charge(user.len()).unwrap();
        layer.user = Some(Owned::new(user, name));
        // Room for the packet's parse; everything else is held elsewhere.
        let parse = wire::Message::most_heap_of(&open(3));
        let elsewhere = budget
            .charge(budget.limit() - budget.used() - parse)
            .unwrap();
        assert!(matches!(
            layer.packet(0, &open(3), &mut env).unwrap(),
            Handled::Done
        ));
        assert!(layer.take_event(&mut env).is_none());
        assert!(layer.channels.is_empty());
        assert!(!layer.is_terminal());
        // The packet transport writes payloads as they are.
        let Some(StreamCommand::Write(reply)) = layer.take_command(&mut env) else {
            panic!("refusal missing")
        };
        assert!(matches!(
            wire::Message::parse(&reply).unwrap(),
            wire::Message::ChannelOpenFailure {
                recipient: 3,
                reason: 4,
                ..
            }
        ));
        drop(elsewhere);
        assert!(layer.room(&budget));
        paid(&mut layer, 1, &open(4), &mut env).unwrap();
        let Some(MuxEvent::Opened(child, opening, max)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        assert_eq!(opening.channel, 0);
        // A channel the children above refuse for want of memory is refused
        // for resource shortage too; one past their limit is prohibited.
        let full = Budget::new(4096);
        let squeezed = full.clone();
        let no_memory = children(8).budgets(move |_, _, _| squeezed.clone());
        let elsewhere = full.charge(full.limit()).unwrap();
        let opened = MuxEvent::Opened(child, opening, max);
        assert_eq!(
            refused(&mut layer, &mut env, no_memory, opened),
            (4, Closing::ResourceShortage)
        );
        drop(elsewhere);
        paid(&mut layer, 2, &open(5), &mut env).unwrap();
        let opened = layer.take_event(&mut env).expect("opening missing");
        assert_eq!(
            refused(&mut layer, &mut env, children(0), opened),
            (1, Closing::Prohibited)
        );
        assert!(layer.channels.is_empty());
        assert!(!layer.is_terminal());
    });
}

/// A channel layer that takes everything and says nothing.
struct Quiet;
impl Layer for Quiet {
    type Lower = ChannelPort;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = std::convert::Infallible;
    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        _: ChannelEvent,
    ) -> Result<Admit<ChannelEvent>, std::convert::Infallible> {
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: std::convert::Infallible,
    ) -> Result<Admit<std::convert::Infallible>, std::convert::Infallible> {
        match command {}
    }
    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<ChannelCommand> {
        None
    }
    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<std::convert::Infallible> {
        None
    }
}

type QuietChildren = crate::stdlib::layer::Driver<Children<Quiet, Top, Owned<channel::Opening>>>;

/// Children of at most `limit` channels, as a connection's sessions are.
fn children(limit: usize) -> Children<Quiet, Top, Owned<channel::Opening>> {
    Children::new(limit, u64::from(WINDOW), |_, _, _| Some(Quiet))
}

/// Hands the connection's `opened` channel to `children`, which refuse
/// it, and their close to the connection. Returns the reason the peer
/// was told and the cause Children reported.
fn refused(
    layer: &mut Ssh<tests::Observed, Packets>,
    env: &mut SshEnv<'_>,
    children: Children<Quiet, Top, Owned<channel::Opening>>,
    opened: MuxEvent<ChannelPort, Top, Owned<channel::Opening>>,
) -> (u32, Closing) {
    let mut driver: QuietChildren = crate::stdlib::layer::Driver::new(
        children,
        crate::Stream::new(crate::Seed::from_u64(2)),
        Budget::new(1 << 20),
        Instant::ZERO,
    );
    assert!(matches!(driver.deliver(opened), Ok(Admit::Taken)));
    let reported = driver
        .observations()
        .drain()
        .find_map(|report| match report {
            ChildReport::Refused(_, why) => Some(why),
            _ => None,
        })
        .expect("Children reported the refusal");
    let close = driver.take_command().expect("Children closed the channel");
    let MuxOp::Close(id, why) = *close.op() else {
        panic!("Children closed the channel")
    };
    assert_eq!(why, reported, "the close carries the reported cause");
    assert!(layer.on_command(env, close).unwrap().moved());
    assert!(matches!(layer.take_event(&mut env), Some(MuxEvent::Closed(gone)) if gone == id));
    let Some(StreamCommand::Write(reply)) = layer.take_command(env) else {
        panic!("refusal missing")
    };
    let wire::Message::ChannelOpenFailure { reason, .. } = wire::Message::parse(&reply).unwrap()
    else {
        panic!("the peer is told the channel is refused")
    };
    (reason, reported)
}

/// A channel the children take and then give up on before it is
/// confirmed is refused as failed to connect; one confirmed is closed,
/// whatever the cause, since CLOSE carries none.
#[test]
fn a_failed_channel_is_refused_before_confirmation_and_closed_after() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        layer.user = Some(guest(&budget));
        fn take_opened(
            layer: &mut Ssh<tests::Observed, Packets>,
            sender: u32,
            env: &mut SshEnv<'_>,
        ) -> crate::stdlib::layer::Child {
            paid(layer, sender, &open(sender), env).unwrap();
            let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
                panic!("opening missing")
            };
            child
        }
        let unconfirmed = take_opened(&mut layer, 3, &mut env);
        let id = unconfirmed.id();
        assert!(
            layer
                .on_command(&mut env, unconfirmed.close(Closing::Failed))
                .unwrap()
                .moved()
        );
        assert!(matches!(layer.take_event(&mut env), Some(MuxEvent::Closed(gone)) if gone == id));
        let Some(StreamCommand::Write(reply)) = layer.take_command(&mut env) else {
            panic!("refusal missing")
        };
        assert!(matches!(
            wire::Message::parse(&reply).unwrap(),
            wire::Message::ChannelOpenFailure {
                recipient: 3,
                reason: 2,
                ..
            }
        ));
        let confirmed = take_opened(&mut layer, 4, &mut env);
        layer.channels.get_mut(confirmed.id()).unwrap().confirmed = true;
        assert!(
            layer
                .on_command(&mut env, confirmed.close(Closing::Failed))
                .unwrap()
                .moved()
        );
        let Some(StreamCommand::Write(reply)) = layer.take_command(&mut env) else {
            panic!("close missing")
        };
        assert!(matches!(
            wire::Message::parse(&reply).unwrap(),
            wire::Message::Close(4)
        ));
    });
}

/// A decoded packet the budget cannot pay to process waits, unparsed and
/// unchanged, and goes on once memory frees: the connection does not fail
/// for want of memory.
#[test]
fn a_packet_without_memory_waits_for_it() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        layer.user = Some(guest(&budget));
        let payload = open(3);
        let decoded = Owned::new(payload.clone(), budget.charge(payload.capacity()).unwrap());
        assert!(layer.pending_packets.push_back((0, decoded)).is_ok());
        let elsewhere = budget.charge(budget.limit() - budget.used()).unwrap();
        let used = budget.used();
        assert!(!layer.advance(&mut env).unwrap());
        assert_eq!(layer.pending_packets.len(), 1);
        assert!(layer.take_event(&mut env).is_none());
        assert!(!layer.is_terminal());
        assert_eq!(budget.used(), used);
        drop(elsewhere);
        assert!(layer.advance(&mut env).unwrap());
        assert_eq!(layer.pending_packets.len(), 0);
        assert!(matches!(
            layer.take_event(&mut env),
            Some(MuxEvent::Opened(..))
        ));
    });
}

fn rekey_packets(
    layer: &mut Ssh<tests::Observed, Packets>,
    budget: &Budget,
    count: u32,
    size: usize,
) {
    layer.started = true;
    layer.transport.rekeying = true;
    for sequence in 0..count {
        let charge = budget.charge(size).unwrap();
        layer.transport.events.push_back(transport::Event::Packet {
            sequence,
            payload: Owned::new(vec![200; size], charge),
        });
    }
    layer
        .transport
        .events
        .push_back(transport::Event::Established { rekey: true });
}

fn rekey_replies(layer: &mut Ssh<tests::Observed, Packets>, env: &mut SshEnv<'_>, count: u32) {
    assert!(layer.advance(env).unwrap());
    for sequence in 0..count {
        assert!(layer.advance(env).unwrap());
        let Some(StreamCommand::Write(reply)) = layer.take_command(env) else {
            panic!("request was not answered");
        };
        assert!(
            matches!(ssh::Message::parse(&reply).unwrap(), ssh::Message::Unimplemented(answer) if answer == sequence)
        );
        assert!(
            layer
                .on_event(env, StreamEvent::Written(reply.len() as u64))
                .unwrap()
                .moved()
        );
    }
    assert!(!layer.is_terminal());
    assert!(!layer.advance(env).unwrap());
}

#[test]
fn rekey_holds_many_packets_until_their_ordered_replies_can_be_sent() {
    rekey_holds_packets(257, 1);
}

#[test]
fn rekey_holds_large_payloads_until_their_ordered_replies_can_be_sent() {
    rekey_holds_packets(65, 8192);
}

fn rekey_holds_packets(count: u32, size: usize) {
    let mut layer = layer();
    let budget = Budget::new(8 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        rekey_packets(&mut layer, &budget, count, size);
        for _ in 0..count {
            assert!(layer.advance(&mut env).unwrap());
            assert!(layer.take_command(&mut env).is_none());
            assert!(!layer.is_terminal());
        }
        rekey_replies(&mut layer, &mut env, count);
    });
}

#[test]
fn rekey_waits_for_queue_memory_without_taking_the_packet() {
    let mut layer = layer();
    let budget = Budget::new(8 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        rekey_packets(&mut layer, &budget, 129, 1);
        for _ in 0..128 {
            assert!(layer.advance(&mut env).unwrap());
        }
        let elsewhere = budget.charge(budget.limit() - budget.used()).unwrap();
        let used = budget.used();
        assert!(!layer.advance(&mut env).unwrap());
        assert!(!layer.is_terminal());
        assert_eq!(budget.used(), used);
        assert!(matches!(
            layer.transport.events.front(),
            Some(transport::Event::Packet { sequence: 128, .. })
        ));
        drop(elsewhere);
        assert!(layer.advance(&mut env).unwrap());
        rekey_replies(&mut layer, &mut env, 129);
    });
}

fn service_request() -> Vec<u8> {
    ssh::Message::ServiceRequest("ssh-userauth".into())
        .to_bytes()
        .unwrap()
}

fn userauth(user: &str, method: auth::Method) -> Vec<u8> {
    userauth_for(user, "ssh-connection", method)
}

fn userauth_for(user: &str, service: &str, method: auth::Method) -> Vec<u8> {
    auth::Request {
        user: user.into(),
        service: service.into(),
        method,
    }
    .to_bytes()
    .unwrap()
}

fn password(user: &str) -> Vec<u8> {
    userauth(
        user,
        auth::Method::Password {
            password: b"secret".to_vec(),
            new_password: None,
        },
    )
}

/// What authenticating keeps is charged for what it holds, and nothing
/// else stays charged: while the client authenticates, the user name it
/// gave and the service it named; once it has, the account it
/// authenticated as alone, in the room the name was charged. Every
/// packet's parse and copies were given back.
#[test]
fn authenticating_keeps_only_the_account_name_charged() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        let before = budget.used();
        let user = "u".repeat(300);
        paid(&mut layer, 0, &service_request(), &mut env).unwrap();
        assert_eq!(budget.used(), before);
        paid(
            &mut layer,
            1,
            &userauth(&user, auth::Method::None),
            &mut env,
        )
        .unwrap();
        let pending = layer.auth_user.as_ref().expect("the name the client gave");
        let service = layer.auth_service.as_ref().expect("the service it named");
        assert_eq!(pending.charged(), Heap::heap(&**pending));
        assert_eq!(service.charged(), Heap::heap(&**service));
        assert_eq!(
            budget.used(),
            before + Heap::heap(&**pending) + Heap::heap(&**service)
        );
        paid(&mut layer, 2, &password(&user), &mut env).unwrap();
        assert!(layer.auth_user.is_none() && layer.auth_service.is_none());
        assert!(layer.challenge.is_none());
        let signed_in = layer.user.as_ref().expect("authenticated");
        assert_eq!(signed_in.charged(), Heap::heap(&**signed_in));
        assert_eq!(budget.used(), before + Heap::heap(&**signed_in));
    });
}

/// The account a client authenticates as is what the server's
/// [`UserNames`] reads from the name its first request gave, not the
/// whole name: one that gave `ubuntu:a` and logs in as `ubuntu:b` is
/// `ubuntu`, as OpenSSH's user is the name before its style.
#[test]
fn the_authenticated_account_is_the_name_without_its_style() {
    /// The account ends at a colon.
    struct Styled;
    impl UserNames for Styled {
        fn account<'a>(&self, name: &'a [u8]) -> Option<&'a [u8]> {
            Some(name.split(|&byte| byte == b':').next().unwrap_or(name))
        }
    }
    let mut config = Config::new(
        Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
        ssh::Identification::new("2.0", "test", None).unwrap(),
    );
    config.user_names = Arc::new(Styled);
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(config),
        Arc::new(tests::Observed(std::sync::Mutex::new(Vec::new()))),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        paid(&mut layer, 0, &service_request(), &mut env).unwrap();
        paid(
            &mut layer,
            1,
            &userauth("ubuntu:a", auth::Method::None),
            &mut env,
        )
        .unwrap();
        paid(&mut layer, 2, &password("ubuntu:b"), &mut env).unwrap();
        assert_eq!(
            layer.user.as_deref().map(Vec::as_slice),
            Some(&b"ubuntu"[..])
        );
    });
}

/// A packet is taken once the budget has room for its parse and what
/// handling it copies, all of it within a few copies of the packet: a
/// request of any size, not 64 heap bytes per byte of it. Until then it
/// waits, and each wait changes nothing: no state, no observation, no
/// output and no charge.
#[test]
fn a_packet_waits_unchanged_until_its_parse_and_copies_fit() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        paid(&mut layer, 0, &service_request(), &mut env).unwrap();
        let observed = layer.handler.0.lock().unwrap().len();
        let written = layer.out.as_ref().unwrap().len();
        let request = password(&"u".repeat(2000));
        let mut room = 0;
        loop {
            let elsewhere = budget
                .charge(budget.limit() - budget.used() - room)
                .unwrap();
            let used = budget.used();
            match layer.packet(1, &request, &mut env).unwrap() {
                Handled::Done => break,
                Handled::Waiting => {
                    assert_eq!(budget.used(), used, "a wait holds nothing");
                    assert_eq!(layer.auth_requests, 0);
                    assert!(layer.auth_user.is_none() && layer.user.is_none());
                    assert_eq!(layer.handler.0.lock().unwrap().len(), observed);
                    assert_eq!(layer.out.as_ref().unwrap().len(), written);
                }
            }
            drop(elsewhere);
            room += 1;
        }
        assert!(layer.user.is_some());
        assert!(
            room <= 4 * request.len(),
            "{room} bytes of room to take {} bytes",
            request.len()
        );
    });
}

/// What a channel opening and a channel request hold moves on charged
/// for exactly what it holds, and once both are dropped nothing they
/// took stays charged.
#[test]
fn openings_and_channel_requests_are_charged_what_they_hold() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        layer.user = Some(guest(&budget));
        let before = budget.used();
        let open = wire::Message::ChannelOpen {
            sender: 3,
            window: 1024,
            max_packet: 1024,
            kind: wire::OpenKind::DirectTcpIp(wire::TcpIp {
                host: "example.com".into(),
                port: 80,
                originator: "10.0.0.1".into(),
                originator_port: 5000,
            }),
        };
        paid(&mut layer, 0, &open.to_bytes().unwrap(), &mut env).unwrap();
        let Some(MuxEvent::Opened(_, opening, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        assert_eq!(opening.charged(), opening.heap());
        let request = wire::Message::ChannelRequest {
            recipient: opening.channel,
            want_reply: true,
            request: wire::SessionRequest::Pty {
                terminal: "xterm-256color".into(),
                dimensions: wire::Dimensions::default(),
                modes: vec![
                    wire::TerminalMode {
                        opcode: 53,
                        value: 1,
                    };
                    30
                ],
            },
        };
        paid(&mut layer, 1, &request.to_bytes().unwrap(), &mut env).unwrap();
        let Some(MuxEvent::Child(_, ChannelEvent::Request { request, .. })) =
            layer.take_event(&mut env)
        else {
            panic!("request missing")
        };
        assert_eq!(request.charged(), request.heap());
        assert_eq!(budget.used(), before + opening.heap() + request.heap());
        drop((opening, request));
        assert_eq!(budget.used(), before);
    });
}

/// Channel output is copied for its message and for the observer before
/// it is sealed. Without room for both copies the write waits, changing
/// nothing; with it, the write goes out and the copies are given back.
#[test]
fn channel_output_waits_for_its_copies() {
    let mut layer = layer();
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        layer.user = Some(guest(&budget));
        paid(&mut layer, 0, &open(3), &mut env).unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        let channel = layer.channels.get_mut(child.id()).unwrap();
        channel.confirmed = true;
        channel.granted = 1024;
        let data = vec![b'x'; 600];
        let write = || {
            child.send(ChannelCommand::Stream(StreamCommand::Write(Bytes::unpaid(
                data.clone(),
            ))))
        };
        let elsewhere = budget
            .charge(budget.limit() - budget.used() - (2 * data.len() - 1))
            .unwrap();
        let used = budget.used();
        assert!(!layer.on_command(&mut env, write()).unwrap().moved());
        assert_eq!(budget.used(), used);
        assert_eq!(layer.channels.get(child.id()).unwrap().granted, 1024);
        assert!(!layer.out_pending());
        drop(elsewhere);
        let elsewhere = budget
            .charge(budget.limit() - budget.used() - 2 * data.len())
            .unwrap();
        let used = budget.used();
        assert!(layer.on_command(&mut env, write()).unwrap().moved());
        assert_eq!(budget.used(), used, "the copies were given back");
        assert!(layer.out_pending());
        drop(elsewhere);
    });
}

/// Challenges each keyboard-interactive login once, and accepts its
/// answers.
struct Challenging;
impl Handler for Challenging {
    type Session = tests::NoSession;
    fn authenticate(&self, _: &Context<'_>, attempt: &AuthAttempt<'_>) -> AuthDecision {
        if attempt.responses.is_some() {
            return AuthDecision::Accept;
        }
        AuthDecision::Challenge {
            name: String::new(),
            instruction: String::new(),
            prompts: vec![auth::Prompt {
                text: "Password: ".into(),
                echo: false,
            }],
        }
    }
    fn open(&self, _: &Context<'_>, _: &SessionRequest, _: &mut Output) -> Option<Self::Session> {
        None
    }
}

/// A challenged request is kept with the charge its parse made, for what
/// it holds; the answers give it back, and once authenticated only the
/// account name stays charged. An answer that comes without room waits,
/// with the challenge still kept.
#[test]
fn a_challenge_keeps_its_request_charged_until_answered() {
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(Config::new(
            Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
            ssh::Identification::new("2.0", "test", None).unwrap(),
        )),
        Arc::new(Challenging),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        let before = budget.used();
        let user = "u".repeat(500);
        let take = |layer: &mut Ssh<Challenging, Packets>, payload: &[u8], env: &mut SshEnv<'_>| {
            layer.packet(0, payload, env).unwrap()
        };
        assert!(matches!(
            take(&mut layer, &service_request(), &mut env),
            Handled::Done
        ));
        let start = userauth(
            &user,
            auth::Method::KeyboardInteractive {
                language: String::new(),
                submethods: String::new(),
            },
        );
        assert!(matches!(take(&mut layer, &start, &mut env), Handled::Done));
        let (request, count) = layer.challenge.as_ref().expect("challenged");
        assert_eq!(*count, 1);
        assert_eq!(request.charged(), Heap::heap(&**request));
        let names = Heap::heap(&**layer.auth_user.as_ref().unwrap())
            + Heap::heap(&**layer.auth_service.as_ref().unwrap());
        assert_eq!(budget.used(), before + request.charged() + names);
        let answers = auth::Message::InfoResponse(vec![b"secret".to_vec()])
            .to_bytes()
            .unwrap();
        let elsewhere = budget.charge(budget.limit() - budget.used()).unwrap();
        assert!(matches!(
            take(&mut layer, &answers, &mut env),
            Handled::Waiting
        ));
        assert!(layer.challenge.is_some() && layer.user.is_none());
        drop(elsewhere);
        assert!(matches!(
            take(&mut layer, &answers, &mut env),
            Handled::Done
        ));
        assert!(layer.challenge.is_none());
        let signed_in = layer.user.as_ref().expect("authenticated");
        assert_eq!(budget.used(), before + Heap::heap(&**signed_in));
    });
}

/// RFC 4254 section 5.3: a channel stays open for the peer until it has
/// our CLOSE. What it sent before that (data, a request, EOF) arrives
/// after we closed. It is dropped, nothing is answered on the closed
/// channel, and the connection and its other channels go on.
#[test]
fn what_the_peer_sent_before_our_close_arrived_is_dropped() {
    let mut layer = layer();
    let budget = Budget::unlimited();
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        layer.user = Some(guest(&budget));
        take(
            &mut layer,
            wire::Message::ChannelOpen {
                sender: 3,
                window: 1024,
                max_packet: 1024,
                kind: wire::OpenKind::Session,
            },
            &mut env,
        )
        .unwrap();
        let Some(MuxEvent::Opened(child, _, _)) = layer.take_event(&mut env) else {
            panic!("opening missing")
        };
        let channel = layer.channels.get_mut(child.id()).unwrap();
        channel.confirmed = true;
        channel.receive = 1024;
        channel.advertised = 1024;
        assert!(
            layer
                .on_command(&mut env, child.send(ChannelCommand::Close))
                .unwrap()
                .moved()
        );
        assert!(layer.take_urgent(&mut env).is_some());
        assert!(layer.take_command(&mut env).is_some(), "our CLOSE");
        let late = [
            wire::Message::Data {
                recipient: 0,
                data: b"late".to_vec(),
            },
            wire::Message::ExtendedData {
                recipient: 0,
                kind: 1,
                data: b"late".to_vec(),
            },
            wire::Message::ChannelRequest {
                recipient: 0,
                want_reply: true,
                request: wire::SessionRequest::WindowChange(wire::Dimensions {
                    columns: 80,
                    rows: 24,
                    pixel_width: 0,
                    pixel_height: 0,
                }),
            },
            wire::Message::Eof(0),
        ];
        for message in late {
            take(&mut layer, message, &mut env).expect("the peer had not seen our CLOSE");
        }
        assert!(
            layer.take_event(&mut env).is_none(),
            "nothing reaches the retired child"
        );
        assert!(
            layer.take_command(&mut env).is_none(),
            "nothing is answered on a closed channel"
        );
        take(&mut layer, wire::Message::Close(0), &mut env).unwrap();
        assert!(!layer.channels.contains(child.id()));
        assert!(
            layer.take_command(&mut env).is_none(),
            "CLOSE was sent once"
        );
    });
}

/// Rejects every attempt after a delay.
struct Slow;
impl Handler for Slow {
    type Session = tests::NoSession;
    fn authenticate(&self, _: &Context<'_>, _: &AuthAttempt<'_>) -> AuthDecision {
        AuthDecision::Reject {
            methods: vec![AuthMethod::Password],
            partial_success: false,
            delay: Duration::from_secs(1),
        }
    }
    fn open(&self, _: &Context<'_>, _: &SessionRequest, _: &mut Output) -> Option<Self::Session> {
        None
    }
}

/// RFC 4252 section 5: a client may send several requests without
/// waiting for the replies, and the server answers each in turn. A
/// request that arrives while an earlier failure waits out its delay
/// waits behind it; it does not end the connection.
#[test]
fn a_request_sent_before_the_last_failure_waits_for_it() {
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(Config::new(
            Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
            ssh::Identification::new("2.0", "test", None).unwrap(),
        )),
        Arc::new(Slow),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        for (sequence, payload) in [service_request(), password("guest"), password("guest")]
            .into_iter()
            .enumerate()
        {
            let decoded = Owned::new(payload.clone(), budget.charge(payload.capacity()).unwrap());
            assert!(
                layer
                    .pending_packets
                    .push_back((sequence as u32, decoded))
                    .is_ok()
            );
        }
        let mut replies = Vec::new();
        let mut step = |layer: &mut Ssh<Slow, Packets>, env: &mut SshEnv<'_>| {
            let progressed = layer.advance(env).expect("the connection goes on");
            while let Some(StreamCommand::Write(bytes)) = layer.take_command(env) {
                replies.push(bytes.to_vec()[0]);
            }
            progressed
        };
        while step(&mut layer, &mut env) {}
        assert_eq!(layer.pending_packets.len(), 1, "the second request waits");
        for second in 1..=2 {
            let now = Instant::ZERO + Duration::from_secs(second);
            assert_eq!(
                timers.get(&Timer::Failure),
                Some(now),
                "each failure waits out its delay"
            );
            let due = timers.take_due(now).expect("the failure is due");
            let mut later = Env::new(
                now,
                &mut entropy,
                &budget,
                &mut observations,
                &mut timers,
                room.reborrow(),
            );
            layer.on_timer(&mut later, due).unwrap();
            while step(&mut layer, &mut later) {}
        }
        assert_eq!(layer.pending_packets.len(), 0);
        assert_eq!(timers.get(&Timer::Failure), None, "no failure waits");
        assert_eq!(
            replies,
            [ssh::msg::SERVICE_ACCEPT, 51, 51],
            "a failure for each request, in order"
        );
        assert!(!layer.is_terminal());
    });
}

/// Accepts only a public key whose signature verified.
struct Verifying;
impl Handler for Verifying {
    type Session = tests::NoSession;
    fn authenticate(&self, _: &Context<'_>, attempt: &AuthAttempt<'_>) -> AuthDecision {
        if attempt.signature_verified {
            return AuthDecision::Accept;
        }
        AuthDecision::Reject {
            methods: vec![AuthMethod::PublicKey],
            partial_success: false,
            delay: Duration::ZERO,
        }
    }
    fn open(&self, _: &Context<'_>, _: &SessionRequest, _: &mut Output) -> Option<Self::Session> {
        None
    }
}

/// RFC 4252 section 7: a signature that is not correct fails the request
/// with USERAUTH_FAILURE; the client may go on to another key or method.
#[test]
fn a_signature_that_does_not_verify_is_answered_with_failure() {
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(Config::new(
            Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
            ssh::Identification::new("2.0", "test", None).unwrap(),
        )),
        Arc::new(Verifying),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        let string = |parts: &[&[u8]]| {
            let mut out = Vec::new();
            for part in parts {
                ssh::SshString(part.to_vec()).write(&mut out).unwrap();
            }
            out
        };
        let forged = userauth(
            "guest",
            auth::Method::PublicKey {
                algorithm: "ssh-ed25519".into(),
                key: string(&[b"ssh-ed25519", &[1; 32]]),
                host_key: None,
                flag: 1,
                signature: Some(string(&[b"ssh-ed25519", &[2; 64]])),
            },
        );
        let mut replies = Vec::new();
        for payload in [service_request(), forged, password("guest")] {
            // Room for the reply, as each step makes sure of first.
            assert!(layer.room(&budget));
            assert!(matches!(
                layer
                    .packet(0, &payload, &mut env)
                    .expect("the connection goes on"),
                Handled::Done
            ));
            while let Some(StreamCommand::Write(bytes)) = layer.take_command(&mut env) {
                replies.push(bytes.to_vec()[0]);
            }
        }
        assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, 51, 51]);
        assert!(layer.user.is_none() && !layer.is_terminal());
    });
}

/// A host-bound public key request (OpenSSH's PROTOCOL section 2.5)
/// naming `host_key`, signed by a user key over the stand-in transport's
/// session identifier, as a client bound to that host key signs it.
fn signed_hostbound(host_key: &[u8]) -> Vec<u8> {
    use ring::signature::{Ed25519KeyPair, KeyPair};
    let pair = Ed25519KeyPair::from_seed_unchecked(&[5; 32]).unwrap();
    let string = |parts: &[&[u8]]| {
        let mut out = Vec::new();
        for part in parts {
            ssh::SshString(part.to_vec()).write(&mut out).unwrap();
        }
        out
    };
    let mut request = auth::Request {
        user: "guest".into(),
        service: "ssh-connection".into(),
        method: auth::Method::PublicKey {
            algorithm: "ssh-ed25519".into(),
            key: string(&[b"ssh-ed25519", pair.public_key().as_ref()]),
            host_key: Some(host_key.to_vec()),
            flag: 1,
            signature: Some(Vec::new()),
        },
    };
    let prefix = request.to_bytes().unwrap();
    let signed = [&string(&[b"session"])[..], &prefix[..prefix.len() - 4]].concat();
    let signature = string(&[b"ssh-ed25519", pair.sign(&signed).as_ref()]);
    if let auth::Method::PublicKey { signature: s, .. } = &mut request.method {
        *s = Some(signature);
    }
    request.to_bytes().unwrap()
}

/// A host-bound signature counts only for the host key the exchange was
/// signed with: one that names it logs in, and one that names another
/// host's key, or a blob that is no key, ends the connection though its
/// signature verifies, so a signature a client made for another server is
/// never taken here.
#[test]
fn a_hostbound_signature_for_another_host_key_ends_the_connection() {
    for (named, logs_in) in [
        (host_blob(7), true),
        (host_blob(8), false),
        (b"host".to_vec(), false),
    ] {
        let mut layer = Ssh::with_transport(
            &ScopeSource::default(),
            Arc::new(Config::new(
                Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
                ssh::Identification::new("2.0", "test", None).unwrap(),
            )),
            Arc::new(Verifying),
            Arc::new(ConnInfo::default()),
            Packets {
                negotiated: negotiated(),
                rekeying: false,
                events: Default::default(),
            },
        );
        let budget = Budget::new(4 << 20);
        let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
        let mut observations = Observations::new(8);
        let mut timers: Timetable<Timer> = Timetable::new();
        let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
        world.enter(Instant::ZERO, |mut room| {
            let mut env = Env::new(
                Instant::ZERO,
                &mut entropy,
                &budget,
                &mut observations,
                &mut timers,
                room.reborrow(),
            );
            assert!(layer.reserve(&budget) && layer.room(&budget));
            layer.started = true;
            assert!(matches!(
                layer.packet(0, &service_request(), &mut env),
                Ok(Handled::Done)
            ));
            while layer.take_command(&mut env).is_some() {}
            assert!(layer.room(&budget));
            let answered = layer.packet(1, &signed_hostbound(&named), &mut env);
            assert_eq!(answered.is_ok(), logs_in, "{named:?}");
            assert_eq!(layer.user.is_some(), logs_in, "{named:?}");
        });
    }
}

/// Takes passwords for `ssh-connection` only, as a server must (RFC 4252
/// section 5), and keeps whether each attempt was for it.
struct ConnectionOnly(std::sync::Mutex<Vec<bool>>);
impl Handler for ConnectionOnly {
    type Session = tests::NoSession;
    fn authenticate(&self, _: &Context<'_>, attempt: &AuthAttempt<'_>) -> AuthDecision {
        self.0.lock().unwrap().push(attempt.service_available);
        if attempt.service_available
            && matches!(attempt.request.method, auth::Method::Password { .. })
        {
            return AuthDecision::Accept;
        }
        AuthDecision::Reject {
            methods: vec![AuthMethod::Password],
            partial_success: false,
            delay: Duration::ZERO,
        }
    }
    fn open(&self, _: &Context<'_>, _: &SessionRequest, _: &mut Output) -> Option<Self::Session> {
        None
    }
}

/// The farewells a server said, each fault's users and services kept.
#[derive(Default)]
struct Said(std::sync::Mutex<Vec<[Vec<u8>; 4]>>);
impl Farewells for Said {
    fn farewell(&self, fault: Fault<'_>) -> Farewell {
        let Fault::Changed { from, to } = fault else {
            panic!("only a change is said farewell to here: {fault:?}");
        };
        self.0
            .lock()
            .unwrap()
            .push([from.user, from.service, to.user, to.service].map(<[u8]>::to_vec));
        Plain.farewell(fault)
    }
}

/// Feeds `payloads` to a fresh layer with `handler` and `farewells`, one
/// step each, and gives the message number of each reply, the error that
/// ended the connection if one did, and whether it ended.
fn authenticate<H: Handler>(
    handler: Arc<H>,
    farewells: Arc<Said>,
    user_names: Arc<dyn UserNames>,
    payloads: &[Vec<u8>],
) -> (Vec<u8>, Option<Error>, bool) {
    authenticate_with(
        handler,
        farewells,
        |config| config.user_names = user_names,
        payloads,
    )
}

/// [`authenticate`], with `configure` run on the server's configuration.
fn authenticate_with<H: Handler>(
    handler: Arc<H>,
    farewells: Arc<Said>,
    configure: impl FnOnce(&mut Config),
    payloads: &[Vec<u8>],
) -> (Vec<u8>, Option<Error>, bool) {
    let mut config = Config::new(
        Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
        ssh::Identification::new("2.0", "test", None).unwrap(),
    );
    config.farewells = farewells;
    configure(&mut config);
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(config),
        handler,
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut env = Env::new(
        Instant::ZERO,
        &mut entropy,
        &budget,
        &mut observations,
        &mut timers,
    );
    assert!(layer.reserve(&budget));
    layer.started = true;
    let mut replies = Vec::new();
    for (sequence, payload) in payloads.iter().enumerate() {
        assert!(layer.room(&budget));
        match layer.packet(sequence as u32, payload, &mut env) {
            Ok(Handled::Done) => {}
            Ok(Handled::Waiting) => panic!("the budget has room for the packet"),
            Err(error) => return (replies, Some(error), true),
        }
        while let Some(StreamCommand::Write(bytes)) = layer.take_command(&mut env) {
            replies.push(bytes[0]);
        }
        if layer.ended {
            break;
        }
    }
    (replies, None, layer.ended)
}

/// RFC 4252 section 5: every authentication request must name the user
/// and service the first one named. A request that names another ends
/// the connection with the farewell for the change, which names both;
/// the same request again is answered as before.
#[test]
fn a_change_of_user_or_service_ends_the_connection_with_its_farewell() {
    let none = || auth::Method::None;
    for (second, change) in [
        (userauth("ubuntu", none()), None),
        (
            userauth("root", none()),
            Some(["ubuntu", "ssh-connection", "root", "ssh-connection"]),
        ),
        (
            userauth_for("ubuntu", "x", none()),
            Some(["ubuntu", "ssh-connection", "ubuntu", "x"]),
        ),
    ] {
        let said = Arc::new(Said::default());
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let payloads = [service_request(), userauth("ubuntu", none()), second];
        let (replies, error, ended) =
            authenticate(handler, said.clone(), Arc::new(Plain), &payloads);
        assert!(error.is_none(), "{error:?}");
        let said = said.0.lock().unwrap().clone();
        match change {
            None => {
                assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, 51, 51]);
                assert!(said.is_empty() && !ended);
            }
            Some(change) => {
                // The stand-in transport writes a DISCONNECT as its number.
                assert_eq!(
                    replies,
                    [ssh::msg::SERVICE_ACCEPT, 51, ssh::msg::DISCONNECT]
                );
                assert_eq!(said, [change.map(|part| part.as_bytes().to_vec())]);
                assert!(ended);
            }
        }
    }
}

/// The account a request is for is what the server's [`UserNames`] reads
/// from its user name, any bytes as C strings are read
/// ([`ssh::Strings::Cstrings`]), and a change of account is found from
/// the fields a request starts with, before its method's are read: a
/// request for another account that stops after its method's name gets
/// the change's farewell, and one for the same account that does is
/// refused. A name the reader refuses ends the connection.
#[test]
fn a_change_is_found_by_account_before_the_method_is_read() {
    /// The account ends at a colon.
    struct Styled;
    impl UserNames for Styled {
        fn account<'a>(&self, name: &'a [u8]) -> Option<&'a [u8]> {
            Some(name.split(|&byte| byte == b':').next().unwrap_or(name))
        }
    }
    let styled = |config: &mut Config| {
        config.strings = ssh::Strings::Cstrings;
        config.user_names = Arc::new(Styled);
    };
    /// A request from `user` by `method`, with none of its fields.
    fn bare(user: &[u8], method: &str) -> Vec<u8> {
        let mut payload = vec![50];
        for field in [user, b"ssh-connection", method.as_bytes()] {
            payload.extend_from_slice(&(field.len() as u32).to_be_bytes());
            payload.extend_from_slice(field);
        }
        payload
    }
    let connection = b"ssh-connection".as_slice();
    let failure = 51;
    for (first, second, change) in [
        (bare(b"ubuntu:a", "none"), bare(b"ubuntu:b", "none"), None),
        (bare(b"ubuntu:a", "none"), bare(b"ubuntu", "none"), None),
        (
            bare(b"ubuntu:a", "none"),
            bare(b"root:a", "none"),
            Some([b"ubuntu".as_slice(), connection, b"root", connection]),
        ),
        (
            bare(b"ubuntu", "none"),
            bare(b"root", "password"),
            Some([b"ubuntu".as_slice(), connection, b"root", connection]),
        ),
        (
            bare(&[0xff], "none"),
            bare(&[0x7f], "none"),
            Some([[0xff].as_slice(), connection, &[0x7f], connection]),
        ),
    ] {
        let said = Arc::new(Said::default());
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let payloads = [service_request(), first, second];
        let (replies, error, ended) = authenticate_with(handler, said.clone(), styled, &payloads);
        assert!(error.is_none(), "{error:?}");
        let said = said.0.lock().unwrap().clone();
        match change {
            None => {
                assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, failure, failure]);
                assert!(said.is_empty() && !ended);
            }
            Some(change) => {
                // The stand-in transport writes a DISCONNECT as its number.
                assert_eq!(
                    replies,
                    [ssh::msg::SERVICE_ACCEPT, failure, ssh::msg::DISCONNECT]
                );
                assert_eq!(said, [change.map(<[u8]>::to_vec)]);
                assert!(ended);
            }
        }
    }
    for payloads in [
        [
            service_request(),
            bare(b"ubuntu", "none"),
            bare(b"ubuntu", "password"),
        ],
        [
            service_request(),
            bare(b"ubuntu", "none"),
            bare(b"ub\0untu", "none"),
        ],
    ] {
        let said = Arc::new(Said::default());
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (_, error, ended) = authenticate_with(handler, said.clone(), styled, &payloads);
        assert!(error.is_some() && ended);
        assert!(said.0.lock().unwrap().is_empty());
    }
    let handler = Arc::new(ConnectionOnly(Default::default()));
    let payloads = [service_request(), bare(&[0xff], "none")];
    let (_, error, _) = authenticate(handler, Arc::default(), Arc::new(Plain), &payloads);
    assert!(error.is_some(), "Plain takes only UTF-8 names");
}

/// A request's head as the client sent it: `user`, `service` and
/// `method`, with nothing after them.
fn head_only(user: &[u8], service: &[u8], method: &[u8]) -> Vec<u8> {
    let mut payload = vec![50];
    for field in [user, service, method] {
        payload.extend_from_slice(&(field.len() as u32).to_be_bytes());
        payload.extend_from_slice(field);
    }
    payload
}

/// The service and method names are read by the server's
/// [`Strings`](ssh::Strings), before anything else is looked at: read as
/// C strings, which drop a NUL at the end and take any other bytes
/// without NUL, they read
/// `ssh-connection` with a NUL after it as `ssh-connection`, so a second
/// request that names it is no change, and takes a service that is not a
/// name, a method name with a NUL after it and an empty one, each failed
/// and the connection going on. [`Plain`] reads them as names, and ends
/// the connection for each.
#[test]
fn service_and_method_names_are_read_by_the_servers_names() {
    let connection = b"ssh-connection".as_slice();
    for request in [
        head_only(b"ubuntu", b"ssh-connection\0", b"none"),
        head_only(b"ubuntu", connection, b"none\0"),
        head_only(b"ubuntu", connection, b""),
        head_only(b"ubuntu", b"ssh connection", b"none"),
    ] {
        let payloads = [
            service_request(),
            request.clone(),
            head_only(b"ubuntu", connection, b"none"),
        ];
        let said = Arc::new(Said::default());
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (replies, error, ended) = authenticate_with(
            handler,
            said.clone(),
            |config| config.strings = ssh::Strings::Cstrings,
            &payloads,
        );
        assert!(error.is_none(), "{error:?}");
        let space = request.windows(14).any(|w| w == b"ssh connection");
        if space {
            // A service that is not `ssh-connection` is a change from it.
            assert_eq!(
                replies,
                [ssh::msg::SERVICE_ACCEPT, 51, ssh::msg::DISCONNECT]
            );
            assert!(ended);
        } else {
            assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, 51, 51]);
            assert!(said.0.lock().unwrap().is_empty() && !ended);
        }

        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (_, error, ended) =
            authenticate(handler, Arc::default(), Arc::new(Plain), &payloads[..2]);
        assert!(error.is_some() && ended, "Plain takes only names");
    }
}

/// RFC 4252 section 5 lets a server fail a method it does not support.
/// One the server does not run ([`Config::methods`]) is handed to the
/// handler as [`auth::Method::Other`], its fields never read, so a
/// request that stops after the method's name, or whose fields are ones
/// the method would refuse, is failed and the connection goes on. One
/// the server runs is read by its fields, and such a request ends it.
#[test]
fn a_method_the_server_does_not_run_is_failed_unread() {
    let connection = b"ssh-connection".as_slice();
    let mut odd = head_only(b"ubuntu", connection, b"keyboard-interactive");
    for field in [b"".as_slice(), &[0xff]] {
        odd.extend_from_slice(&(field.len() as u32).to_be_bytes());
        odd.extend_from_slice(field);
    }
    let requests = [
        head_only(b"ubuntu", connection, b"keyboard-interactive"),
        odd,
        head_only(b"ubuntu", connection, b"password"),
    ];
    for request in requests {
        let named = request.windows(8).any(|w| w == b"password");
        let runs = if named {
            AuthMethod::Password
        } else {
            AuthMethod::KeyboardInteractive
        };
        let payloads = [service_request(), request.clone()];
        let observed = Arc::new(tests::Observed(Default::default()));
        let (replies, error, ended) = authenticate_with(
            observed.clone(),
            Arc::default(),
            |config| config.methods.retain(|method| *method != runs),
            &payloads,
        );
        assert!(error.is_none(), "{error:?}");
        assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, 51]);
        assert!(!ended);
        let (_, fields) = auth::Head::split(&request).unwrap();
        assert!(observed.0.lock().unwrap().iter().any(|event| matches!(
            event,
            Event::Authentication {
                request: auth::Request {
                    method: auth::Method::Other { name, data },
                    ..
                },
                ..
            } if name.as_slice() == runs.name().as_bytes() && data.as_slice() == fields
        )));

        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (_, error, ended) = authenticate_with(handler, Arc::default(), |_| {}, &payloads);
        assert!(error.is_some() && ended, "a method the server runs is read");
    }
}

/// The failure that reaches [`Config::max_attempts`] is answered with the
/// farewell for [`Fault::Attempts`] in place of its USERAUTH_FAILURE; the
/// first `none` does not count.
#[test]
fn the_failure_that_reaches_the_limit_gets_the_farewell() {
    let none = || head_only(b"ubuntu", b"ssh-connection", b"none");
    let plain = |config: &mut Config| config.farewells = Arc::new(Plain);
    for (count, ends) in [(7, true), (6, false)] {
        let payloads = [vec![service_request()], vec![none(); count]].concat();
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (replies, error, ended) = authenticate_with(handler, Arc::default(), plain, &payloads);
        assert!(error.is_none(), "{error:?}");
        let mut expected = vec![ssh::msg::SERVICE_ACCEPT];
        expected.extend([51].repeat(6));
        if ends {
            expected.push(ssh::msg::DISCONNECT);
        }
        assert_eq!(replies, expected);
        assert_eq!(ended, ends);
    }
}

/// Under [`NoneMethod::Once`] the server runs `none` only the first time:
/// a later `none` request is for a method it does not run, failed with
/// its fields never read, so one with bytes after its name is failed and
/// the connection goes on. The first is read, and with bytes after its
/// name ends the connection, as under [`NoneMethod::Always`] every one
/// does.
#[test]
fn none_runs_as_often_as_the_server_says() {
    let connection = b"ssh-connection".as_slice();
    let none = head_only(b"ubuntu", connection, b"none");
    let trailing = [&none[..], &[0]].concat();
    for (runs, payloads, read) in [
        (
            NoneMethod::Once,
            [service_request(), none.clone(), trailing.clone()],
            true,
        ),
        (
            NoneMethod::Always,
            [service_request(), none.clone(), trailing.clone()],
            false,
        ),
        (
            NoneMethod::Once,
            [service_request(), trailing.clone(), none.clone()],
            false,
        ),
    ] {
        let handler = Arc::new(ConnectionOnly(Default::default()));
        let (replies, error, ended) = authenticate_with(
            handler,
            Arc::default(),
            |config| config.none = runs,
            &payloads,
        );
        if read {
            assert!(error.is_none(), "{error:?}");
            assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT, 51, 51]);
            assert!(!ended);
        } else {
            assert!(error.is_some() && ended, "{runs:?}");
        }
    }
}

/// RFC 4252 section 5: a first request for a service the server does not
/// run is answered like any other, the handler told it cannot succeed,
/// and a later one for `ssh-connection` is a change that ends the
/// connection. A handler that accepts a request for another service
/// anyway is never obeyed: the connection ends without success.
#[test]
fn a_request_for_another_service_never_succeeds() {
    let password = || auth::Method::Password {
        password: b"secret".to_vec(),
        new_password: None,
    };
    let said = Arc::new(Said::default());
    let handler = Arc::new(ConnectionOnly(Default::default()));
    let payloads = [
        service_request(),
        userauth_for("ubuntu", "x", password()),
        userauth_for("ubuntu", "x", password()),
        userauth("ubuntu", password()),
    ];
    let (replies, error, ended) =
        authenticate(handler.clone(), said.clone(), Arc::new(Plain), &payloads);
    assert!(error.is_none(), "{error:?}");
    assert_eq!(
        replies,
        [ssh::msg::SERVICE_ACCEPT, 51, 51, ssh::msg::DISCONNECT]
    );
    assert_eq!(*handler.0.lock().unwrap(), [false, false]);
    assert_eq!(
        *said.0.lock().unwrap(),
        [["ubuntu", "x", "ubuntu", "ssh-connection"].map(|part| part.as_bytes().to_vec())]
    );
    assert!(ended);

    let observed = Arc::new(tests::Observed(Default::default()));
    let payloads = [service_request(), userauth_for("ubuntu", "x", password())];
    let (replies, error, ended) =
        authenticate(observed, Arc::default(), Arc::new(Plain), &payloads);
    assert_eq!(replies, [ssh::msg::SERVICE_ACCEPT]);
    assert!(error.is_some() && ended);
}

/// With a failure the handler delays, as the honeypot's are, the failure
/// that reaches [`Config::max_attempts`] is answered with the farewell for
/// [`Fault::Attempts`] once its delay has passed, in place of its
/// USERAUTH_FAILURE, and the request queued after it is never read.
#[test]
fn a_delayed_failure_that_reaches_the_limit_gets_the_farewell() {
    let mut config = Config::new(
        Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap())),
        ssh::Identification::new("2.0", "test", None).unwrap(),
    );
    config.max_attempts = 2;
    config.farewells = Arc::new(Plain);
    let mut layer = Ssh::with_transport(
        &ScopeSource::default(),
        Arc::new(config),
        Arc::new(Slow),
        Arc::new(ConnInfo::default()),
        Packets {
            negotiated: negotiated(),
            rekeying: false,
            events: Default::default(),
        },
    );
    let budget = Budget::new(4 << 20);
    let mut entropy = crate::Stream::new(crate::Seed::from_u64(1));
    let mut observations = Observations::new(8);
    let mut timers: Timetable<Timer> = Timetable::new();
    let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
    world.enter(Instant::ZERO, |mut room| {
        let mut env = Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut observations,
            &mut timers,
            room.reborrow(),
        );
        assert!(layer.reserve(&budget) && layer.room(&budget));
        layer.started = true;
        for (sequence, payload) in [
            service_request(),
            password("guest"),
            password("guest"),
            password("guest"),
        ]
        .into_iter()
        .enumerate()
        {
            let decoded = Owned::new(payload.clone(), budget.charge(payload.capacity()).unwrap());
            assert!(
                layer
                    .pending_packets
                    .push_back((sequence as u32, decoded))
                    .is_ok()
            );
        }
        let mut replies = Vec::new();
        let mut step = |layer: &mut Ssh<Slow, Packets>, env: &mut SshEnv<'_>| {
            let progressed = layer.advance(env).expect("the connection goes on");
            while let Some(StreamCommand::Write(bytes)) = layer.take_command(env) {
                replies.push(bytes[0]);
            }
            progressed
        };
        while step(&mut layer, &mut env) {}
        // Each delayed failure is a timer; the farewell ends the connection,
        // which leaves none armed.
        while let Some(at) = timers.next() {
            let due = timers
                .take_due(at)
                .expect("the next timer is due at its time");
            let mut later = Env::new(
                at,
                &mut entropy,
                &budget,
                &mut observations,
                &mut timers,
                room.reborrow(),
            );
            layer.on_timer(&mut later, due).unwrap();
            while !layer.ended && step(&mut layer, &mut later) {}
        }
        assert_eq!(
            replies,
            [ssh::msg::SERVICE_ACCEPT, 51, ssh::msg::DISCONNECT]
        );
        assert!(layer.ended);
    });
}

/// The login grace is a timer armed when the connection starts.
/// Authenticating disarms it, and the connection goes on past the grace;
/// a connection that has not authenticated when it goes off is ended, and
/// keeps no timers.
#[test]
fn the_login_grace_ends_only_a_connection_that_has_not_authenticated() {
    for authenticates in [true, false] {
        let layer = layer();
        let grace = layer.config.login_grace;
        let mut driver = crate::stdlib::layer::Driver::new(
            layer,
            crate::Stream::new(crate::Seed::from_u64(1)),
            Budget::new(4 << 20),
            Instant::ZERO,
        );
        driver.run().unwrap();
        let due = Instant::ZERO + grace;
        assert_eq!(driver.timers().get(&Timer::Login), Some(due));
        if authenticates {
            driver
                .with_layer(|layer, env| {
                    paid(layer, 0, &service_request(), env)?;
                    paid(layer, 1, &password("guest"), env)
                })
                .unwrap();
            assert!(driver.layer().user.is_some(), "authenticated");
            assert_eq!(driver.timers().get(&Timer::Login), None);
        }
        driver.set_now(due);
        driver.run().unwrap();
        assert_eq!(driver.layer().ended, !authenticates);
        assert!(driver.timers().is_empty());
    }
}

/// A login grace of zero is no limit, as OpenSSH's `LoginGraceTime 0`:
/// the connection starts, arms no login timer, and is still open long
/// after without authenticating.
#[test]
fn a_login_grace_of_zero_never_ends_the_connection() {
    let mut layer = layer();
    Arc::make_mut(&mut layer.config).login_grace = Duration::ZERO;
    let mut driver = crate::stdlib::layer::Driver::new(
        layer,
        crate::Stream::new(crate::Seed::from_u64(1)),
        Budget::new(4 << 20),
        Instant::ZERO,
    );
    driver.run().unwrap();
    assert!(driver.layer().started, "the connection started");
    assert_eq!(driver.timers().get(&Timer::Login), None);
    driver.set_now(Instant::ZERO + Duration::from_secs(24 * 60 * 60));
    driver.run().unwrap();
    assert!(!driver.layer().ended);
    assert!(driver.layer().user.is_none(), "not authenticated");
}
