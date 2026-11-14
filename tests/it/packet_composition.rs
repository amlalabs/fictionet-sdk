//! The same application directly on TCP and behind a stream packet tunnel.
use crate::common::echo_stack::Echo;
use fictionet::stdlib::layer::ScopeSource;
use fictionet::stdlib::layer::*;
use fictionet::stdlib::network::packet::{self, IpLayer};
use fictionet::stdlib::network::tcp::{Options, TcpLayer};
use fictionet::stdlib::network::transport::{Request, TcpControl, TcpNotice, TcpOpening};
use fictionet::time::Instant;
use fictionet::{Packet, Seed, SeededEntropy};
use fictionet::{RunBoxed, TaskWorks};
use std::collections::VecDeque;
use std::convert::Infallible;
use std::net::{IpAddr, SocketAddr};
use std::sync::{Arc, Mutex};
use std::time::Duration;

type Raw = Packets<Packet, Packet>;
type ControlPort = Messages<TcpNotice, TcpControl>;

#[derive(fictionet_buf::Audit)]
struct Control(VecDeque<TcpControl>);
impl Layer for Control {
    type Lower = ControlPort;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;
    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        _: MessageEvent<TcpNotice>,
    ) -> Result<Admit<MessageEvent<TcpNotice>>, Infallible> {
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<MessageCommand<TcpControl>> {
        self.0.pop_front().map(MessageCommand::Send)
    }
    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}

fn endpoint(
    addr: IpAddr,
    server: bool,
    make: impl Fn() -> RunBoxed + Send + 'static,
) -> RunBoxed<Raw> {
    endpoint_to(addr, "10.0.0.1".parse().unwrap(), server, make)
}

/// An endpoint at `addr` whose server listens on port 1234, or whose
/// client connects to port 1234 at `server_addr`.
fn endpoint_to(
    addr: IpAddr,
    server_addr: IpAddr,
    server: bool,
    make: impl Fn() -> RunBoxed + Send + 'static,
) -> RunBoxed<Raw> {
    let entropy = SeededEntropy::new(Seed::from_u64(9));
    let tcp = TcpLayer::new(
        &ScopeSource::default(),
        addr,
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    let commands = if server {
        vec![
            TcpControl::Listen {
                port: 1234,
                backlog: None,
                answer: None,
            },
            TcpControl::Accept {
                port: 1234,
                count: 1,
            },
        ]
    } else {
        vec![TcpControl::Connect {
            request: Request(0),
            remote: SocketAddr::new(server_addr, 1234),
        }]
    };
    let children =
        Children::<_, ControlPort, TcpOpening>::new(4, 16 * 1024, move |_, _, _| Some(make()));
    RunBoxed::new(Chain::new(
        Chain::new(Chain::new(IpLayer::host(), tcp), children),
        Control(commands.into()),
    ))
}

#[derive(fictionet_buf::Audit)]
struct Client {
    request: Option<Chunk>,
    output: Arc<Mutex<Vec<u8>>>,
}
impl Layer for Client {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;
    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if let StreamEvent::Data(bytes) = event {
            self.output.lock().unwrap().extend_from_slice(&bytes);
        }
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.request.take().map(StreamCommand::Write)
    }
    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}

/// Bad overlapping fragments precede out-of-order valid fragments. Each
/// original packet gets its own fragment identity, including retransmits.
fn fragments(bytes: &[u8], serial: &mut u16) -> Vec<Vec<u8>> {
    assert_eq!(bytes[0] >> 4, 4);
    let header = ((bytes[0] & 15) * 4) as usize;
    let payload = &bytes[header..];
    assert!(payload.len() > 16);
    assert_eq!(bytes[9], 6);
    let mut poisoned = payload.to_vec();
    let data = usize::from(payload[12] >> 4) * 4;
    if data < poisoned.len() {
        // If overlap rejection fails, TCP receives valid-checksum bytes at
        // the expected sequence number, and the application sees corruption.
        poisoned[data] ^= 0x20;
        poisoned[16..18].fill(0);
        let mut pseudo = bytes[12..20].to_vec();
        pseudo.extend_from_slice(&[0, 6]);
        pseudo.extend_from_slice(&(poisoned.len() as u16).to_be_bytes());
        pseudo.extend_from_slice(&poisoned);
        poisoned[16..18].copy_from_slice(&checksum(&pseudo).to_be_bytes());
    }
    let part = |payload: &[u8], start: usize, end: usize, more: bool, id: u16| {
        let mut packet = bytes[..header].to_vec();
        packet[2..4].copy_from_slice(&((header + end - start) as u16).to_be_bytes());
        packet[4..6].copy_from_slice(&id.to_be_bytes());
        packet[6..8]
            .copy_from_slice(&((start as u16 / 8) | if more { 0x2000 } else { 0 }).to_be_bytes());
        packet[10..12].fill(0);
        let checksum = checksum(&packet);
        packet[10..12].copy_from_slice(&checksum.to_be_bytes());
        packet.extend_from_slice(&payload[start..end]);
        packet
    };
    *serial = serial.wrapping_add(2);
    vec![
        part(&poisoned, 0, 16, true, *serial),
        part(&poisoned, 8, payload.len(), false, *serial),
        part(payload, 8, payload.len(), false, serial.wrapping_add(1)),
        part(payload, 0, 8, true, serial.wrapping_add(1)),
    ]
}

/// Disturbs the inner network before framing puts it on the outer stream.
#[derive(fictionet_buf::Audit)]
struct Fragmented {
    frames: packet::Framed,
    packets: VecDeque<Packet>,
    serial: u16,
}
impl Layer for Fragmented {
    type Lower = ByteStream;
    type Upper = Raw;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = packet::FrameError;
    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        self.frames.on_event(env, event)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, Infallible>,
        command: PacketCommand<Packet>,
    ) -> Result<Admit<PacketCommand<Packet>>, Self::Error> {
        if !self.packets.is_empty() {
            return Ok(Admit::Blocked(command));
        }
        match command {
            PacketCommand::Send(bytes) => self.packets.extend(
                fragments(&bytes, &mut self.serial)
                    .into_iter()
                    .map(Packet::new),
            ),
            PacketCommand::End => return self.frames.on_command(env, PacketCommand::End),
        }
        Ok(Admit::Taken)
    }
    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Self::Error> {
        let Some(packet) = self.packets.pop_front() else {
            return Ok(false);
        };
        if let Admit::Blocked(PacketCommand::Send(packet)) =
            self.frames.on_command(env, PacketCommand::Send(packet))?
        {
            self.packets.push_front(packet);
            return Ok(false);
        }
        // The packet went to the framing part.
        env.took_input();
        Ok(true)
    }
    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.frames.take_command(env)
    }
    fn take_event(&mut self) -> Option<PacketEvent<Packet>> {
        self.frames.take_event()
    }
}

fn echo() -> RunBoxed {
    RunBoxed::new(Echo::stack())
}

#[test]
fn unchanged_application_runs_directly_and_in_a_packet_stream_with_overlapping_fragments() {
    let mut results = Vec::new();
    for tunnel in [false, true] {
        let output = Arc::new(Mutex::new(Vec::new()));
        let client_output = output.clone();
        let client = move || {
            RunBoxed::new(Client {
                request: Some(Chunk::unpaid(b"one\n".repeat(1000))),
                output: client_output.clone(),
            })
        };
        let server_app: Box<dyn Fn() -> RunBoxed + Send> = if tunnel {
            Box::new(move || {
                RunBoxed::new(Chain::new(
                    Fragmented {
                        frames: packet::Framed::new(),
                        packets: VecDeque::new(),
                        serial: 0,
                    },
                    endpoint("10.0.0.1".parse().unwrap(), true, echo),
                ))
            })
        } else {
            Box::new(echo)
        };
        let client_app: Box<dyn Fn() -> RunBoxed + Send> = if tunnel {
            Box::new(move || {
                let captured = client.clone();
                RunBoxed::new(Chain::new(
                    Fragmented {
                        frames: packet::Framed::new(),
                        packets: VecDeque::new(),
                        serial: 0,
                    },
                    endpoint("10.0.0.2".parse().unwrap(), false, captured),
                ))
            })
        } else {
            Box::new(client)
        };
        let expected = [b"hello\n".as_slice(), &b"one\n".repeat(1000)].concat();
        let (exchanged, wanted) = (output.clone(), expected.clone());
        fictionet::block_on(fictionet::lab(Seed::from_u64(0), move |fcx| async move {
            exchange(&fcx, server_app, client_app, || {
                *exchanged.lock().unwrap() == wanted
            });
            Ok(())
        }))
        .unwrap();
        let got = output.lock().unwrap().clone();
        assert_eq!(got, expected, "tunnel={tunnel}");
        results.push(got);
    }
    assert_eq!(results[0], results[1]);
}

fn checksum(bytes: &[u8]) -> u16 {
    let mut sum: u32 = bytes
        .chunks(2)
        .map(|pair| u16::from_be_bytes([pair[0], *pair.get(1).unwrap_or(&0)]) as u32)
        .sum();
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

#[test]
fn nested_packet_tunnels_own_independent_input_paths() {
    let output = Arc::new(Mutex::new(Vec::new()));
    let client_output = output.clone();
    let server = || {
        RunBoxed::new(Chain::new(
            packet::Framed::new(),
            endpoint("10.0.0.1".parse().unwrap(), true, || {
                RunBoxed::new(Chain::new(
                    packet::Framed::new(),
                    endpoint("10.0.0.1".parse().unwrap(), true, echo),
                ))
            }),
        ))
    };
    let client = move || {
        let client_output = client_output.clone();
        RunBoxed::new(Chain::new(
            packet::Framed::new(),
            endpoint("10.0.0.2".parse().unwrap(), false, move || {
                let client_output = client_output.clone();
                RunBoxed::new(Chain::new(
                    packet::Framed::new(),
                    endpoint("10.0.0.2".parse().unwrap(), false, move || {
                        RunBoxed::new(Client {
                            request: Some(Chunk::unpaid(b"nested\n".repeat(100))),
                            output: client_output.clone(),
                        })
                    }),
                ))
            }),
        ))
    };
    let expected = [b"hello\n".as_slice(), &b"nested\n".repeat(100)].concat();
    fictionet::block_on(fictionet::lab(Seed::from_u64(0), move |fcx| async move {
        exchange(&fcx, server, client, || *output.lock().unwrap() == expected);
        assert_eq!(*output.lock().unwrap(), expected);
        Ok(())
    }))
    .unwrap();
}

/// Runs a server and a client endpoint against each other, their work
/// stepped in the task of `fcx`, until `done`.
pub(super) fn exchange(
    fcx: &fictionet::Cx,
    server_app: impl Fn() -> RunBoxed + Send + 'static,
    client_app: impl Fn() -> RunBoxed + Send + 'static,
    done: impl Fn() -> bool,
) {
    let mut server = Driver::new(
        endpoint("10.0.0.1".parse().unwrap(), true, server_app),
        Arc::new(SeededEntropy::new(Seed::from_u64(3))),
        Budget::unlimited(),
        Instant::ZERO,
    );
    let mut client = Driver::new(
        endpoint("10.0.0.2".parse().unwrap(), false, client_app),
        Arc::new(SeededEntropy::new(Seed::from_u64(4))),
        Budget::unlimited(),
        Instant::ZERO,
    );
    let (mut server_jobs, mut client_jobs) = (TaskWorks::new(fcx), TaskWorks::new(fcx));
    let mut serial = 0;
    for tick in 0..10000 {
        for direction in [false, true] {
            let (from, to, jobs) = if direction {
                (&mut server, &mut client, &mut server_jobs)
            } else {
                (&mut client, &mut server, &mut client_jobs)
            };
            from.set_now(Instant::ZERO + Duration::from_millis(tick));
            from.run().unwrap();
            jobs.work(from).unwrap();
            from.run().unwrap();
            let mut packets = Vec::new();
            from.send_below(|command| {
                if let PacketCommand::Send(bytes) = command {
                    packets.extend(fragments(&bytes, &mut serial));
                }
                Admit::Taken
            });
            for packet in packets {
                let mut event = PacketEvent::Packet(Packet::new(packet));
                loop {
                    to.run().unwrap();
                    match to.deliver(event).unwrap() {
                        Admit::Blocked(back) => event = back,
                        _ => break,
                    }
                }
            }
        }
        if done() {
            return;
        }
    }
    panic!("packet composition did not finish within ten simulated seconds");
}

#[test]
fn unchanged_application_runs_through_live_tcp_and_a_live_packet_tunnel() {
    for tunnel in [false, true] {
        live_echo(tunnel, "10.0.0.1".parse().unwrap());
    }
}

/// The tunnel's network uses the outer connection's own addresses, and
/// both networks number their fragments from the same serial, so inner and
/// outer fragments share source, destination, protocol and identification,
/// overlapping copies included. Each is put together only by its own
/// network's IP layer, so the echo still comes back whole.
#[test]
fn inner_fragments_with_the_outer_keys_stay_in_their_network() {
    live_echo(true, "192.0.2.1".parse().unwrap());
}

/// The echo at 192.0.2.1, reached from 10.0.0.2 over a world link that
/// fragments its TCP packets, directly or through a packet tunnel whose
/// echo is at `inner_server`.
fn live_echo(tunnel: bool, inner_server: IpAddr) {
    use fictionet::stdlib::network::ports::{Event, Ports};
    use fictionet::stdlib::network::{ConnInfo, ConnectionExt};
    use fictionet::stdlib::services::stack::{self, StreamLimits};
    use fictionet::stdlib::world::net::Net;
    use fictionet::{Cx, End, Packet};
    use std::task::Poll;

    /// The end to use in place of `inner`, from a task that fragments the
    /// IPv4 TCP packets that pass it, both ways.
    fn fragmenting(fcx: &Cx, inner: End) -> End {
        let (outer, mine) = fictionet::pair();
        fcx.spawn(move |fcx| async move {
            let mut ports = Ports::new(vec![inner, mine]);
            let mut serial = 0u16;
            loop {
                match ports.next(&fcx, None, |_| Poll::Pending).await? {
                    Event::Packet(i, packet) => {
                        if packet.len() >= 40 && packet[0] >> 4 == 4 && packet[9] == 6 {
                            for fragment in fragments(&packet[..], &mut serial) {
                                ports.send(1 - i, Packet::new(fragment));
                            }
                        } else {
                            ports.send(1 - i, packet);
                        }
                    }
                    Event::Timer => {}
                    Event::Closed(_) | Event::Extra => return Ok(()),
                }
            }
        });
        outer
    }

    fictionet_test_support::world::world(Duration::from_secs(30), move |fcx| async move {
        let (attacher, attachments) = fictionet::attachments();
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .host("echo", |host| {
                host.at("192.0.2.1".parse::<IpAddr>().unwrap()).tcp_stack(
                    1234,
                    fictionet::stdlib::layer::Discard,
                    move |_| {
                        if tunnel {
                            RunBoxed::new(Chain::new(
                                Fragmented {
                                    frames: packet::Framed::new(),
                                    packets: VecDeque::new(),
                                    serial: 0,
                                },
                                endpoint(inner_server, true, echo),
                            ))
                        } else {
                            echo()
                        }
                    },
                )
            })
            .start(&fcx, attachments)?;
        let machine = fictionet_test_support::sandbox::machine(
            &fcx,
            fragmenting(&fcx, attacher.attach("client")?),
            "10.0.0.2".parse::<IpAddr>().unwrap(),
        );
        let conn = machine
            .tcp
            .connect(&fcx, "192.0.2.1:1234".parse().unwrap())
            .await?;
        let info = ConnInfo::new(1, conn.local_addr(), conn.peer_addr());
        let (sent, received) = tokio::sync::oneshot::channel();
        let sent = Arc::new(Mutex::new(Some(sent)));
        let client = move || {
            let sent = sent.clone();
            RunBoxed::new(stack::Tunnel::new(move |fcx, mut conn| async move {
                fcx.until_cancelled(conn.write_all(&b"one\n".repeat(1000)))
                    .await
                    .unwrap();
                let mut response = Vec::new();
                while response.len() < 4006 {
                    let mut bytes = [0; 1024];
                    let n = fcx.until_cancelled(conn.read(&mut bytes)).await.unwrap();
                    assert!(n > 0, "echo closed before its response completed");
                    response.extend_from_slice(&bytes[..n]);
                }
                sent.lock().unwrap().take().unwrap().send(response).unwrap();
            }))
        };
        let layer = if tunnel {
            RunBoxed::new(Chain::new(
                Fragmented {
                    frames: packet::Framed::new(),
                    packets: VecDeque::new(),
                    serial: 0,
                },
                endpoint_to("10.0.0.2".parse().unwrap(), inner_server, false, client),
            ))
        } else {
            client()
        };
        fcx.spawn(move |fcx| async move {
            stack::stream(
                &fcx,
                conn,
                &info,
                layer,
                Budget::unlimited(),
                StreamLimits::default(),
                |_| {},
            )
            .await
            .map_err(|error| fictionet::Error::msg(error.to_string()))?;
            Ok(())
        });
        let response = received.await?;
        assert_eq!(
            response,
            [b"hello\n".as_slice(), &b"one\n".repeat(1000)].concat()
        );
        Ok(())
    });
}

#[test]
fn a_custom_ip_stack_can_wait_for_a_timer_with_output_backpressured() {
    use fictionet::stdlib::network::ConnectionExt;
    use fictionet::stdlib::world::net::Net;
    use std::net::{Ipv4Addr, SocketAddr};
    use std::sync::atomic::{AtomicBool, Ordering};

    #[derive(fictionet_buf::Audit)]
    struct TimedDatagrams {
        at: Instant,
        fired: Arc<Mutex<Option<Instant>>>,
        armed: bool,
    }
    impl Layer for TimedDatagrams {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn on_timer(&mut self, env: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
            *self.fired.lock().unwrap() = Some(env.now());
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            if !std::mem::replace(&mut self.armed, true) {
                env.arm((), self.at).expect("the timer is for later");
            }
            Ok(false)
        }
        fn take_event(&mut self) -> Option<Infallible> {
            None
        }
        fn take_command(
            &mut self,
            _: &mut Env<'_, Self::Report>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            None
        }
    }

    #[derive(fictionet_buf::Audit)]
    struct Gate {
        at: Instant,
        armed: bool,
        ready: bool,
        blocked: Arc<AtomicBool>,
        up: Option<PacketEvent<packet::CheckedIpPacket>>,
        down: Option<PacketCommand<Packet>>,
    }
    impl Layer for Gate {
        type Lower = Packets<packet::CheckedIpPacket, Packet>;
        type Upper = Self::Lower;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: PacketEvent<packet::CheckedIpPacket>,
        ) -> Result<Admit<PacketEvent<packet::CheckedIpPacket>>, Infallible> {
            if self.up.is_some() {
                return Ok(Admit::Blocked(event));
            }
            self.up = Some(event);
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: PacketCommand<Packet>,
        ) -> Result<Admit<PacketCommand<Packet>>, Infallible> {
            if !self.ready {
                self.blocked.store(true, Ordering::SeqCst);
                return Ok(Admit::Blocked(command));
            }
            if self.down.is_some() {
                return Ok(Admit::Blocked(command));
            }
            self.down = Some(command);
            Ok(Admit::Taken)
        }
        fn on_timer(&mut self, _: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
            self.ready = true;
            Ok(())
        }
        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            if !std::mem::replace(&mut self.armed, true) {
                env.arm((), self.at).expect("the gate opens later");
            }
            Ok(false)
        }
        fn take_event(&mut self) -> Option<PacketEvent<packet::CheckedIpPacket>> {
            self.up.take()
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<PacketCommand<Packet>> {
            self.down.take()
        }
    }

    fictionet_test_support::world::world(Duration::from_secs(10), |cx| async move {
        let blocked = Arc::new(AtomicBool::new(false));
        let observed = blocked.clone();
        let delay = Duration::from_millis(5);
        let factory = packet::Factory::new(move |opening| {
            Chain::new(
                IpLayer::host(),
                Gate {
                    at: opening.cx.now() + delay,
                    ready: false,
                    armed: false,
                    blocked: observed.clone(),
                    up: None,
                    down: None,
                },
            )
        });
        let address = Ipv4Addr::new(192, 0, 2, 1);
        let application_at = cx.now() + Duration::from_millis(1);
        let fired = Arc::new(Mutex::new(None));
        let (attach, attachments) = fictionet::attachments();
        Net::new(fictionet_extras::network::cdn_pools())
            .ipv4_only()
            .host("echo", |host| {
                host.at(address)
                    .ip_factory(factory)
                    .tcp_stack(1234, fictionet::stdlib::layer::Discard, |_| Echo::stack())
                    .udp_stack(
                        1234,
                        Budget::new(64 * 1024),
                        fictionet::stdlib::layer::Discard,
                        {
                            let fired = fired.clone();
                            move |_| TimedDatagrams {
                                at: application_at,
                                fired: fired.clone(),
                                armed: false,
                            }
                        },
                    )
            })
            .start(&cx, attachments)?;
        let mut wire = attach.attach("client")?;
        // Fill the host's reply queue while its IP layer refuses output.
        // A held echo request must not hide the UDP application's deadline.
        for sequence in 0..256 {
            let mut request = Vec::new();
            etherparse::PacketBuilder::ipv4([10, 0, 0, 2], address.octets(), 64)
                .icmpv4_echo_request(1, sequence)
                .write(&mut request, b"timer")?;
            wire.send(fictionet::Packet::new(request));
        }
        let client =
            fictionet_test_support::sandbox::machine(&cx, wire, Ipv4Addr::new(10, 0, 0, 2));
        let began = cx.now();
        let mut stream = client
            .tcp
            .connect(&cx, SocketAddr::from((address, 1234)))
            .await?;
        let mut greeting = [0; 6];
        let mut used = 0;
        while used < greeting.len() {
            let n = cx
                .until_cancelled(stream.read(&mut greeting[used..]))
                .await?;
            assert!(n > 0, "echo ended before its greeting");
            used += n;
        }
        assert_eq!(&greeting, b"hello\n");
        assert!(blocked.load(Ordering::SeqCst));
        assert!(cx.now() >= began + delay);
        assert_eq!(*fired.lock().unwrap(), Some(application_at));
        Ok(())
    });
}
