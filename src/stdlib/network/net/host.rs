//! [`EndHost`]: the stdlib's machine, which runs the world's programs and
//! accepts the connections they listen for.

use std::marker::PhantomData;
use std::net::SocketAddr;

use fictionet::stdlib::layer::Layer;
use fictionet::stdlib::network::icmp;
use fictionet::stdlib::network::ip::{self, Header};
use fictionet::stdlib::network::tcp::{
    self, Attempt, ConnectionProc, Keys, SegmentsIn, Settings, Wire,
};
use fictionet::stdlib::network::{Flow, Listeners, MachineId, Network, Port, Protocol};
use fictionet::world::{BudgetId, Env, LinkEnd};
use fictionet::{Label, Packet, Stream};
use fictionet_buf::Fork;

use super::{Machine, MachineOut};

/// What a program listens with: what each connection it accepts is made
/// with, and where the program hears of it. The world's state keeps one
/// for each listened port ([`Listeners`]).
pub trait Listener {
    /// The program's handle, kept with its reserved accept place.
    type Connection;
    /// The stack above each connection.
    type Stack: Layer;
    /// The transport beneath each application.
    type Transport: Layer;
    /// The constructor kept until the connection has reserved its storage.
    type Factory: tcp::Build<Self::Segments, Transport = Self::Transport>;
    /// Selects the transport constructor for the next connection.
    fn factory(&self) -> Self::Factory;
    /// The options each connection puts on its segments, and so whether the
    /// listener has a say in its handshakes: [`NoSegments`](tcp::NoSegments)
    /// for none, [`Answered`](tcp::Answered) for an [`Answer`](tcp::Answer)
    /// the listener owns, which the world's state hands out by port
    /// ([`Answers`](tcp::Answers)).
    type Segments: tcp::ConnectionOptions;
    /// What gets each connection's proc stepped again when a layer of its
    /// stack is woken:
    /// `()` in a world that forks, the run's [`RunWake`](fictionet::RunWake)
    /// in a run.
    type Wake;

    /// The stack for a new connection on `flow`, which names the peer, with
    /// what wakes it, or `None` to refuse it: the SYN then gets a RST, as a
    /// closed port's does. A run's listener puts its program's job region
    /// in the stack, so the connection's work runs in the program's region.
    fn stack(&self, flow: &Flow) -> Option<(Self::Stack, Self::Wake, Self::Connection)>;

    /// The program's node, where each connection's proc and inbox count.
    /// It must be the network proc's node or under it, as a node the
    /// world makes in [`Programs::start`] is. `None` for a program that
    /// has no node there, as a run's task: its connections count in the
    /// machine's node, which the machine makes as it opens.
    fn node(&self) -> Option<BudgetId>;

    /// The bytes each connection's inbox holds. Default as many as its
    /// window.
    fn room(&self) -> usize {
        tcp::ROOM
    }

    /// The node that pays for the listener's accept queue.
    fn queue_node(&self) -> Option<BudgetId> {
        self.node()
    }

    /// The most connections whose handshake is done that wait for the
    /// program to take them, as Linux's listen backlog. While that many
    /// wait, the machine answers a SYN as [`Settings::reset_full_queue`]
    /// says, with a RST or not at all, and drops an ACK that would finish
    /// a handshake, so the peer sends it again.
    fn backlog(&self) -> usize;

    /// The most incomplete handshakes retained in the listener queue.
    fn syn_backlog(&self) -> usize {
        self.backlog()
    }

    /// The TCP settings of each connection. Default the core's. A
    /// `timestamp_clock` gives connections whose exploration key cannot be
    /// taken, as an exploration refuses sockets with timestamps.
    fn settings(&self) -> Settings {
        Settings::default()
    }

    /// What each connection's segments show of the stack. Default the
    /// core's.
    fn wire(&self) -> Wire {
        Wire::default()
    }
}

/// A world state that starts the programs of its machines: what makes a
/// machine one the world has.
pub trait Programs<P>: Sized {
    /// Starts the programs of `machine`, as the network proc opens it, in
    /// that proc's step: each program is spawned into a node made there,
    /// under the network proc's node. Gives the machine's random stream,
    /// or `None` when the world has no such machine.
    fn start(env: &mut Env<'_, Self, P>, machine: MachineId) -> Option<Stream>;

    /// Runs commands in the fabric's step, so the transports they open
    /// belong to the machine instead of the task submitting them.
    fn run(
        env: &mut Env<'_, Self, P>,
        machine: MachineId,
        node: BudgetId,
        post: LinkEnd,
        entropy: &mut Stream,
    ) {
        let _ = (env, machine, node, post, entropy);
    }
}

/// The stdlib's machine: it starts the world's programs on itself as it
/// opens ([`Programs`]), and answers what the fabric brings it as Linux
/// does:
///
/// - A segment of a connection in the connection table goes to that
///   connection.
/// - A SYN for a port a program listens on opens a connection
///   ([`ConnectionProc`]) in the program's node. Once its handshake is
///   done, its [`Accepted`](fictionet::stdlib::network::Accepted) is queued
///   in the world's network state and the program is rung. One whose
///   handshake never finishes ends by its own timer. While the listener's
///   backlog is full ([`Listener::backlog`]), a SYN opens nothing and an
///   ACK that would finish a handshake is dropped.
/// - Any other segment for a listened port with ACK gets a RST, and the
///   rest are dropped. A segment for a port with no listener gets a RST,
///   unless it is one.
/// - A UDP datagram goes to the socket bound to its port, and one for a
///   closed port gets ICMP port unreachable.
/// - An ICMP echo request, over either family, gets its reply.
/// - Anything else is dropped.
pub struct EndHost<L> {
    machine: MachineId,
    /// Its node, under the network proc's: where the connections of a
    /// listener with no node of its own count.
    node: BudgetId,
    /// Where its connections post what they send.
    post: LinkEnd,
    /// The key of its connections' initial sequence numbers.
    keys: Keys,
    /// The key from which each connection derives its stream.
    entropy: Stream,
    /// The next successfully opened connection on this machine.
    connections: u32,
    listener: PhantomData<fn() -> L>,
}

impl<L> EndHost<L> {
    /// Ends ingress while existing transports drain the packets already delivered.
    pub(crate) fn end_ingress<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        let mut after = None;
        while let Some((flow, _post)) = env
            .state()
            .network()
            .next_machine_connection(self.machine, after)
        {
            after = Some(flow);
            if let Some(owner) = env.state().network().end_connection_ingress(&flow) {
                env.ring(owner);
            }
        }
        let mut after = None;
        while let Some((port, _post)) = env
            .state()
            .network()
            .next_machine_socket(self.machine, after)
        {
            after = Some(port);
            if let Some(owner) = env.state().network().end_socket_ingress(&port) {
                env.ring(owner);
            }
        }
        let mut after = None;
        while let Some((port, owner)) = env
            .state()
            .network()
            .next_machine_listener(self.machine, after)
        {
            after = Some(port);
            env.cancel(owner);
        }
    }

    pub(crate) fn quiescent<S: Network>(&self, state: &mut S) -> bool {
        state.network().machine_empty(self.machine)
    }

    /// Answers `segment`, which no connection or listener takes, with a
    /// RST, unless it is one.
    fn refuse<S: Network, P>(
        &self,
        env: &mut Env<'_, S, P>,
        segment: &Packet,
        out: &mut MachineOut,
        closed_port: bool,
    ) {
        if env.state().tcp_settings(self.machine).closed_port == tcp::ClosedPort::Silent {
            return;
        }
        if let Some(rst) = tcp::refuse(env, self.machine, segment) {
            if closed_port
                && let Some(header) = Header::parse_whole(segment)
                && let Some((number, remote, _)) = ports(&header, segment)
            {
                env.state().port_refused(
                    Port {
                        machine: self.machine,
                        protocol: Protocol::Tcp,
                        number,
                    },
                    SocketAddr::new(header.src, remote),
                    SocketAddr::new(header.dst, number),
                );
            }
            out.send(rst);
        }
    }

    /// A stream determined by this address pair and its machine connection ordinal.
    fn connection_entropy(&mut self, flow: Flow) -> Stream {
        let nth = self.connections;
        self.entropy.child(Label::Tcp {
            local: SocketAddr::new(flow.local, flow.port.number),
            remote: flow.remote,
            nth,
        })
    }
}

impl<L> Fork for EndHost<L> {
    fn fork(&self) -> EndHost<L> {
        EndHost {
            machine: self.machine,
            node: self.node,
            post: self.post,
            keys: self.keys.fork(),
            entropy: self.entropy.fork(),
            connections: self.connections,
            listener: PhantomData,
        }
    }
}

impl<S, P, L> Machine<S, P> for EndHost<L>
where
    S: Listeners<L> + Programs<P> + Network<Connection = L::Connection>,
    P: From<ConnectionProc<L::Stack, L::Segments, L::Wake, L::Transport, L::Factory>>
        + From<tcp::CookieProc<L::Segments>>,
    L: Listener,
    L::Segments: SegmentsIn<S>,
{
    fn open(env: &mut Env<'_, S, P>, machine: MachineId, post: LinkEnd) -> Option<Self> {
        let mut entropy = S::start(env, machine)?;
        let keys = Keys::new(&mut entropy);
        // It bounds nothing of its own: what it holds counts in the
        // network proc's node.
        let node = env.node();
        let mut host = EndHost {
            machine,
            node,
            post,
            keys,
            entropy,
            connections: 0,
            listener: PhantomData,
        };
        S::run(env, machine, node, post, &mut host.entropy);
        Some(host)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        while let Some(owner) = env.state().network().retire_machine(self.machine) {
            env.cancel(owner);
        }
    }

    fn run(&mut self, env: &mut Env<'_, S, P>, out: &mut MachineOut) {
        while let Some((flow, post)) = env.state().network().returned_connection(self.machine) {
            env.state().network().give_back(&flow, post);
            let read = post.other();
            while let Ok(Some((packet, charge))) = env.recv_paid(read) {
                self.arrive(env, packet, out);
                env.release(charge);
            }
            env.close(read);
        }
        S::run(env, self.machine, self.node, self.post, &mut self.entropy);
    }

    fn arrive(&mut self, env: &mut Env<'_, S, P>, packet: Packet, out: &mut MachineOut) {
        let Some(header) = Header::parse_whole(&packet) else {
            return;
        };
        match header.protocol {
            ip::protocol::TCP => self.segment(env, &header, packet, out),
            ip::protocol::UDP => self.datagram(env, &header, packet, out),
            ip::protocol::ICMP | ip::protocol::ICMPV6 => {
                if header.protocol == ip::protocol::ICMP {
                    let message = header.payload(&packet);
                    if message.len() >= 8
                        && message[0] == 3
                        && let Some(quoted) = Header::parse_truncated(&message[8..])
                        && quoted.protocol == ip::protocol::TCP
                    {
                        let tcp = quoted.payload(&message[8..]);
                        if tcp.len() >= 4 {
                            let flow = Flow {
                                port: Port {
                                    machine: self.machine,
                                    protocol: Protocol::Tcp,
                                    number: u16::from_be_bytes([tcp[0], tcp[1]]),
                                },
                                local: quoted.src,
                                remote: SocketAddr::new(
                                    quoted.dst,
                                    u16::from_be_bytes([tcp[2], tcp[3]]),
                                ),
                            };
                            if let Some(to) = env.state().network().connection(&flow) {
                                let _ = env.send(to, packet);
                                return;
                            }
                        }
                    }
                }
                if let Some(reply) = icmp::echo_reply(&packet, header.dst) {
                    out.send(reply);
                }
            }
            _ => {}
        }
    }
}

impl<L: Listener> EndHost<L> {
    /// Takes the TCP segment `packet`, whose IP header is `header`.
    fn segment<S, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        header: &Header,
        packet: Packet,
        out: &mut MachineOut,
    ) where
        S: Listeners<L> + Network<Connection = L::Connection>,
        L::Segments: SegmentsIn<S>,
        P: From<ConnectionProc<L::Stack, L::Segments, L::Wake, L::Transport, L::Factory>>
            + From<tcp::CookieProc<L::Segments>>,
    {
        if !tcp::unicast(header.src) || header.dst.is_unspecified() {
            return;
        }
        let Some((number, remote, flags)) = ports(header, &packet) else {
            return;
        };
        if remote == 0
            && flags & 0x17 == 2
            && env.state().tcp_settings(self.machine).source_port_zero == tcp::SourcePortZero::Drop
        {
            return;
        }
        let flow = Flow {
            port: Port {
                machine: self.machine,
                protocol: Protocol::Tcp,
                number,
            },
            local: header.dst,
            remote: SocketAddr::new(header.src, remote),
        };
        // The connections done with their handshake that wait for the
        // program to take them.
        let waiting = env.state().network().pending(&flow.port);
        let ready = env.state().network().accepted(&flow.port);
        let peer_waiting = env
            .state()
            .network()
            .pending_peer(&flow.port, flow.remote.ip());
        if let Some(to) = env.state().network().connection(&flow) {
            // A segment the connection has no room for is dropped, and the
            // peer sends it again.
            let _ = env.send(to, packet);
            return;
        }
        let isolated = env.state().isolated_peer(self.machine, flow.remote.ip());
        let holder = env.state().network().holder(&flow.port);
        let listened = match env.state().listeners().get(&flow.port) {
            Some(listened) if Some(listened.lease()) == holder => listened,
            stale => {
                if stale.is_some() {
                    // The program that listened let the port go.
                    env.state().listeners().remove(&flow.port);
                }
                self.refuse(env, &packet, out, true);
                return;
            }
        };
        let lease = listened.lease();
        let listener = listened.listener();
        let settings = listener.settings();
        let wire = listener.wire();
        let room = listener.room();
        let backlog = listener.backlog();
        let syn_backlog = listener.syn_backlog();
        let is_syn = flags & 0x17 == 2;
        let is_cookie = flags & 0x17 == 0x10 && settings.cookies.is_some();
        if !is_syn && !is_cookie {
            if flags & 0x10 != 0 {
                self.refuse(env, &packet, out, false);
            }
            return;
        }
        let peer_full = settings
            .backlog_per_peer
            .is_some_and(|limit| peer_waiting >= limit);
        if ready >= backlog || isolated && peer_full {
            if settings.reset_full_queue {
                self.refuse(env, &packet, out, false);
            }
            return;
        }
        if is_syn && (waiting.saturating_sub(ready) >= syn_backlog || peer_full) {
            tcp::cookie::<S, P, L::Segments>(
                env, &self.keys, flow, packet, settings, wire, lease, room, self.post,
            );
            return;
        }
        if is_cookie && waiting >= backlog.saturating_add(syn_backlog) {
            return;
        }
        let listener = env
            .state()
            .listeners()
            .get(&flow.port)
            .expect("the listener remains while accepting")
            .listener();
        let (stack, node, room, settings, wire) = (
            listener.stack(&flow),
            listener.node(),
            listener.room(),
            listener.settings(),
            listener.wire(),
        );
        let Some((stack, wake, connection)) = stack else {
            self.refuse(env, &packet, out, false);
            return;
        };
        let into = tcp::AcceptWith {
            to_net: self.post,
            node: node.unwrap_or(self.node),
            room,
            stack,
            wake,
            lease,
            settings,
            wire,
            entropy: self.connection_entropy(flow),
        };
        let factory = env
            .state()
            .listeners()
            .get(&flow.port)
            .expect("the listener remains during acceptance")
            .listener()
            .factory();
        match tcp::accept(env, &self.keys, flow, packet, into, factory) {
            // The program hears of the connection once its handshake is
            // done, so a SYN that is never answered, as a scan's, is no
            // accepted connection.
            Attempt::Opened(proc) => {
                self.connections = self
                    .connections
                    .checked_add(1)
                    .expect("a machine opens fewer than 2^32 connections");
                env.state()
                    .network()
                    .await_handshake(flow, proc, connection, backlog);
                env.ring(lease);
            }
            Attempt::Dropped => {}
        }
    }

    /// Takes the UDP datagram `packet`, whose IP header is `header`: to the
    /// socket bound to its port, or answered with ICMP port unreachable,
    /// as Linux answers a closed port.
    fn datagram<S: Network, P>(
        &self,
        env: &mut Env<'_, S, P>,
        header: &Header,
        packet: Packet,
        out: &mut MachineOut,
    ) {
        datagram(
            env,
            self.machine,
            header,
            packet,
            out,
            &icmp::Options::default(),
            false,
            false,
        );
    }
}

/// Routes a validated datagram or answers a closed unicast port.
pub(crate) fn datagram<S: Network, P>(
    env: &mut Env<'_, S, P>,
    machine: MachineId,
    header: &Header,
    packet: Packet,
    out: &mut MachineOut,
    icmp: &icmp::Options,
    group: bool,
    silent_zero: bool,
) {
    let Some(udp) = crate::stdlib::network::udp::Datagram::parse(header.payload(&packet)) else {
        return;
    };
    if !udp.checksum_ok(header.src, header.dst) {
        return;
    }
    let local = SocketAddr::new(header.dst, udp.destination_port());
    let peer = SocketAddr::new(header.src, udp.source_port());
    let port = Port {
        machine,
        protocol: Protocol::Udp,
        number: local.port(),
    };
    if let Some(to) = env.state().network().receiver(&port) {
        let _ = env.send(to, packet);
    } else if !group {
        if local.port() != 0 || !silent_zero {
            let (kind, code) = if header.dst.is_ipv4() { (3, 3) } else { (1, 4) };
            if let Some(unreachable) = icmp.error(&packet, header.dst, kind, code, 0) {
                out.send(unreachable);
            }
        }
        env.state().port_refused(port, peer, local);
    }
}

/// The destination port, the source port and, for TCP, the flags of the
/// segment or datagram `packet`, whose IP header is `header`.
fn ports(header: &Header, packet: &Packet) -> Option<(u16, u16, u8)> {
    let t = packet.get(header.payload.clone())?;
    let src = u16::from_be_bytes([*t.first()?, *t.get(1)?]);
    let dst = u16::from_be_bytes([*t.get(2)?, *t.get(3)?]);
    let flags = t.get(13).copied().unwrap_or(0);
    Some((dst, src, flags))
}
