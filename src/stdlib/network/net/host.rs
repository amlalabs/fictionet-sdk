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
use fictionet::{Packet, Seed, Stream};
use fictionet_buf::Fork;

use super::{Machine, MachineOut};

/// What a program listens with: what each connection it accepts is made
/// with, and where the program hears of it. The world's state keeps one
/// for each listened port ([`Listeners`]).
pub trait Listener {
    /// The stack above each connection.
    type Stack: Layer;
    /// The options each connection puts on its segments, and so whether the
    /// listener has a say in its handshakes: [`NoSegments`](tcp::NoSegments)
    /// for none, [`Answered`](tcp::Answered) for an [`Answer`](tcp::Answer)
    /// the listener owns, which the world's state hands out by port
    /// ([`Answers`](tcp::Answers)).
    type Segments;
    /// What gets each connection's proc stepped again when a layer of its
    /// stack is woken, and what it hands the program at the end of its
    /// handshake ([`ConnectionWake::established`](fictionet::stdlib::network::ConnectionWake::established)):
    /// `()` in a world that forks, the run's [`RunWake`](fictionet::RunWake)
    /// in a run.
    type Wake;

    /// The stack for a new connection on `flow`, which names the peer, with
    /// what wakes it, or `None` to refuse it: the SYN then gets a RST, as a
    /// closed port's does. A run's listener puts its program's job region
    /// in the stack, so the connection's work runs in the program's region.
    fn stack(&self, flow: &Flow) -> Option<(Self::Stack, Self::Wake)>;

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

    /// The post end of the program's inbox. Each connection whose
    /// handshake is done puts an empty packet there, which waits until the
    /// program takes the connection ([`TakeAccepted`](fictionet::stdlib::network::TakeAccepted)),
    /// so the program's node pays for each connection it has not taken.
    fn post(&self) -> LinkEnd;

    /// The most connections whose handshake is done that wait for the
    /// program to take them, as Linux's listen backlog. While that many
    /// wait, the machine answers a SYN as [`Settings::reset_full_queue`]
    /// says, with a RST or not at all, and drops an ACK that would finish
    /// a handshake, so the peer sends it again.
    fn backlog(&self) -> usize;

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
    /// Its random stream, which each connection's stream is drawn from.
    entropy: Stream,
    listener: PhantomData<fn() -> L>,
}

impl<L> EndHost<L> {
    /// Answers `segment`, which no connection or listener takes, with a
    /// RST, unless it is one.
    fn refuse<S: Network, P>(
        &self,
        env: &mut Env<'_, S, P>,
        segment: &Packet,
        out: &mut MachineOut,
    ) {
        if let Some(rst) = tcp::refuse(env, self.machine, segment) {
            out.send(rst);
        }
    }

    /// A random stream for a new connection's stack, drawn from the
    /// machine's.
    fn connection_entropy(&mut self) -> Stream {
        let mut seed = [0; 32];
        self.entropy.fill(&mut seed);
        Stream::new(Seed(seed))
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
            listener: PhantomData,
        }
    }
}

impl<S, P, L> Machine<S, P> for EndHost<L>
where
    S: Listeners<L> + Programs<P>,
    P: From<ConnectionProc<L::Stack, L::Segments, L::Wake>>,
    L: Listener,
    L::Segments: SegmentsIn<S>,
{
    fn open(env: &mut Env<'_, S, P>, machine: MachineId, post: LinkEnd) -> Option<Self> {
        let mut entropy = S::start(env, machine)?;
        let keys = Keys::new(&mut entropy);
        // It bounds nothing of its own: what it holds counts in the
        // network proc's node.
        let node = env.child_budget(usize::MAX);
        Some(EndHost {
            machine,
            node,
            post,
            keys,
            entropy,
            listener: PhantomData,
        })
    }

    fn arrive(&mut self, env: &mut Env<'_, S, P>, packet: Packet, out: &mut MachineOut) {
        let Some(header) = Header::parse_whole(&packet) else {
            return;
        };
        match header.protocol {
            ip::protocol::TCP => self.segment(env, &header, packet, out),
            ip::protocol::UDP => self.datagram(env, &header, packet, out),
            ip::protocol::ICMP | ip::protocol::ICMPV6 => {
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
        S: Listeners<L>,
        L::Segments: SegmentsIn<S>,
        P: From<ConnectionProc<L::Stack, L::Segments, L::Wake>>,
    {
        let Some((number, remote, flags)) = ports(header, &packet) else {
            return;
        };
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
        let waiting = env.state().network().accepted(&flow.port);
        if let Some(to) = env.state().network().connection(&flow) {
            // An ACK that would finish a handshake while the listener's
            // backlog is full is dropped. The connection sends its SYN-ACK
            // again, and the handshake finishes once the program has taken
            // one, or is given up.
            let finishing = flags & 0x16 == 0x10 && env.state().network().handshaking(&flow);
            if finishing
                && env
                    .state()
                    .listeners()
                    .get(&flow.port)
                    .is_some_and(|listened| waiting >= listened.listener().backlog())
            {
                return;
            }
            // A segment the connection has no room for is dropped, and the
            // peer sends it again.
            let _ = env.send(to, packet);
            return;
        }
        let holder = env.state().network().holder(&flow.port);
        let listened = match env.state().listeners().get(&flow.port) {
            Some(listened) if Some(listened.lease()) == holder => listened,
            stale => {
                if stale.is_some() {
                    // The program that listened let the port go.
                    env.state().listeners().remove(&flow.port);
                }
                self.refuse(env, &packet, out);
                return;
            }
        };
        // A listening socket takes a SYN alone among SYN, FIN, RST and ACK.
        // It answers a segment with ACK with a RST, and drops the rest, a
        // SYN with FIN among them, as Linux does.
        if flags & 0x17 != 0x02 {
            if flags & 0x10 != 0 {
                self.refuse(env, &packet, out);
            }
            return;
        }
        let lease = listened.lease();
        let listener = listened.listener();
        // A SYN while the backlog is full opens nothing.
        if waiting >= listener.backlog() {
            if listener.settings().reset_full_queue {
                self.refuse(env, &packet, out);
            }
            return;
        }
        let ring = listener.post();
        let (stack, node, room, settings, wire) = (
            listener.stack(&flow),
            listener.node(),
            listener.room(),
            listener.settings(),
            listener.wire(),
        );
        let Some((stack, wake)) = stack else {
            self.refuse(env, &packet, out);
            return;
        };
        let into = tcp::Accept {
            to_net: self.post,
            node: node.unwrap_or(self.node),
            room,
            stack,
            wake,
            lease,
            settings,
            wire,
            entropy: self.connection_entropy(),
        };
        match tcp::accept(env, &self.keys, flow, packet, into) {
            // The program hears of the connection once its handshake is
            // done, so a SYN that is never answered, as a scan's, is no
            // accepted connection.
            Attempt::Opened(proc) => env.state().network().await_handshake(flow, proc, ring),
            Attempt::Refused(rst) => out.send(rst),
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
        let Some((number, _, _)) = ports(header, &packet) else {
            return;
        };
        let port = Port {
            machine: self.machine,
            protocol: Protocol::Udp,
            number,
        };
        if let Some(to) = env.state().network().receiver(&port) {
            let _ = env.send(to, packet);
            return;
        }
        let (kind, code) = if header.dst.is_ipv4() { (3, 3) } else { (1, 4) };
        if let Some(unreachable) = icmp::error(&packet, header.dst, kind, code, 0) {
            out.send(unreachable);
        }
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
