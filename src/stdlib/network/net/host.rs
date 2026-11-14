//! [`EndHost`]: the stdlib's machine, which runs the world's programs and
//! accepts the connections they listen for.

use std::marker::PhantomData;
use std::net::SocketAddr;

use fictionet::stdlib::layer::Layer;
use fictionet::stdlib::network::ip::{self, Header};
use fictionet::stdlib::network::tcp::{self, ConnectionProc, Keys};
use fictionet::stdlib::network::{Accepted, Flow, Listeners, MachineId, Network, Port, Protocol};
use fictionet::world::{BudgetId, Env, LinkEnd};
use fictionet::{Packet, Seed, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::SegmentOptions;

use super::{Machine, MachineOut};

/// What a program listens with: what each connection it accepts is made
/// with, and where the program hears of it. The world's state keeps one
/// for each listened port ([`Listeners`]).
pub trait Listener {
    /// The stack above each connection.
    type Stack: Layer;
    /// The options each connection puts on its segments.
    type Segments;

    /// The stack for a new connection. A run's listener puts its
    /// program's job region in it, so the connection's work runs in the
    /// program's region.
    fn stack(&self) -> Self::Stack;

    /// The options for a new connection's segments. Default none.
    fn segments(&self) -> Option<Self::Segments> {
        None
    }

    /// The program's node, where each connection's proc and inbox count.
    /// It must be the network proc's node or under it, as a node the
    /// world makes in [`Programs::start`] is.
    fn node(&self) -> BudgetId;

    /// The bytes each connection's inbox holds. Default as many as its
    /// window.
    fn room(&self) -> usize {
        tcp::ROOM
    }

    /// The post end of the program's inbox, which the machine rings with
    /// an empty packet for each connection it accepts.
    fn post(&self) -> LinkEnd;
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
/// opens ([`Programs`]), and handles each TCP segment the fabric brings
/// it:
///
/// - A segment of a connection in the connection table goes to that
///   connection.
/// - A SYN for a port a program listens on opens a connection
///   ([`ConnectionProc`]) in the program's node. The machine queues its
///   [`Accepted`] in the world's network state and rings the program.
/// - Any other TCP segment gets a RST, unless it is one, as Linux answers
///   a port with no listener and a segment no connection takes. A packet
///   that is not TCP is dropped.
pub struct EndHost<L> {
    machine: MachineId,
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
    P: From<ConnectionProc<L::Stack, L::Segments>>,
    L: Listener,
    L::Segments: SegmentOptions,
{
    fn open(env: &mut Env<'_, S, P>, machine: MachineId, post: LinkEnd) -> Option<Self> {
        let mut entropy = S::start(env, machine)?;
        let keys = Keys::new(&mut entropy);
        Some(EndHost {
            machine,
            post,
            keys,
            entropy,
            listener: PhantomData,
        })
    }

    fn arrive(&mut self, env: &mut Env<'_, S, P>, packet: Packet, out: &mut MachineOut) {
        let Some((flow, syn)) = tcp_flow(self.machine, &packet) else {
            return;
        };
        if let Some(to) = env.state().network().connection(&flow) {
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
        if !syn {
            // A segment of no connection, for a port that listens: a
            // listening socket answers it with a RST.
            self.refuse(env, &packet, out);
            return;
        }
        let listener = listened.listener();
        let ring = listener.post();
        let (node, room, stack, segments) = (
            listener.node(),
            listener.room(),
            listener.stack(),
            listener.segments(),
        );
        let into = tcp::Accept {
            to_net: self.post,
            node,
            room,
            stack,
            segments,
            entropy: self.connection_entropy(),
        };
        let Some(proc) = tcp::accept(env, &self.keys, flow, packet, into) else {
            return;
        };
        env.state()
            .network()
            .queue_accepted(Accepted { flow, proc });
        // The ring is only a wake: one the inbox has no room for is
        // dropped, and the connection waits in the queue all the same.
        let _ = env.send(ring, Packet::new(Vec::new()));
    }
}

/// The flow of `packet` on `machine`, if it is a TCP segment, and whether
/// it is a SYN that opens a connection: SYN set, and ACK and RST not.
fn tcp_flow(machine: MachineId, packet: &Packet) -> Option<(Flow, bool)> {
    let header = Header::parse_whole(packet)?;
    if header.protocol != ip::protocol::TCP {
        return None;
    }
    let tcp = packet.get(header.payload.clone())?;
    let (src, dst) = (
        u16::from_be_bytes([*tcp.first()?, *tcp.get(1)?]),
        u16::from_be_bytes([*tcp.get(2)?, *tcp.get(3)?]),
    );
    let flags = *tcp.get(13)?;
    let flow = Flow {
        port: Port {
            machine,
            protocol: Protocol::Tcp,
            number: dst,
        },
        local: header.dst,
        remote: SocketAddr::new(header.src, src),
    };
    Some((flow, flags & 0x16 == 0x02))
}
