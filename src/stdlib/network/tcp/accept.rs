//! [`accept`]: a SYN for a port a program listens on becomes a
//! [`ConnectionProc`] of its own.
//!
//! A machine calls it in the network proc's step, for a SYN whose flow no
//! connection holds. The connection gets a socket of its own, which takes
//! the SYN and waits in SYN-RECEIVED. Its proc's first step sends the
//! SYN-ACK, and the rest of the handshake is the proc's.
//!
//! This is the plain listener: no SYN cookies and no backlog, which the
//! engine's listener has. ECN is declined: the SYN-ACK carries no ECE, so
//! the peer marks nothing.

use std::net::SocketAddr;

use fictionet::stdlib::layer::Layer;
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::{Flow, MachineId, Network};
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId};
use fictionet::{Packet, Seed, SeededEntropy, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::{self as stcp, NoSegments, SegmentOptions, State as TcpState};
use smoltcp::wire::{IpRepr, TcpPacket, TcpRepr, TcpSum};

use super::engine::{Output, Sequences, new_socket};
use super::proc::{ConnectionProc, Parts, open, own_blocks};
use super::{BUFFER, Settings, Wire};

/// The bytes an accepted connection's inbox holds: as many as its window.
pub(crate) const ROOM: usize = BUFFER;

/// A machine's keys for the connections it accepts: the key of their
/// initial sequence numbers, which each connection keeps a copy of, and
/// the secret their timestamp offsets come from, when the settings derive
/// one.
pub(crate) struct Keys {
    sequences: Sequences,
    secret: [u8; 32],
}

impl Keys {
    /// Keys drawn from `entropy`, the machine's random stream.
    pub(crate) fn new(entropy: &mut Stream) -> Keys {
        let mut seed = [0; 32];
        entropy.fill(&mut seed);
        let mut secret = [0; 32];
        entropy.fill(&mut secret);
        Keys {
            sequences: Sequences::new(&SeededEntropy::new(Seed(seed))),
            secret,
        }
    }
}

/// A fork uses the same keys: a key is never changed.
impl Fork for Keys {
    fn fork(&self) -> Keys {
        Keys {
            sequences: self.sequences.clone(),
            secret: self.secret,
        }
    }
}

/// What an accepted connection is made with: where its segments go, the
/// node it counts in, and what runs above it.
pub(crate) struct Accept<C, O> {
    /// The post end of the machine's inbox in the network.
    pub(crate) to_net: LinkEnd,
    /// The node of the program that listens, where the connection's proc
    /// and its inbox count.
    pub(crate) node: BudgetId,
    /// The bytes its inbox holds.
    pub(crate) room: usize,
    /// The stack above it.
    pub(crate) stack: C,
    /// The options it puts on its segments, if any.
    pub(crate) segments: Option<O>,
    /// Its TCP settings, and what its segments show of the stack.
    pub(crate) settings: Settings,
    pub(crate) wire: Wire,
    /// Its random stream: its stack's, and its IPv4 identification's
    /// when the settings draw one.
    pub(crate) entropy: Stream,
}

/// Opens a connection for `syn`, a SYN on `flow` that no connection holds,
/// in the step of `env`'s proc, the network: a socket of its own takes the
/// SYN and waits in SYN-RECEIVED, and its proc is opened in `into.node`
/// with [`open`]. Its first step sends the SYN-ACK.
///
/// `None`, with nothing made, when the segment is not a SYN its socket
/// takes, or another connection holds the flow.
pub(crate) fn accept<S, P, C, O, W: Default>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    syn: Packet,
    into: Accept<C, O>,
) -> Option<ProcId>
where
    S: Network,
    P: From<ConnectionProc<C, O, W>>,
    C: Layer,
    O: SegmentOptions,
{
    let Accept {
        to_net,
        node,
        room,
        stack,
        segments,
        settings,
        wire,
        mut entropy,
    } = into;
    let sum = match syn.checksums().transport {
        true => TcpSum::Verified,
        false => TcpSum::Check,
    };
    let packet = syn.into_chunk();
    let ip = Header::parse_whole(&packet)?;
    let ip_repr = IpRepr::parse(&packet).ok()?;
    let t = &packet[ip.payload.clone()];
    let tcp = TcpPacket::new_unchecked(t);
    let mut repr = TcpRepr::parse_with(
        &tcp,
        &ip.src.into(),
        &ip.dst.into(),
        settings.ignore_malformed_options,
        sum,
    )
    .ok()?;
    // A SYN alone among SYN, FIN, RST and ACK: a listening socket drops a
    // SYN with FIN, as Linux does.
    if t[13] & 0x17 != 0x02 {
        return None;
    }
    repr.ignore_extensions(wire.window_scale, wire.sack);
    let local = SocketAddr::new(flow.local, flow.port.number);
    let (budget, pool) = own_blocks();
    let mut socket = new_socket(BUFFER, &budget, &pool).with_options(segments);
    socket.set_settings(settings.socket);
    socket.set_syn_mss(wire.mss);
    if let Some(id) = settings.ipv4_id {
        let mut seed = [0; 32];
        entropy.fill(&mut seed);
        socket.set_ipv4_identification(id(&SeededEntropy::new(Seed(seed))));
    }
    socket.set_timeout(settings.timeout.map(Into::into));
    socket.set_keep_alive(settings.keep_alive.map(Into::into));
    socket.set_tsval_generator(settings.timestamp_clock);
    socket
        .listen(local.port())
        .expect("a new socket listens on any port");
    let mut cx = keys.sequences.context(local.ip(), env.now());
    if !socket.accepts(&mut cx, &ip_repr, &repr) {
        return None;
    }
    let start = ip.payload.start + usize::from(tcp.header_len());
    let payload = packet.slice(start..start + repr.payload.len());
    // A SYN taken in LISTEN gets no reply here: the SYN-ACK is the
    // socket's to send, in the proc's first step.
    let _ = socket.process(&mut cx, &ip_repr, &repr, tcp.options(), &payload);
    if socket.state() != TcpState::SynReceived {
        return None;
    }
    if let Some(offset) = settings.timestamp_offset {
        socket.set_timestamp_offset(offset(&keys.secret, local.ip(), flow.remote.ip()));
    }
    let parts = Parts {
        socket,
        sequences: keys.sequences.clone(),
        local,
        remote: flow.remote,
        flow,
        to_net,
        ecn: false,
        settings,
        wire,
        stack,
        entropy,
        budget,
    };
    open(env, node, room, parts).ok()
}

/// The RST that answers `segment`, which arrived at `machine` for a port
/// with no listener and no connection, as RFC 9293 section 3.10.7.1 says
/// of the CLOSED state and as Linux answers. `None` for a segment that is
/// itself a RST, or that is not TCP.
pub(crate) fn refuse<S: Network, P>(
    env: &mut Env<'_, S, P>,
    machine: MachineId,
    segment: &Packet,
) -> Option<Packet> {
    let ip = Header::parse_whole(segment)?;
    let ip_repr = IpRepr::parse(&segment[..]).ok()?;
    let t = &segment[ip.payload.clone()];
    let repr = TcpRepr::parse_with(
        &TcpPacket::new_unchecked(t),
        &ip.src.into(),
        &ip.dst.into(),
        Settings::default().ignore_malformed_options,
        TcpSum::Check,
    )
    .ok()?;
    if t[13] & 0x04 != 0 {
        return None;
    }
    let (ip, tcp) = stcp::Socket::<NoSegments>::rst_reply(&ip_repr, &repr);
    let mut output = Output::for_connection(Wire::default());
    let blocks = env.state().network().blocks().clone();
    let mut ids = || env.state().network().next_ipv4_id(machine);
    output
        .emit_with(ip, tcp, None, &mut ids, Some(&blocks))
        .ok()?;
    output.ready_sent(|_| {});
    output.take_ready()
}

#[cfg(test)]
mod tests;
