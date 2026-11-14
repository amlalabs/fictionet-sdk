//! [`accept`]: a SYN for a port a program listens on becomes a
//! [`ConnectionProc`] of its own.
//!
//! A machine calls it in the network proc's step, for a SYN whose flow no
//! connection holds. The connection gets a socket of its own, which takes
//! the SYN and waits in SYN-RECEIVED. Its proc's first step sends the
//! SYN-ACK, and the rest of the handshake is the proc's.
//!
//! A listener with an [`Answer`] has its say in the handshake as the
//! engine's listener does: the machine asks it of the SYN here, and the
//! connection keeps its handshake ([`Handshaking`]) and asks the
//! listener's answer, through the world's state, of its SYN-ACKs sent
//! again and of the ACK that completes the handshake.
//!
//! This is the plain listener: no SYN cookies and no backlog, which the
//! engine's listener has. ECN is declined: the SYN-ACK carries no ECE, so
//! the peer marks nothing.

use std::net::SocketAddr;
use std::sync::Arc;

use fictionet::stdlib::layer::Layer;
use fictionet::stdlib::network::ip::{
    Header, Ipv4Option, Ipv4Reply, encode_ipv4_options, ipv4_options, set_header_checksum,
};
use fictionet::stdlib::network::{Flow, MachineId, Network, Port};
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId};
use fictionet::{Packet, Seed, SeededEntropy, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::{self as stcp, State as TcpState};
use smoltcp::wire::{IpRepr, TcpPacket, TcpRepr, TcpSum};

use super::engine::{Output, Sequences, new_socket};
use super::proc::{ConnectionProc, Parts, open, own_blocks};
use super::{
    AckAnswer, Answer, BUFFER, Handshake, HandshakeOrigin, SegmentsIn, Settings, Syn, SynAnswer,
    TcpOption, Wire, encode, segment_options,
};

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
/// node it counts in, what runs above it, and what wakes it.
pub(crate) struct Accept<C, W> {
    /// The post end of the machine's inbox in the network.
    pub(crate) to_net: LinkEnd,
    /// The node of the program that listens, where the connection's proc
    /// and its inbox count.
    pub(crate) node: BudgetId,
    /// The bytes its inbox holds.
    pub(crate) room: usize,
    /// The stack above it.
    pub(crate) stack: C,
    /// What gets its proc stepped when a layer of the stack is woken, and
    /// what it hands the program once its handshake is done.
    pub(crate) wake: W,
    /// The lease that holds the listened port: the handshake asks only
    /// the answer of the listener it names.
    pub(crate) lease: ProcId,
    /// Its TCP settings, and what its segments show of the stack.
    pub(crate) settings: Settings,
    pub(crate) wire: Wire,
    /// Its random stream: its stack's, and its IPv4 identification's
    /// when the settings draw one.
    pub(crate) entropy: Stream,
}

/// What [`accept`] made of a SYN.
pub(crate) enum Attempt {
    /// A connection opened for it, in this proc.
    Opened(ProcId),
    /// The listener's answer refused it, with this RST.
    Refused(Packet),
    /// Nothing: it is not a SYN a socket takes, the listener's answer
    /// dropped it, or another connection holds the flow.
    Dropped,
}

/// Opens a connection for `syn`, a SYN on `flow` that no connection holds,
/// in the step of `env`'s proc, the network: a socket of its own takes the
/// SYN and waits in SYN-RECEIVED, and its proc is opened in `into.node`
/// with [`open`]. Its first step sends the SYN-ACK.
///
/// The listener's [`Answer`], which the world's state hands out
/// ([`SegmentsIn::answer`]), is asked of the SYN once the socket would take
/// it, as the engine asks it: what it adds goes on the SYN-ACK and its
/// IPv4 header, and a refusal is answered with a RST.
pub(crate) fn accept<S, P, C, O, W>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    syn: Packet,
    into: Accept<C, W>,
) -> Attempt
where
    S: Network,
    P: From<ConnectionProc<C, O, W>>,
    C: Layer,
    O: SegmentsIn<S>,
{
    let Accept {
        to_net,
        node,
        room,
        stack,
        wake,
        lease,
        settings,
        wire,
        mut entropy,
    } = into;
    let sum = match syn.checksums().transport {
        true => TcpSum::Verified,
        false => TcpSum::Check,
    };
    let packet = syn.into_chunk();
    let Some(ip) = Header::parse_whole(&packet) else {
        return Attempt::Dropped;
    };
    let Ok(ip_repr) = IpRepr::parse(&packet) else {
        return Attempt::Dropped;
    };
    let t = &packet[ip.payload.clone()];
    let tcp = TcpPacket::new_unchecked(t);
    let Ok(mut repr) = TcpRepr::parse_with(
        &tcp,
        &ip.src.into(),
        &ip.dst.into(),
        settings.ignore_malformed_options,
        sum,
    ) else {
        return Attempt::Dropped;
    };
    // A SYN alone among SYN, FIN, RST and ACK: a listening socket drops a
    // SYN with FIN, as Linux does.
    if t[13] & 0x17 != 0x02 {
        return Attempt::Dropped;
    }
    repr.ignore_extensions(wire.window_scale, wire.sack);
    let local = SocketAddr::new(flow.local, flow.port.number);
    let (budget, pool) = own_blocks();
    let mut socket = new_socket(BUFFER, &budget, &pool).with_options(None);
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
        return Attempt::Dropped;
    }
    let mut handshaking = None;
    if let Some(answer) = O::answer(env.state(), &flow.port) {
        let syn = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        match syn_answer(
            answer,
            &packet,
            &ip,
            t,
            local,
            flow.remote,
            syn,
            wire,
            lease,
        ) {
            SynSaid::Accept(said) => handshaking = Some(said),
            SynSaid::Reset(options) => {
                let machine = flow.port.machine;
                return reset(env, machine, &ip_repr, &repr, &options, wire)
                    .map_or(Attempt::Dropped, Attempt::Refused);
            }
            SynSaid::Drop => return Attempt::Dropped,
        }
    }
    let start = ip.payload.start + usize::from(tcp.header_len());
    let payload = packet.slice(start..start + repr.payload.len());
    // A SYN taken in LISTEN gets no reply here: the SYN-ACK is the
    // socket's to send, in the proc's first step.
    let _ = socket.process(&mut cx, &ip_repr, &repr, tcp.options(), &payload);
    if socket.state() != TcpState::SynReceived {
        return Attempt::Dropped;
    }
    if let Some(offset) = settings.timestamp_offset {
        socket.set_timestamp_offset(offset(&keys.secret, local.ip(), flow.remote.ip()));
    }
    let handshaking = handshaking.map(|(handshaking, reply): (Handshaking, Ipv4Reply)| {
        let added = handshaking.handshake.syn_ack.as_deref().unwrap_or_default();
        let wire: Vec<_> = added.iter().filter_map(TcpOption::to_wire).collect();
        socket
            .set_syn_options(&wire)
            .expect("the answer's SYN-ACK options were checked");
        socket
            .set_syn_ipv4_options(&reply.options, reply.destination)
            .expect("the answer's IPv4 options were checked");
        Box::new(handshaking)
    });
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
        handshaking,
    };
    match open(env, node, room, parts, wake) {
        Ok(proc) => Attempt::Opened(proc),
        Err(_) => Attempt::Dropped,
    }
}

/// What a listener's answer said of a SYN.
enum SynSaid {
    /// Take it: the handshake the connection keeps, and the IPv4 options
    /// of its SYN-ACK.
    Accept((Handshaking, Ipv4Reply)),
    /// Refuse it with a RST that carries these options, whole options from
    /// [`encode`].
    Reset(Vec<u8>),
    /// Drop it without a word.
    Drop,
}

/// Asks `answer` of the SYN `t`, whose IP packet is `packet` with header
/// `ip`, from `remote` to `local` with sequence number `seq`, as the
/// engine asks it: [`Answer::syn`], and then, over IPv4,
/// [`Answer::ipv4_options`]. Options the SYN-ACK cannot carry refuse it
/// with a plain RST.
#[allow(clippy::too_many_arguments)]
fn syn_answer<A: Answer + ?Sized>(
    answer: &mut A,
    packet: &[u8],
    ip: &Header,
    t: &[u8],
    local: SocketAddr,
    remote: SocketAddr,
    seq: u32,
    wire: Wire,
    lease: ProcId,
) -> SynSaid {
    let syn: Arc<[TcpOption]> = segment_options(t)
        .iter()
        .filter(|option| match option {
            TcpOption::SackPermitted | TcpOption::Sack(_) => wire.sack,
            TcpOption::WindowScale(_) => wire.window_scale,
            _ => true,
        })
        .cloned()
        .collect();
    let syn_ipv4 = match ip.src.is_ipv4() {
        true => match ipv4_options(packet) {
            Ok(options) => Some(options),
            Err(_) => return SynSaid::Drop,
        },
        false => None,
    };
    let asked = Syn {
        options: &syn,
        ipv4_options: syn_ipv4.as_deref().unwrap_or_default(),
        to: local,
        from: remote,
        seq,
        cookie: false,
    };
    let added = match answer.syn(&asked) {
        SynAnswer::Accept(added) => added,
        // Options that cannot be sent leave a plain RST.
        SynAnswer::Refuse(refusal) => return SynSaid::Reset(encode(&refusal).unwrap_or_default()),
    };
    if encode(&added).is_none() {
        return SynSaid::Reset(Vec::new());
    }
    let reply = match local.is_ipv4() {
        true => match answer.ipv4_options(&asked) {
            Some(reply) => reply,
            None => return SynSaid::Drop,
        },
        false => Ipv4Reply::default(),
    };
    if encode_ipv4_options(&reply.options).is_err() {
        return SynSaid::Reset(Vec::new());
    }
    let handshake = Handshake {
        origin: HandshakeOrigin::Syn,
        syn: Some(syn),
        syn_ack: Some(added.into()),
        syn_ipv4: syn_ipv4.map(Arc::from),
        syn_ack_ipv4: local.is_ipv4().then(|| reply.options.clone().into()),
        ack: Arc::default(),
        ack_payload: 0,
        irs: seq,
        iss: 0,
    };
    let handshaking = Handshaking {
        handshake,
        lease,
        sent: false,
        done: false,
    };
    SynSaid::Accept((handshaking, reply))
}

/// What a connection whose listener has an [`Answer`] keeps of its
/// handshake, as the answer sees it: what the connection shows the
/// listener's answer at its SYN-ACKs sent again and at the ACK that
/// completes the handshake. The answer itself stays with the listener.
#[derive(Clone)]
pub(super) struct Handshaking {
    handshake: Handshake,
    /// The lease that held the listened port when the SYN came: the
    /// listener whose answer the handshake is.
    lease: ProcId,
    /// A SYN-ACK went out: the next is one sent again.
    sent: bool,
    /// The ACK that completes it came.
    done: bool,
}

/// What the listener's answer says of the ACK that completed a handshake.
pub(super) enum AckSaid<O> {
    /// Take the connection, with these options on its segments from that
    /// ACK on, if any.
    Take(Option<O>),
    /// Refuse it with a RST that carries these options, whole options from
    /// [`encode`], in answer to that ACK.
    Reset(Vec<u8>),
    /// Forget it without a word.
    Drop,
}

impl Handshaking {
    /// The handshake, as far as it has gone.
    pub(super) fn handshake(&self) -> &Handshake {
        &self.handshake
    }

    /// Whether the listener the handshake was accepted under still listens
    /// on `port`: whether its lease still holds the port in `state`.
    fn listens<S: Network>(&self, state: &mut S, port: &Port) -> bool {
        state.network().holder(port) == Some(self.lease)
    }

    /// Sees `packet`, a segment the connection on `port` sends, until its
    /// handshake is done: a SYN-ACK gives the handshake its initial
    /// sequence number, and one sent again, over IPv4, carries the IPv4
    /// options of the listener's
    /// [`Answer::retransmit_ipv4_options`], which `state` hands out, in
    /// place of the first one's, when it gives some that can be sent, and
    /// while that listener still listens.
    pub(super) fn sent<S: Network, O: SegmentsIn<S>>(
        &mut self,
        packet: &mut Packet,
        state: &mut S,
        port: &Port,
    ) {
        if self.done {
            return;
        }
        let Some(ip) = Header::parse_whole(packet) else {
            return;
        };
        let t = ip.payload(packet);
        if t.len() < 20 || t[13] & 0x12 != 0x12 {
            return;
        }
        self.handshake.iss = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        let again = std::mem::replace(&mut self.sent, true);
        if again
            && ip.src.is_ipv4()
            && self.listens(state, port)
            && let Some(options) =
                O::answer(state, port).and_then(|a| a.retransmit_ipv4_options(&self.handshake))
        {
            with_ipv4_options(packet, ip.payload.start, &options);
        }
    }

    /// The ACK from `from` that completed the handshake came, with
    /// `options` and `payload` bytes of data: what the answer of the
    /// listener on `port`, which `state` hands out, says of it. A
    /// handshake answered with a SYN cookie takes what the answer kept of
    /// its SYN first ([`Answer::cookie`]). Only the listener the handshake
    /// was accepted under is asked: once its lease no longer holds the
    /// port, the ACK gets a plain RST, as a closed port answers, and no
    /// other listener's answer sees the handshake.
    pub(super) fn completed<S: Network, O: SegmentsIn<S>>(
        &mut self,
        state: &mut S,
        port: &Port,
        from: SocketAddr,
        options: Arc<[TcpOption]>,
        payload: usize,
    ) -> AckSaid<O> {
        self.done = true;
        if !self.listens(state, port) {
            return AckSaid::Reset(Vec::new());
        }
        let handshake = &mut self.handshake;
        handshake.ack = options;
        handshake.ack_payload = payload;
        let Some(answer) = O::answer(state, port) else {
            return AckSaid::Take(None);
        };
        if handshake.syn_ack.is_none()
            && let Some(kept) = answer.cookie(from, handshake)
        {
            handshake.syn = Some(kept.syn);
            handshake.syn_ack = Some(kept.syn_ack);
            handshake.syn_ipv4 = kept.syn_ipv4;
            handshake.syn_ack_ipv4 = kept.syn_ack_ipv4;
        }
        match answer.ack(handshake) {
            AckAnswer::Accept => AckSaid::Take(O::segments(state, port, handshake)),
            // Options that cannot be sent leave a plain RST.
            AckAnswer::Refuse(refusal) => AckSaid::Reset(encode(&refusal).unwrap_or_default()),
            AckAnswer::Drop => AckSaid::Drop,
        }
    }
}

/// A fork keeps the same handshake: the answer is the listener's, in the
/// world's state, which forks with the world.
impl Fork for Handshaking {
    fn fork(&self) -> Handshaking {
        self.clone()
    }
}

/// Puts `options` in place of the IPv4 options of `packet`, an IPv4
/// packet whose header ends at `header_end`, padded to a whole header.
/// The header changes length, so the packet is written again. Options
/// that cannot be encoded, or a packet that would grow too long, leave it
/// as it is.
pub(super) fn with_ipv4_options(packet: &mut Packet, header_end: usize, options: &[Ipv4Option]) {
    let Ok(mut bytes) = encode_ipv4_options(options) else {
        return;
    };
    bytes.resize(bytes.len().div_ceil(4) * 4, 0);
    let header_len = 20 + bytes.len();
    let Ok(length) = u16::try_from(packet.len() + header_len - header_end) else {
        return;
    };
    let mut rebuilt = Vec::with_capacity(packet.len() + bytes.len());
    rebuilt.extend_from_slice(&packet[..20]);
    rebuilt.extend_from_slice(&bytes);
    rebuilt.extend_from_slice(&packet[header_end..]);
    rebuilt[0] = 0x40 | (header_len / 4) as u8;
    rebuilt[2..4].copy_from_slice(&length.to_be_bytes());
    set_header_checksum(&mut rebuilt[..header_len]);
    *packet = Packet::new(rebuilt);
}

/// The RST that answers the segment `tcp` in `ip`, which arrived at
/// `machine`, as RFC 9293 section 3.10.7.1 forms a reset, with window 0
/// and `options`, whole options from [`encode`], as its only options,
/// written with `wire`'s header fields.
fn reset<S: Network, P>(
    env: &mut Env<'_, S, P>,
    machine: MachineId,
    ip: &IpRepr,
    tcp: &TcpRepr<'_>,
    options: &[u8],
    wire: Wire,
) -> Option<Packet> {
    let (ip, tcp) = stcp::Socket::rst_reply_with(ip, tcp, options);
    let mut output = Output::for_connection(wire);
    let blocks = env.state().network().blocks().clone();
    let mut ids = || env.state().network().next_ipv4_id(machine);
    output
        .emit_with(ip, tcp, None, &mut ids, Some(&blocks))
        .ok()?;
    output.ready_sent(|_| {});
    output.take_ready()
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
    reset(env, machine, &ip_repr, &repr, &[], Wire::default())
}

#[cfg(test)]
mod tests;
