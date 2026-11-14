//! [`accept`]: a SYN for a port a program listens on becomes a
//! [`ConnectionProc`] of its own.
//!
//! A machine calls it in the network proc's step, for a SYN whose flow no
//! connection holds. The connection gets a socket of its own, which takes
//! the SYN and waits in SYN-RECEIVED. Its proc's first step sends the
//! SYN-ACK, and the rest of the handshake is the proc's.
//!
//! A listener with an [`Answer`] has its say in the handshake as the
//! machine routes the SYN here, and the
//! connection keeps its handshake ([`Handshaking`]) and asks the
//! listener's answer, through the world's state, of its SYN-ACKs sent
//! again and of the ACK that completes the handshake.
//!
//! The machine and connection enforce the listener's accept backlog.
//! A full half-open backlog uses stateless cookies when configured. ECN
//! negotiation and accepted handshake options stay with the connection.

use std::net::SocketAddr;
use std::sync::Arc;

use fictionet::stdlib::layer::Layer;
use fictionet::stdlib::network::ip::{
    Header, Ipv4Option, Ipv4Reply, encode_ipv4_options, ipv4_options, set_header_checksum,
};
use fictionet::stdlib::network::{Flow, MachineId, Network, Port};
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId, Step};
use fictionet::{Packet, Seed, Stream};
use fictionet_buf::{Audit, Fork};
use smoltcp::socket::tcp::{self as stcp, State as TcpState};
use smoltcp::wire::{IpRepr, TcpPacket, TcpRepr, TcpSum};

use super::proc::ConnectionProc;
use super::socket::{Output, Sequences, new_socket};
use super::{
    AckAnswer, Answer, BUFFER, Handshake, HandshakeOrigin, SegmentsIn, Settings, SynAnswer,
    TcpOption, Wire, encode, segment_options,
};

/// The bytes an accepted connection's inbox holds: as many as its window.
pub(crate) const ROOM: usize = BUFFER;

/// A machine's keys for the connections it accepts: the key of their
/// initial sequence numbers, which each connection keeps a copy of, and
/// the secret their timestamp offsets come from, when the settings derive
/// one.
#[derive(PartialEq, Eq, Hash)]
pub(crate) struct Keys {
    sequences: Sequences,
    secret: [u8; 32],
}

impl Keys {
    /// Keys drawn from `entropy`, the machine's random stream.
    pub(crate) fn new(entropy: &mut Stream) -> Keys {
        let mut seed = [0; 32];
        entropy.fill(&mut seed);
        let secret = timestamp_secret(entropy);
        Keys {
            sequences: Sequences::new(&mut Stream::new(Seed(seed))),
            secret,
        }
    }
}

pub(super) fn timestamp_secret(entropy: &Stream) -> [u8; 32] {
    let mut secret = [0; 32];
    entropy
        .child(fictionet::Label::Named("TCP timestamp offsets"))
        .fill(&mut secret);
    secret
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
    /// Nothing: it is not a SYN a socket takes, the listener's answer
    /// dropped it, or another connection holds the flow.
    Dropped,
}

/// Reserves one connection owner; its first step builds the socket.
pub(crate) fn accept<S, P, C, O, W, T, F>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    syn: Packet,
    into: Accept<C, W>,
    factory: F,
) -> Attempt
where
    S: Network,
    P: From<ConnectionProc<C, O, W, T, F>>,
    C: Layer,
    O: SegmentsIn<S>,
    T: Layer,
{
    // Reject malformed traffic before it consumes an opening or backlog place.
    // This borrows the wire representation and allocates no socket storage.
    let Some(header) = Header::parse_whole(&syn) else {
        return Attempt::Dropped;
    };
    let bytes = header.payload(&syn);
    let packet = TcpPacket::new_unchecked(bytes);
    let sum = if syn.checksums().transport {
        TcpSum::Verified
    } else {
        TcpSum::Check
    };
    if TcpRepr::parse_with(
        &packet,
        &header.src.into(),
        &header.dst.into(),
        into.settings.ignore_malformed_options,
        sum,
    )
    .is_err()
        || !bytes
            .get(13)
            .is_some_and(|flags| matches!(flags & 0x17, 2 | 0x10))
    {
        return Attempt::Dropped;
    }
    let checksums = fictionet::Checksums {
        transport: true,
        ..syn.checksums()
    };
    let syn = Packet::verified(syn.into_chunk(), checksums);
    super::proc::accept_in(env, keys.fork(), flow, syn, into, factory)
        .map_or(Attempt::Dropped, Attempt::Opened)
}

pub(super) enum Prepared<O: super::ConnectionOptions> {
    Ready(super::TcpLayer<O>, Option<Packet>),
    Refused(Packet),
    Dropped,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prepare<S: Network, P, O: SegmentsIn<S>>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    syn: Packet,
    room: usize,
    lease: ProcId,
    settings: Settings,
    wire: Wire,
    entropy: &mut Stream,
    budget: &fictionet::stdlib::layer::Budget,
) -> Prepared<O> {
    let sum = match syn.checksums().transport {
        true => TcpSum::Verified,
        false => TcpSum::Check,
    };
    let packet = syn.into_chunk();
    let Some(ip) = Header::parse_whole(&packet) else {
        return Prepared::Dropped;
    };
    let Ok(ip_repr) = IpRepr::parse(&packet) else {
        return Prepared::Dropped;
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
        return Prepared::Dropped;
    };
    // A SYN alone among SYN, FIN, RST and ACK: a listening socket drops a
    // SYN with FIN, as Linux does.
    let cookie = if t[13] & 0x17 == 0x10 {
        let Some(codec) = settings.cookies else {
            return Prepared::Dropped;
        };
        let irs = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_sub(1);
        let iss = u32::from_be_bytes(t[8..12].try_into().unwrap()).wrapping_sub(1);
        let options = segment_options(t);
        let input = super::CookieInput {
            key: &keys.secret,
            local: SocketAddr::new(flow.local, flow.port.number),
            remote: flow.remote,
            sequence: irs,
            now: env.now().since_start(),
            options: &options,
            ecn: false,
        };
        let Some(kept) = codec.validate(&input, iss) else {
            return Prepared::Dropped;
        };
        Some((irs, iss, kept))
    } else if t[13] & 0x17 == 0x02 {
        None
    } else {
        return Prepared::Dropped;
    };
    repr.ignore_extensions(wire.window_scale, wire.sack);
    let local = SocketAddr::new(flow.local, flow.port.number);
    let pool = fictionet::stdlib::layer::Pool::new(
        budget,
        super::socket::PACKET_SLOT,
        super::EGRESS_PACKETS,
    );
    let Some(socket) = new_socket(room, budget, &pool) else {
        return Prepared::Dropped;
    };
    let mut socket = socket.with_options(None);
    socket.set_settings(settings.socket);
    socket.set_syn_mss(wire.mss);
    if let Some(id) = settings.ipv4_id {
        let mut seed = [0; 32];
        entropy.fill(&mut seed);
        socket.set_ipv4_identification(id(&mut Stream::new(Seed(seed))));
    }
    socket.set_timeout(settings.timeout.map(Into::into));
    socket.set_keep_alive(settings.keep_alive.map(Into::into));
    socket.set_tsval_generator(settings.timestamp_clock);
    socket
        .listen(local.port())
        .expect("a new socket listens on any port");
    let mut cx = keys.sequences.context(local.ip(), env.now());
    if cookie.is_none() && !socket.accepts(&mut cx, &ip_repr, &repr) {
        return Prepared::Dropped;
    }
    let ip_ecn = if ip.src.is_ipv4() {
        packet[1] & 3
    } else {
        packet[1] >> 4 & 3
    };
    let ecn = cookie.as_ref().map_or(
        t[13] & 0xc0 == 0xc0 && (settings.ecn_syn)(ip_ecn, t[12] & 15),
        |(_, _, kept)| kept.ecn,
    );
    let handshaking;
    let mut offered = None;
    if let Some((irs, iss, kept)) = cookie {
        socket.accept_syn_cookie(
            local.into(),
            flow.remote.into(),
            irs,
            iss,
            kept.mss,
            super::socket::smol(env.now()),
        );
        socket.restore_cookie_options(
            kept.scale,
            kept.sack,
            kept.timestamp.and_then(|(offset, remote)| {
                settings
                    .timestamp_clock
                    .map(|clock| (clock, offset, remote))
            }),
        );
        handshaking = Some((
            Handshaking {
                handshake: Handshake {
                    origin: HandshakeOrigin::Cookie,
                    irs,
                    iss,
                    ..Handshake::default()
                },
                lease,
                sent: true,
                done: false,
            },
            Ipv4Reply::default(),
        ));
    } else {
        let Some(offer) = syn_offer(&packet, &ip, t, local, flow.remote, wire, false) else {
            return Prepared::Dropped;
        };
        handshaking = Some((Handshaking::offered(&offer, lease), Ipv4Reply::default()));
        offered = Some(offer);
    }
    let start = ip.payload.start + usize::from(tcp.header_len());
    let payload = packet.slice(start..start + repr.payload.len());
    // A SYN taken in LISTEN gets no reply here: the SYN-ACK is the
    // socket's to send, in the proc's first step.
    if cookie.is_none() {
        let _ = socket.process(&mut cx, &ip_repr, &repr, tcp.options(), &payload);
    }
    if socket.state() != TcpState::SynReceived {
        return Prepared::Dropped;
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
    let mut tcp = super::TcpLayer::from_socket(
        socket,
        keys.sequences.clone(),
        flow,
        settings,
        wire,
        budget.clone(),
        handshaking,
        env.now(),
        ecn,
    );
    let packet = Packet::from_chunk(packet);
    if let Some(offer) = offered {
        tcp.ask_syn(offer, packet);
        Prepared::Ready(tcp, None)
    } else {
        Prepared::Ready(tcp, Some(packet))
    }
}

fn syn_offer(
    packet: &[u8],
    ip: &Header,
    t: &[u8],
    local: SocketAddr,
    remote: SocketAddr,
    wire: Wire,
    cookie: bool,
) -> Option<super::Offer> {
    let options = segment_options(t)
        .iter()
        .filter(|option| match option {
            TcpOption::SackPermitted | TcpOption::Sack(_) => wire.sack,
            TcpOption::WindowScale(_) => wire.window_scale,
            _ => true,
        })
        .cloned()
        .collect();
    let ipv4_options = if ip.src.is_ipv4() {
        ipv4_options(packet).ok()?.into()
    } else {
        Arc::default()
    };
    Some(super::Offer {
        options,
        ipv4_options,
        to: local,
        from: remote,
        seq: u32::from_be_bytes(t[4..8].try_into().ok()?),
        cookie,
    })
}

/// What a connection whose listener has an [`Answer`] keeps of its
/// handshake, as the answer sees it: what the connection shows the
/// listener's answer at its SYN-ACKs sent again and at the ACK that
/// completes the handshake. The answer itself stays with the listener.
#[derive(Clone, PartialEq, Eq, Hash)]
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
    pub(super) fn listens<S: Network>(&self, state: &mut S, port: &Port) -> bool {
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

    pub(super) fn lease(&self) -> ProcId {
        self.lease
    }

    fn offered(offer: &super::Offer, lease: ProcId) -> Self {
        Self {
            handshake: Handshake {
                origin: HandshakeOrigin::Syn,
                syn: Some(offer.options.clone()),
                syn_ack: Some(Arc::default()),
                syn_ipv4: offer.to.is_ipv4().then(|| offer.ipv4_options.clone()),
                irs: offer.seq,
                ..Handshake::default()
            },
            lease,
            sent: false,
            done: false,
        }
    }

    pub(super) fn syn_replied<G>(
        &mut self,
        reply: super::Reply<G>,
        ipv4: bool,
    ) -> Result<Option<Ipv4Reply>, Vec<u8>> {
        let super::Reply::Syn {
            answer,
            ipv4: header,
        } = reply
        else {
            return Err(Vec::new());
        };
        let added = match answer {
            SynAnswer::Accept(added) => added,
            SynAnswer::Refuse(options) => return Err(encode(&options).unwrap_or_default()),
        };
        if encode(&added).is_none() {
            return Err(Vec::new());
        }
        let reply = if ipv4 {
            let Some(reply) = header else {
                return Ok(None);
            };
            if encode_ipv4_options(&reply.options).is_err() {
                return Err(Vec::new());
            }
            reply
        } else {
            Ipv4Reply::default()
        };
        self.handshake.syn_ack = Some(added.into());
        self.handshake.syn_ack_ipv4 = ipv4.then(|| reply.options.clone().into());
        Ok(Some(reply))
    }

    pub(super) fn begin(&mut self, options: Arc<[TcpOption]>, payload: usize) {
        self.handshake.ack = options;
        self.handshake.ack_payload = payload;
    }

    pub(super) fn completed<O: super::ConnectionOptions>(
        &mut self,
        reply: super::Reply<O::Segments>,
    ) -> AckSaid<O> {
        self.done = true;
        let super::Reply::Ack {
            answer,
            segments,
            kept,
        } = reply
        else {
            return AckSaid::Reset(Vec::new());
        };
        if self.handshake.origin == HandshakeOrigin::Cookie {
            if let Some(kept) = kept {
                self.handshake.syn = Some(kept.syn);
                self.handshake.syn_ack = Some(kept.syn_ack);
                self.handshake.syn_ipv4 = kept.syn_ipv4;
                self.handshake.syn_ack_ipv4 = kept.syn_ack_ipv4;
            }
        }
        match answer {
            AckAnswer::Accept => AckSaid::Take(segments.map(O::accepted)),
            AckAnswer::Refuse(options) => AckSaid::Reset(encode(&options).unwrap_or_default()),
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

impl fictionet::world::Rebase for Handshaking {
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        self.lease.rebase(basis)
    }
}

/// A bounded, one-shot owner of a listener's SYN-cookie decision and reply.
pub struct CookieProc<O: super::ConnectionOptions>(Box<Cookie<O::Work>>);

#[derive(PartialEq, Eq, Hash)]
struct Cookie<W> {
    owner: ProcId,
    charge: Option<fictionet::world::Charge>,
    flow: Flow,
    keys: Keys,
    packet: Packet,
    output: Option<Packet>,
    handshake: Handshaking,
    offer: super::Offer,
    work: Option<W>,
    settings: Settings,
    wire: Wire,
    buffer: usize,
    post: LinkEnd,
    until: fictionet::time::Instant,
    answered: bool,
}

impl<W: Fork> Fork for Cookie<W> {
    fn fork(&self) -> Self {
        Self {
            owner: self.owner,
            charge: self.charge.fork(),
            flow: self.flow,
            keys: self.keys.fork(),
            packet: self.packet.fork(),
            output: self.output.fork(),
            handshake: self.handshake.fork(),
            offer: self.offer.fork(),
            work: self.work.fork(),
            settings: self.settings,
            wire: self.wire,
            buffer: self.buffer,
            post: self.post,
            until: self.until,
            answered: self.answered,
        }
    }
}

/// Admits a cookie decision before retaining its packet or allocating its owner.
pub(crate) fn cookie<S: Network, P, O: SegmentsIn<S>>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    packet: Packet,
    settings: Settings,
    wire: Wire,
    lease: ProcId,
    buffer: usize,
    post: LinkEnd,
) where
    P: From<CookieProc<O>>,
{
    if settings.cookies.is_none() {
        return;
    }
    let Some(ip) = Header::parse_whole(&packet) else {
        return;
    };
    let t = ip.payload(&packet);
    if t.len() < 20 || t[13] & 0x17 != 2 {
        return;
    }
    if TcpRepr::parse_with(
        &TcpPacket::new_unchecked(t),
        &ip.src.into(),
        &ip.dst.into(),
        settings.ignore_malformed_options,
        if packet.checksums().transport {
            TcpSum::Verified
        } else {
            TcpSum::Check
        },
    )
    .is_err()
    {
        return;
    }
    // Each wire header has at most forty option bytes. Pay the largest
    // decoded option arrays and reply before parsing those arrays.
    let bytes = std::mem::size_of::<Cookie<O::Work>>()
        + packet.chunk().capacity()
        + 80 * (std::mem::size_of::<TcpOption>() + std::mem::size_of::<Ipv4Option>())
        + 240;
    let Some(charge) = env.room().try_charge(bytes) else {
        return;
    };
    let Some(offer) = syn_offer(
        &packet,
        &ip,
        t,
        SocketAddr::new(flow.local, flow.port.number),
        flow.remote,
        wire,
        true,
    ) else {
        env.release(charge);
        return;
    };
    let mut part = Some(CookieProc::<O>(Box::new(Cookie {
        owner: env.id(),
        charge: Some(charge),
        flow,
        keys: keys.fork(),
        packet,
        output: None,
        handshake: Handshaking::offered(&offer, lease),
        offer,
        work: None,
        settings,
        wire,
        buffer,
        post,
        until: env.now() + settings.handshake_timeout,
        answered: false,
    })));
    let _ = env.enter(lease, |env| {
        env.spawn(part.take().expect("cookie owner starts once"))
    });
    env.ring(lease);
    if let Some(mut part) = part {
        env.release(part.0.charge.take().expect("unpublished cookie payment"));
    }
}

impl<S: Network, P, O: SegmentsIn<S>> fictionet::world::Step<S, P> for CookieProc<O>
where
    O::Work: fictionet::world::Step<S, P, Output = super::Reply<O::Segments>>,
{
    type Output = ();
    fn step(&mut self, env: &mut Env<'_, S, P>) -> std::task::Poll<()> {
        let c = &mut self.0;
        if env.now() >= c.until || !c.handshake.listens(env.state(), &c.flow.port) {
            self.finish(env);
            return std::task::Poll::Ready(());
        }
        let _ = env.wake_at(c.until);
        if !c.answered {
            let reply = match super::layer::decide::<S, P, O>(
                env,
                &c.flow,
                &c.handshake,
                &mut c.work,
                super::Question::Syn(c.offer.clone()),
            ) {
                std::task::Poll::Pending => return std::task::Poll::Pending,
                std::task::Poll::Ready(reply) => reply,
            };
            c.output = match c.handshake.syn_replied(reply, c.flow.local.is_ipv4()) {
                Ok(Some(reply)) => cookie_reply(
                    env,
                    &c.keys,
                    c.flow,
                    &c.packet,
                    c.settings,
                    c.wire,
                    c.buffer,
                    &c.handshake,
                    reply,
                ),
                Ok(None) => None,
                Err(options) => Header::parse_whole(&c.packet).and_then(|header| {
                    let ip = IpRepr::parse(&c.packet[..]).ok()?;
                    let tcp = TcpPacket::new_unchecked(header.payload(&c.packet));
                    let repr = TcpRepr::parse_with(
                        &tcp,
                        &header.src.into(),
                        &header.dst.into(),
                        c.settings.ignore_malformed_options,
                        TcpSum::Check,
                    )
                    .ok()?;
                    reset(env, c.flow.port.machine, &ip, &repr, &options, c.wire)
                }),
            };
            c.answered = true;
            c.work = None;
        }
        if let Some(packet) = c.output.take() {
            if let Err(packet) = env.send(c.post, packet) {
                c.output = Some(packet);
                return std::task::Poll::Pending;
            }
        }
        self.finish(env);
        std::task::Poll::Ready(())
    }
    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        self.finish(env);
    }
}

impl<O: super::ConnectionOptions> CookieProc<O> {
    fn finish<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        O::Work: fictionet::world::Step<S, P>,
    {
        if let Some(work) = self.0.work.take() {
            work.cancel(env);
        }
        self.0.packet = Packet::new(Vec::new());
        self.0.output = None;
        if let Some(charge) = self.0.charge.take() {
            let owner = self.0.owner;
            let _ = env.enter(owner, |env| env.release(charge));
            env.ring(owner);
        }
    }
}

impl<O: super::ConnectionOptions> Fork for CookieProc<O>
where
    O::Work: Fork,
{
    fn fork(&self) -> Self {
        Self(self.0.fork())
    }
}

impl<O: super::ConnectionOptions> fictionet_buf::Audit for CookieProc<O> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.0.packet.audit(held);
        self.0.output.audit(held);
        self.0.work.audit(held);
    }
}

/// Builds the wire response after a typed cookie decision completes.
fn cookie_reply<S: Network, P>(
    env: &mut Env<'_, S, P>,
    keys: &Keys,
    flow: Flow,
    packet: &Packet,
    settings: Settings,
    wire: Wire,
    buffer: usize,
    handshake: &Handshaking,
    reply: Ipv4Reply,
) -> Option<Packet> {
    let codec = settings.cookies?;
    let ip = Header::parse_whole(packet)?;
    let t = ip.payload(packet);
    let local = SocketAddr::new(flow.local, flow.port.number);
    let seq = u32::from_be_bytes(t[4..8].try_into().ok()?);
    let syn = handshake.handshake.syn.as_deref().unwrap_or_default();
    let ip_ecn = if ip.src.is_ipv4() {
        packet[1] & 3
    } else {
        packet[1] >> 4 & 3
    };
    let ecn = t[13] & 0xc0 == 0xc0 && (settings.ecn_syn)(ip_ecn, t[12] & 15);
    let issued = codec.issue(&super::CookieInput {
        key: &keys.secret,
        local,
        remote: flow.remote,
        sequence: seq,
        now: env.now().since_start(),
        options: syn,
        ecn,
    });
    let interface = (super::MTU - if local.is_ipv4() { 40 } else { 60 }) as u16;
    let mss = match wire.mss {
        super::Mss::Interface => interface,
        super::Mss::Fixed(n) => n,
        super::Mss::Peer { max } => syn
            .iter()
            .find_map(|o| match o {
                TcpOption::MaxSegmentSize(n) if *n != 0 => Some(*n),
                _ => None,
            })
            .map_or(max, |n| n.min(max)),
    };
    let mut options = vec![2, 4];
    options.extend_from_slice(&mss.to_be_bytes());
    options.extend_from_slice(&encode(&issued.options)?);
    options.extend_from_slice(&encode(
        handshake.handshake.syn_ack.as_deref().unwrap_or_default(),
    )?);
    if options.len() > 40 {
        return None;
    }
    let timestamps = issued
        .options
        .iter()
        .any(|o| matches!(o, TcpOption::Timestamps { .. }));
    let window = if timestamps {
        settings
            .socket
            .syn_window_with_timestamps
            .or(settings.socket.syn_window)
    } else {
        settings.socket.syn_window
    }
    .unwrap_or(buffer.min(u16::MAX as usize) as u16);
    let mut packet = Packet::new(super::socket::segment(
        local,
        flow.remote,
        issued.sequence,
        Some(seq.wrapping_add(1)),
        2 | if issued.ecn { 0x40 } else { 0 },
        window,
        &options,
    ));
    if let (std::net::IpAddr::V4(local), std::net::IpAddr::V4(peer)) =
        (local.ip(), flow.remote.ip())
    {
        let id = if wire.identification == super::Identification::Shared {
            env.state()
                .network()
                .next_ipv4_id(flow.port.machine)
                .unwrap_or(0)
        } else {
            0
        };
        packet = crate::stdlib::network::ip::packet_with_ipv4_options(
            local,
            reply.destination.unwrap_or(peer),
            super::TCP,
            crate::stdlib::network::ip::Fields {
                ttl: wire.segments.ttl,
                dont_fragment: wire.segments.dont_fragment,
                id,
                ..Default::default()
            },
            &reply.options,
            &packet[20..],
        )
        .ok()?;
    }
    Some(packet)
}
