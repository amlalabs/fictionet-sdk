//! One TCP connection as a packet-to-stream layer.

use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::Arc;
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, Audit, Budget, ByteStream, Env, Held, Layer, LayerWork, PacketCommand, PacketEvent,
    Packets, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::packet::CheckedIpPacket;
use fictionet::stdlib::network::{ConnError, Flow, Network};
use fictionet::time::{Duration, Instant};
use fictionet::world::{Env as WorldEnv, Step};
use fictionet::{Packet, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::PollAt;
use smoltcp::socket::tcp::{self as stcp, State};
use smoltcp::wire::{IpRepr, TcpPacket, TcpRepr, TcpSum};

use super::accept::{AckSaid, Handshaking};
use super::socket::{DATA_MAX, Output, Sequences, echo_congestion, smol, unsmol};
use super::{
    Answer, Answered, ClosedPort, ConnectionOptions, Handshake, Offer, Question, Reply, Request,
    SegmentsIn, Settings, TcpOption, Wire, segment_options,
};
use fictionet::stdlib::services::tls::Pick;

/// A connection's TCP implementation. Its ordinary layer ports carry
/// every received packet, emitted packet and stream operation. World work
/// asks the listener about a handshake and reports transport lifetime.
pub struct TcpLayer<O: super::ConnectionOptions = Answered> {
    pub(super) socket: stcp::Socket<O>,
    cx: smoltcp::iface::Context,
    sequences: Sequences,
    flow: Flow,
    settings: Settings,
    output: Output,
    pub(super) budget: Budget,
    handshaking: Option<Box<Handshaking>>,
    work: VecDeque<TcpWork<O>>,
    waiting: bool,
    ack: Option<Packet>,
    ready: Option<Packet>,
    written: u64,
    ended: bool,
    reset: bool,
    shut: bool,
    opening: bool,
    until: Option<Instant>,
    orphan: Option<Instant>,
    failure: Option<ConnError>,
    initial: Option<u32>,
    ecn: bool,
    congestion_echo: bool,
    #[cfg(feature = "explore")]
    pub(super) repay: bool,
}

/// A listener answer or a machine's shared packet identification.
#[derive(Fork)]
pub struct TcpWork<O: ConnectionOptions>(Action<O::Work>);

impl<O: ConnectionOptions> PartialEq for TcpWork<O>
where
    O::Work: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<O: ConnectionOptions> Eq for TcpWork<O> where O::Work: Eq {}
impl<O: ConnectionOptions> std::hash::Hash for TcpWork<O>
where
    O::Work: std::hash::Hash,
{
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

#[derive(Fork, PartialEq, Eq, Hash)]
enum Action<W> {
    Syn {
        flow: Flow,
        handshake: Handshaking,
        offer: Offer,
        work: Option<W>,
    },
    Ack {
        flow: Flow,
        handshake: Handshaking,
        #[fork(share)]
        options: Arc<[TcpOption]>,
        payload: usize,
        work: Option<W>,
    },
    Sent {
        flow: Flow,
        handshake: Option<Handshaking>,
        shared: bool,
        packet: Packet,
    },
}

/// A listener's answer returned to the layer that asked it.
pub struct TcpDone<O: ConnectionOptions>(Done<O>);

enum Done<O: ConnectionOptions> {
    Syn(Handshaking, Reply<O::Segments>),
    Ack(Handshaking, AckSaid<O>),
    Sent(Option<Handshaking>, Packet),
}

impl<S: Network, P, O: SegmentsIn<S>> Step<S, P> for TcpWork<O>
where
    O::Work: Step<S, P, Output = Reply<O::Segments>>,
{
    type Output = TcpDone<O>;

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Self::Output> {
        Poll::Ready(TcpDone(match &mut self.0 {
            Action::Syn {
                flow,
                handshake,
                offer,
                work,
            } => {
                let reply = match decide::<S, P, O>(
                    env,
                    flow,
                    handshake,
                    work,
                    Question::Syn(offer.clone()),
                ) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(reply) => reply,
                };
                Done::Syn(handshake.clone(), reply)
            }
            Action::Ack {
                flow,
                handshake,
                options,
                payload,
                work,
            } => {
                match env.state().network().completion_room(flow) {
                    Some(false) => return Poll::Pending,
                    None => {
                        return Poll::Ready(TcpDone(Done::Ack(
                            handshake.clone(),
                            AckSaid::Reset(Vec::new()),
                        )));
                    }
                    Some(true) => {}
                }
                handshake.begin(options.clone(), *payload);
                let reply = match decide::<S, P, O>(
                    env,
                    flow,
                    handshake,
                    work,
                    Question::Ack {
                        from: flow.remote,
                        handshake: handshake.handshake().clone(),
                    },
                ) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(reply) => reply,
                };
                let said = handshake.completed::<O>(reply);
                let hidden = flow.remote.port() == 0
                    && env.state().tcp_settings(flow.port.machine).source_port_zero
                        == super::SourcePortZero::CloseAfterHandshake;
                if !hidden
                    && matches!(said, AckSaid::Take(_))
                    && let Some((accepted, owner)) = env.state().network().established(flow)
                {
                    env.state().network().queue_accepted(accepted);
                    env.ring(owner);
                }
                Done::Ack(handshake.clone(), said)
            }
            Action::Sent {
                flow,
                handshake,
                packet,
                shared,
                ..
            } => {
                if *shared
                    && packet.first().is_some_and(|b| b >> 4 == 4)
                    && let Some(id) = env.state().network().next_ipv4_id(flow.port.machine)
                {
                    if packet.get_mut().is_none() {
                        *packet = Packet::new(packet.to_vec());
                    }
                    let bytes = packet.get_mut().expect("an owned packet");
                    bytes[4..6].copy_from_slice(&id.to_be_bytes());
                    let end = usize::from(bytes[0] & 15) * 4;
                    crate::stdlib::network::ip::set_header_checksum(&mut bytes[..end]);
                }
                if let Some(handshake) = handshake {
                    handshake.sent::<S, O>(packet, env.state(), &flow.port);
                }
                Done::Sent(
                    handshake.clone(),
                    std::mem::replace(packet, Packet::new(Vec::new())),
                )
            }
        }))
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        match self.0 {
            Action::Syn {
                work: Some(work), ..
            }
            | Action::Ack {
                work: Some(work), ..
            } => work.cancel(env),
            _ => {}
        }
    }
}

pub(super) fn decide<S: Network, P, O: SegmentsIn<S>>(
    env: &mut WorldEnv<'_, S, P>,
    flow: &Flow,
    handshake: &Handshaking,
    work: &mut Option<O::Work>,
    question: Question,
) -> Poll<Reply<O::Segments>>
where
    O::Work: Step<S, P, Output = Reply<O::Segments>>,
{
    if !handshake.listens(env.state(), &flow.port) {
        if let Some(work) = work.take() {
            work.cancel(env);
        }
        return Poll::Ready(match question {
            Question::Syn(_) => Reply::syn(super::SynAnswer::Refuse(Vec::new())),
            Question::Ack { .. } => Reply::Ack {
                answer: super::AckAnswer::Refuse(Vec::new()),
                segments: None,
                kept: None,
            },
        });
    }
    if work.is_none() {
        let connection = env.id();
        let selected = match O::answer(env.state(), &flow.port) {
            Some(answer) => answer.answer(Request {
                listener: handshake.lease(),
                connection,
                question,
            }),
            None => Pick::Now(Reply::plain(&question)),
        };
        match selected {
            Pick::Now(reply) => return Poll::Ready(reply),
            Pick::Step(next) => *work = Some(next),
        }
    }
    work.as_mut().expect("pending listener decision").step(env)
}

impl<S: Network, P, O: SegmentsIn<S>> LayerWork<S, P> for TcpWork<O> where
    O::Work: Step<S, P, Output = Reply<O::Segments>>
{
}

impl<O: ConnectionOptions> Audit for TcpWork<O> {
    fn audit(&self, held: &mut Held) {
        match &self.0 {
            Action::Sent { packet, .. } => packet.audit(held),
            Action::Syn { work, .. } | Action::Ack { work, .. } => work.audit(held),
        }
    }
}

impl<O: super::ConnectionOptions> TcpLayer<O> {
    pub(super) fn ask_syn(&mut self, offer: Offer, packet: Packet) {
        let handshake = *self
            .handshaking
            .take()
            .expect("accepted SYN has a listener");
        self.work.push_back(TcpWork(Action::Syn {
            flow: self.flow,
            handshake,
            offer,
            work: None,
        }));
        self.ack = Some(packet);
        self.waiting = true;
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_socket(
        socket: stcp::Socket<O>,
        sequences: Sequences,
        flow: Flow,
        settings: Settings,
        wire: Wire,
        budget: Budget,
        handshaking: Option<Box<Handshaking>>,
        now: Instant,
        ecn: bool,
    ) -> Self {
        let opening = socket.state() == State::SynSent;
        let until = matches!(socket.state(), State::SynSent | State::SynReceived)
            .then_some(now + settings.handshake_timeout);
        Self {
            socket,
            cx: sequences.context(flow.local, now),
            sequences,
            flow,
            settings,
            output: {
                let mut output = Output::for_connection(wire);
                output.budget = Some(budget.clone());
                output
            },
            budget,
            handshaking,
            work: VecDeque::new(),
            waiting: false,
            ack: None,
            ready: None,
            written: 0,
            ended: false,
            reset: false,
            shut: false,
            opening,
            until,
            orphan: None,
            failure: None,
            initial: None,
            ecn,
            congestion_echo: false,
            #[cfg(feature = "explore")]
            repay: true,
        }
    }

    /// Starts an outgoing TCP connection, without doing I/O.
    pub fn connect(
        flow: Flow,
        options: super::Options,
        entropy: &mut Stream,
        now: Instant,
        budget: Budget,
    ) -> Result<Self, ConnError> {
        if flow.local.is_ipv4() != flow.remote.is_ipv4() || flow.remote.ip().is_unspecified() {
            return Err(ConnError::Refused);
        }
        let pool = fictionet::stdlib::layer::Pool::new(
            &budget,
            super::socket::PACKET_SLOT,
            super::EGRESS_PACKETS,
        );
        let sequences = Sequences::new(entropy);
        let mut cx = sequences.context(flow.local, now);
        let mut socket = super::socket::new_socket(options.buffer, &budget, &pool)
            .ok_or(ConnError::Refused)?
            .with_options::<O>(None);
        socket.set_settings(options.settings.socket);
        socket.set_syn_mss(options.wire.mss);
        socket.set_timeout(options.settings.timeout.map(Into::into));
        socket.set_keep_alive(options.settings.keep_alive.map(Into::into));
        socket.set_tsval_generator(options.settings.timestamp_clock);
        if let Some(offset) = options.settings.timestamp_offset {
            socket.set_timestamp_offset(offset(
                &super::accept::timestamp_secret(entropy),
                flow.local,
                flow.remote.ip(),
            ));
        }
        if let Some(id) = options.settings.ipv4_id {
            socket.set_ipv4_identification(id(entropy));
        }
        socket
            .connect(
                &mut cx,
                flow.remote,
                std::net::SocketAddr::new(flow.local, flow.port.number),
            )
            .map_err(|_| ConnError::Refused)?;
        Ok(Self::from_socket(
            socket,
            sequences,
            flow,
            options.settings,
            options.wire,
            budget,
            None,
            now,
            false,
        ))
    }

    pub(super) fn opening_until(&mut self, deadline: Instant) {
        self.until = Some(self.until.map_or(deadline, |at| at.min(deadline)));
    }

    /// The current TCP state.
    pub fn state(&self) -> State {
        if self.ack.is_some() {
            State::SynReceived
        } else {
            self.socket.state()
        }
    }

    /// The completed or pending listener handshake.
    pub fn handshake(&self) -> Option<&Handshake> {
        self.handshaking.as_deref().map(Handshaking::handshake)
    }

    /// Changes the socket's keepalive interval.
    pub fn keep_alive(&mut self, interval: Option<Duration>) {
        self.socket.set_keep_alive(interval.map(Into::into));
    }

    fn ingress(
        &mut self,
        _env: &mut Env<'_, (), ()>,
        packet: Packet,
    ) -> Admit<PacketEvent<CheckedIpPacket>> {
        let sum = if packet.checksums().transport {
            TcpSum::Verified
        } else {
            TcpSum::Check
        };
        let mut packet = packet.into_chunk();
        #[cfg(feature = "explore")]
        let repay = self.repay;
        #[cfg(not(feature = "explore"))]
        let repay = true;
        if repay && !packet.repay(&self.budget) {
            return Admit::Taken;
        }
        let Some(ip) = Header::parse_whole(&packet) else {
            return Admit::Taken;
        };
        if ip.protocol == crate::stdlib::network::ip::protocol::ICMP {
            self.unreachable(&packet, &ip);
            return Admit::Taken;
        }
        if ip.protocol != super::TCP
            || ip.payload.len() < 20
            || ip.src != self.flow.remote.ip()
            || ip.dst != self.flow.local
        {
            return Admit::Taken;
        }
        let Ok(ip_repr) = IpRepr::parse(&packet) else {
            return Admit::Taken;
        };
        let t = &packet[ip.payload.clone()];
        let tcp = TcpPacket::new_unchecked(t);
        let Ok(mut repr) = TcpRepr::parse_with(
            &tcp,
            &ip.src.into(),
            &ip.dst.into(),
            self.settings.ignore_malformed_options,
            sum,
        ) else {
            return Admit::Taken;
        };
        let wire = self.output.wire();
        repr.ignore_extensions(wire.window_scale, wire.sack);
        if self.ecn {
            let ecn = if ip.src.is_ipv4() {
                packet[1] & 3
            } else {
                packet[1] >> 4 & 3
            };
            if t[13] & 0x80 != 0 {
                self.congestion_echo = false;
            }
            if ecn == 3 {
                self.congestion_echo = true;
            }
        }
        if !self.socket.accepts(&mut self.cx, &ip_repr, &repr) {
            if self.settings.closed_port == ClosedPort::Reset && t[13] & 4 == 0 {
                let (ip, tcp) = stcp::Socket::rst_reply(&ip_repr, &repr);
                let _ = self.output.emit_with(ip, tcp, None, &mut || None, None);
            }
            return Admit::Taken;
        }
        let fin = t[13] & 1 != 0;
        let before = self.socket.state();
        let start = ip.payload.start + usize::from(tcp.header_len());
        let payload = packet.slice(start..start + repr.payload.len());
        let reply = self
            .socket
            .process(&mut self.cx, &ip_repr, &repr, tcp.options(), &payload);
        if before == State::SynReceived && self.socket.state() == State::Listen {
            self.socket.abort();
        }
        let after = self.socket.state();
        if t[13] & 4 != 0 && after == State::Closed && before != State::Closed {
            self.failure = Some(if self.opening && t[13] & 2 == 0 {
                ConnError::Refused
            } else {
                ConnError::Reset
            });
        }
        if before == State::Listen && after == State::SynReceived {
            self.until = Some(self.cx_time() + self.settings.handshake_timeout);
        }
        if !matches!(after, State::SynSent | State::SynReceived) {
            if self.handshaking.is_none() || after == State::Closed {
                self.until = None;
            }
            if after != State::Closed {
                self.opening = false;
            } else {
                self.waiting = false;
                self.ack = None;
                self.work.clear();
            }
        }
        if let Some((ip, tcp)) = reply {
            let _ = self.output.emit_with(ip, tcp, None, &mut || None, None);
        }
        if before == State::SynReceived
            && !matches!(after, State::SynReceived | State::Closed)
            && let Some(handshake) = self.handshaking.take()
        {
            self.work.push_back(TcpWork(Action::Ack {
                flow: self.flow,
                handshake: *handshake,
                options: segment_options(t),
                payload: repr.payload.len(),
                work: None,
            }));
            self.ack = Some(Packet::from_chunk(packet));
            self.waiting = true;
        }
        if fin
            && before != after
            && matches!(after, State::CloseWait | State::Closing | State::TimeWait)
        {
            self.socket.set_ack_delay(None);
        }
        Admit::Taken
    }

    fn cx_time(&self) -> Instant {
        unsmol(self.cx.now())
    }

    fn refuse_opening(&mut self, options: Option<Vec<u8>>) {
        while self.output.take_ready().is_some() {}
        if let Some(options) = options
            && let Some(packet) = &self.ack
            && let Some(header) = Header::parse_whole(packet)
            && let Ok(ip) = IpRepr::parse(&packet[..])
            && let Ok(tcp) = TcpRepr::parse_with(
                &TcpPacket::new_unchecked(header.payload(packet)),
                &header.src.into(),
                &header.dst.into(),
                self.settings.ignore_malformed_options,
                TcpSum::Check,
            )
        {
            let (ip, tcp) = stcp::Socket::rst_reply_with(&ip, &tcp, &options);
            let _ = self.output.emit_with(ip, tcp, None, &mut || None, None);
        }
        self.socket.forget();
    }

    fn unreachable(&mut self, packet: &[u8], outer: &Header) {
        if !self.opening
            || !matches!(self.socket.state(), State::SynSent | State::SynReceived)
            || outer.dst != self.flow.local
        {
            return;
        }
        let message = outer.payload(packet);
        if message.len() < 8
            || message[0] != 3
            || message[1] == 4
            || message[1] > 15
            || crate::stdlib::network::ip::checksum(message) != 0
        {
            return;
        }
        let quoted = &message[8..];
        let Some(ip) = Header::parse_truncated(quoted) else {
            return;
        };
        if !ip.src.is_ipv4()
            || ip.protocol != super::TCP
            || ip.fragment.is_some()
            || !smoltcp::wire::Ipv4Packet::new_unchecked(quoted).verify_checksum()
        {
            return;
        }
        let tcp = ip.payload(quoted);
        let total = u16::from_be_bytes([quoted[2], quoted[3]]) as usize;
        if tcp.len() < 8
            || total < ip.payload.start + 20
            || (tcp.len() >= 14 && tcp[13] & 0x17 != 2)
        {
            return;
        }
        let local = std::net::SocketAddr::new(ip.src, u16::from_be_bytes([tcp[0], tcp[1]]));
        let remote = std::net::SocketAddr::new(ip.dst, u16::from_be_bytes([tcp[2], tcp[3]]));
        let sequence = u32::from_be_bytes(tcp[4..8].try_into().unwrap());
        if local != std::net::SocketAddr::new(self.flow.local, self.flow.port.number)
            || remote != self.flow.remote
            || self.initial != Some(sequence)
        {
            return;
        }
        if quoted.len() >= total
            && TcpRepr::parse_with(
                &TcpPacket::new_unchecked(tcp),
                &ip.src.into(),
                &ip.dst.into(),
                self.settings.ignore_malformed_options,
                TcpSum::Check,
            )
            .is_err()
        {
            return;
        }
        self.failure = Some(ConnError::Unreachable(message[1]));
        self.socket.forget();
        self.until = None;
    }

    fn schedule(&mut self, env: &mut Env<'_, (), ()>) {
        let socket = match self.socket.poll_at(&mut self.cx, stcp::DispatchMode::All) {
            PollAt::Time(at) => Some(unsmol(at)),
            PollAt::Now | PollAt::Ingress => None,
        };
        match [socket, self.until, self.orphan]
            .into_iter()
            .flatten()
            .filter(|at| *at > env.now())
            .min()
        {
            Some(at) => {
                let _ = env.arm((), at);
            }
            None => {
                env.disarm(&());
            }
        }
    }

    fn bind(&mut self, budget: &Budget) {
        if self.socket.rebind_budget(budget) {
            self.budget = budget.clone();
            self.output.budget = Some(budget.clone());
        }
    }

    fn progress(&mut self, env: &mut Env<'_, (), ()>) -> bool {
        self.bind(env.budget());
        self.cx.set_now(smol(env.now()));
        let before = self.socket.state();
        if self.until.is_some_and(|at| at <= env.now())
            || self.orphan.is_some_and(|at| at <= env.now())
        {
            self.socket.forget();
            self.failure = Some(ConnError::TimedOut);
            self.until = None;
            self.orphan = None;
            self.waiting = false;
            self.ack = None;
            self.work.clear();
        }
        if self.shut && self.socket.send_queue() == 0 {
            self.socket.close();
        }
        if self.socket.state() == State::FinWait2 && self.shut && self.orphan.is_none() {
            self.orphan = Some(env.now() + self.settings.orphan_timeout);
        }
        if self.socket.state() != State::FinWait2 {
            self.orphan = None;
        }
        let mut emitted = false;
        if !self.waiting && self.output.reserve_reply() {
            for _ in 0..crate::world::TURN {
                let mut sent = false;
                let output = &mut self.output;
                let result: Result<(), ()> = self.socket.dispatch(
                    &mut self.cx,
                    stcp::DispatchMode::All,
                    |_, (ip, tcp, piece)| {
                        output.emit_with(ip, tcp, piece, &mut || None, None)?;
                        sent = true;
                        Ok(())
                    },
                );
                if result.is_err() && output.waiting_data() && !output.full() {
                    let _: Result<(), ()> = self.socket.dispatch(
                        &mut self.cx,
                        stcp::DispatchMode::Control,
                        |_, (ip, tcp, piece)| {
                            output.emit_with(ip, tcp, piece, &mut || None, None)?;
                            sent = true;
                            Ok(())
                        },
                    );
                }
                emitted |= sent;
                if !sent {
                    break;
                }
            }
        }
        if self.socket.state() == State::Closed
            && !matches!(before, State::Closed | State::TimeWait | State::LastAck)
            && self.failure.is_none()
        {
            self.failure = Some(ConnError::TimedOut);
        }
        let (echo, negotiate, flow) = (self.ecn && self.congestion_echo, self.ecn, self.flow);
        let initial = &mut self.initial;
        self.output.ready_sent(|packet| {
            if initial.is_none()
                && let Some(ip) = Header::parse_whole(packet)
            {
                let tcp = ip.payload(packet);
                if tcp[13] & 0x12 == 2 {
                    *initial = Some(u32::from_be_bytes(tcp[4..8].try_into().unwrap()));
                }
            }
            if let Some(ip) = Header::parse_whole(packet)
                && (echo || negotiate && ip.payload(packet)[13] & 0x12 == 0x12)
                && ip.payload(packet)[13] & 4 == 0
            {
                echo_congestion(packet, ip.payload, flow.local, flow.remote.ip());
            }
        });
        let before = self.work.len();
        self.schedule(env);
        if emitted || self.work.len() != before {
            env.made_output();
        }
        emitted || self.work.len() != before
    }
}

impl<O: super::ConnectionOptions> Layer for TcpLayer<O> {
    type Lower = Packets<CheckedIpPacket, Packet>;
    type Upper = ByteStream;
    type Report = ();
    type Timer = ();
    type Work = TcpWork<O>;
    type Done = TcpDone<O>;
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: PacketEvent<CheckedIpPacket>,
    ) -> Result<Admit<PacketEvent<CheckedIpPacket>>, Infallible> {
        self.bind(env.budget());
        self.cx.set_now(smol(env.now()));
        let reset = matches!(&event,PacketEvent::Packet(packet) if Header::parse_whole(packet.bytes()).is_some_and(|header|header.payload(packet.bytes()).get(13).is_some_and(|flags|flags&4!=0)));
        if self.waiting && !(self.ack.is_some() && reset)
            || self.output.full()
            || !self.output.reserve_reply()
        {
            return Ok(Admit::Blocked(event));
        }
        match event {
            PacketEvent::Packet(packet) => {
                let _ = self.ingress(env, packet.into_packet());
            }
            PacketEvent::Ended => {
                self.failure = Some(ConnError::Closed);
                self.socket.abort();
            }
        }
        self.progress(env);
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Infallible> {
        self.bind(env.budget());
        match command {
            StreamCommand::Write(mut chunk) => {
                if self.shut
                    || matches!(
                        self.socket.state(),
                        State::Closed
                            | State::TimeWait
                            | State::LastAck
                            | State::FinWait1
                            | State::FinWait2
                            | State::Closing
                    )
                {
                    return Ok(Admit::Closed(StreamCommand::Write(chunk)));
                }
                if !self.output.reserve_reply() {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                if self.waiting
                    || matches!(self.socket.state(), State::SynSent | State::SynReceived)
                {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                if !chunk.repay(&self.budget) {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                let n = chunk.len().min(
                    self.socket
                        .send_capacity()
                        .saturating_sub(self.socket.send_queue()),
                );
                if n == 0 && !chunk.is_empty() {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                let whole = n == chunk.len();
                let head = if whole {
                    std::mem::take(&mut chunk)
                } else {
                    chunk.slice(0..n)
                };
                match self.socket.push(head) {
                    Ok(()) => {
                        self.written += n as u64;
                    }
                    Err((_, head)) => {
                        return Ok(Admit::Blocked(StreamCommand::Write(if whole {
                            head
                        } else {
                            chunk
                        })));
                    }
                }
                self.progress(env);
                if !whole {
                    chunk.advance(n);
                    return Ok(Admit::Partial(StreamCommand::Write(chunk)));
                }
            }
            StreamCommand::End => {
                self.socket.set_keep_alive(None);
                self.shut = true;
                self.progress(env);
            }
            StreamCommand::Reset => {
                if self.socket.state() == State::TimeWait {
                    return Ok(Admit::Taken);
                }
                self.waiting = false;
                self.ack = None;
                self.work.clear();
                self.socket.abort();
                self.failure = Some(ConnError::Reset);
                self.progress(env);
            }
            StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match never {},
        }
        Ok(Admit::Taken)
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        Ok(self.progress(env))
    }
    fn on_timer(&mut self, env: &mut Env<'_, ()>, _: ()) -> Result<(), Infallible> {
        self.progress(env);
        Ok(())
    }

    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<PacketCommand<Packet>> {
        if self.waiting {
            return None;
        }
        if let Some(packet) = self.ready.take() {
            return Some(PacketCommand::Send(packet));
        }
        let packet = self.output.take_ready()?;
        let syn_ack =
            Header::parse_whole(&packet).is_some_and(|ip| ip.payload(&packet)[13] & 0x12 == 0x12);
        let handshake = if syn_ack {
            self.handshaking.take().map(|h| *h)
        } else {
            None
        };
        let shared = self.output.wire().identification == super::Identification::Shared;
        if handshake.is_some() || shared {
            self.work.push_back(TcpWork(Action::Sent {
                flow: self.flow,
                handshake,
                shared,
                packet,
            }));
            self.waiting = true;
            env.made_output();
            return None;
        }
        Some(PacketCommand::Send(packet))
    }

    fn take_event(&mut self, env: &mut Env<'_, ()>) -> Option<StreamEvent> {
        if self.waiting {
            return None;
        }
        if let Some(event) = self.take_urgent(env) {
            return Some(event);
        }
        if self.reset {
            return None;
        }
        match self.socket.pop(DATA_MAX) {
            Ok(Some(bytes)) => Some(StreamEvent::Data(bytes)),
            Err(stcp::RecvError::Finished) if !self.ended => {
                self.ended = true;
                Some(StreamEvent::Ended)
            }
            Err(_) if self.socket.state() == State::Closed => {
                self.reset = true;
                Some(StreamEvent::Reset)
            }
            _ => None,
        }
    }

    fn take_urgent(&mut self, _: &mut Env<'_, ()>) -> Option<StreamEvent> {
        if self.waiting {
            return None;
        }
        if self.written != 0 {
            return Some(StreamEvent::Written(std::mem::take(&mut self.written)));
        }
        if !self.reset && self.failure.is_some() && self.socket.state() == State::Closed {
            self.reset = true;
            return Some(StreamEvent::Reset);
        }
        None
    }

    fn take_work(&mut self, _: &mut Env<'_, ()>) -> Option<TcpWork<O>> {
        self.work.pop_front()
    }

    fn on_done(&mut self, env: &mut Env<'_, ()>, done: TcpDone<O>) -> Result<(), Infallible> {
        self.bind(env.budget());
        match done.0 {
            Done::Syn(mut handshake, reply) => {
                if self.socket.state() == State::Closed {
                    return Ok(());
                }
                self.waiting = false;
                match handshake.syn_replied(reply, self.flow.local.is_ipv4()) {
                    Ok(Some(reply)) => {
                        let added = handshake.handshake().syn_ack.as_deref().unwrap_or_default();
                        let options: Vec<_> = added.iter().filter_map(TcpOption::to_wire).collect();
                        self.socket
                            .set_syn_options(&options)
                            .expect("validated SYN-ACK options");
                        self.socket
                            .set_syn_ipv4_options(&reply.options, reply.destination)
                            .expect("validated IPv4 options");
                        self.handshaking = Some(Box::new(handshake));
                    }
                    Ok(None) => self.refuse_opening(None),
                    Err(options) => self.refuse_opening(Some(options)),
                }
                self.ack = None;
            }
            Done::Sent(handshake, packet) => {
                if let Some(handshake) = handshake {
                    self.handshaking = Some(Box::new(handshake));
                }
                self.ready = Some(packet);
                self.waiting = false;
            }
            Done::Ack(handshake, said) => {
                if self.socket.state() == State::Closed {
                    return Ok(());
                }
                self.until = None;
                self.waiting = false;
                match said {
                    AckSaid::Take(options) => {
                        if let Some(options) = options {
                            self.socket.set_segment_options(options);
                            if let Some(packet) = &self.ack
                                && let Some(ip) = Header::parse_whole(packet)
                            {
                                self.socket.process_handshake_data(
                                    handshake.handshake().irs.wrapping_add(1),
                                    TcpPacket::new_unchecked(ip.payload(packet)).options(),
                                );
                            }
                        }
                    }
                    refused => {
                        self.refuse_opening(match refused {
                            AckSaid::Reset(options) => Some(options),
                            _ => None,
                        });
                    }
                }
                self.handshaking = Some(Box::new(handshake));
                self.ack = None;
            }
        }
        self.progress(env);
        Ok(())
    }

    fn is_terminal(&self) -> bool {
        self.socket.state() == State::Closed
            && self.socket.remote_endpoint().is_none()
            && !self.output.holds()
            && self.ready.is_none()
            && self.work.is_empty()
            && !self.waiting
            && (self.reset || self.ended)
    }
}

impl<O: super::ConnectionOptions + Audit> Audit for TcpLayer<O> {
    fn audit(&self, held: &mut Held) {
        self.socket.audit(held);
        self.output.audit(held);
        self.ack.audit(held);
        self.ready.audit(held);
        self.work.audit(held);
    }
}

impl<O: ConnectionOptions + Audit> Audit for TcpDone<O> {
    fn audit(&self, held: &mut Held) {
        match &self.0 {
            Done::Sent(_, packet) => packet.audit(held),
            Done::Ack(_, AckSaid::Take(options)) => options.audit(held),
            Done::Syn(_, reply) => reply.audit(held),
            _ => {}
        }
    }
}

impl<O: super::ConnectionOptions> super::Transport for TcpLayer<O> {
    fn keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive(interval)
    }
    fn state(&self) -> State {
        self.state()
    }
    fn handshake(&self) -> Option<&Handshake> {
        self.handshake()
    }
    fn failure(&self) -> Option<ConnError> {
        (self.socket.state() == State::Closed)
            .then_some(self.failure)
            .flatten()
    }
}

impl<O: super::ConnectionOptions> TcpLayer<O> {
    /// Listens for one connection on this flow, using its carrier's budget.
    pub fn listen(
        flow: Flow,
        options: super::Options,
        entropy: &mut Stream,
        now: Instant,
        budget: Budget,
    ) -> Result<Self, ConnError> {
        let sequences = Sequences::new(entropy);
        let pool = fictionet::stdlib::layer::Pool::new(
            &budget,
            super::socket::PACKET_SLOT,
            super::EGRESS_PACKETS,
        );
        let mut socket = super::socket::new_socket(options.buffer, &budget, &pool)
            .ok_or(ConnError::Refused)?
            .with_options::<O>(None);
        socket.set_settings(options.settings.socket);
        socket.set_syn_mss(options.wire.mss);
        socket.set_timeout(options.settings.timeout.map(Into::into));
        socket.set_keep_alive(options.settings.keep_alive.map(Into::into));
        socket.set_tsval_generator(options.settings.timestamp_clock);
        if let Some(offset) = options.settings.timestamp_offset {
            socket.set_timestamp_offset(offset(
                &super::accept::timestamp_secret(entropy),
                flow.local,
                flow.remote.ip(),
            ));
        }
        if let Some(id) = options.settings.ipv4_id {
            socket.set_ipv4_identification(id(entropy));
        }
        socket
            .listen(flow.port.number)
            .expect("a new socket listens");
        Ok(Self::from_socket(
            socket,
            sequences,
            flow,
            options.settings,
            options.wire,
            budget,
            None,
            now,
            false,
        ))
    }
}

impl<O: ConnectionOptions + Fork> Fork for TcpLayer<O>
where
    O::Work: Fork,
{
    fn fork(&self) -> Self {
        self.fork_into(&Budget::unlimited())
    }
    fn fork_into(&self, budget: &Budget) -> Self {
        let pool = fictionet::stdlib::layer::Pool::new(
            budget,
            super::socket::PACKET_SLOT,
            super::EGRESS_PACKETS,
        );
        let mut cx = self
            .sequences
            .context(self.flow.local, unsmol(self.cx.now()));
        cx.set_now(self.cx.now());
        Self {
            socket: self.socket.fork_in(budget.clone(), &pool),
            cx,
            sequences: self.sequences.clone(),
            flow: self.flow,
            settings: self.settings,
            output: {
                let mut output = self.output.fork_for_connection();
                output.budget = Some(budget.clone());
                output.fork_control(&self.output);
                for packet in output.packets.iter_mut() {
                    assert!(packet.repay(budget))
                }
                output
            },
            budget: budget.clone(),
            handshaking: self.handshaking.fork(),
            work: self.work.fork_into(budget),
            waiting: self.waiting,
            ack: self.ack.fork_into(budget),
            ready: self.ready.fork_into(budget),
            written: self.written,
            ended: self.ended,
            reset: self.reset,
            shut: self.shut,
            opening: self.opening,
            until: self.until,
            orphan: self.orphan,
            failure: self.failure,
            initial: self.initial,
            ecn: self.ecn,
            congestion_echo: self.congestion_echo,
            #[cfg(feature = "explore")]
            repay: self.repay,
        }
    }
}

impl<O: ConnectionOptions> fictionet::world::Rebase for TcpWork<O>
where
    O::Work: fictionet::world::Rebase,
{
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        match &mut self.0 {
            Action::Syn {
                handshake, work, ..
            }
            | Action::Ack {
                handshake, work, ..
            } => {
                handshake.rebase(basis);
                work.rebase(basis);
            }
            Action::Sent { handshake, .. } => handshake.rebase(basis),
        }
    }
}

#[cfg(feature = "explore")]
impl<O: ConnectionOptions + PartialEq> PartialEq for TcpLayer<O>
where
    O::Work: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.socket
            .explore_state(smoltcp::time::Instant::from_micros(0))
            == other
                .socket
                .explore_state(smoltcp::time::Instant::from_micros(0))
            && self.flow == other.flow
            && self.output == other.output
            && self.handshaking == other.handshaking
            && self.work == other.work
            && self.ack == other.ack
            && self.ready == other.ready
            && self.written == other.written
            && self.waiting == other.waiting
            && self.ended == other.ended
            && self.reset == other.reset
            && self.shut == other.shut
            && self.opening == other.opening
            && self.until == other.until
            && self.orphan == other.orphan
            && self.failure == other.failure
            && self.initial == other.initial
            && self.ecn == other.ecn
            && self.congestion_echo == other.congestion_echo
    }
}
#[cfg(feature = "explore")]
impl<O: ConnectionOptions + Eq> Eq for TcpLayer<O> where O::Work: Eq {}
#[cfg(feature = "explore")]
impl<O: ConnectionOptions + std::hash::Hash> std::hash::Hash for TcpLayer<O>
where
    O::Work: std::hash::Hash,
{
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.socket
            .explore_state(smoltcp::time::Instant::from_micros(0))
            .hash(h);
        self.flow.hash(h);
        self.output.hash(h);
        self.handshaking.hash(h);
        self.work.hash(h);
        self.ack.hash(h);
        self.ready.hash(h);
        self.written.hash(h);
        (
            self.waiting,
            self.ended,
            self.reset,
            self.shut,
            self.opening,
            self.until,
            self.orphan,
            self.failure,
            self.initial,
            self.ecn,
            self.congestion_echo,
        )
            .hash(h);
    }
}
#[cfg(feature = "explore")]
impl<O: ConnectionOptions> fictionet::world::Rebase for TcpLayer<O>
where
    O::Work: fictionet::world::Rebase,
{
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        let mut rebased = unsmol(self.cx.now());
        basis.time(&mut rebased);
        let origin = fictionet::world::Basis::origin().since_start().as_micros();
        let before = (origin as i128 - rebased.since_start().as_micros() as i128) as i64;
        let now = self.cx.now().total_micros() + before;
        let shift = |at: smoltcp::time::Instant| {
            smoltcp::time::Instant::from_micros(at.total_micros() - now)
        };
        self.socket.shift_times(shift);
        self.cx.set_now(shift(self.cx.now()));
        if let Some(handshake) = &mut self.handshaking {
            handshake.rebase(basis);
        }
        for work in &mut self.work {
            work.rebase(basis);
        }
        self.until.rebase(basis);
        self.orphan.rebase(basis);
    }
}

#[cfg(test)]
#[path = "layer_tests.rs"]
mod tests;
