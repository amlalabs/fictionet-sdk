//! TCP over smoltcp, with explicit application decisions and byte credit.
//! Segments are complete IP packets, including their TCP header and checksum.
//! The clock and all durations are in microseconds. The engine retains a SYN
//! until acceptance, rejection or expiry; sockets retain reliable byte streams.

use alloc::{boxed::Box, collections::BTreeMap, vec, vec::Vec};
use core::{net::IpAddr, ops::Bound};
use fictionet_codec::Fed;
use fictionet_core::{Piece, SM, Source, Time, TimerList, Timers};
use fictionet_protocols::tcp::{Header, flags};
use smoltcp::{
    iface::{Config, Context},
    socket::{
        PollAt,
        tcp::{Socket as SmolSocket, SocketBuffer, State, SynMss},
    },
    time::{Duration, Instant},
    wire::{IpRepr, TcpPacket, TcpRepr},
};

mod state;
use state::Credit;

/// A name allocated once, including for a request that expires unanswered.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Conn(u64);

pub type Endpoint = core::net::SocketAddr;

/// An owned complete IPv4 or IPv6 TCP packet. IP reassembles fragments first.
pub struct Segment<B> {
    pub bytes: Piece<B>,
}

/// The original SYN fields. Options include padding in their original order.
#[derive(Clone, Copy, Debug)]
pub struct Syn {
    pub local: Endpoint,
    pub remote: Endpoint,
    pub header: Header,
    pub ttl: u8,
    pub mss: Option<u16>,
    pub options: [u8; 40],
    pub options_len: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Settings {
    pub receive_buffer: usize,
    pub send_buffer: usize,
    pub ttl: u8,
    pub mss: u16,
    pub timeout: Duration,
    pub transport: smoltcp::socket::tcp::Settings,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            receive_buffer: 65535,
            send_buffer: 65535,
            ttl: 64,
            mss: 1460,
            timeout: Duration::from_micros(60_000_000),
            transport: smoltcp::socket::tcp::Settings::default(),
        }
    }
}

/// Inbound table slots include terminal events until the application reads them.
/// Locally opened connections do not consume these limits.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub half_open: usize,
    pub connections: usize,
    pub pending_timeout: Duration,
    pub mtu: usize,
}

pub enum Command<B> {
    Open {
        local: Endpoint,
        remote: Endpoint,
        settings: Settings,
    },
    Accept {
        conn: Conn,
        settings: Settings,
    },
    Reject {
        conn: Conn,
    },
    Write {
        conn: Conn,
        bytes: B,
    },
    Read {
        conn: Conn,
        more: usize,
    },
    Close {
        conn: Conn,
    },
    Reset {
        conn: Conn,
    },
    /// Treat this as a segment arriving on the named connection. If the
    /// immediate-reply slot is occupied, drop and count this datagram.
    Inject {
        conn: Conn,
        segment: Segment<B>,
    },
}

pub enum Event<B> {
    Request {
        conn: Conn,
        syn: Syn,
    },
    Established {
        conn: Conn,
        local: Endpoint,
        remote: Endpoint,
    },
    Writable {
        conn: Conn,
        more: usize,
    },
    Data {
        conn: Conn,
        bytes: Piece<B>,
    },
    End {
        conn: Conn,
    },
    Reset {
        conn: Conn,
    },
    Closed {
        conn: Conn,
    },
}

/// A TCP socket supplies the RFC state machine. Its send queue includes all
/// unacknowledged bytes. Reads return received bytes in sequence order once,
/// with FIN visible only after those bytes. Reassembly preserves older ranges
/// and drops the newest arrival when full. Processing checks the address pair,
/// checksum and sequence space; dispatch commits only an emitted segment.
/// Polling reports the earliest deadline, and dispatch applies due timeouts.
/// Queued sends never exceed capacity; successful reads and writes report
/// exactly the bytes consumed, at most the supplied slice length. States
/// advance only through RFC transitions, including a completed handshake
/// before ESTABLISHED or CLOSE-WAIT is first reported.
/// Every method must be total, including construction with invalid settings.
pub trait TcpSocket: Sized {
    fn new(settings: Settings) -> Option<Self>;
    fn listen(&mut self, local: Endpoint) -> bool;
    fn connect(&mut self, context: &mut Context, remote: Endpoint, local: Endpoint) -> bool;
    fn state(&self) -> State;
    fn process<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
        segment: &Segment<B>,
    ) -> Option<Segment<B>>;
    fn dispatch<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
    ) -> Option<Segment<B>>;
    fn rst_reply<B: AsRef<[u8]> + From<Vec<u8>>>(segment: &Segment<B>) -> Option<Segment<B>>;
    fn poll_at(&mut self, context: &mut Context) -> PollAt;
    fn send_capacity(&self) -> usize;
    fn send_queue(&self) -> usize;
    fn recv_queue(&self) -> usize;
    fn write(&mut self, bytes: &[u8]) -> Option<usize>;
    fn read(&mut self, bytes: &mut [u8]) -> Option<usize>;
    fn finished(&mut self) -> bool;
    fn close(&mut self);
    fn abort(&mut self);
    fn forget(&mut self);
}

struct Pending<B> {
    segment: Segment<B>,
    syn: Syn,
    deadline: Time,
    announced: bool,
    rejected: bool,
    expired: bool,
    notified: bool,
    replied: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Terminal {
    None,
    Reset,
    Closed,
}

struct Live<S> {
    socket: S,
    context: Context,
    credit: Credit,
    established_sent: bool,
    end_sent: bool,
    terminal: Terminal,
    terminal_sent: bool,
    wire_done: bool,
    close_after_handshake: bool,
}

enum Flow<B, S> {
    Pending(Pending<B>),
    Live(Box<Live<S>>),
}

struct Slot<B, S> {
    local: Endpoint,
    remote: Endpoint,
    inbound: bool,
    flow: Flow<B, S>,
}

/// `R` supplies random seeds through `Source<u64>`. `S` supplies the TCP
/// socket, defaulting to smoltcp. `B` is the world's owned byte type;
/// outputs are built with its `From<Vec<u8>>` implementation.
pub struct Tcp<B, R, S = SmolSocket<'static>> {
    address: IpAddr,
    random: R,
    limits: Limits,
    slots: BTreeMap<Conn, Slot<B, S>>,
    pairs: BTreeMap<(Endpoint, Endpoint), Conn>,
    timers: TimerList<Conn>,
    next_name: Option<u64>,
    event_cursor: Conn,
    segment_cursor: Conn,
    now: Time,
    reply: Option<Segment<B>>,
    dropped: u64,
    completed: u64,
}

fn instant(now: Time) -> Instant {
    Instant::from_micros(now.0.min(i64::MAX as u64) as i64)
}

fn decode<B: AsRef<[u8]>>(segment: &Segment<B>) -> Option<(IpRepr, Header, u8)> {
    let bytes = segment.bytes.as_ref();
    let ip = IpRepr::parse(bytes).ok()?;
    let (protocol, ttl) = match ip {
        IpRepr::Ipv4(_) => (*bytes.get(9)?, *bytes.get(8)?),
        IpRepr::Ipv6(_) => (*bytes.get(6)?, *bytes.get(7)?),
    };
    if protocol != 6 || ttl == 0 {
        return None;
    }
    let tcp = bytes.get(ip.header_len()..ip.buffer_len())?;
    let packet = TcpPacket::new_checked(tcp).ok()?;
    TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
    let mut parser = Header::parser();
    parser.step(Time(0), &mut Piece::new(tcp));
    match parser.next() {
        Some(Ok(Fed::Last(header))) => Some((ip, header, ttl)),
        _ => None,
    }
}

fn encode<B: AsRef<[u8]> + From<Vec<u8>>>(ip: IpRepr, tcp: TcpRepr<'_>) -> Option<Segment<B>> {
    let length = ip.buffer_len();
    if length > 65535 {
        return None;
    }
    let mut bytes = vec![0; length];
    ip.emit(&mut bytes);
    tcp.emit(
        &mut TcpPacket::new_unchecked(bytes.get_mut(ip.header_len()..)?),
        &ip.src_addr(),
        &ip.dst_addr(),
    );
    Some(Segment {
        bytes: Piece::new(B::from(bytes)),
    })
}

impl TcpSocket for SmolSocket<'static> {
    fn new(settings: Settings) -> Option<Self> {
        if settings.receive_buffer == 0
            || settings.receive_buffer > (1 << 30)
            || settings.send_buffer == 0
            || settings.send_buffer > (1 << 30)
            || settings.ttl == 0
            || settings.mss == 0
        {
            return None;
        }
        let mut socket = SmolSocket::new(
            SocketBuffer::new(vec![0; settings.receive_buffer]),
            SocketBuffer::new(vec![0; settings.send_buffer]),
        );
        socket.set_settings(settings.transport);
        socket.set_syn_mss(SynMss::Fixed(settings.mss));
        socket.set_hop_limit(Some(settings.ttl));
        socket.set_timeout(Some(settings.timeout));
        Some(socket)
    }

    fn listen(&mut self, local: Endpoint) -> bool {
        SmolSocket::listen(self, local).is_ok()
    }
    fn connect(&mut self, context: &mut Context, remote: Endpoint, local: Endpoint) -> bool {
        SmolSocket::connect(self, context, remote, local).is_ok()
    }
    fn state(&self) -> State {
        SmolSocket::state(self)
    }
    fn process<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
        segment: &Segment<B>,
    ) -> Option<Segment<B>> {
        let (ip, _, _) = decode(segment)?;
        let bytes = segment
            .bytes
            .as_ref()
            .get(ip.header_len()..ip.buffer_len())?;
        let packet = TcpPacket::new_checked(bytes).ok()?;
        let tcp = TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
        let (ip, tcp) = SmolSocket::process(self, context, &ip, &tcp, packet.options())?;
        encode(ip, tcp)
    }
    fn dispatch<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
    ) -> Option<Segment<B>> {
        let mut out = None;
        let _ = SmolSocket::dispatch(self, context, |_, (ip, tcp)| {
            out = encode(ip, tcp);
            if out.is_some() { Ok(()) } else { Err(()) }
        });
        out
    }
    fn rst_reply<B: AsRef<[u8]> + From<Vec<u8>>>(segment: &Segment<B>) -> Option<Segment<B>> {
        let (ip, header, _) = decode(segment)?;
        if header.flags & flags::RST != 0 {
            return None;
        }
        let bytes = segment
            .bytes
            .as_ref()
            .get(ip.header_len()..ip.buffer_len())?;
        let packet = TcpPacket::new_checked(bytes).ok()?;
        let tcp = TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
        let (ip, tcp) = SmolSocket::<smoltcp::socket::tcp::NoSegments>::rst_reply(&ip, &tcp);
        encode(ip, tcp)
    }
    fn poll_at(&mut self, context: &mut Context) -> PollAt {
        SmolSocket::poll_at(self, context)
    }
    fn send_capacity(&self) -> usize {
        SmolSocket::send_capacity(self)
    }
    fn send_queue(&self) -> usize {
        SmolSocket::send_queue(self)
    }
    fn recv_queue(&self) -> usize {
        SmolSocket::recv_queue(self)
    }
    fn write(&mut self, bytes: &[u8]) -> Option<usize> {
        SmolSocket::send_slice(self, bytes).ok()
    }
    fn read(&mut self, bytes: &mut [u8]) -> Option<usize> {
        SmolSocket::recv_slice(self, bytes).ok()
    }
    fn finished(&mut self) -> bool {
        matches!(
            SmolSocket::peek(self, 1),
            Err(smoltcp::socket::tcp::RecvError::Finished)
        )
    }
    fn close(&mut self) {
        SmolSocket::close(self);
    }
    fn abort(&mut self) {
        SmolSocket::abort(self);
    }
    fn forget(&mut self) {
        SmolSocket::forget(self);
    }
}

impl<S: TcpSocket> Live<S> {
    fn new(address: IpAddr, seed: u64, mtu: usize, now: Time, settings: Settings) -> Option<Self> {
        let context = Context::new(
            Config {
                ip_addr: address.into(),
                random_seed: seed,
            },
            mtu,
            instant(now),
        )?;
        let socket = S::new(settings)?;
        Some(Self {
            socket,
            context,
            credit: Credit::default(),
            established_sent: false,
            end_sent: false,
            terminal: Terminal::None,
            terminal_sent: false,
            wire_done: false,
            close_after_handshake: false,
        })
    }

    fn reset(&mut self) {
        self.socket.abort();
        self.credit.write = 0;
        self.terminal = Terminal::Reset;
    }

    fn observe(&mut self, before: State) -> bool {
        let after = self.socket.state();
        let first = self
            .credit
            .establish(matches!(after, State::Established | State::CloseWait));
        if first && self.close_after_handshake {
            self.socket.close();
        }
        if self.terminal == Terminal::None && matches!(after, State::Closed | State::Listen) {
            self.terminal = if matches!(before, State::LastAck | State::TimeWait) {
                Terminal::Closed
            } else {
                Terminal::Reset
            };
            if after == State::Listen {
                self.socket.forget();
            }
        }
        first
    }

    fn event<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        conn: Conn,
        local: Endpoint,
        remote: Endpoint,
    ) -> Option<Event<B>> {
        if self.terminal == Terminal::Reset {
            if self.terminal_sent {
                None
            } else {
                self.terminal_sent = true;
                Some(Event::Reset { conn })
            }
        } else if self.credit.established && !self.established_sent {
            self.established_sent = true;
            Some(Event::Established {
                conn,
                local,
                remote,
            })
        } else if self.credit.read > 0 && self.socket.recv_queue() > 0 {
            let count = self.credit.read.min(self.socket.recv_queue());
            let mut bytes = vec![0; count];
            match self.socket.read(&mut bytes) {
                Some(read) => {
                    bytes.truncate(read);
                    self.credit.read(read);
                    Some(Event::Data {
                        conn,
                        bytes: Piece::new(B::from(bytes)),
                    })
                }
                None => None,
            }
        } else if !self.end_sent && self.socket.finished() {
            self.end_sent = true;
            Some(Event::End { conn })
        } else if self.terminal == Terminal::Closed
            && !self.terminal_sent
            && self.socket.recv_queue() == 0
        {
            self.terminal_sent = true;
            Some(Event::Closed { conn })
        } else if self.established_sent
            && matches!(self.socket.state(), State::Established | State::CloseWait)
        {
            let room = self
                .socket
                .send_capacity()
                .saturating_sub(self.socket.send_queue());
            let more = self.credit.grant(room);
            if more == 0 {
                None
            } else {
                Some(Event::Writable { conn, more })
            }
        } else {
            None
        }
    }
}

impl<B, R, S: TcpSocket> Tcp<B, R, S> {
    pub fn new(address: IpAddr, random: R, limits: Limits) -> Option<Self> {
        if !(60..=65535).contains(&limits.mtu) {
            return None;
        }
        Context::new(
            Config {
                ip_addr: address.into(),
                random_seed: 0,
            },
            limits.mtu,
            instant(Time(0)),
        )?;
        Some(Self {
            address,
            random,
            limits,
            slots: BTreeMap::new(),
            pairs: BTreeMap::new(),
            timers: TimerList::default(),
            next_name: Some(1),
            event_cursor: Conn(0),
            segment_cursor: Conn(0),
            now: Time(0),
            reply: None,
            dropped: 0,
            completed: 0,
        })
    }

    pub fn dropped(&self) -> u64 {
        self.dropped
    }
    pub fn completed_handshakes(&self) -> u64 {
        self.completed
    }

    pub fn half_open(&self) -> usize {
        let mut count = 0usize;
        for slot in self.slots.values() {
            let mut is_half_open = false;
            match &slot.flow {
                Flow::Pending(p) => {
                    if !p.rejected && !p.expired {
                        is_half_open = true;
                    }
                }
                Flow::Live(l) => {
                    if !l.credit.established && l.terminal == Terminal::None {
                        is_half_open = true;
                    }
                }
            }
            if is_half_open {
                count = count.saturating_add(1);
            }
        }
        count
    }

    fn name(&mut self) -> Option<Conn> {
        let name = self.next_name?;
        self.next_name = name.checked_add(1);
        Some(Conn(name))
    }

    fn next_slot(&self, cursor: Conn) -> Option<Conn> {
        let (conn, _) = match self
            .slots
            .range((Bound::Excluded(cursor), Bound::Unbounded))
            .next()
        {
            Some(pair) => pair,
            None => self.slots.first_key_value()?,
        };
        Some(*conn)
    }

    fn store(&mut self, conn: Conn, mut slot: Slot<B, S>) {
        let remove;
        let deadline = match &mut slot.flow {
            Flow::Pending(p) => {
                remove = p.notified && (p.expired || p.replied);
                if p.rejected || p.expired {
                    None
                } else {
                    Some(p.deadline)
                }
            }
            Flow::Live(l) => {
                remove = l.terminal_sent && l.wire_done;
                match l.socket.poll_at(&mut l.context) {
                    PollAt::Now => Some(self.now),
                    PollAt::Time(t) => Some(Time(t.total_micros().max(0) as u64)),
                    PollAt::Ingress => None,
                }
            }
        };
        self.timers.cancel(&conn);
        if remove {
            self.pairs.remove(&(slot.local, slot.remote));
        } else {
            if let Some(at) = deadline {
                self.timers.set(conn, at);
            }
            self.slots.insert(conn, slot);
        }
    }

    fn advance(&mut self, now: Time) -> bool {
        self.now = now;
        let mut left = self.slots.len();
        let mut active = true;
        let mut changed = false;
        while left > 0 && active {
            match self.timers.pop_due(now) {
                Some(conn) => {
                    changed = true;
                    if let Some(mut slot) = self.slots.remove(&conn) {
                        match &mut slot.flow {
                            Flow::Pending(p) => {
                                p.expired = true;
                            }
                            Flow::Live(l) => {
                                l.context.set_now(instant(now));
                            }
                        }
                        self.slots.insert(conn, slot);
                    }
                }
                None => {
                    active = false;
                }
            }
            left = left.saturating_sub(1);
        }
        changed
    }
}

impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> Tcp<B, R, S> {
    fn process(&mut self, live: &mut Live<S>, segment: &Segment<B>) {
        let before = live.socket.state();
        live.context.set_now(instant(self.now));
        if let Some(reply) = live.socket.process(&mut live.context, segment) {
            if self.reply.is_none() {
                self.reply = Some(reply);
            } else {
                self.dropped = self.dropped.saturating_add(1);
            }
        }
        if live.observe(before) {
            self.completed = self.completed.saturating_add(1);
        }
    }

    fn receive(&mut self, segment: Segment<B>) {
        if let Some((ip, header, ttl)) = decode(&segment) {
            let local = Endpoint::new(ip.dst_addr().into(), header.destination);
            let remote = Endpoint::new(ip.src_addr().into(), header.source);
            if local.ip() != self.address {
                self.dropped = self.dropped.saturating_add(1);
            } else if let Some(conn) = self.pairs.get(&(local, remote)).copied() {
                if let Some(mut slot) = self.slots.remove(&conn) {
                    if let Flow::Live(live) = &mut slot.flow
                        && live.terminal == Terminal::None
                    {
                        self.process(live, &segment);
                    }
                    self.store(conn, slot);
                }
            } else if header.flags & (flags::SYN | flags::ACK | flags::RST | flags::FIN)
                == flags::SYN
            {
                let mut inbound = 0usize;
                for slot in self.slots.values() {
                    let is_inbound = slot.inbound;
                    if is_inbound {
                        inbound = inbound.saturating_add(1);
                    }
                }
                if self.half_open() >= self.limits.half_open || inbound >= self.limits.connections {
                    self.dropped = self.dropped.saturating_add(1);
                } else if let Some(conn) = self.name() {
                    let mut options = [0; 40];
                    if let Some(transport) =
                        segment.bytes.as_ref().get(ip.header_len()..ip.buffer_len())
                        && let Ok(packet) = TcpPacket::new_checked(transport)
                        && let Ok(summary) = packet.options_summary()
                        && let Some(bytes) = header.options.of(transport)
                        && let Some(out) = options.get_mut(..bytes.len())
                    {
                        out.copy_from_slice(bytes);
                        let syn = Syn {
                            local,
                            remote,
                            header,
                            ttl,
                            mss: summary.max_segment_size,
                            options,
                            options_len: bytes.len(),
                        };
                        let deadline = Time(
                            self.now
                                .0
                                .saturating_add(self.limits.pending_timeout.total_micros()),
                        );
                        self.pairs.insert((local, remote), conn);
                        self.store(
                            conn,
                            Slot {
                                local,
                                remote,
                                inbound: true,
                                flow: Flow::Pending(Pending {
                                    segment,
                                    syn,
                                    deadline,
                                    announced: false,
                                    rejected: false,
                                    expired: false,
                                    notified: false,
                                    replied: false,
                                }),
                            },
                        );
                    }
                } else {
                    self.dropped = self.dropped.saturating_add(1);
                }
            } else if header.flags & flags::RST == 0 {
                self.reply = S::rst_reply(&segment);
            }
        } else {
            self.dropped = self.dropped.saturating_add(1);
        }
    }

    fn command(&mut self, command: Command<B>) {
        if let Command::Open {
            local,
            remote,
            settings,
        } = command
        {
            if local.ip() == self.address
                && !self.pairs.contains_key(&(local, remote))
                && let Some(conn) = self.name()
                && let Some(seed) = self.random.next()
                && let Some(mut live) =
                    Live::<S>::new(self.address, seed, self.limits.mtu, self.now, settings)
            {
                if !live.socket.connect(&mut live.context, remote, local) {
                    live.reset();
                }
                self.pairs.insert((local, remote), conn);
                self.store(
                    conn,
                    Slot {
                        local,
                        remote,
                        inbound: false,
                        flow: Flow::Live(Box::new(live)),
                    },
                );
            }
        } else {
            let conn = match &command {
                Command::Accept { conn, .. }
                | Command::Reject { conn }
                | Command::Write { conn, .. }
                | Command::Read { conn, .. }
                | Command::Close { conn }
                | Command::Reset { conn }
                | Command::Inject { conn, .. } => *conn,
                Command::Open { .. } => Conn(0),
            };
            if let Some(mut slot) = self.slots.remove(&conn) {
                match (&mut slot.flow, command) {
                    (Flow::Pending(p), Command::Accept { settings, .. })
                        if !p.rejected && !p.expired =>
                    {
                        if let Some(seed) = self.random.next()
                            && let Some(mut live) = Live::<S>::new(
                                self.address,
                                seed,
                                self.limits.mtu,
                                self.now,
                                settings,
                            )
                        {
                            if live.socket.listen(slot.local) {
                                self.process(&mut live, &p.segment);
                                slot.flow = Flow::Live(Box::new(live));
                            } else {
                                p.rejected = true;
                            }
                        } else {
                            p.rejected = true;
                        }
                    }
                    (
                        Flow::Pending(p),
                        Command::Reject { .. } | Command::Reset { .. } | Command::Close { .. },
                    ) if !p.rejected && !p.expired => {
                        p.rejected = true;
                    }
                    (Flow::Live(l), Command::Read { more, .. })
                        if l.terminal != Terminal::Reset && !l.terminal_sent =>
                    {
                        l.credit.receive(more);
                    }
                    (Flow::Live(l), command) if l.terminal == Terminal::None => match command {
                        Command::Write { bytes, .. } => {
                            let count = bytes.as_ref().len();
                            if !l.credit.write(count)
                                || l.socket.write(bytes.as_ref()) != Some(count)
                            {
                                l.reset();
                            }
                        }
                        Command::Close { .. } => {
                            l.credit.write = 0;
                            if l.socket.state() == State::SynReceived {
                                l.close_after_handshake = true;
                            } else {
                                l.socket.close();
                            }
                        }
                        Command::Reset { .. } => {
                            l.reset();
                        }
                        Command::Inject { segment, .. } => {
                            if self.reply.is_none() {
                                self.process(l, &segment);
                            } else {
                                self.dropped = self.dropped.saturating_add(1);
                            }
                        }
                        _ => {}
                    },
                    _ => {}
                }
                self.store(conn, slot);
            }
        }
    }
}

impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> SM<Segment<B>> for Tcp<B, R, S> {
    fn step<I: Source<Segment<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let changed = self.advance(now);
        if self.reply.is_some() {
            if changed {
                Some(now)
            } else {
                self.timers.next_deadline()
            }
        } else if let Some(segment) = inputs.next() {
            self.receive(segment);
            Some(now)
        } else if changed {
            Some(now)
        } else {
            self.timers.next_deadline()
        }
    }
}

impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> SM<Command<B>> for Tcp<B, R, S> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let changed = self.advance(now);
        match inputs.next() {
            Some(command) => {
                self.command(command);
                Some(now)
            }
            None => {
                if changed {
                    Some(now)
                } else {
                    self.timers.next_deadline()
                }
            }
        }
    }
}

impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> Source<Event<B>>
    for Tcp<B, R, S>
{
    fn next(&mut self) -> Option<Event<B>> {
        let mut out = None;
        let mut left = self.slots.len();
        while left > 0 && out.is_none() {
            if let Some(conn) = self.next_slot(self.event_cursor) {
                self.event_cursor = conn;
                if let Some(mut slot) = self.slots.remove(&conn) {
                    out = match &mut slot.flow {
                        Flow::Pending(p) if p.rejected || p.expired => {
                            if p.notified {
                                None
                            } else {
                                p.notified = true;
                                Some(Event::Reset { conn })
                            }
                        }
                        Flow::Pending(p) => {
                            if p.announced {
                                None
                            } else {
                                p.announced = true;
                                Some(Event::Request { conn, syn: p.syn })
                            }
                        }
                        Flow::Live(l) => l.event(conn, slot.local, slot.remote),
                    };
                    self.store(conn, slot);
                }
            }
            left = left.saturating_sub(1);
        }
        out
    }
}

impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> Source<Segment<B>>
    for Tcp<B, R, S>
{
    fn next(&mut self) -> Option<Segment<B>> {
        if self.reply.is_some() {
            return self.reply.take();
        }
        let mut out = None;
        let mut left = self.slots.len();
        while left > 0 && out.is_none() {
            if let Some(conn) = self.next_slot(self.segment_cursor) {
                self.segment_cursor = conn;
                if let Some(mut slot) = self.slots.remove(&conn) {
                    match &mut slot.flow {
                        Flow::Pending(p) if p.rejected && !p.expired && !p.replied => {
                            out = S::rst_reply(&p.segment);
                            p.replied = true;
                        }
                        Flow::Live(l) => {
                            l.context.set_now(instant(self.now));
                            let before = l.socket.state();
                            out = l.socket.dispatch(&mut l.context);
                            if l.observe(before) {
                                self.completed = self.completed.saturating_add(1);
                            }
                            l.wire_done = l.socket.state() == State::Closed
                                && l.socket.poll_at(&mut l.context) == PollAt::Ingress;
                        }
                        _ => {}
                    }
                    self.store(conn, slot);
                }
            }
            left = left.saturating_sub(1);
        }
        out
    }
}

#[cfg(test)]
mod tests;
