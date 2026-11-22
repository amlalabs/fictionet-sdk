//! A TCP socket, as smoltcp's `socket::tcp::Socket` is used: made on two
//! buffers, then `listen` or `connect`, `send`/`recv` between polls, and
//! `close` or `abort`.
//!
//! The socket is a name in the socket layer of its set's stack
//! (`fictionet_engine_sockets::Sockets`) and translates each call into the
//! layer's: `listen` binds the endpoint with a backlog of one and accepts,
//! `connect` is an active OPEN, `send` a SEND, `recv` a RECEIVE of what was
//! read, `close` a CLOSE (or an unbind of a binding), `abort` an ABORT. The
//! socket's two buffers go down to TCP with the bind or open and come back
//! when TCP closes the connection. Received octets are read where they lie
//! in the receive buffer (`Tcp::readable`), as smoltcp's ring is. What the
//! socket reports (its state, what is ready, the room to write) it reads
//! from TCP's connection on its slot.
//!
//! What differs from smoltcp:
//! - A socket's `listen` and `connect` before its set is first polled are
//!   carried out at that poll.
//! - A listening socket reads `Listen` until its connection is synchronized,
//!   SYN-RECEIVED included.
//! - The engine's settings are the host's, the same for every connection:
//!   an MSS of 1460 (an IPv4 path MTU of 1500), with timestamps, window
//!   scaling, SACK and ECN offered. A buffer holds at most 65536 octets of
//!   a connection's data.
//! - The delayed-ACK time is the connection's (`set_ack_delay`), 10 ms
//!   unless set, as smoltcp's. The engine takes a time only under half a
//!   second less its timer slack of 100 ms (RFC 9293 3.8.6.3, MUST-40), and
//!   keeps the one it has for a longer one. A time of zero, like `None`,
//!   acknowledges every segment at once.
//! - A keep-alive interval sets the idle time before the first probe; the
//!   time between probes is the engine's setting.
//! - The initial sequence number is RFC 6528's: a clock and a keyed hash
//!   of the socket pair, keyed by the stack's secret, drawn from the seed
//!   of the interface that first polls the set.

use fictionet_core::pool::Id;
use fictionet_engine_sockets::{sockets, streams};
use fictionet_engine_tcp::{
    Changes, Endpoint, KeepAlive, OpenOptions, SendParams, Socket as Ends, State as Engine,
    TcpConnection,
};

use crate::iface::{Context, Link, SocketHandle};
use crate::stack::{Answer, Net, Opening, TcpMemory, send_of};
use crate::storage::ManagedSlice;
use crate::time::Duration;
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

/// The connection states of RFC 9293 3.3.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum State {
    /// No connection.
    Closed,
    /// Waiting for a connection request.
    Listen,
    /// A connection request sent.
    SynSent,
    /// A connection request received and answered.
    SynReceived,
    /// Open.
    Established,
    /// Closed by this end, the FIN not yet acknowledged.
    FinWait1,
    /// Closed by this end and acknowledged.
    FinWait2,
    /// Closed by the peer.
    CloseWait,
    /// Closed by both ends at once.
    Closing,
    /// Closed by the peer, then by this end.
    LastAck,
    /// Waiting out old segments.
    TimeWait,
}

impl core::fmt::Display for State {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self {
            Self::Closed => "CLOSED",
            Self::Listen => "LISTEN",
            Self::SynSent => "SYN-SENT",
            Self::SynReceived => "SYN-RECEIVED",
            Self::Established => "ESTABLISHED",
            Self::FinWait1 => "FIN-WAIT-1",
            Self::FinWait2 => "FIN-WAIT-2",
            Self::CloseWait => "CLOSE-WAIT",
            Self::Closing => "CLOSING",
            Self::LastAck => "LAST-ACK",
            Self::TimeWait => "TIME-WAIT",
        };
        f.write_str(name)
    }
}

const fn state_of(state: Engine) -> State {
    match state {
        Engine::Closed => State::Closed,
        Engine::Listen => State::Listen,
        Engine::SynSent => State::SynSent,
        Engine::SynReceived => State::SynReceived,
        Engine::Established => State::Established,
        Engine::FinWaitOne => State::FinWait1,
        Engine::FinWaitTwo => State::FinWait2,
        Engine::CloseWait => State::CloseWait,
        Engine::Closing => State::Closing,
        Engine::LastAck => State::LastAck,
        Engine::TimeWait => State::TimeWait,
    }
}

/// Why `listen` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListenError {
    /// The socket is open.
    InvalidState,
    /// The port is zero.
    Unaddressable,
}

/// Why `connect` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConnectError {
    /// The socket is open.
    InvalidState,
    /// An address or port is unspecified, or no source address reaches the
    /// remote.
    Unaddressable,
}

/// Why `send` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The connection does not take data now.
    InvalidState,
}

/// Why `recv` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// The connection gives no data in its state.
    InvalidState,
    /// The peer closed its side and every octet was read.
    Finished,
}

impl core::fmt::Display for ListenError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for ConnectError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for SendError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for RecvError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ListenError {}
impl std::error::Error for ConnectError {}
impl std::error::Error for SendError {}
impl std::error::Error for RecvError {}

/// A socket buffer: the caller's storage, handed to the connection with
/// its open and back when it closes.
#[derive(Debug)]
pub struct SocketBuffer<'a> {
    storage: ManagedSlice<'a, u8>,
}

impl<'a> SocketBuffer<'a> {
    /// A buffer over `storage`.
    pub fn new<S: Into<ManagedSlice<'a, u8>>>(storage: S) -> Self {
        Self {
            storage: storage.into(),
        }
    }

    /// Its size.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.storage.len()
    }
}

impl AsRef<[u8]> for SocketBuffer<'_> {
    fn as_ref(&self) -> &[u8] {
        &self.storage
    }
}

impl AsMut<[u8]> for SocketBuffer<'_> {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.storage
    }
}

/// A call that waits for the set's stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Intent {
    /// None waits.
    None,
    /// A listen on `listen`.
    Listen,
    /// An open from `local` to `remote`.
    Connect,
}

/// A connection of the stack's TCP, as the socket reads it.
type Connection<'a> = TcpConnection<TcpMemory<'a>>;

/// A TCP socket.
pub struct Socket<'a> {
    /// The set's stack and the socket's handle in the set, once added.
    link: Option<(Link<'a>, SocketHandle)>,
    /// The two buffers while TCP does not hold them.
    buffers: Option<(SocketBuffer<'a>, SocketBuffer<'a>)>,
    rx_capacity: usize,
    tx_capacity: usize,
    /// A call made before the stack was there to take it.
    intent: Intent,
    /// The layer's binding of a listening socket, before its accept.
    binding: Option<Id>,
    /// The layer's connection.
    connection: Option<Id>,
    listen: Option<IpListenEndpoint>,
    local: Option<IpEndpoint>,
    remote: Option<IpEndpoint>,
    /// `close` was called: no more data is taken, as smoltcp's state after
    /// `close`.
    closed: bool,
    timeout: Option<Duration>,
    keep_alive: Option<Duration>,
    nagle: bool,
    ack_delay: Option<Duration>,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut out = f.debug_struct("Socket");
        out.field("state", &self.state())
            .field("local", &self.local_endpoint())
            .field("remote", &self.remote_endpoint());
        self.with_connection(|c| {
            out.field("unsent", &c.unsent())
                .field("flight", &c.in_flight())
                .field("ready", &c.ready())
                .field("snd_wnd", &c.snd_wnd())
                .field("cwnd", &c.congestion_window())
                .field("rcv_wnd", &c.rcv_wnd());
        });
        out.finish_non_exhaustive()
    }
}

impl<'a> Socket<'a> {
    /// A closed socket that receives into `rx_buffer` and sends from
    /// `tx_buffer`.
    #[must_use]
    pub fn new<T: Into<SocketBuffer<'a>>>(rx_buffer: T, tx_buffer: T) -> Self {
        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        Self {
            link: None,
            rx_capacity: rx.capacity(),
            tx_capacity: tx.capacity(),
            buffers: Some((rx, tx)),
            intent: Intent::None,
            binding: None,
            connection: None,
            listen: None,
            local: None,
            remote: None,
            closed: false,
            timeout: None,
            keep_alive: None,
            nagle: true,
            ack_delay: Some(ACK_DELAY_DEFAULT),
        }
    }

    // ---- The stack.

    /// `f` of the stack, once the set has one.
    fn with_net<R>(&self, f: impl FnOnce(&Net<'a>) -> R) -> Option<R> {
        let (link, _) = self.link.as_ref()?;
        let shared = link.borrow();
        shared.net.as_ref().map(f)
    }

    /// The layer's connection the socket has, an accepted one included.
    fn current(&self, net: &Net<'a>) -> Option<Id> {
        match (self.connection, self.binding) {
            (Some(connection), _) => Some(connection),
            (None, Some(binding)) => net.peek_accepted(binding),
            (None, None) => None,
        }
    }

    /// `f` of the socket's connection in TCP, if it has one.
    fn with_connection<R>(&self, f: impl FnOnce(&Connection<'a>) -> R) -> Option<R> {
        self.with_net(|net| {
            let slot = net.slot_of(self.current(net)?)?;
            net.tcp().connection(&slot).map(f)
        })
        .flatten()
    }

    /// Takes in what the stack keeps for the socket: the connection its
    /// binding accepted, which ends the binding, and its buffers once TCP
    /// gave them back.
    fn refresh(&mut self, net: &mut Net<'a>) {
        if let Some(binding) = self.binding {
            if let Some(connection) = net.accepted(binding) {
                self.connection = Some(connection);
                self.binding = None;
                net.set(connection, self.changes());
                // The binding has no record left: its backlog was one.
                let _ = net.call(sockets::Command::Unbind { binding });
                if let Some(pair) = net.slot_of(connection).and_then(|s| net.tcp().pair(&s)) {
                    self.local = Some(IpEndpoint::new(
                        IpAddress::from_engine(pair.local.address),
                        pair.local.port,
                    ));
                    self.remote = Some(IpEndpoint::new(
                        IpAddress::from_engine(pair.remote.address),
                        pair.remote.port,
                    ));
                }
            } else if let Some(buffers) = net.returned(binding) {
                self.buffers = Some(buffers);
                self.binding = None;
            }
        }
        if let Some(connection) = self.connection
            && let Some(buffers) = net.returned(connection)
        {
            self.buffers = Some(buffers);
            self.connection = None;
        }
    }

    /// `f` of the stack, after taking in what it keeps for the socket.
    fn with_net_mut<R>(&mut self, f: impl FnOnce(&mut Self, &mut Net<'a>) -> R) -> Option<R> {
        let (link, _) = self.link.as_ref()?;
        let link = link.clone();
        let mut shared = link.borrow_mut();
        let net = shared.net.as_mut()?;
        self.refresh(net);
        Some(f(self, net))
    }

    /// The connection's slot in TCP, after taking in what the stack keeps.
    fn slot(&self, net: &Net<'a>) -> Option<(Id, Id)> {
        let connection = self.connection?;
        Some((connection, net.slot_of(connection)?))
    }

    /// Joins the socket to its set's stack, as the set's `handle`.
    pub(crate) fn attach(&mut self, link: Link<'a>, handle: SocketHandle) {
        if self.intent != Intent::None {
            link.borrow_mut().pending.push(handle);
        }
        self.link = Some((link, handle));
    }

    /// Ends the socket's connection or binding, and leaves the stack.
    pub(crate) fn detach(&mut self) {
        self.abort();
        self.link = None;
    }

    /// Carries out the call that waited for the stack. Whether one still
    /// waits: never, as the call is carried out or refused.
    pub(crate) fn start(&mut self, net: &mut Net<'a>) -> bool {
        self.refresh(net);
        match self.intent {
            Intent::None => {}
            Intent::Listen => self.bind(net),
            Intent::Connect => self.open(net),
        }
        false
    }

    /// The call waits for the stack, or is carried out now.
    fn ask(&mut self, intent: Intent) {
        self.intent = intent;
        let Some((link, handle)) = &self.link else {
            return;
        };
        let link = link.clone();
        let handle = *handle;
        let mut shared = link.borrow_mut();
        match shared.net.as_mut() {
            Some(net) => {
                let _ = self.start(net);
            }
            None => shared.pending.push(handle),
        }
    }

    /// The settings chosen so far, for an OPEN.
    fn options(&self) -> OpenOptions {
        OpenOptions {
            changes: self.changes(),
            ..OpenOptions::kept()
        }
    }

    /// The settings chosen so far.
    fn changes(&self) -> Changes {
        Changes {
            timeout_ms: Some(self.timeout.map(|d| d.total_millis())),
            keep_alive: Some(keep_alive_of(self.keep_alive)),
            nagle: Some(self.nagle),
            ack_delay: Some(ack_delay_of(self.ack_delay)),
            ..Changes::kept()
        }
    }

    /// RFC 9293 3.9.1.1: a passive OPEN, through a binding with a backlog
    /// of one and its accept.
    fn bind(&mut self, net: &mut Net<'a>) {
        self.intent = Intent::None;
        let (Some(local), Some((receive, send))) = (self.listen, self.buffers.take()) else {
            return;
        };
        let address = local.addr.map(IpAddress::to_engine);
        let endpoint = Endpoint {
            address,
            port: local.port,
            remote: None,
            route: None,
            options: self.options(),
            remote_broadcast: false,
            local_foreign: address.is_some_and(|a| net.foreign(&a)),
        };
        let opening = sockets::Opening::Bind {
            endpoint,
            backlog: 1,
            receive,
            send,
        };
        if let Err(opening) = net.open(opening) {
            self.take_back(opening);
            return;
        }
        match net.answer() {
            Some(Answer::Bound(binding)) => {
                self.binding = Some(binding);
                let _ = net.call(sockets::Command::Accept { binding });
            }
            Some(Answer::Refused(receive, send)) => {
                self.buffers = Some((receive, send));
                self.listen = None;
            }
            _ => {}
        }
    }

    /// RFC 9293 3.9.1.1: an active OPEN.
    fn open(&mut self, net: &mut Net<'a>) {
        self.intent = Intent::None;
        let (Some(local), Some(remote), Some((receive, send))) =
            (self.local, self.remote, self.buffers.take())
        else {
            return;
        };
        let endpoint = Endpoint {
            address: Some(local.addr.to_engine()),
            port: local.port,
            remote: Some(Ends {
                address: remote.addr.to_engine(),
                port: remote.port,
            }),
            route: None,
            options: self.options(),
            remote_broadcast: net.directed_broadcast(&remote.addr.to_engine()),
            local_foreign: net.foreign(&local.addr.to_engine()),
        };
        let opening = sockets::Opening::Open {
            endpoint,
            receive,
            send,
        };
        if let Err(opening) = net.open(opening) {
            self.take_back(opening);
            return;
        }
        match net.answer() {
            Some(Answer::Opening(connection)) => self.connection = Some(connection),
            Some(Answer::Refused(receive, send)) => {
                self.buffers = Some((receive, send));
                self.local = None;
                self.remote = None;
            }
            _ => {}
        }
    }

    /// The buffers of a bind or open the layer had no room for.
    fn take_back(&mut self, opening: Opening<'a>) {
        match opening {
            sockets::Opening::Bind { receive, send, .. }
            | sockets::Opening::Listen { receive, send, .. }
            | sockets::Opening::Open { receive, send, .. } => self.buffers = Some((receive, send)),
        }
        self.listen = None;
        self.local = None;
        self.remote = None;
    }

    /// A call on the socket's connection; whether the layer took it.
    fn stream(&mut self, call: streams::Call<SendParams>) -> bool {
        self.with_net_mut(|socket, net| {
            let Some(connection) = socket.connection else {
                return false;
            };
            net.call(sockets::Command::Stream { connection, call })
        })
        .unwrap_or(false)
    }

    /// The settings chosen so far, to the connection once it is open; else
    /// kept for its OPEN, or for the connection a listen accepts.
    fn change(&mut self) {
        let changes = self.changes();
        let _ = self.with_net_mut(|socket, net| {
            if let Some(connection) = socket.connection {
                net.set(connection, changes);
            }
        });
    }

    // ---- smoltcp's calls.

    /// The connection's state.
    #[must_use]
    pub fn state(&self) -> State {
        if let Some(state) = self.with_connection(Connection::state) {
            return state_of(state);
        }
        if self.binding.is_some() || self.intent == Intent::Listen {
            return State::Listen;
        }
        if self.intent == Intent::Connect {
            return State::SynSent;
        }
        State::Closed
    }

    /// Whether the socket is open: not closed, not in TIME-WAIT.
    #[must_use]
    pub fn is_open(&self) -> bool {
        !matches!(self.state(), State::Closed | State::TimeWait)
    }

    /// Whether it waits for a connection.
    #[must_use]
    pub fn is_listening(&self) -> bool {
        self.state() == State::Listen
    }

    /// Whether a connection is in progress or open.
    #[must_use]
    pub fn is_active(&self) -> bool {
        !matches!(
            self.state(),
            State::Closed | State::TimeWait | State::Listen
        )
    }

    /// Whether the connection takes data to send.
    #[must_use]
    pub fn may_send(&self) -> bool {
        !self.closed && matches!(self.state(), State::Established | State::CloseWait)
    }

    /// Whether data may still arrive or wait to be read.
    #[must_use]
    pub fn may_recv(&self) -> bool {
        match self.state() {
            State::Established | State::FinWait1 | State::FinWait2 => true,
            _ => self.recv_queue() > 0,
        }
    }

    /// Whether `send` would take at least one octet.
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.may_send() && self.send_room() > 0
    }

    /// Whether `recv` would give at least one octet.
    #[must_use]
    pub fn can_recv(&self) -> bool {
        self.recv_queue() > 0
    }

    /// The octets waiting to be read.
    #[must_use]
    pub fn recv_queue(&self) -> usize {
        self.with_connection(|c| c.ready() as usize).unwrap_or(0)
    }

    /// The octets written and not yet acknowledged.
    #[must_use]
    pub fn send_queue(&self) -> usize {
        self.with_connection(|c| {
            let flight = match c.state() {
                Engine::SynSent | Engine::SynReceived => c.in_flight().saturating_sub(1),
                _ => c.in_flight(),
            };
            (c.unsent() + flight) as usize
        })
        .unwrap_or(0)
    }

    /// Room in the send buffer now.
    fn send_room(&self) -> usize {
        self.with_connection(|c| c.send_room() as usize)
            .unwrap_or(0)
    }

    /// The receive buffer's size.
    #[must_use]
    pub const fn recv_capacity(&self) -> usize {
        self.rx_capacity
    }

    /// The send buffer's size.
    #[must_use]
    pub const fn send_capacity(&self) -> usize {
        self.tx_capacity
    }

    /// This end of the connection.
    #[must_use]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        self.local.or_else(|| self.pair().map(|(local, _)| local))
    }

    /// The peer's end of the connection.
    #[must_use]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        self.remote
            .or_else(|| self.pair().map(|(_, remote)| remote))
    }

    /// The connection's socket pair, from TCP.
    fn pair(&self) -> Option<(IpEndpoint, IpEndpoint)> {
        self.with_net(|net| {
            let slot = net.slot_of(self.current(net)?)?;
            let pair = net.tcp().pair(&slot)?;
            Some((
                IpEndpoint::new(IpAddress::from_engine(pair.local.address), pair.local.port),
                IpEndpoint::new(
                    IpAddress::from_engine(pair.remote.address),
                    pair.remote.port,
                ),
            ))
        })
        .flatten()
    }

    /// What it listens on.
    #[must_use]
    pub fn listen_endpoint(&self) -> IpListenEndpoint {
        self.listen.unwrap_or_default()
    }

    /// The user timeout (RFC 9293 3.8.4): how long sent data may stay
    /// unacknowledged before the connection is dropped.
    #[must_use]
    pub const fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Sets the user timeout. `None` leaves the engine's own limits.
    pub fn set_timeout(&mut self, duration: Option<Duration>) {
        self.timeout = duration;
        self.change();
    }

    /// The keep-alive interval.
    #[must_use]
    pub const fn keep_alive(&self) -> Option<Duration> {
        self.keep_alive
    }

    /// Sends a keep-alive after `interval` of quiet (RFC 1122 4.2.3.6,
    /// RFC 9293 3.8.4); further probes follow at the engine's interval.
    pub fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive = interval;
        self.change();
    }

    /// The delayed-ACK time (RFC 9293 3.8.6.3).
    #[must_use]
    pub const fn ack_delay(&self) -> Option<Duration> {
        self.ack_delay
    }

    /// Sets the delayed-ACK time: `None` acknowledges every segment at
    /// once.
    pub fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.ack_delay = duration;
        self.change();
    }

    /// Whether Nagle's algorithm is on (RFC 9293 3.7.4).
    #[must_use]
    pub const fn nagle_enabled(&self) -> bool {
        self.nagle
    }

    /// Turns Nagle's algorithm on or off.
    pub fn set_nagle_enabled(&mut self, enabled: bool) {
        self.nagle = enabled;
        self.change();
    }

    /// Back to the start: a connection still in TIME-WAIT is aborted so its
    /// buffers come back.
    fn reset(&mut self) {
        if self.buffers.is_none() {
            self.abort();
            let _ = self.with_net_mut(|_, _| ());
        }
        self.closed = false;
        self.listen = None;
        self.local = None;
        self.remote = None;
    }

    /// Waits for a connection on `local_endpoint`: a passive OPEN, the
    /// socket's buffers handed to TCP with it.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when the socket is
    /// open.
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let local = local_endpoint.into();
        if local.port == 0 {
            return Err(ListenError::Unaddressable);
        }
        if self.is_open() {
            return Err(ListenError::InvalidState);
        }
        self.reset();
        if self.buffers.is_none() {
            return Err(ListenError::InvalidState);
        }
        self.listen = Some(local);
        self.ask(Intent::Listen);
        Ok(())
    }

    /// Opens a connection from `local_endpoint` to `remote_endpoint`: an
    /// active OPEN, the socket's buffers handed to TCP with it. The local
    /// address, when not given, is the interface's source for the remote.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unspecified remote or port, or no source;
    /// `InvalidState` when the socket is open.
    pub fn connect<T, U>(
        &mut self,
        cx: &mut Context,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> Result<(), ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
    {
        let remote = remote_endpoint.into();
        let local = local_endpoint.into();
        if self.is_open() {
            return Err(ConnectError::InvalidState);
        }
        if remote.port == 0 || remote.addr.is_unspecified() || local.port == 0 {
            return Err(ConnectError::Unaddressable);
        }
        let address = match local.addr {
            Some(address) => address,
            None => cx
                .get_source_address(&remote.addr)
                .ok_or(ConnectError::Unaddressable)?,
        };
        self.reset();
        if self.buffers.is_none() {
            return Err(ConnectError::InvalidState);
        }
        self.local = Some(IpEndpoint::new(address, local.port));
        self.remote = Some(remote);
        self.ask(Intent::Connect);
        Ok(())
    }

    /// Closes this end: a FIN once the written data is sent. A listening
    /// socket closes at once.
    pub fn close(&mut self) {
        self.closed = true;
        if self.intent == Intent::Listen {
            self.intent = Intent::None;
            self.listen = None;
        }
        if self.binding.is_some() {
            self.unbind();
            return;
        }
        let _ = self.stream(streams::Call::Close);
    }

    /// Drops the connection at once, with a reset to the peer if it was
    /// synchronized.
    pub fn abort(&mut self) {
        self.intent = Intent::None;
        if self.binding.is_some() {
            self.unbind();
        }
        let _ = self.stream(streams::Call::Abort);
    }

    /// Ends the binding of a listening socket: its listening record closes
    /// and its buffers come back.
    fn unbind(&mut self) {
        let _ = self.with_net_mut(|socket, net| {
            if let Some(binding) = socket.binding {
                let _ = net.call(sockets::Command::Unbind { binding });
            }
        });
        let _ = self.with_net_mut(|_, _| ());
    }

    /// Writes up to `data.len()` octets; gives how many were taken. They
    /// go into the send buffer's free room in place, around its end as
    /// smoltcp's ring takes them: one `send` for each of the two parts.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        let first = self.send(|room| put(room, data))?;
        if first == data.len() || first == 0 {
            return Ok(first);
        }
        let rest = &data[first..];
        Ok(first + self.send(|room| put(room, rest))?)
    }

    /// Calls `f` with the free room of the send buffer, where it lies (the
    /// part up to the buffer's end, as smoltcp's ring gives it); `f` fills
    /// a prefix and gives its length and a result. The octets are written
    /// in place, and the SEND says how many (RFC 9293 3.9.1.2).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send<F, R>(&mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }
        let mut f = Some(f);
        let written = self.with_net_mut(|socket, net| {
            let f = f.take()?;
            let slot = socket.slot(net);
            let room = match slot {
                Some((_, slot)) if net.takes_send() => net.tcp_mut().writable_front_mut(&slot),
                _ => None,
            };
            let (n, result) = match room {
                Some(room) => {
                    let len = room.len();
                    let (n, result) = f(room);
                    (n.min(len), result)
                }
                None => f(&mut []),
            };
            if let (Some((connection, _)), true) = (slot, n > 0) {
                let _ = net.call(send_of(connection, n as u64));
            }
            Some(result)
        });
        if let Some(result) = written.flatten() {
            return Ok(result);
        }
        let f = f.ok_or(SendError::InvalidState)?;
        Ok(f(&mut []).1)
    }

    /// Calls `f` with the oldest unread octets, where they lie in the
    /// receive buffer (the part up to the buffer's end, as smoltcp's ring
    /// gives it); `f` gives how many it read and a result.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and everything was read,
    /// `InvalidState` when no data can come.
    pub fn recv<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        self.check_recv()?;
        let read = self.with_net_mut(|socket, net| {
            let slot = socket.slot(net);
            let front = match slot {
                Some((_, slot)) => net.tcp_mut().readable_front_mut(&slot),
                None => None,
            };
            let (n, result) = match front {
                Some(first) => {
                    let len = first.len();
                    let (n, result) = f(first);
                    (n.min(len), result)
                }
                None => f(&mut []),
            };
            if let (Some((connection, _)), true) = (slot, n > 0) {
                let call = streams::Call::Receive { count: n as u64 };
                let _ = net.call(sockets::Command::Stream { connection, call });
            }
            result
        });
        read.ok_or(RecvError::InvalidState)
    }

    /// Copies unread octets into `data`; gives how many.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        let read = self.peek_slice(data)?;
        if read > 0 {
            let _ = self.with_net_mut(|socket, net| {
                if let Some(connection) = socket.connection {
                    let call = streams::Call::Receive { count: read as u64 };
                    let _ = net.call(sockets::Command::Stream { connection, call });
                }
            });
        }
        Ok(read)
    }

    /// Copies unread octets into `data`, leaving them unread.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.check_recv()?;
        let copied = self.with_net_mut(|socket, net| {
            let Some((_, slot)) = socket.slot(net) else {
                return 0;
            };
            let (first, second) = net.tcp().readable(&slot);
            let a = first.len().min(data.len());
            data[..a].copy_from_slice(&first[..a]);
            let b = second.len().min(data.len() - a);
            data[a..a + b].copy_from_slice(&second[..b]);
            a + b
        });
        Ok(copied.unwrap_or(0))
    }

    fn check_recv(&self) -> Result<(), RecvError> {
        if self.recv_queue() > 0 {
            return Ok(());
        }
        match self.state() {
            State::Established | State::FinWait1 | State::FinWait2 => Ok(()),
            State::CloseWait | State::LastAck | State::Closing | State::TimeWait => {
                Err(RecvError::Finished)
            }
            _ => Err(RecvError::InvalidState),
        }
    }
}

/// Copies as much of `data` as fits into `room`; gives how many, twice, as
/// a `send` closure gives its length and result.
fn put(room: &mut [u8], data: &[u8]) -> (usize, usize) {
    let n = room.len().min(data.len());
    room[..n].copy_from_slice(&data[..n]);
    (n, n)
}

/// The delayed-ACK time a socket starts with, smoltcp's.
const ACK_DELAY_DEFAULT: Duration = Duration::from_millis(10);

/// The engine's delayed-ACK time for a socket's, in whole milliseconds:
/// none for none or zero.
const fn ack_delay_of(delay: Option<Duration>) -> Option<u64> {
    match delay {
        Some(d) if d.total_millis() > 0 => Some(d.total_millis()),
        _ => None,
    }
}

/// The keep-alive settings for an interval: on after `interval` of quiet,
/// else off (RFC 1122 4.2.3.6's two hours as the idle time).
fn keep_alive_of(interval: Option<Duration>) -> KeepAlive {
    KeepAlive {
        on: interval.is_some(),
        idle_ms: interval.map_or(7_200_000, |d| d.total_millis().max(1)),
    }
}

impl core::fmt::Write for Socket<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let mut rest = s.as_bytes();
        while !rest.is_empty() {
            match self.send_slice(rest) {
                Ok(0) | Err(_) => return Err(core::fmt::Error),
                Ok(n) => rest = &rest[n..],
            }
        }
        Ok(())
    }
}
