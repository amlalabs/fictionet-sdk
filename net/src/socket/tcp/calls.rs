//! smoltcp's TCP socket calls on a socket of a set: each is one call of
//! the set's TCP host or one view, made at the moment of the set's last
//! poll (`Member::now`).

#[cfg(feature = "async")]
use core::task::Waker;

use crate::socket::tcp::Algorithm;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting};

use super::super::{
    ConnectError, ListenError, RecvError, SendError, State, active_open, hop_limit_setting,
    passive_open,
};
use super::Member;
use crate::iface::Context;
use crate::time::Duration;
use crate::wire::{IpEndpoint, IpListenEndpoint, TcpTimestampGenerator};

/// Copies as much of `first` then `second` as fits into `out`.
#[inline]
fn copy_runs(first: &[u8], second: &[u8], out: &mut [u8]) -> usize {
    let a = crate::storage::copy_prefix(out, first);
    if (a >= out.len()) | second.is_empty() {
        return a;
    }
    let b = out
        .get_mut(a..)
        .map_or(0, |tail| crate::storage::copy_prefix(tail, second));
    a.saturating_add(b)
}

impl Member<'_> {
    /// Gives `setting` to the connection, if there is one.
    pub(crate) fn set(&mut self, setting: TcpSetting) {
        if let Some(name) = self.name() {
            self.mark_input();
            let _ = self
                .host
                .host_call(self.now, TcpHostCall::Set { name, setting });
        }
    }

    /// Sets the TCP timestamp generator (RFC 7323): off by default, as
    /// smoltcp's; it takes effect at the next OPEN's SYN.
    pub fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>) {
        self.slot_mut().set_tsval_generator(generator);
        self.set(TcpSetting::Timestamps(generator.is_some()));
    }

    /// Whether TCP timestamps are enabled on this socket (off by default).
    #[must_use]
    pub fn timestamp_enabled(&self) -> bool {
        self.view().timestamp_enabled()
    }

    /// Registers a waker for receive operations: woken on a change of state
    /// or readiness at a poll.
    #[cfg(feature = "async")]
    pub fn register_recv_waker(&mut self, waker: &Waker) {
        let state = self.view().state();
        let s = self.slot_mut();
        s.shell_mut().last_waker_state = state;
        s.shell_mut().rx_waker.register(waker);
    }

    /// Registers a waker for send operations: woken on a change of state
    /// or readiness at a poll.
    #[cfg(feature = "async")]
    pub fn register_send_waker(&mut self, waker: &Waker) {
        let state = self.view().state();
        let s = self.slot_mut();
        s.shell_mut().last_waker_state = state;
        s.shell_mut().tx_waker.register(waker);
    }

    /// Wakes both wakers after a call that changed the state. With no
    /// waker ever registered there is none to wake, and a waker registered
    /// later takes the state then.
    #[cfg(feature = "async")]
    #[inline]
    fn wake_after_call(&mut self) {
        if crate::socket::WakerRegistration::any_registered() {
            self.wake_after_call_cold();
        }
    }

    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn wake_after_call_cold(&mut self) {
        let state = self.view().state();
        let may_recv = self.view().may_recv();
        let s = self.slot_mut();
        s.shell_mut().tx_waker.wake();
        if !may_recv {
            s.shell_mut().rx_waker.wake();
        }
        s.shell_mut().last_waker_state = state;
    }

    /// The connection's state (STATUS).
    #[inline]
    #[must_use]
    pub fn state(&self) -> State {
        self.view().state()
    }

    /// Takes the last soft ICMP error TCP reported about the connection
    /// (RFC 1122 section 4.2.3.9: TCP "SHOULD make the information
    /// available to the application"). smoltcp has no such call.
    pub fn take_icmp_error(&mut self) -> Option<IcmpMessage> {
        self.slot_mut().shell_mut().icmp_error.take()
    }

    /// Takes the count of octets `send` queued in SYN-RECEIVED that went
    /// with a connection returned to LISTEN (RFC 9293 section 3.10.7.4),
    /// summed since the last call; zero when none. The layer reports them
    /// (`Report::Abandoned`); smoltcp has no such call, since it takes no
    /// data before ESTABLISHED.
    #[inline]
    pub fn take_abandoned(&mut self) -> u64 {
        let _ = self.pull_reports(self.now);
        let shell = self.slot_mut().shell_mut();
        let octets = shell.abandoned;
        shell.abandoned = 0;
        octets
    }

    /// Whether the socket is open: neither CLOSED nor TIME-WAIT.
    #[must_use]
    pub fn is_open(&self) -> bool {
        self.view().is_open()
    }

    /// Whether the socket listens.
    #[must_use]
    pub fn is_listening(&self) -> bool {
        self.view().is_listening()
    }

    /// Whether the socket has a connection, in any state but CLOSED,
    /// LISTEN and TIME-WAIT.
    #[must_use]
    pub fn is_active(&self) -> bool {
        self.view().is_active()
    }

    /// Whether data may still be sent: ESTABLISHED or CLOSE-WAIT, before
    /// `close`.
    #[inline]
    #[must_use]
    pub fn may_send(&self) -> bool {
        self.view().may_send()
    }

    /// Whether data may still arrive: ESTABLISHED, FIN-WAIT-1 or
    /// FIN-WAIT-2, or data waits to be read (`can_recv`).
    #[must_use]
    pub fn may_recv(&self) -> bool {
        self.view().may_recv()
    }

    /// Whether data can be sent now: `may_send` and room in the buffer.
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.view().can_send()
    }

    /// Whether data waits to be read.
    #[inline]
    #[must_use]
    pub fn can_recv(&self) -> bool {
        self.view().can_recv()
    }

    /// The receive buffer's size.
    #[must_use]
    pub fn recv_capacity(&self) -> usize {
        self.view().recv_capacity()
    }

    /// The send buffer's size.
    #[must_use]
    pub fn send_capacity(&self) -> usize {
        self.view().send_capacity()
    }

    /// The octets waiting to be read.
    #[must_use]
    pub fn recv_queue(&self) -> usize {
        self.view().recv_queue()
    }

    /// The octets in the send buffer: not yet sent, or not yet
    /// acknowledged.
    #[must_use]
    pub fn send_queue(&self) -> usize {
        self.view().send_queue()
    }

    /// The local endpoint of a connection.
    #[must_use]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        self.view().local_endpoint()
    }

    /// The remote endpoint of a connection.
    #[must_use]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        self.view().remote_endpoint()
    }

    /// What the socket listens on, or listened on before its connection;
    /// the unspecified endpoint for an active socket.
    #[must_use]
    pub fn listen_endpoint(&self) -> IpListenEndpoint {
        self.view().listen_endpoint()
    }

    /// Sets the user timeout (RFC 9293 section 3.9.1.1).
    pub fn set_timeout(&mut self, duration: Option<Duration>) {
        self.slot_mut().set_timeout(duration);
        let ms = self.slot().shell().settings.user_timeout_ms;
        self.set(TcpSetting::UserTimeoutMs(ms));
    }

    /// The user timeout, in whole milliseconds.
    #[must_use]
    pub fn timeout(&self) -> Option<Duration> {
        self.view().timeout()
    }

    /// Sets the keep-alive interval, `None` for off (RFC 9293 section
    /// 3.8.4), counted from the host's clock. As smoltcp's, the interval
    /// is both the idle time before the first keep-alive and the time
    /// between unanswered ones (each at least an RTO apart, MUST-29).
    pub fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.slot_mut().set_keep_alive(interval);
        let ms = self.slot().shell().settings.keep_alive_ms;
        if interval.is_some() {
            self.set(TcpSetting::KeepAliveIntvlMs(ms));
        }
        self.set(TcpSetting::KeepAliveMs(ms));
    }

    /// The keep-alive interval, in whole milliseconds.
    #[must_use]
    pub fn keep_alive(&self) -> Option<Duration> {
        self.view().keep_alive()
    }

    /// Sets the delayed-ACK time.
    pub fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.slot_mut().set_ack_delay(duration);
        let ms = self.slot().shell().settings.ack_delay_ms;
        self.set(TcpSetting::AckDelayMs(ms));
    }

    /// The delayed-ACK time, or `None` for immediate ACKs.
    #[must_use]
    pub fn ack_delay(&self) -> Option<Duration> {
        self.view().ack_delay()
    }

    /// Turns Nagle's algorithm on or off.
    pub fn set_nagle_enabled(&mut self, enabled: bool) {
        self.slot_mut().set_nagle_enabled(enabled);
        self.set(TcpSetting::Nagle(enabled));
    }

    /// Whether Nagle's algorithm is on.
    #[must_use]
    pub fn nagle_enabled(&self) -> bool {
        self.view().nagle_enabled()
    }

    /// The hop limit set, `None` for the interface's.
    #[must_use]
    pub fn hop_limit(&self) -> Option<u8> {
        self.view().hop_limit()
    }

    /// Sets the per-connection hop limit / TTL (RFC 9293 MUST-49).
    ///
    /// # Panics
    ///
    /// For a hop limit of zero (RFC 1122 section 3.2.1.7: a host MUST NOT
    /// send a datagram with a Time-to-Live of zero).
    pub fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        self.slot_mut().set_hop_limit(hop_limit);
        self.set(hop_limit_setting(hop_limit));
    }

    /// Sets the per-connection Diffserv / TOS field (RFC 9293 MUST-48).
    pub fn set_tos(&mut self, tos: u8) {
        self.slot_mut().set_tos(tos);
        self.set(TcpSetting::Tos(tos));
    }

    /// The per-connection Diffserv / TOS field.
    #[must_use]
    pub fn tos(&self) -> u8 {
        self.view().tos()
    }

    /// Selects the congestion control algorithm (Reno or RFC 9438 CUBIC).
    pub fn set_congestion_control(&mut self, algorithm: Algorithm) {
        self.slot_mut().set_congestion_control(algorithm);
        self.set(TcpSetting::Cubic(super::super::is_cubic(algorithm)));
    }

    /// The selected congestion control algorithm.
    #[must_use]
    pub fn congestion_control(&self) -> Algorithm {
        self.view().congestion_control()
    }

    #[cold]
    #[inline(never)]
    fn abort_before_open(&mut self) {
        if self.host.abort_at(self.now, self.at) == Some(true) {
            self.mark_input();
        }
    }

    #[cold]
    #[inline(never)]
    fn close_unkeyed(&mut self) {
        self.slot_mut().close();
    }

    #[cold]
    #[inline(never)]
    fn abort_unkeyed(&mut self) {
        self.slot_mut().abort();
    }

    #[cold]
    #[inline(never)]
    fn listen_retry_time_wait(
        &mut self,
        port: u16,
        bound: fictionet_interface_streams::tcp::TcpBound,
        endpoint: IpListenEndpoint,
    ) -> Result<(), ListenError> {
        if matches!(
            self.host.row_state(self.at),
            Some(fictionet_interface_streams::tcp::TcpState::TimeWait)
        ) {
            self.abort_before_open();
            self.open_passive(port, bound, Some(endpoint))
                .map_err(|_| ListenError::InvalidState)
        } else {
            Err(ListenError::InvalidState)
        }
    }

    /// Listens on `local_endpoint` (a passive OPEN). Several sockets may
    /// listen on one port; a SYN goes to the lowest.
    ///
    /// Once the socket has a connection, it keeps the port open until that
    /// connection is closed (2 MSL after TIME-WAIT, a reset or `abort`),
    /// the socket is removed from the set, or it connects out. With a
    /// cookie key ([`crate::iface::Config::with_cookie_key`]) a SYN that
    /// arrives meanwhile with no socket in LISTEN gets a SYN cookie, and the
    /// client is seated in the next socket that listens on the port. Without
    /// the key it is reset.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when open.
    #[inline]
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let endpoint = local_endpoint.into();
        let open = passive_open(endpoint)?;
        if !self.keyed() {
            if !matches!(self.view().state(), State::Closed) {
                return Err(ListenError::InvalidState);
            }
            let s = self.slot_mut();
            s.shell_mut().open = open;
            s.shell_mut().listen = Some(endpoint);
            return Ok(());
        }
        let super::Open::Passive { port, bound } = open else {
            return Err(ListenError::InvalidState);
        };
        match self.open_passive(port, bound, Some(endpoint)) {
            Ok(()) => Ok(()),
            Err(_) => self.listen_retry_time_wait(port, bound, endpoint),
        }
    }

    /// Connects to `remote_endpoint` from `local_endpoint` (an active
    /// OPEN); the SYN goes at the next poll. A local port of zero takes an
    /// ephemeral port, the next one when a connection of the set holds the
    /// same four ends; a local address of none, the interface's source for
    /// the remote.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the socket has a connection, or a connection of
    /// the set has the same four ends (RFC 9293 section 3.10.1);
    /// `Unaddressable` for an unspecified remote address or port, a
    /// broadcast or multicast remote, an unspecified local address, or a
    /// remote no local address reaches.
    #[inline]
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
        self.connect_endpoints(cx, remote_endpoint.into(), local_endpoint.into())
    }

    #[inline]
    fn connect_endpoints(
        &mut self,
        cx: &mut Context,
        remote_endpoint: IpEndpoint,
        local_endpoint: IpListenEndpoint,
    ) -> Result<(), ConnectError> {
        let state = self.view().state();
        if !matches!(state, State::Closed | State::Listen | State::TimeWait) {
            return Err(ConnectError::InvalidState);
        }
        let open = active_open(cx, remote_endpoint, local_endpoint)?;
        if !self.keyed() {
            self.key(cx.tcp_key, cx.cookie_key);
        }
        if matches!(state, State::TimeWait | State::Listen) {
            self.abort_before_open();
        }
        match self.open_active(open) {
            Ok(()) => Ok(()),
            Err(TcpError::ConnectionAlreadyExists | TcpError::InsufficientResources) => {
                Err(ConnectError::InvalidState)
            }
            Err(_) => Err(ConnectError::Unaddressable),
        }
    }

    /// Closes this end (CLOSE): the FIN goes after the data.
    #[inline]
    pub fn close(&mut self) {
        match self.host.close_at(self.now, self.at) {
            Some(res) => {
                if !matches!(res, Err(TcpError::ConnectionDoesNotExist)) {
                    self.mark_input();
                    self.called = true;
                }
            }
            None => self.close_unkeyed(),
        }
        #[cfg(feature = "async")]
        self.wake_after_call();
    }

    /// Aborts the connection (ABORT): the socket is CLOSED at once, and
    /// the reset RFC 9293 section 3.10.5 sends goes at the next poll.
    #[inline]
    pub fn abort(&mut self) {
        match self.host.abort_at(self.now, self.at) {
            Some(true) => {
                self.mark_input();
                self.called = true;
            }
            Some(false) => {}
            None => self.abort_unkeyed(),
        }
        #[cfg(feature = "async")]
        if crate::socket::WakerRegistration::any_registered() {
            self.wake_after_abort();
        }
    }

    /// Wakes both wakers after an ABORT.
    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn wake_after_abort(&mut self) {
        let state = self.view().state();
        let s = self.slot_mut();
        s.shell_mut().rx_waker.wake();
        s.shell_mut().tx_waker.wake();
        s.shell_mut().last_waker_state = state;
    }

    /// Writes as much of `data` as fits the send buffer (SEND): into the
    /// free room, then `SendWritten`.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    #[inline]
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        match self.host.write_send_at(self.at, data) {
            Ok(count) => {
                if count > 0 {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(_) => Err(SendError::InvalidState),
        }
    }

    /// Writes into the send buffer's free room in place: `f` gets the first
    /// run of the room (`Tcp::send_room`) and answers how much it wrote and
    /// a value (SEND, `SendWritten`).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data; what `f` wrote is
    /// then not sent.
    pub fn send<F, R>(&mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        let Some(name) = self.name() else {
            return Err(SendError::InvalidState);
        };
        let (count, r) = match self.host.send_room(name) {
            Some((first, _)) => f(first),
            None => f(&mut []),
        };
        self.mark_input();
        match self.host.host_call(
            self.now,
            TcpHostCall::SendWritten {
                name,
                count,
                urgent: false,
            },
        ) {
            TcpHostAnswer::Taken => Ok(r),
            _ => Err(SendError::InvalidState),
        }
    }

    /// Whether RECEIVE may read now, when no octet is ready. Before the
    /// connection is open (LISTEN, SYN-SENT, SYN-RECEIVED) nothing can be
    /// read: `InvalidState`, as smoltcp answers.
    #[cold]
    #[inline(never)]
    fn recv_empty(&self) -> Result<(), RecvError> {
        let Some(st) = self.view().status() else {
            return Err(RecvError::InvalidState);
        };
        let state = super::super::state_of(Some(st.state));
        if st.closed_there | matches!(state, State::Closing | State::LastAck | State::TimeWait) {
            return Err(RecvError::Finished);
        }
        if matches!(
            state,
            State::Established | State::FinWait1 | State::FinWait2
        ) {
            Ok(())
        } else {
            Err(RecvError::InvalidState)
        }
    }

    /// Takes `count` ready octets (RECEIVE, `ReceiveRead`) on `name`. Out of
    /// line so callers' loops keep compact registers and do not hoist
    /// `self.now`.
    #[inline(never)]
    fn received_named(&mut self, name: TcpName, count: usize) {
        self.mark_input();
        let _ = self
            .host
            .host_call(self.now, TcpHostCall::ReceiveRead { name, count });
    }

    /// Reads the receive buffer in place: `f` gets the first run of ready
    /// octets (`Tcp::readable`) and answers how many it took and a value
    /// (RECEIVE, `ReceiveRead`). The octets are given to read only.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and every octet was read,
    /// `InvalidState` with no connection.
    pub fn recv<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&[u8]) -> (usize, R),
    {
        let Some(name) = self.name() else {
            return Err(RecvError::InvalidState);
        };
        let (first, _) = self.host.readable(name);
        if !first.is_empty() {
            let (count, r) = f(first);
            if count > 0 {
                self.received_named(name, count);
            }
            return Ok(r);
        }
        self.recv_empty()?;
        let (_, r) = f(&[]);
        Ok(r)
    }

    /// Copies ready octets into `data` and takes them (RECEIVE: the octets
    /// `Tcp::readable` gives, then `ReceiveRead`).
    ///
    /// # Errors
    ///
    /// As `recv`.
    #[inline]
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        match self.host.read_recv_at(self.at, data) {
            Ok((count, owes)) => {
                if owes {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(TcpError::ConnectionClosing) => Err(RecvError::Finished),
            Err(_) => Err(RecvError::InvalidState),
        }
    }

    /// The first run of ready octets, `size` at most, read in place and
    /// left in the buffer.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek(&mut self, size: usize) -> Result<&[u8], RecvError> {
        let Some(name) = self.name() else {
            return Err(RecvError::InvalidState);
        };
        let (first, _) = self.host.readable(name);
        if first.is_empty() {
            self.recv_empty()?;
            return Ok(&[]);
        }
        Ok(first.get(..size).unwrap_or(first))
    }

    /// Copies ready octets into `data` and leaves them in the buffer.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        let Some(name) = self.name() else {
            return Err(RecvError::InvalidState);
        };
        let (first, second) = self.host.readable(name);
        if first.is_empty() {
            self.recv_empty()?;
            return Ok(0);
        }
        Ok(copy_runs(first, second, data))
    }
}
