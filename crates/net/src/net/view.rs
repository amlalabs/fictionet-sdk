//! One socket of a net, borrowed: [`Tcp`], [`Udp`] and [`Listener`]. Each
//! call is the set's own call on the socket's handle; making the view looks
//! nothing up. A view from a shared borrow of the net reads; one from a
//! mutable borrow makes every call.

use core::ops::{Deref, DerefMut};

use fictionet_core::Address;
use fictionet_interface_byte_stream::socket::{RecvOutcome, SendOutcome, TcpSocketFacade};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{
    Endpoint, TcpCalls, TcpHandle, TcpMemory, TcpSockets, UdpCalls, UdpHandle, UdpMemory,
    UdpSockets, UdpTo,
};

use super::{Error, TcpListener};
use crate::socket::tcp::{State, TcpOptions, TcpStatus};
use crate::socket::udp::{UdpError, UdpOptions, UdpStatus};

/// The addresses of a datagram, as smoltcp's `UdpMetadata`.
///
/// The remote end ([`Self::endpoint`]) and the local address it goes from
/// or came to ([`Self::local_address`]; `None`: the socket's, or the
/// interface's source for the remote). Prints as the remote end with
/// `{}`. A send takes an [`Endpoint`], an `(address, port)` pair or one
/// of these; make it once for many sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpMetadata(UdpTo);

impl UdpMetadata {
    /// The addresses `endpoint` and, when given, the local address `local`.
    #[must_use]
    pub const fn new(endpoint: Endpoint, local: Option<Address>) -> Self {
        Self(UdpTo {
            remote: endpoint,
            local,
        })
    }

    /// The remote address and port.
    #[must_use]
    pub const fn endpoint(&self) -> Endpoint {
        self.0.remote
    }

    /// The local address, when one was given or the datagram came to one.
    #[must_use]
    pub const fn local_address(&self) -> Option<Address> {
        self.0.local
    }
}

impl From<Endpoint> for UdpMetadata {
    #[inline]
    fn from(endpoint: Endpoint) -> Self {
        Self::new(endpoint, None)
    }
}

impl<T: Into<Address>> From<(T, u16)> for UdpMetadata {
    #[inline]
    fn from((address, port): (T, u16)) -> Self {
        Endpoint::from((address, port)).into()
    }
}

impl From<UdpTo> for UdpMetadata {
    #[inline]
    fn from(to: UdpTo) -> Self {
        Self(to)
    }
}

impl core::fmt::Display for UdpMetadata {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.endpoint(), f)
    }
}

/// A TCP connection of a net: from [`Net::tcp`](super::Net::tcp), with
/// `T` a shared borrow of the table, the calls that read; from
/// [`Net::tcp_mut`](super::Net::tcp_mut), with a mutable one, every call
/// (smoltcp's socket's calls).
pub struct Tcp<T> {
    pub(super) table: T,
    pub(super) h: TcpHandle,
}

impl<TM: TcpMemory, T: Deref<Target = TcpSockets<TM>>> Tcp<T> {
    /// The connection's status, a copy made now. `may_send` is true once
    /// the handshake is done, as smoltcp's; `state` is
    /// [`State::Closed`](crate::socket::tcp::State::Closed) after a
    /// refused or reset connection.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn status(&self) -> Result<TcpStatus, Error> {
        self.table.status(self.h).map_err(Error::from)
    }

    /// The connection's settings.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn options(&self) -> Result<TcpOptions, Error> {
        self.table.options(self.h).map_err(Error::from)
    }

    /// The first run of ready octets, `max` at most, left in the buffer;
    /// empty when none is ready.
    ///
    /// # Errors
    ///
    /// As [`Self::recv`].
    #[inline]
    pub fn peek<'s>(&'s self, max: usize) -> Result<&'s [u8], Error>
    where
        TM: 's,
    {
        match self.table.peek(self.h, max) {
            Ok(r) => Ok(r),
            Err(e) => Err(e.into()),
        }
    }

    /// The first run of ready octets, for [`Self::consume`]: the zero-copy
    /// receive in two calls.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_with`].
    #[inline]
    pub fn fill_buf<'s>(&'s self) -> Result<&'s [u8], Error>
    where
        TM: 's,
    {
        match self.table.readable(self.h) {
            Ok(r) => Ok(r),
            Err(e) => Err(e.into()),
        }
    }
}

impl<TM: TcpMemory, T: DerefMut<Target = TcpSockets<TM>>> TcpSocketFacade for Tcp<TcpCalls<T>> {
    fn recv_ready(&self) -> usize {
        let Ok(status) = self.status() else {
            return 0;
        };
        status.recv_queue
    }

    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        match self.recv(buf) {
            Ok(0) => RecvOutcome::Empty,
            Ok(n) => RecvOutcome::Data(n),
            Err(Error::Finished) => RecvOutcome::Finished,
            Err(_) => RecvOutcome::Reset,
        }
    }

    fn send_data(&mut self, data: &[u8]) -> SendOutcome {
        match self.send(data) {
            Ok(0) => SendOutcome::Full,
            Ok(n) => SendOutcome::Sent(n),
            Err(_) => SendOutcome::Closed,
        }
    }

    fn close(&mut self) {
        let _ = self.shutdown();
    }

    fn abort(&mut self) {
        let _ = self.table.by_ref().abort(self.h);
    }

    fn is_closed(&self) -> bool {
        let Ok(status) = self.status() else {
            return true;
        };
        matches!(status.state, State::Closed)
    }
}

impl<TM: TcpMemory, T: DerefMut<Target = TcpSockets<TM>>> Tcp<TcpCalls<T>> {
    /// Sets the connection's settings, for what it does from now on. To
    /// change one: `set_options(tcp.options()?.nagle(false))`.
    ///
    /// Timestamps are agreed in the handshake: once the connection has sent
    /// its SYN, a change of [`TcpOptions::timestamps`] has no effect on it,
    /// though [`Self::options`] shows it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle`, or `InvalidOption` for a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: TcpOptions) -> Result<(), Error> {
        self.table
            .by_ref()
            .set_options(self.h, &options)
            .map_err(Error::from)
    }

    /// Closes this end and keeps reading (CLOSE, smoltcp's `close`): the
    /// FIN goes after the queued data at a later poll. The handle stays
    /// valid; `Net::close` gives it up.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle; `InvalidState` when no connection
    /// is left, after a reset, a timeout or the end of both sides.
    #[inline]
    pub fn shutdown(&mut self) -> Result<(), Error> {
        self.table.by_ref().close(self.h).map_err(Error::from)
    }

    /// The last soft ICMP error reported for the connection, taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn take_error(&mut self) -> Result<Option<IcmpMessage>, Error> {
        self.table
            .by_ref()
            .take_icmp_error(self.h)
            .map_err(Error::from)
    }

    /// The octets the connection abandoned since this was last asked,
    /// taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn take_abandoned(&mut self) -> Result<u64, Error> {
        self.table
            .by_ref()
            .take_abandoned(self.h)
            .map_err(Error::from)
    }

    /// Queues as much of `data` as the send buffer has room for: how much,
    /// short or zero when it is full.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection sends no more.
    #[inline]
    pub fn send(&mut self, data: &[u8]) -> Result<usize, Error> {
        self.table
            .by_ref()
            .send_slice(self.h, data)
            .map_err(Error::from)
    }

    /// Copies ready octets into `out` and takes them: how many, `Ok(0)`
    /// with none ready, also before the handshake is done.
    ///
    /// # Errors
    ///
    /// Once every octet was read, the end, each time: `Finished` when the
    /// peer closed its side, else `Reset`, `Refused` or `TimedOut` as the
    /// connection ended. `InvalidState` when this end closed it before the
    /// handshake was done.
    #[inline]
    pub fn recv(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        self.table
            .by_ref()
            .recv_slice(self.h, out)
            .map_err(Error::from)
    }

    /// Lends `fill` the first run of the send buffer's free room, in place:
    /// it writes at the start and gives how many octets to send, with its
    /// own result (smoltcp's `send`). A count of zero sends nothing.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when the buffer is full, `InvalidState` when the
    /// connection sends no more, `InvalidCount` for a count past the room;
    /// nothing is sent then.
    #[inline]
    pub fn send_with<R>(&mut self, fill: impl FnOnce(&mut [u8]) -> (usize, R)) -> Result<R, Error> {
        let room = self.table.by_ref().send_room(self.h)?;
        let (n, r) = fill(room);
        match self.table.by_ref().send_written(self.h, n) {
            Ok(()) => Ok(r),
            Err(e) => {
                // Gives the room up: nothing of it is sent.
                let _ = self.table.by_ref().send_written(self.h, 0);
                Err(e.into())
            }
        }
    }

    /// Lends `read` the first run of ready octets, in place: it gives how
    /// many it took, with its own result (smoltcp's `recv`); the rest stay.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none is ready, `InvalidCount` for a count past the
    /// run, else as [`Self::recv`]; nothing is taken then.
    #[inline]
    pub fn recv_with<R>(&mut self, read: impl FnOnce(&[u8]) -> (usize, R)) -> Result<R, Error> {
        let ready = self.table.readable(self.h)?;
        let run = ready.len();
        let (n, r) = read(ready);
        if n > run {
            return Err(Error::InvalidCount);
        }
        self.table
            .by_ref()
            .consume(self.h, n)
            .map_err(Error::from)?;
        Ok(r)
    }

    /// The first run of the send buffer's free room, for [`Self::commit`]:
    /// the zero-copy send in two calls.
    ///
    /// # Errors
    ///
    /// As [`Self::send_with`].
    #[inline]
    pub fn reserve<'s>(&'s mut self) -> Result<&'s mut [u8], Error>
    where
        TM: 's,
    {
        match self.table.by_ref().send_room(self.h) {
            Ok(r) => Ok(r),
            Err(e) => Err(e.into()),
        }
    }

    /// Sends the first `n` octets of the room [`Self::reserve`] gave; zero
    /// gives the room up.
    ///
    /// # Errors
    ///
    /// `InvalidCount` past the room or with no room reserved since the last
    /// poll.
    #[inline]
    pub fn commit(&mut self, n: usize) -> Result<(), Error> {
        self.table
            .by_ref()
            .send_written(self.h, n)
            .map_err(Error::from)
    }

    /// Copies ready octets into `out`, leaving them: how many, zero when
    /// none is ready. [`Self::consume`] takes as many.
    ///
    /// # Errors
    ///
    /// As [`Self::recv`].
    #[inline]
    pub fn peek_slice(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        self.table
            .by_ref()
            .peek_slice(self.h, out)
            .map_err(Error::from)
    }

    /// Takes the first `n` ready octets: after [`Self::peek`],
    /// [`Self::fill_buf`] or [`Self::peek_slice`].
    ///
    /// # Errors
    ///
    /// `InvalidCount` when the first run holds fewer than `n` and
    /// [`Self::peek_slice`] did not show as many.
    #[inline]
    pub fn consume(&mut self, n: usize) -> Result<(), Error> {
        self.table.by_ref().consume(self.h, n).map_err(Error::from)
    }
}

/// A UDP socket of a net: from [`Net::udp`](super::Net::udp), the calls
/// that read; from [`Net::udp_mut`](super::Net::udp_mut), every call
/// (smoltcp's socket's calls).
pub struct Udp<T> {
    pub(super) table: T,
    pub(super) h: UdpHandle,
}

/// The table of a net's UDP sockets with the interface that sends for them: what
/// [`Net::udp_mut`](super::Net::udp_mut) gives [`Udp`].
pub type UdpTable<'a, UM, const R: usize, const MB: usize> =
    SocketsOn<UdpCalls<&'a mut UdpSockets<UM>>, &'a InterfaceOf<R, MB>>;

/// The sockets a call works on, and the interface it sends through. Its parts
/// are type parameters because Aeneas returns no borrow through a field
/// that is itself a `&mut`.
pub struct SocketsOn<S, K> {
    pub(super) sockets: S,
    pub(super) iface: K,
}

impl<S: Deref, K> Deref for SocketsOn<S, K> {
    type Target = S::Target;
    #[inline]
    fn deref(&self) -> &S::Target {
        &self.sockets
    }
}

impl<UM: UdpMemory, T: Deref<Target = UdpSockets<UM>>> Udp<T> {
    /// The socket's status, a copy made now.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn status(&self) -> Result<UdpStatus, Error> {
        self.table.status(self.h).map_err(Error::from)
    }

    /// The socket's settings.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn options(&self) -> Result<UdpOptions, Error> {
        self.table.options(self.h).map_err(Error::from)
    }

    /// The oldest datagram, left in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[inline]
    pub fn peek<'s>(&'s self) -> Result<(&'s [u8], UdpMetadata), Error>
    where
        UM: 's,
    {
        match self.table.peek(self.h) {
            Ok((data, to)) => Ok((data, UdpMetadata(to))),
            Err(e) => Err(e.into()),
        }
    }

    /// The IP options of the oldest datagram, the one [`Self::peek`] gives:
    /// their octets as they stood in its IPv4 header, padding included
    /// ("UDP MUST pass any IP option that it receives from the IP layer
    /// transparently to the application layer", RFC 1122 4.1.3.2). They go
    /// with the datagram, so read them before a call that takes it. Empty
    /// for a header without options, and for IPv6, which has none: its
    /// extension headers are not given. No RFC asks UDP for them; RFC 3542,
    /// which is informational, describes calls that would.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[inline]
    pub fn peek_options<'s>(&'s self) -> Result<&'s [u8], Error>
    where
        UM: 's,
    {
        match self.table.peek_options(self.h) {
            Ok(options) => Ok(options),
            Err(e) => Err(e.into()),
        }
    }

    /// Copies the oldest datagram into `out`, leaving it in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied.
    #[inline]
    pub fn peek_slice(&self, out: &mut [u8]) -> Result<(usize, UdpMetadata), Error> {
        match self.table.peek_slice(self.h, out) {
            Ok((n, to)) => Ok((n, UdpMetadata(to))),
            Err(e) => Err(e.into()),
        }
    }
}

impl<UM: UdpMemory, S: DerefMut<Target = UdpSockets<UM>>, K> Udp<SocketsOn<UdpCalls<S>, K>> {
    /// Sets the socket's settings, for the datagrams it queues from now on.
    ///
    /// # Errors
    ///
    /// `InvalidHandle`, or `InvalidOption` for a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: UdpOptions) -> Result<(), Error> {
        self.table
            .sockets
            .by_ref()
            .set_options(self.h, &options)
            .map_err(Error::from)
    }

    /// The socket's last error, taken: an ICMP error about a datagram it
    /// sent, or IP's refusal of one it queued that never went.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle.
    #[inline]
    pub fn take_error(&mut self) -> Result<Option<UdpError>, Error> {
        self.table
            .sockets
            .by_ref()
            .take_error(self.h)
            .map_err(Error::from)
    }

    /// Copies the oldest datagram into `out` and takes it: its length and
    /// addresses.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied and the datagram stays the oldest, so the
    /// same call gives `Truncated` again. [`Self::peek`] gives its length,
    /// for a buffer that holds it; `recv_from_with(|_, _| ())` drops it.
    /// Linux's `recv` cuts it short instead and loses the rest.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop, as the set's own"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_from(&mut self, out: &mut [u8]) -> Result<(usize, UdpMetadata), Error> {
        match self.table.sockets.by_ref().recv_slice(self.h, out) {
            Ok((n, to)) => Ok((n, UdpMetadata(to))),
            Err(e) => Err(e.into()),
        }
    }

    /// Takes the oldest datagram and lends `read` its octets, in place, and
    /// its addresses; `read`'s result.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[inline]
    pub fn recv_from_with<R>(
        &mut self,
        read: impl FnOnce(&[u8], UdpMetadata) -> R,
    ) -> Result<R, Error> {
        match self.table.sockets.by_ref().recv(self.h) {
            Ok((data, to)) => Ok(read(data, UdpMetadata(to))),
            Err(e) => Err(e.into()),
        }
    }
}

/// Room for a datagram of `len` octets to `to`, which `fill` fills: sent
/// when `fill` answers `Some`, else given up.
pub(super) fn udp_send_with<UM, S, const R: usize, const MB: usize, T>(
    sockets: &mut UdpCalls<S>,
    iface: &InterfaceOf<R, MB>,
    h: UdpHandle,
    len: usize,
    to: &UdpTo,
    fill: impl FnOnce(&mut [u8]) -> Option<T>,
) -> Result<Option<T>, Error>
where
    UM: UdpMemory,
    S: DerefMut<Target = UdpSockets<UM>>,
{
    let room = sockets.by_ref().send_room(iface, h, len, to)?;
    let filled = fill(room);
    if filled.is_some() {
        sockets.by_ref().send_written(iface, h)?;
    } else {
        sockets.by_ref().give_up_room(h)?;
    }
    Ok(filled)
}

impl<UM, S, const R: usize, const MB: usize> Udp<SocketsOn<UdpCalls<S>, &InterfaceOf<R, MB>>>
where
    UM: UdpMemory,
    S: DerefMut<Target = UdpSockets<UM>>,
{
    /// Queues `data` as one datagram to `to`: an [`Endpoint`], an
    /// `(address, port)` pair or a [`UdpMetadata`].
    ///
    /// # Errors
    ///
    /// `WouldBlock` when the send queue has no room, `TooLarge` for a
    /// datagram the interface does not send whole, or, under
    /// [`DfMode::Do`](crate::socket::udp::DfMode::Do), one the path to `to`
    /// is known not to take whole, `Unaddressable` for an unspecified
    /// remote, for a source the interface does not hold, and, naming none,
    /// while it holds no address of the remote's family (an IPv6 address is
    /// held once its duplicate test ends). What the path takes is judged at
    /// the time of the last poll: a path MTU that has aged out since still
    /// counts until the next one.
    #[inline]
    pub fn send_to(&mut self, data: &[u8], to: impl Into<UdpMetadata>) -> Result<(), Error> {
        let to = to.into();
        self.table
            .sockets
            .by_ref()
            .send_slice(self.table.iface, self.h, data, &to.0)
            .map_err(Error::from)
    }

    /// Lends `fill` the `len` octets of the next datagram to `to`, in place:
    /// `Some` from `fill` queues it, `None` queues nothing. Either way a
    /// place from [`Self::reserve`] is given up, since `fill` may have
    /// written over it.
    ///
    /// # Errors
    ///
    /// As [`Self::send_to`]; nothing is queued then.
    #[inline]
    pub fn send_to_with<T>(
        &mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
        fill: impl FnOnce(&mut [u8]) -> Option<T>,
    ) -> Result<Option<T>, Error> {
        let to = to.into();
        udp_send_with(
            &mut self.table.sockets,
            self.table.iface,
            self.h,
            len,
            &to.0,
            fill,
        )
    }

    /// The `len` octets of the next datagram to `to`, for [`Self::commit`]:
    /// the zero-copy send in two calls. Another send or a successful
    /// reservation gives the place up.
    ///
    /// # Errors
    ///
    /// As [`Self::send_to`]. A failed reservation preserves the earlier
    /// reservation and any bytes written to it.
    #[inline]
    pub fn reserve<'s>(
        &'s mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
    ) -> Result<&'s mut [u8], Error>
    where
        UM: 's,
    {
        let to = to.into();
        match self
            .table
            .sockets
            .by_ref()
            .send_room(self.table.iface, self.h, len, &to.0)
        {
            Ok(room) => Ok(room),
            Err(e) => Err(e.into()),
        }
    }

    /// Queues the datagram [`Self::reserve`] placed.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when none was placed since the last send.
    #[inline]
    pub fn commit(&mut self) -> Result<(), Error> {
        let iface = self.table.iface;
        self.table
            .sockets
            .by_ref()
            .send_written(iface, self.h)
            .map_err(Error::from)
    }
}

/// A listener of a net: from [`Net::listener`](super::Net::listener), the
/// calls that read; from [`Net::listener_mut`](super::Net::listener_mut),
/// these and its settings changed. `L` borrows the listener, `T` the
/// table.
pub struct Listener<L, T> {
    pub(super) handle: L,
    pub(super) table: T,
}

impl<TM: TcpMemory, L: Deref<Target = TcpListener>, T: Deref<Target = TcpSockets<TM>>>
    Listener<L, T>
{
    /// The status of the row it listens on, a copy made now: `state` is
    /// [`State::Listen`](crate::socket::tcp::State::Listen), or
    /// [`State::SynReceived`](crate::socket::tcp::State::SynReceived) while
    /// a handshake is under way; `None` while it waits for a free row.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the row names no live socket of this network.
    #[inline]
    pub fn status(&self) -> Result<Option<TcpStatus>, Error> {
        match self.handle.listening.row {
            Some(h) => Ok(Some(self.table.status(h)?)),
            None => Ok(None),
        }
    }

    /// Whether it has a row listening now: `false` while it waits for a
    /// free row.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the row names no live socket of this network.
    #[inline]
    pub fn is_listening(&self) -> Result<bool, Error> {
        Ok(self
            .status()?
            .is_some_and(|s| matches!(s.state, State::Listen | State::SynReceived)))
    }

    /// The settings every connection it takes starts with.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the row names no live socket of this network.
    #[inline]
    pub fn options(&self) -> Result<TcpOptions, Error> {
        if let Some(h) = self.handle.listening.row {
            let _ = self.table.options(h)?;
        }
        Ok(self.handle.listening.options)
    }
}

impl<TM: TcpMemory, L: DerefMut<Target = TcpListener>, T: DerefMut<Target = TcpSockets<TM>>>
    Listener<L, TcpCalls<T>>
{
    /// Sets the settings every connection it takes starts with, the one it
    /// is taking now (in SYN-RECEIVED) among them. That one keeps the
    /// timestamps its handshake agreed.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the row names no live socket of this network,
    /// `InvalidOption` for a hop limit of zero; nothing changes then.
    #[inline]
    pub fn set_options(&mut self, options: TcpOptions) -> Result<(), Error> {
        match self.handle.listening.row {
            Some(h) => self.table.by_ref().set_options(h, &options)?,
            None if matches!(options.get_hop_limit(), Some(0)) => return Err(Error::InvalidOption),
            None => {}
        }
        self.handle.listening.options = options;
        Ok(())
    }
}
