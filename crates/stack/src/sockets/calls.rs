//! The socket tables of a set, to change through their calls alone: no
//! `&mut` to a table leaves the set, so a program cannot put another in its
//! place. Every table reads through [`Deref`].

use core::ops::{Deref, DerefMut};
use fictionet_core::Endpoint;
use fictionet_layer_ip::Memory as IpMemory;

use fictionet_interface_datagrams::IcmpMessage;

use crate::LinkMemory;
use crate::iface::InterfaceOf;

use super::{
    CloseError, ConnectError, InvalidHandle, ListenEndpoint, ListenError, Listening, OptionsError,
    RecvError, SendError, TcpHandle, TcpMemory, TcpOptions, TcpSockets, UdpError, UdpHandle,
    UdpMemory, UdpOptions, UdpOptionsError, UdpRecvError, UdpSendError, UdpSockets, UdpTo,
};

/// The TCP table of a set, to change: from [`SocketSet::tcp_mut`](super::SocketSet::tcp_mut).
///
/// Each call takes the view; one that is kept lends itself with [`Self::by_ref`].
///
/// ```
/// use fictionet_stack::sockets::{SocketSet, TcpHandle, TcpMemory, UdpMemory};
///
/// fn serve<TM: TcpMemory, UM: UdpMemory>(
///     set: &mut SocketSet<TM, UM>,
///     web: TcpHandle,
///     old: TcpHandle,
/// ) {
///     let _ = set.tcp_mut().listen(web, 80.into());
///
///     let mut tcp = set.tcp_mut();
///     let _ = tcp.by_ref().close(old);
///     let _ = tcp.by_ref().take_abandoned(old);
///     let _ = tcp.status(old);
/// }
/// ```
///
/// What it holds is a type parameter, since Aeneas returns no borrow through
/// a field that is itself a `&mut`.
pub struct TcpCalls<T>(pub(super) T);

impl<T: Deref> Deref for TcpCalls<T> {
    type Target = T::Target;

    #[inline]
    fn deref(&self) -> &T::Target {
        &self.0
    }
}

impl<TM: TcpMemory, T: DerefMut<Target = TcpSockets<TM>>> TcpCalls<T> {
    /// A view of the same table, for one call.
    #[inline]
    pub fn by_ref(&mut self) -> TcpCalls<&mut TcpSockets<TM>> {
        TcpCalls(&mut self.0)
    }
}

impl<'a, TM: TcpMemory> TcpCalls<&'a mut TcpSockets<TM>> {
    /// Sets the socket's settings: each changed one is given to its
    /// connection now, and every one to each later connection.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket, `InvalidOption` for a
    /// hop limit of zero; nothing changes then.
    #[inline]
    pub fn set_options(self, h: TcpHandle, options: &TcpOptions) -> Result<(), OptionsError> {
        self.0.set_options(h, options)
    }

    /// Sets the settings of a listener: those of every row it holds, and of each
    /// one it takes later.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the listener was closed, `InvalidOption` for a hop
    /// limit of zero; nothing changes then.
    pub fn set_listener_options(
        self,
        listener: &mut Listening,
        options: &TcpOptions,
    ) -> Result<(), OptionsError> {
        self.0.set_listener_options(listener, options)
    }

    /// Listens on `local` (a passive OPEN). Several sockets may listen on
    /// one port; a SYN goes to the lowest row. The connection a SYN opens
    /// is this socket's, on this handle: listen on another socket for the
    /// next client.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when the socket has a
    /// connection.
    #[inline]
    pub fn listen(self, h: TcpHandle, local: ListenEndpoint) -> Result<(), ListenError> {
        self.0.listen(h, local)
    }

    /// Connects to `remote` from `local` (an active OPEN); the SYN goes at
    /// the next poll. A local port of zero takes an ephemeral port, the
    /// next one when a connection of the set holds the same four ends; a
    /// local address of none, the source `interface` chooses for the remote
    /// ([`InterfaceOf::source_for`]).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the socket has a connection or no row is free
    /// for the OPEN; `Unaddressable` for an unspecified remote address or
    /// port, a broadcast or multicast remote, an unspecified local address,
    /// a remote no local address reaches, one off the link that no route
    /// leads to, or an IPv6 remote on a link whose MTU is under 1280 (RFC
    /// 8200 section 5).
    #[inline]
    pub fn connect<LM: LinkMemory, IM: IpMemory>(
        self,
        h: TcpHandle,
        interface: &mut InterfaceOf<LM, IM>,
        remote: Endpoint,
        local: ListenEndpoint,
    ) -> Result<(), ConnectError> {
        self.0.connect(h, interface, remote, local)
    }

    /// Closes this end (CLOSE): the FIN goes after the data.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket; `InvalidState` when no
    /// connection is left.
    #[inline]
    pub fn close(self, h: TcpHandle) -> Result<(), CloseError> {
        self.0.close(h)
    }

    /// Aborts the connection (ABORT): the socket is CLOSED at once, and
    /// the reset RFC 9293 section 3.10.5 sends goes at the next poll.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn abort(self, h: TcpHandle) -> Result<(), InvalidHandle> {
        self.0.abort(h)
    }

    /// The last soft ICMP error reported for the connection, taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn take_icmp_error(self, h: TcpHandle) -> Result<Option<IcmpMessage>, InvalidHandle> {
        self.0.take_icmp_error(h)
    }

    /// The octets the connection abandoned since this was last asked,
    /// taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn take_abandoned(self, h: TcpHandle) -> Result<u64, InvalidHandle> {
        self.0.take_abandoned(h)
    }

    /// The first run of the send buffer's free room, to write the octets
    /// to send at its start; [`Self::send_written`] then says how many.
    /// Writing in the room changes nothing TCP holds. Another run may
    /// follow it, given after the octets of this one are said written.
    /// Before the handshake is done (SYN-SENT and SYN-RECEIVED) the octets
    /// are queued and go after it (RFC 9293 section 3.10.2).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data, `WouldBlock` when
    /// the buffer is full.
    #[inline]
    pub fn send_room(self, h: TcpHandle) -> Result<&'a mut [u8], SendError>
    where
        TM: 'a,
    {
        self.0.send_room(h)
    }

    /// SEND of the first `n` octets of the room [`Self::send_room`] last
    /// gave, which the caller wrote. Zero gives the room up.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when `n` is more than that room held, or no room was
    /// given since the last poll, CLOSE, ABORT or OPEN of the socket;
    /// `InvalidState` when the connection takes no data now.
    #[inline]
    pub fn send_written(self, h: TcpHandle, n: usize) -> Result<(), SendError> {
        self.0.send_written(h, n)
    }

    /// RECEIVE of the first `n` ready octets: any of the current readable
    /// run, and past its end those [`Self::peek_slice`] showed.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when `n` is past both, `InvalidState` with no
    /// connection.
    #[inline]
    pub fn consume(self, h: TcpHandle, n: usize) -> Result<(), RecvError> {
        self.0.consume(h, n)
    }

    /// Writes as much of `data` as fits the send buffer (SEND); how much.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when the buffer is full, `InvalidState` when the
    /// connection takes no data.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn send_slice(self, h: TcpHandle, data: &[u8]) -> Result<usize, SendError> {
        self.0.send_slice(h, data)
    }

    /// Copies ready octets into `out` and takes them (RECEIVE); how many.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none is ready, also in SYN-SENT and SYN-RECEIVED
    /// (RFC 9293 section 3.10.3), where a listener's row may be too.
    /// Once every octet was read, the end, each time: `Finished` when the
    /// peer closed its side, else `Reset`, `Refused` or `TimedOut` as the
    /// connection ended. `InvalidState` with no connection: in LISTEN, or
    /// after the socket's own abort.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_slice(self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        self.0.recv_slice(h, out)
    }

    /// Copies ready octets into `out`, leaving them in the buffer; how
    /// many. [`Self::consume`] takes as many.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_slice`].
    #[inline]
    pub fn peek_slice(self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        self.0.peek_slice(h, out)
    }
}

/// The UDP table of a set, to change: from [`SocketSet::udp_mut`](super::SocketSet::udp_mut).
/// Its calls take the view, as those of [`TcpCalls`] do.
///
/// What it holds is a type parameter, since Aeneas returns no borrow through
/// a field that is itself a `&mut`.
pub struct UdpCalls<T>(pub(super) T);

impl<T: Deref> Deref for UdpCalls<T> {
    type Target = T::Target;

    #[inline]
    fn deref(&self) -> &T::Target {
        &self.0
    }
}

impl<UM: UdpMemory, T: DerefMut<Target = UdpSockets<UM>>> UdpCalls<T> {
    /// A view of the same table, for one call.
    #[inline]
    pub fn by_ref(&mut self) -> UdpCalls<&mut UdpSockets<UM>> {
        UdpCalls(&mut self.0)
    }
}

impl<'a, UM: UdpMemory> UdpCalls<&'a mut UdpSockets<UM>> {
    /// Sets the socket's settings, for the datagrams it queues from now on.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket, `InvalidOption` for a
    /// hop limit of zero; nothing changes then.
    #[inline]
    pub fn set_options(self, h: UdpHandle, options: &UdpOptions) -> Result<(), UdpOptionsError> {
        self.0.set_options(h, *options)
    }

    /// Closes the socket: its handle names nothing from now on, its port is
    /// free, and the datagrams it received are gone. Nothing is sent here:
    /// the datagrams queued to send go at the following polls, and the row
    /// is free again once each has gone or been refused, at once when there
    /// are none. An error about one of them after the close is dropped.
    /// [`SocketSet::remove_udp`](super::SocketSet::remove_udp) is this call.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn close(self, h: UdpHandle) -> Result<(), InvalidHandle> {
        self.0.close(h)
    }

    /// The socket's last error, taken: an ICMP error about a datagram it
    /// sent, or IP's refusal of one it queued.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn take_error(self, h: UdpHandle) -> Result<Option<UdpError>, InvalidHandle> {
        self.0.take_error(h)
    }

    /// Queues `data` as one datagram to `to`, which `interface` is to send.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unbound socket, an unspecified remote, or an
    /// IPv6 remote on a link whose MTU is under 1280 (RFC 8200 section 5),
    /// `TooLarge` for a datagram the interface does not send whole, or,
    /// under `Do`, one the path to `to` is known not to take whole, or for one
    /// longer than the send queue, `WouldBlock` when that has no room for it now.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn send_slice<LM: LinkMemory, IM: IpMemory>(
        self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
        data: &[u8],
        to: &UdpTo,
    ) -> Result<(), UdpSendError> {
        self.0.send_slice(interface, h, data, to)
    }

    /// The `len` octets of the send queue the next datagram to `to` is to
    /// fill. Nothing is queued until [`Self::send_written`] says the
    /// datagram is written; another send, a place given anew,
    /// [`Self::give_up_room`] or a close of the socket before then gives
    /// the place up. The datagram goes with the IP options the socket has
    /// now.
    ///
    /// # Errors
    ///
    /// As [`Self::send_slice`]. An earlier place not yet said written stays,
    /// with what was written there.
    #[inline]
    pub fn send_room<LM: LinkMemory, IM: IpMemory>(
        self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
        len: usize,
        to: &UdpTo,
    ) -> Result<&'a mut [u8], UdpSendError>
    where
        UM: 'a,
    {
        self.0.send_room(interface, h, len, to)
    }

    /// Queues the datagram [`Self::send_room`] last placed, which the
    /// caller wrote, as [`Self::send_slice`] queues it now: the host's
    /// addresses, the path's MTU, the socket's mode or its bootstrap
    /// permission may have changed since the place was given.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when no datagram was placed since the last send or
    /// close of the socket, or the queue moved the place since; else as
    /// [`Self::send_slice`]. The place is given up on any error.
    #[inline]
    pub fn send_written<LM: LinkMemory, IM: IpMemory>(
        self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
    ) -> Result<(), UdpSendError> {
        self.0.send_written(interface, h)
    }

    /// Gives up the place [`Self::send_room`] last gave: no
    /// [`Self::send_written`] queues it. A socket without one answers the
    /// same. What is queued already, and every other socket, stays.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    #[inline]
    pub fn give_up_room(self, h: UdpHandle) -> Result<(), InvalidHandle> {
        self.0.give_up_room(h)
    }

    /// Takes the oldest datagram: its octets, which no poll can change
    /// while they are borrowed, and its addresses.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv(self, h: UdpHandle) -> Result<(&'a [u8], UdpTo), UdpRecvError>
    where
        UM: 'a,
    {
        self.0.recv(h)
    }

    /// Copies the oldest datagram into `out` and takes it.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied and the datagram stays the oldest, until it
    /// is read into a buffer that holds it ([`peek`](UdpSockets::peek) gives its length)
    /// or taken by [`Self::recv`]. Linux's `recv` cuts it short instead and
    /// loses the rest.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_slice(self, h: UdpHandle, out: &mut [u8]) -> Result<(usize, UdpTo), UdpRecvError> {
        self.0.recv_slice(h, out)
    }
}
