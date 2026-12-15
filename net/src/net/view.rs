//! One socket of a net, borrowed: [`Tcp`] and [`Udp`]. Each call is the
//! set's own call on the socket's handle; making the view looks nothing up.

use fictionet_interface_datagrams::IcmpMessage;
use fictionet_stack::sockets::{
    TcpHandle, TcpMemory, TcpSockets, UdpHandle, UdpMemory, UdpSockets,
};

use super::Error;
use crate::iface::{address_of, ip_of};
use crate::socket::tcp::{TcpOptions, TcpStatus};
use crate::socket::udp::{UdpOptions, UdpStatus, UdpTo};
use crate::wire::{IpAddress, IpEndpoint};

/// The addresses of a datagram, as smoltcp's.
///
/// The remote end, and the local address it goes from or came to (`None`:
/// the socket's, or the interface's source for the remote). Prints as the
/// remote end with `{}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpMetadata {
    /// The remote address and port.
    pub endpoint: IpEndpoint,
    /// The local address.
    pub local_address: Option<IpAddress>,
}

impl From<IpEndpoint> for UdpMetadata {
    fn from(endpoint: IpEndpoint) -> Self {
        Self {
            endpoint,
            local_address: None,
        }
    }
}

impl<T: Into<IpAddress>> From<(T, u16)> for UdpMetadata {
    fn from((address, port): (T, u16)) -> Self {
        IpEndpoint::new(address.into(), port).into()
    }
}

impl core::fmt::Display for UdpMetadata {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.endpoint, f)
    }
}

impl UdpMetadata {
    /// The stack's form.
    #[inline]
    pub(super) fn to(self) -> UdpTo {
        UdpTo {
            remote: self.endpoint.into(),
            local: self.local_address.map(address_of),
        }
    }

    /// From the stack's form.
    #[inline]
    pub(super) fn of(to: UdpTo) -> Self {
        Self {
            endpoint: to.remote.into(),
            local_address: to.local.map(ip_of),
        }
    }
}

/// A TCP connection of a net, from [`Net::tcp`](super::Net::tcp): the
/// smoltcp socket's calls.
pub struct Tcp<'a, TM: TcpMemory> {
    table: &'a mut TcpSockets<TM>,
    h: TcpHandle,
}

impl<'a, TM: TcpMemory> Tcp<'a, TM> {
    /// The socket `h` of `table`.
    #[inline]
    pub(super) const fn new(table: &'a mut TcpSockets<TM>, h: TcpHandle) -> Self {
        Self { table, h }
    }

    /// The connection's status, a copy made now. `may_send` is true once
    /// the handshake is done, as smoltcp's; `state` is
    /// [`State::Closed`](crate::socket::tcp::State::Closed) after a
    /// refused or reset connection.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn status(&self) -> Result<TcpStatus, Error> {
        Ok(self.table.status(self.h)?)
    }

    /// The connection's settings.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn options(&self) -> Result<TcpOptions, Error> {
        Ok(self.table.options(self.h)?)
    }

    /// Sets the connection's settings.
    ///
    /// # Errors
    ///
    /// `InvalidHandle`, or `InvalidOption` for a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: &TcpOptions) -> Result<(), Error> {
        Ok(self.table.set_options(self.h, options)?)
    }

    /// Closes this end and keeps reading (CLOSE, smoltcp's `close`): the
    /// FIN goes after the queued data at a later poll. The handle stays
    /// valid; `Net::close` gives it up.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn shutdown(&mut self) -> Result<(), Error> {
        Ok(self.table.close(self.h)?)
    }

    /// The last soft ICMP error reported for the connection, taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn take_icmp_error(&mut self) -> Result<Option<IcmpMessage>, Error> {
        Ok(self.table.take_icmp_error(self.h)?)
    }

    /// The octets the connection abandoned since this was last asked,
    /// taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn take_abandoned(&mut self) -> Result<u64, Error> {
        Ok(self.table.take_abandoned(self.h)?)
    }

    /// Queues as much of `data` as the send buffer has room for: how much,
    /// short or zero when it is full.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection sends no more.
    #[inline]
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, Error> {
        Ok(self.table.send_slice(self.h, data)?)
    }

    /// Copies ready octets into `out` and takes them: how many, `Ok(0)` on
    /// an open connection with none ready.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and every octet was read,
    /// `InvalidState` with no connection open to receive.
    #[inline]
    pub fn recv_slice(&mut self, out: &mut [u8]) -> Result<usize, Error> {
        Ok(self.table.recv_slice(self.h, out)?)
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
    pub fn send<R>(&mut self, fill: impl FnOnce(&mut [u8]) -> (usize, R)) -> Result<R, Error> {
        let room = self.table.send_room(self.h)?;
        let (n, r) = fill(room);
        match self.table.send_written(self.h, n) {
            Ok(()) => Ok(r),
            Err(e) => {
                // Gives the room up: nothing of it is sent.
                let _ = self.table.send_written(self.h, 0);
                Err(e.into())
            }
        }
    }

    /// Lends `read` the first run of ready octets, in place: it gives how
    /// many it took, with its own result (smoltcp's `recv`); the rest stay.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none is ready, `Finished` once the peer closed and
    /// every octet was read, `InvalidCount` for a count past the run;
    /// nothing is taken then.
    #[inline]
    pub fn recv<R>(&mut self, read: impl FnOnce(&[u8]) -> (usize, R)) -> Result<R, Error> {
        let ready = self.table.readable(self.h)?;
        let (n, r) = read(ready);
        self.table.consume(self.h, n)?;
        Ok(r)
    }

    /// The first run of ready octets, `max` at most, left in the buffer;
    /// empty when none is ready.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_slice`].
    #[inline]
    pub fn peek(&self, max: usize) -> Result<&[u8], Error> {
        Ok(self.table.peek(self.h, max)?)
    }

    /// Copies ready octets into `out`, leaving them: how many, zero when
    /// none is ready.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_slice`].
    #[inline]
    pub fn peek_slice(&self, out: &mut [u8]) -> Result<usize, Error> {
        Ok(self.table.peek_slice(self.h, out)?)
    }

    /// The first run of the send buffer's free room, for
    /// [`Self::send_written`]: the zero-copy send in two calls.
    ///
    /// # Errors
    ///
    /// As [`Self::send`].
    #[inline]
    pub fn send_room(&mut self) -> Result<&mut [u8], Error> {
        Ok(self.table.send_room(self.h)?)
    }

    /// Sends the first `n` octets of the room [`Self::send_room`] gave;
    /// zero gives the room up.
    ///
    /// # Errors
    ///
    /// `InvalidCount` past the room or with no room given since the last
    /// poll.
    #[inline]
    pub fn send_written(&mut self, n: usize) -> Result<(), Error> {
        Ok(self.table.send_written(self.h, n)?)
    }

    /// The first run of ready octets, for [`Self::consume`]: the zero-copy
    /// receive in two calls.
    ///
    /// # Errors
    ///
    /// As [`Self::recv`].
    #[inline]
    pub fn readable(&self) -> Result<&[u8], Error> {
        Ok(self.table.readable(self.h)?)
    }

    /// Takes the first `n` ready octets: after [`Self::peek`] or
    /// [`Self::readable`].
    ///
    /// # Errors
    ///
    /// `InvalidCount` when the first run holds fewer than `n`.
    #[inline]
    pub fn consume(&mut self, n: usize) -> Result<(), Error> {
        Ok(self.table.consume(self.h, n)?)
    }
}

/// A UDP socket of a net, from [`Net::udp`](super::Net::udp): the smoltcp
/// socket's calls.
pub struct Udp<'a, UM: UdpMemory> {
    table: &'a mut UdpSockets<UM>,
    h: UdpHandle,
}

impl<'a, UM: UdpMemory> Udp<'a, UM> {
    /// The socket `h` of `table`.
    #[inline]
    pub(super) const fn new(table: &'a mut UdpSockets<UM>, h: UdpHandle) -> Self {
        Self { table, h }
    }

    /// The socket's status, a copy made now.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn status(&self) -> Result<UdpStatus, Error> {
        Ok(self.table.status(self.h)?)
    }

    /// The socket's settings.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn options(&self) -> Result<UdpOptions, Error> {
        Ok(self.table.options(self.h)?)
    }

    /// Sets the socket's settings, for the datagrams it queues from now on.
    ///
    /// # Errors
    ///
    /// `InvalidHandle`, or `InvalidOption` for a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: &UdpOptions) -> Result<(), Error> {
        Ok(self.table.set_options(self.h, options)?)
    }

    /// The last ICMP error reported for the socket, taken.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle.
    #[inline]
    pub fn take_icmp_error(&mut self) -> Result<Option<IcmpMessage>, Error> {
        Ok(self.table.take_icmp_error(self.h)?)
    }

    /// Queues `data` as one datagram to `to`: an [`IpEndpoint`], an
    /// `(address, port)` pair or a [`UdpMetadata`].
    ///
    /// # Errors
    ///
    /// `WouldBlock` when the send queue has no room, `TooLarge` for a
    /// datagram the interface does not send whole, `Unaddressable` for an
    /// unspecified remote.
    #[inline]
    pub fn send_slice(&mut self, data: &[u8], to: impl Into<UdpMetadata>) -> Result<(), Error> {
        Ok(self.table.send_slice(self.h, data, &to.into().to())?)
    }

    /// Lends `fill` the `len` octets of the next datagram to `to`, in place:
    /// `Some` from `fill` queues it, `None` queues nothing.
    ///
    /// # Errors
    ///
    /// As [`Self::send_slice`]; nothing is queued then.
    #[inline]
    pub fn send_with<R>(
        &mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
        fill: impl FnOnce(&mut [u8]) -> Option<R>,
    ) -> Result<Option<R>, Error> {
        let room = self.table.send_room(self.h, len, &to.into().to())?;
        match fill(room) {
            Some(r) => {
                self.table.send_written(self.h)?;
                Ok(Some(r))
            }
            None => Ok(None),
        }
    }

    /// Takes the oldest datagram: its octets, in place, and its addresses.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[inline]
    pub fn recv(&mut self) -> Result<(&[u8], UdpMetadata), Error> {
        let (data, to) = self.table.recv(self.h)?;
        Ok((data, UdpMetadata::of(to)))
    }

    /// Copies the oldest datagram into `out` and takes it: its length and
    /// addresses.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied and the datagram is taken.
    #[inline]
    pub fn recv_slice(&mut self, out: &mut [u8]) -> Result<(usize, UdpMetadata), Error> {
        let (n, to) = self.table.recv_slice(self.h, out)?;
        Ok((n, UdpMetadata::of(to)))
    }

    /// The oldest datagram, left in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    #[inline]
    pub fn peek(&self) -> Result<(&[u8], UdpMetadata), Error> {
        let (data, to) = self.table.peek(self.h)?;
        Ok((data, UdpMetadata::of(to)))
    }

    /// Copies the oldest datagram into `out`, leaving it in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied.
    #[inline]
    pub fn peek_slice(&self, out: &mut [u8]) -> Result<(usize, UdpMetadata), Error> {
        let (n, to) = self.table.peek_slice(self.h, out)?;
        Ok((n, UdpMetadata::of(to)))
    }

    /// The `len` octets of the next datagram to `to`, for
    /// [`Self::send_written`]: the zero-copy send in two calls. Another
    /// send gives the place up.
    ///
    /// # Errors
    ///
    /// As [`Self::send_slice`].
    #[inline]
    pub fn send_room(
        &mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
    ) -> Result<&mut [u8], Error> {
        Ok(self.table.send_room(self.h, len, &to.into().to())?)
    }

    /// Queues the datagram [`Self::send_room`] placed.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when none was placed since the last send.
    #[inline]
    pub fn send_written(&mut self) -> Result<(), Error> {
        Ok(self.table.send_written(self.h)?)
    }
}
