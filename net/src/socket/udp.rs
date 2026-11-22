//! A UDP socket, as smoltcp's `socket::udp::Socket` is used: made on two
//! packet buffers, bound to a port, then `send_slice` and `recv`.
//!
//! The socket is a port of its set's stack's UDP (`fictionet_engine_udp`),
//! reached through the socket layer: `bind` is UDP's bind, a send UDP's
//! send, `close` UDP's close, and a read UDP's receive request
//! (`ToUdp::Receive`). UDP holds the port's datagrams in the packets they
//! came in; a read takes the oldest, and its octets are copied once, into
//! the reader's slice. A datagram sent goes to UDP at once in a packet
//! of the pool; one sent before the socket's port is bound, or while UDP
//! has no room for it, waits in the send buffer for the next poll.
//!
//! What differs from smoltcp: binding port 0 is refused, as smoltcp
//! refuses it; a `bind` before the set is first polled is carried out at
//! that poll; the receive buffer is not written: UDP holds the port's
//! datagrams in their packets, up to 65536 octets for each port. Asking
//! `can_recv` takes the oldest datagram from UDP into the socket, where
//! the next read finds it.

use fictionet_core::pool::Id;
use fictionet_engine_sockets::{sockets, udp as ports};

use crate::iface::{Link, SocketHandle};
use crate::phy::PacketMeta;
use crate::pool::Packet;
use crate::stack::{Answer, Command, Net};
use crate::storage::ManagedSlice;
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

/// Where a datagram came from or goes, and from which local address.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UdpMetadata {
    /// The remote endpoint.
    pub endpoint: IpEndpoint,
    /// The local address it came to, or goes from.
    pub local_address: Option<IpAddress>,
    /// Facts about the packet.
    pub meta: PacketMeta,
}

impl<T: Into<IpEndpoint>> From<T> for UdpMetadata {
    fn from(endpoint: T) -> Self {
        Self {
            endpoint: endpoint.into(),
            local_address: None,
            meta: PacketMeta::default(),
        }
    }
}

impl core::fmt::Display for UdpMetadata {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.endpoint.fmt(f)
    }
}

/// One packet's place in a packet buffer.
#[derive(Debug, Clone, Copy)]
pub struct PacketMetadata {
    size: usize,
    /// `None` for padding at the end of the payload ring.
    header: Option<UdpMetadata>,
}

impl PacketMetadata {
    /// An empty place.
    pub const EMPTY: Self = Self {
        size: 0,
        header: None,
    };
}

/// A ring of packets: metadata places and one payload ring, each packet's
/// octets contiguous, on the caller's storage.
#[derive(Debug)]
pub struct PacketBuffer<'a> {
    metadata: ManagedSlice<'a, PacketMetadata>,
    payload: ManagedSlice<'a, u8>,
    meta_read: usize,
    meta_len: usize,
    payload_read: usize,
    payload_len: usize,
}

/// The buffer is full.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Full;

impl<'a> PacketBuffer<'a> {
    /// A buffer over the caller's metadata places and payload octets.
    pub fn new<MS, PS>(metadata_storage: MS, payload_storage: PS) -> Self
    where
        MS: Into<ManagedSlice<'a, PacketMetadata>>,
        PS: Into<ManagedSlice<'a, u8>>,
    {
        Self {
            metadata: metadata_storage.into(),
            payload: payload_storage.into(),
            meta_read: 0,
            meta_len: 0,
            payload_read: 0,
            payload_len: 0,
        }
    }

    /// Whether no packet waits.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.meta_len == 0
    }

    /// Whether no packet place is free.
    #[must_use]
    pub fn is_full(&self) -> bool {
        self.meta_len == self.metadata.len()
    }

    /// The packet places.
    #[must_use]
    pub fn packet_capacity(&self) -> usize {
        self.metadata.len()
    }

    /// The payload octets.
    #[must_use]
    pub fn payload_capacity(&self) -> usize {
        self.payload.len()
    }

    fn push_meta(&mut self, meta: PacketMetadata) {
        let at = (self.meta_read + self.meta_len) % self.metadata.len();
        self.metadata[at] = meta;
        self.meta_len += 1;
    }

    /// A place for a packet of `size` octets with `header`, its octets to
    /// fill.
    fn enqueue(&mut self, size: usize, header: UdpMetadata) -> Result<&mut [u8], Full> {
        let cap = self.payload.len();
        if self.metadata.is_empty() || self.is_full() || size > cap {
            return Err(Full);
        }
        let write = (self.payload_read + self.payload_len) % cap.max(1);
        let free = cap - self.payload_len;
        let to_end = cap - write;
        let at = if size <= to_end {
            if size > free {
                return Err(Full);
            }
            write
        } else {
            // Pad to the end of the ring, then start at its beginning.
            if to_end + size > free || self.meta_len + 2 > self.metadata.len() {
                return Err(Full);
            }
            self.push_meta(PacketMetadata {
                size: to_end,
                header: None,
            });
            self.payload_len += to_end;
            0
        };
        self.push_meta(PacketMetadata {
            size,
            header: Some(header),
        });
        self.payload_len += size;
        Ok(&mut self.payload[at..at + size])
    }

    /// Drops padding at the front.
    fn skip_padding(&mut self) {
        while self.meta_len > 0 {
            let meta = self.metadata[self.meta_read];
            if meta.header.is_some() {
                break;
            }
            self.advance(meta.size);
        }
    }

    fn advance(&mut self, size: usize) {
        self.meta_read = (self.meta_read + 1) % self.metadata.len();
        self.meta_len -= 1;
        self.payload_read = (self.payload_read + size) % self.payload.len().max(1);
        self.payload_len -= size;
        if self.payload_len == 0 {
            self.payload_read = 0;
        }
    }

    /// The oldest packet, left in place.
    fn peek(&mut self) -> Option<(UdpMetadata, &[u8])> {
        self.skip_padding();
        if self.meta_len == 0 {
            return None;
        }
        let meta = self.metadata[self.meta_read];
        let header = meta.header?;
        let at = self.payload_read;
        Some((header, &self.payload[at..at + meta.size]))
    }

    /// Drops the oldest packet.
    fn pop(&mut self) {
        self.skip_padding();
        if self.meta_len > 0 {
            let size = self.metadata[self.meta_read].size;
            self.advance(size);
        }
    }
}

/// Why `bind` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindError {
    /// The socket is bound.
    InvalidState,
    /// The port is zero, or the engine refused the endpoint.
    Unaddressable,
}

/// Why a send failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The socket is unbound, or the remote is unspecified.
    Unaddressable,
    /// The send buffer has no room.
    BufferFull,
}

/// Why a receive failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// No datagram waits.
    Exhausted,
    /// The datagram was longer than the buffer given.
    Truncated,
}

impl core::fmt::Display for BindError {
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
impl std::error::Error for BindError {}
impl std::error::Error for SendError {}
impl std::error::Error for RecvError {}

/// A UDP socket.
pub struct Socket<'a> {
    /// The set's stack and the socket's handle in the set, once added.
    link: Option<(Link<'a>, SocketHandle)>,
    /// UDP's handle of the socket's port, once bound.
    port: Option<Id>,
    /// A bind waits for the stack.
    binding: bool,
    endpoint: IpListenEndpoint,
    rx: PacketBuffer<'a>,
    tx: PacketBuffer<'a>,
    hop_limit: Option<u8>,
    /// The datagram last read, which `recv` shows.
    current: Option<(Packet, UdpMetadata)>,
    /// The oldest datagram, taken from UDP and not yet read.
    ahead: core::cell::RefCell<Option<(Packet, UdpMetadata)>>,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("endpoint", &self.endpoint)
            .field("port", &self.port)
            .finish_non_exhaustive()
    }
}

impl<'a> Socket<'a> {
    /// A closed socket on its receive and send buffers.
    #[must_use]
    pub const fn new(rx_buffer: PacketBuffer<'a>, tx_buffer: PacketBuffer<'a>) -> Self {
        Self {
            link: None,
            port: None,
            binding: false,
            endpoint: IpListenEndpoint {
                addr: None,
                port: 0,
            },
            rx: rx_buffer,
            tx: tx_buffer,
            hop_limit: None,
            current: None,
            ahead: core::cell::RefCell::new(None),
        }
    }

    /// Joins the socket to its set's stack, as the set's `handle`.
    pub(crate) fn attach(&mut self, link: Link<'a>, handle: SocketHandle) {
        if self.binding || !self.tx.is_empty() {
            link.borrow_mut().pending.push(handle);
        }
        self.link = Some((link, handle));
    }

    /// Closes the socket's port and leaves the stack.
    pub(crate) fn detach(&mut self) {
        self.close();
        self.link = None;
    }

    /// Carries out the bind and the sends that waited for the stack.
    /// Whether some still wait.
    pub(crate) fn start(&mut self, net: &mut Net<'a>) -> bool {
        if self.binding {
            let _ = self.bind_now(net);
        }
        self.flush(net);
        self.port.is_some() && !self.tx.is_empty()
    }

    /// `f` of the stack, once the set has one.
    fn with_net<R>(&mut self, f: impl FnOnce(&mut Self, &mut Net<'a>) -> R) -> Option<R> {
        let (link, _) = self.link.as_ref()?;
        let link = link.clone();
        let mut shared = link.borrow_mut();
        let net = shared.net.as_mut()?;
        Some(f(self, net))
    }

    /// The next poll carries out what waits.
    fn wait_for_poll(&self) {
        if let Some((link, handle)) = &self.link {
            let mut shared = link.borrow_mut();
            if !shared.pending.contains(handle) {
                shared.pending.push(*handle);
            }
        }
    }

    /// UDP's bind of the socket's endpoint, the held datagrams bounded by
    /// the receive buffer.
    fn bind_now(&mut self, net: &mut Net<'a>) -> Result<(), BindError> {
        self.binding = false;
        let request = ports::BindRequest {
            address: self.endpoint.addr.map(IpAddress::to_engine),
            port: self.endpoint.port,
            remote: None,
        };
        let _ = net.call(sockets::Command::Udp(ports::ToUdp::Bind(request)));
        if let Some(Answer::UdpBound(Some(port))) = net.answer() {
            self.port = Some(port);
            return Ok(());
        }
        self.endpoint = IpListenEndpoint::default();
        Err(BindError::Unaddressable)
    }

    /// Binds the socket to `endpoint`.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero or an endpoint UDP refuses,
    /// `InvalidState` when bound.
    pub fn bind<T: Into<IpListenEndpoint>>(&mut self, endpoint: T) -> Result<(), BindError> {
        let endpoint = endpoint.into();
        if endpoint.port == 0 {
            return Err(BindError::Unaddressable);
        }
        if self.is_open() {
            return Err(BindError::InvalidState);
        }
        self.endpoint = endpoint;
        self.binding = true;
        if let Some(result) = self.with_net(Self::bind_now) {
            return result;
        }
        self.wait_for_poll();
        Ok(())
    }

    /// Unbinds the socket and drops what it holds.
    pub fn close(&mut self) {
        self.binding = false;
        if let Some(port) = self.port.take() {
            let _ = self.with_net(|_, net| {
                let _ = net.call(sockets::Command::Udp(ports::ToUdp::Close(port)));
            });
        }
        self.endpoint = IpListenEndpoint::default();
        self.current = None;
        *self.ahead.borrow_mut() = None;
        while !self.tx.is_empty() {
            self.tx.pop();
        }
    }

    /// What the socket is bound to.
    #[must_use]
    pub const fn endpoint(&self) -> IpListenEndpoint {
        self.endpoint
    }

    /// Whether it is bound.
    #[must_use]
    pub const fn is_open(&self) -> bool {
        self.port.is_some() || self.binding
    }

    /// Whether a datagram can be queued to send.
    #[must_use]
    pub fn can_send(&self) -> bool {
        !self.tx.is_full()
    }

    /// Whether a datagram waits to be read.
    #[must_use]
    pub fn can_recv(&self) -> bool {
        self.receive_ahead()
    }

    /// The hop limit for datagrams sent, or the interface's default.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Sets the hop limit.
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        self.hop_limit = hop_limit;
    }

    /// The packet places of the receive buffer.
    #[must_use]
    pub fn packet_recv_capacity(&self) -> usize {
        self.rx.packet_capacity()
    }

    /// The packet places of the send buffer.
    #[must_use]
    pub fn packet_send_capacity(&self) -> usize {
        self.tx.packet_capacity()
    }

    /// The payload octets of the receive buffer.
    #[must_use]
    pub fn payload_recv_capacity(&self) -> usize {
        self.rx.payload_capacity()
    }

    /// The payload octets of the send buffer.
    #[must_use]
    pub fn payload_send_capacity(&self) -> usize {
        self.tx.payload_capacity()
    }

    /// Checks that a datagram can be sent to `meta`.
    const fn check_send(&self, meta: &UdpMetadata) -> Result<(), SendError> {
        if !self.is_open() || meta.endpoint.port == 0 || meta.endpoint.addr.is_unspecified() {
            return Err(SendError::Unaddressable);
        }
        Ok(())
    }

    /// A place in the send buffer for a datagram of `size` octets to `meta`,
    /// sent at the next poll.
    ///
    /// # Errors
    ///
    /// `Unaddressable` when unbound or the remote is unspecified;
    /// `BufferFull` when there is no room.
    pub fn send(
        &mut self,
        size: usize,
        meta: impl Into<UdpMetadata>,
    ) -> Result<&mut [u8], SendError> {
        let meta = meta.into();
        self.check_send(&meta)?;
        self.wait_for_poll();
        self.tx
            .enqueue(size, meta)
            .map_err(|_| SendError::BufferFull)
    }

    /// Sends a copy of `data` to `meta`: at once, in a packet of the pool,
    /// when UDP takes it now; else from the send buffer at the next poll.
    ///
    /// # Errors
    ///
    /// As `send`.
    pub fn send_slice(
        &mut self,
        data: &[u8],
        meta: impl Into<UdpMetadata>,
    ) -> Result<(), SendError> {
        let meta = meta.into();
        self.check_send(&meta)?;
        if self.tx.is_empty() && self.port.is_some() {
            let sent = self.with_net(|socket, net| {
                let Some(command) =
                    send_of(socket.endpoint.port, socket.hop_limit, net, data, &meta)
                else {
                    return false;
                };
                net.call(command)
            });
            if sent == Some(true) {
                return Ok(());
            }
        }
        self.send(data.len(), meta)?.copy_from_slice(data);
        Ok(())
    }

    /// Sends what waits in the send buffer while UDP takes it.
    fn flush(&mut self, net: &mut Net<'a>) {
        if self.port.is_none() {
            return;
        }
        while let Some((meta, octets)) = self.tx.peek() {
            let Some(command) = send_of(self.endpoint.port, self.hop_limit, net, octets, &meta)
            else {
                return;
            };
            if !net.call(command) {
                return;
            }
            self.tx.pop();
        }
    }

    /// Whether the oldest datagram is in the socket: taken from UDP with a
    /// receive request when it is not already.
    fn receive_ahead(&self) -> bool {
        if self.ahead.borrow().is_some() {
            return true;
        }
        let (Some(port), Some((link, _))) = (self.port, &self.link) else {
            return false;
        };
        let mut shared = link.borrow_mut();
        let Some(net) = shared.net.as_mut() else {
            return false;
        };
        let _ = net.call(sockets::Command::Udp(ports::ToUdp::Receive(port)));
        if let Some(Answer::UdpReceived(Some(datagram))) = net.answer() {
            *self.ahead.borrow_mut() = Some(datagram);
            return true;
        }
        false
    }

    /// Takes the oldest datagram into `current`, read.
    fn take(&mut self) -> bool {
        self.receive_ahead();
        self.current = self.ahead.get_mut().take();
        self.current.is_some()
    }

    /// The oldest datagram and where it came from; it is read.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    pub fn recv(&mut self) -> Result<(&[u8], UdpMetadata), RecvError> {
        if !self.take() {
            return Err(RecvError::Exhausted);
        }
        match &self.current {
            Some((data, meta)) => Ok((data.as_ref(), *meta)),
            None => Err(RecvError::Exhausted),
        }
    }

    /// Copies the oldest datagram into `data`; it is read.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits, `Truncated` when `data` is shorter.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<(usize, UdpMetadata), RecvError> {
        if !self.take() {
            return Err(RecvError::Exhausted);
        }
        let Some((octets, meta)) = self.current.take() else {
            return Err(RecvError::Exhausted);
        };
        let octets = octets.as_ref();
        if octets.len() > data.len() {
            return Err(RecvError::Truncated);
        }
        data[..octets.len()].copy_from_slice(octets);
        Ok((octets.len(), meta))
    }

    /// The oldest datagram, left unread.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    pub fn peek(&mut self) -> Result<(&[u8], &UdpMetadata), RecvError> {
        self.receive_ahead();
        match self.ahead.get_mut().as_ref() {
            Some((data, meta)) => Ok((data.as_ref(), meta)),
            None => Err(RecvError::Exhausted),
        }
    }
}

/// UDP's send of a copy of `data` to `meta` from the port `src_port`, in a
/// packet of the pool, with no IP options; none when the pool has no slot
/// free for it.
fn send_of<'a>(
    src_port: u16,
    ttl: Option<u8>,
    net: &Net<'a>,
    data: &[u8],
    meta: &UdpMetadata,
) -> Option<Command<'a>> {
    let data = net.packets.copy_of(data)?;
    let options = net.packets.copy_of(&[])?;
    Some(sockets::Command::Udp(ports::ToUdp::Send(
        ports::SendRequest {
            src_port,
            source: meta.local_address.map(IpAddress::to_engine),
            destination: meta.endpoint.addr.to_engine(),
            dst_port: meta.endpoint.port,
            data,
            options,
            ttl,
            tos: None,
            checksum_off: false,
        },
    )))
}
