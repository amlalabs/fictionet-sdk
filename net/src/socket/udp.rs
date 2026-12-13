//! A UDP socket, as smoltcp's `socket::udp::Socket` is used: made on two
//! packet buffers, bound to a port, then `send_slice` and `recv`.
//!
//! The socket is one row of the UDP layer (`fictionet_layer_udp::Socket`):
//! its two packet buffers are the row's queues. A datagram received is
//! copied once, from the frame into the receive queue; a read copies it
//! into the reader's slice or reads it in place. A datagram sent is copied
//! into the send queue, or written there in place, and written into the
//! device's buffer at the next poll.
//!
//! What differs from smoltcp: a datagram's source address, when neither
//! the datagram nor the socket names one, is the interface's first address
//! of the destination's family, chosen at the poll that sends it.

#![deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]

#[cfg(feature = "async")]
use core::task::Waker;

use fictionet_core::Address;
pub use fictionet_interface_datagrams::DfMode;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
use fictionet_layer_udp::{Bootstrap, Entry, Meta, Queue, Socket as Row, SourceCheck};

use crate::phy::PacketMeta;
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::storage::ManagedSlice;
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint, Ipv4Address, Ipv6Address};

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
    #[inline]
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

/// One packet's place in a packet buffer: the UDP layer's entry.
pub type PacketMetadata = Meta;

/// A packet buffer: entries and payload octets, the caller's storage.
pub struct PacketBuffer<'a> {
    meta: ManagedSlice<'a, Meta>,
    payload: ManagedSlice<'a, u8>,
}

impl<'a> PacketBuffer<'a> {
    /// A buffer on `metadata_storage` entries and `payload_storage` octets.
    #[inline]
    pub fn new<MS, PS>(metadata_storage: MS, payload_storage: PS) -> Self
    where
        MS: Into<ManagedSlice<'a, Meta>>,
        PS: Into<ManagedSlice<'a, u8>>,
    {
        Self {
            meta: metadata_storage.into(),
            payload: payload_storage.into(),
        }
    }
}

/// Why `bind` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindError {
    /// The socket is bound already.
    InvalidState,
    /// The port is zero.
    Unaddressable,
}

/// Why `send` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The destination or the socket's port is unspecified.
    Unaddressable,
    /// The send buffer is full.
    BufferFull,
    /// The datagram is larger than the interface's MTU lets it go whole:
    /// the interface does not fragment (RFC 1122 section 3.3.3). smoltcp
    /// has no such error.
    TooLarge,
}

/// Why `recv` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// Nothing waits.
    Exhausted,
    /// The datagram is longer than the reader's slice.
    Truncated,
}

macro_rules! display_as_debug {
    ($($t:ty),*) => {$(
        impl core::fmt::Display for $t {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{self:?}")
            }
        }
        impl core::error::Error for $t {}
    )*};
}

display_as_debug!(BindError, SendError, RecvError);

/// The queues of a socket's row.
pub(crate) type Queues<'a> = Row<ManagedSlice<'a, Meta>, ManagedSlice<'a, u8>>;

/// A UDP socket: one row of the UDP layer.
pub struct Socket<'a> {
    /// The row.
    pub(crate) row: Queues<'a>,
    hop_limit: Option<u8>,
    df_mode: DfMode,
    /// What the last `peek` read of the first datagram's entry.
    peeked: UdpMetadata,
    /// Last verified ICMP error routed to this socket.
    pub(crate) icmp_error: Option<IcmpMessage>,
    /// The most data octets a datagram to an IPv4 destination carries,
    /// from the interface's MTU (`MMS_S` less the UDP header, RFC 1122
    /// section 3.3.3); `usize::MAX` until the socket's set meets an
    /// interface.
    pub(crate) payload4_max: usize,
    /// The same for an IPv6 destination.
    pub(crate) payload6_max: usize,
    #[cfg(feature = "async")]
    rx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    tx_waker: WakerRegistration,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("endpoint", &self.endpoint())
            .finish_non_exhaustive()
    }
}

/// Core's address under smoltcp's name.
#[inline]
const fn ip_of(a: Address) -> IpAddress {
    match a {
        Address::V4(o) => IpAddress::Ipv4(Ipv4Address::from_octets(o)),
        Address::V6(o) => IpAddress::Ipv6(Ipv6Address::from_octets(o)),
    }
}

/// smoltcp's address under core's name.
#[inline]
const fn address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(a) => Address::V4(a.octets()),
        IpAddress::Ipv6(a) => Address::V6(a.octets()),
    }
}

/// An entry's remote endpoint and local address.
#[inline]
const fn metadata_of(m: &Meta) -> UdpMetadata {
    UdpMetadata {
        endpoint: IpEndpoint::new(ip_of(m.remote), m.port),
        local_address: Some(ip_of(m.local)),
        meta: PacketMeta {},
    }
}

impl<'a> Socket<'a> {
    /// A socket on the two buffers.
    #[must_use]
    pub fn new(rx_buffer: PacketBuffer<'a>, tx_buffer: PacketBuffer<'a>) -> Self {
        Self {
            row: Row {
                port: 0,
                deferred: false,
                wait_v6: fictionet_layer_udp::WaitV6::None,
                address: None,
                checked4: SourceCheck::Unchecked,
                checked6: SourceCheck::Unchecked,
                remote: None,
                bootstrap: Bootstrap::Off,
                rx: Queue::new(rx_buffer.meta, rx_buffer.payload),
                tx: Queue::new(tx_buffer.meta, tx_buffer.payload),
            },
            hop_limit: None,
            df_mode: DfMode::Want,
            peeked: UdpMetadata::from(IpEndpoint::new(IpAddress::v4(0, 0, 0, 0), 0)),
            icmp_error: None,
            payload4_max: usize::MAX,
            payload6_max: usize::MAX,
            #[cfg(feature = "async")]
            rx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            tx_waker: WakerRegistration::new(),
        }
    }

    /// Takes the last verified ICMP error delivered to this socket (RFC 1122
    /// section 4.1.3.3). smoltcp has no such call.
    pub const fn take_icmp_error(&mut self) -> Option<IcmpMessage> {
        self.icmp_error.take()
    }

    /// Registers a waker for receive operations.
    ///
    /// The waker is woken when a datagram arrives, an ICMP error is
    /// delivered, or the socket is closed.
    #[cfg(feature = "async")]
    pub fn register_recv_waker(&mut self, waker: &Waker) {
        self.rx_waker.register(waker);
    }

    /// Registers a waker for send operations.
    ///
    /// The waker is woken when space becomes available in the transmit
    /// buffer, an ICMP error is delivered, or the socket is closed.
    #[cfg(feature = "async")]
    pub fn register_send_waker(&mut self, waker: &Waker) {
        self.tx_waker.register(waker);
    }

    /// Wakes registered wakers when readiness or error state warrants it.
    #[cfg(feature = "async")]
    #[inline]
    pub(crate) fn wake_wakers(&mut self) {
        if self.rx_waker.is_registered() | self.tx_waker.is_registered() {
            self.wake_wakers_registered();
        }
    }

    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn wake_wakers_registered(&mut self) {
        let has_error = self.icmp_error.is_some();
        if self.rx_waker.is_registered() && (self.can_recv() || has_error || !self.is_open()) {
            self.rx_waker.wake();
        }
        if self.tx_waker.is_registered() && (self.can_send() || has_error || !self.is_open()) {
            self.tx_waker.wake();
        }
    }

    /// Binds the socket to `endpoint`: its port, and its address when it
    /// names one.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when bound.
    pub fn bind<T: Into<IpListenEndpoint>>(&mut self, endpoint: T) -> Result<(), BindError> {
        let endpoint = endpoint.into();
        if endpoint.port == 0 {
            return Err(BindError::Unaddressable);
        }
        if self.row.port != 0 {
            return Err(BindError::InvalidState);
        }
        let address = match endpoint.addr {
            Some(a) => Some(address_of(a)),
            None => None,
        };
        match self.row.bind(&BindRequest {
            address,
            port: endpoint.port,
            remote: None,
        }) {
            BindOutcome::Bound(_) => Ok(()),
            BindOutcome::Refused(_) => Err(BindError::Unaddressable),
        }
    }

    /// Unbinds the socket and empties its buffers.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "wakes registered wakers when the async feature is enabled"
    )]
    pub fn close(&mut self) {
        self.row.close();
        self.row.tx.clear();
        self.row.wait_v6 = fictionet_layer_udp::WaitV6::None;
        self.icmp_error = None;
        #[cfg(feature = "async")]
        {
            self.rx_waker.wake();
            self.tx_waker.wake();
        }
    }

    /// The endpoint the socket is bound to.
    #[inline]
    #[must_use]
    pub const fn endpoint(&self) -> IpListenEndpoint {
        let addr = match self.row.address {
            Some(a) => Some(ip_of(a)),
            None => None,
        };
        IpListenEndpoint {
            addr,
            port: self.row.port,
        }
    }

    /// Whether the socket is bound.
    #[inline]
    #[must_use]
    pub const fn is_open(&self) -> bool {
        self.row.port != 0
    }

    /// Whether the send buffer has room for another datagram's entry.
    #[inline]
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.row.tx.len < self.row.tx.meta.len()
    }

    /// Whether a datagram waits to be read.
    #[inline]
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        self.row.rx.len > 0
    }

    /// How many datagrams the receive buffer holds.
    #[inline]
    #[must_use]
    pub fn packet_recv_capacity(&self) -> usize {
        self.row.rx.meta.len()
    }

    /// How many datagrams the send buffer holds.
    #[inline]
    #[must_use]
    pub fn packet_send_capacity(&self) -> usize {
        self.row.tx.meta.len()
    }

    /// How many octets of data the receive buffer holds.
    #[inline]
    #[must_use]
    pub fn payload_recv_capacity(&self) -> usize {
        self.row.rx.payload.len()
    }

    /// How many octets of data the send buffer holds.
    #[inline]
    #[must_use]
    pub fn payload_send_capacity(&self) -> usize {
        self.row.tx.payload.len()
    }

    /// The octets of data waiting to be sent.
    #[inline]
    #[must_use]
    pub fn send_queue(&self) -> usize {
        self.row.tx.octets()
    }

    /// The octets of data waiting to be read.
    #[inline]
    #[must_use]
    pub fn recv_queue(&self) -> usize {
        self.row.rx.octets()
    }

    /// The hop limit of datagrams sent, or the interface's.
    #[inline]
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Sets the time-to-live (IPv4) or hop limit (IPv6) of datagrams sent by
    /// this socket; `None` uses the interface's default.
    ///
    /// # Panics
    ///
    /// For a hop limit of zero (RFC 1122 section 3.2.1.7: a host MUST NOT
    /// send a datagram with a Time-to-Live of zero).
    #[inline]
    #[allow(clippy::panic)]
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        if let Some(0) = hop_limit {
            panic!("the time-to-live value of a packet must not be zero");
        }
        self.hop_limit = hop_limit;
    }

    /// The IPv4 Don't Fragment policy for datagrams queued by this socket.
    #[inline]
    #[must_use]
    pub const fn df_mode(&self) -> DfMode {
        self.df_mode
    }

    /// Sets the policy for newly queued IPv4 datagrams. The default, `Want`, sets
    /// DF unless path MTU discovery has locked the path estimate at the floor.
    #[inline]
    pub const fn set_df_mode(&mut self, mode: DfMode) {
        self.df_mode = mode;
    }

    /// The entry of a datagram this socket queues.
    #[inline]
    const fn outbound(&self, source: SourceCheck) -> Entry {
        Entry::Outbound {
            source_port: self.row.port,
            tos: 0,
            hop_limit: self.hop_limit,
            df_mode: self.df_mode,
            source,
        }
    }

    /// The local and remote addresses a datagram of `size` octets to `meta`
    /// goes with: its own local address, else the socket's, else
    /// unspecified (the interface's, chosen when it goes); and whether its
    /// source is the socket's, checked (`Socket::source_of`). `TooLarge`
    /// when the interface's MTU does not let it go whole.
    #[allow(
        clippy::inline_always,
        reason = "constant-folds literal endpoint family and local address checks at send sites"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn addresses_for(
        &self,
        meta: &UdpMetadata,
        size: usize,
    ) -> Result<(Address, Address, SourceCheck), SendError> {
        if (self.row.port == 0) | (meta.endpoint.port == 0) {
            return Err(SendError::Unaddressable);
        }
        match meta.endpoint.addr {
            IpAddress::Ipv4(a) => {
                if a.to_bits() == 0 {
                    return Err(SendError::Unaddressable);
                }
                if size > self.payload4_max {
                    return Err(SendError::TooLarge);
                }
                let local = match (meta.local_address, self.row.address) {
                    (Some(IpAddress::Ipv4(l)), _) => {
                        let local = Address::V4(l.octets());
                        let source = self.row.source_of(&local);
                        return Ok((local, Address::V4(a.octets()), source));
                    }
                    (None, Some(Address::V4(l))) => l,
                    (None, None) => [0; 4],
                    _ => return Err(SendError::Unaddressable),
                };
                Ok((
                    Address::V4(local),
                    Address::V4(a.octets()),
                    self.row.checked4,
                ))
            }
            IpAddress::Ipv6(a) => {
                if a.to_bits() == 0 {
                    return Err(SendError::Unaddressable);
                }
                if size > self.payload6_max {
                    return Err(SendError::TooLarge);
                }
                let local = match (meta.local_address, self.row.address) {
                    (Some(IpAddress::Ipv6(l)), _) => {
                        let local = Address::V6(l.octets());
                        let source = self.row.source_of(&local);
                        return Ok((local, Address::V6(a.octets()), source));
                    }
                    (None, Some(Address::V6(l))) => l,
                    (None, None) => [0; 16],
                    _ => return Err(SendError::Unaddressable),
                };
                Ok((
                    Address::V6(local),
                    Address::V6(a.octets()),
                    self.row.checked6,
                ))
            }
        }
    }

    /// Queues a datagram of `size` octets to `meta`'s endpoint and gives
    /// its data to be written in place.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unbound socket or an unspecified
    /// destination, `TooLarge` when the interface's MTU does not let it go
    /// whole (known once the socket's set has been polled), `BufferFull`
    /// when it does not fit the send buffer.
    #[inline]
    pub fn send<T: Into<UdpMetadata>>(
        &mut self,
        size: usize,
        meta: T,
    ) -> Result<&mut [u8], SendError> {
        let meta = meta.into();
        let (local, remote, source) = self.addresses_for(&meta, size)?;
        let entry = self.outbound(source);
        let Some(at) = self
            .row
            .tx
            .reserve(local, remote, meta.endpoint.port, entry, size)
        else {
            return Err(SendError::BufferFull);
        };
        let end = at.checked_add(size).ok_or(SendError::BufferFull)?;
        self.row
            .tx
            .payload
            .as_mut()
            .get_mut(at..end)
            .ok_or(SendError::BufferFull)
    }

    /// Queues a datagram of at most `max_size` octets to `meta`'s endpoint:
    /// `f` writes its data in place and answers its length.
    ///
    /// # Errors
    ///
    /// As `send`.
    #[inline]
    pub fn send_with<T, F>(&mut self, max_size: usize, meta: T, f: F) -> Result<usize, SendError>
    where
        T: Into<UdpMetadata>,
        F: FnOnce(&mut [u8]) -> usize,
    {
        let size = f(self.send(max_size, meta)?);
        self.row.tx.shorten_last(size);
        Ok(size.min(max_size))
    }

    /// Queues `data` to `meta`'s endpoint.
    ///
    /// # Errors
    ///
    /// As `send`.
    #[allow(
        clippy::inline_always,
        reason = "inlining folds constant endpoints and avoids per-datagram call overhead"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn send_slice<T: Into<UdpMetadata>>(
        &mut self,
        data: &[u8],
        meta: T,
    ) -> Result<(), SendError> {
        let meta = meta.into();
        let (local, remote, source) = self.addresses_for(&meta, data.len())?;
        let entry = self.outbound(source);
        if self
            .row
            .tx
            .push(local, remote, meta.endpoint.port, entry, data)
        {
            Ok(())
        } else {
            Err(SendError::BufferFull)
        }
    }

    /// Takes the first datagram waiting: its data, read in place, and
    /// where it came from.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates sret UdpMetadata stack copy when caller discards metadata"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv(&mut self) -> Result<(&[u8], UdpMetadata), RecvError> {
        let Some(&m) = self.row.rx.front() else {
            return Err(RecvError::Exhausted);
        };
        self.row.rx.pop();
        Ok((self.row.rx.data(&m), metadata_of(&m)))
    }

    /// Takes the first datagram waiting and copies it into `data`.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits; `Truncated` when it is longer than
    /// `data` (it is taken all the same, as smoltcp does).
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates sret UdpMetadata stack copy when caller discards metadata"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<(usize, UdpMetadata), RecvError> {
        let Some(&m) = self.row.rx.front() else {
            return Err(RecvError::Exhausted);
        };
        let payload = self.row.rx.data(&m);
        let n = payload.len();
        let fits = n <= data.len();
        if fits {
            let _ = crate::storage::copy_prefix(data, payload);
        }
        self.row.rx.pop();
        if !fits {
            return Err(RecvError::Truncated);
        }
        Ok((n, metadata_of(&m)))
    }

    /// The first datagram waiting, read in place and left in the buffer,
    /// and where it came from.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    #[inline]
    pub fn peek(&mut self) -> Result<(&[u8], &UdpMetadata), RecvError> {
        let Some(&m) = self.row.rx.front() else {
            return Err(RecvError::Exhausted);
        };
        self.peeked = metadata_of(&m);
        Ok((self.row.rx.data(&m), &self.peeked))
    }

    /// Copies the first datagram waiting into `data` and leaves it in the
    /// buffer.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits; `Truncated`, copying nothing, when it
    /// is longer than `data`.
    #[inline]
    pub fn peek_slice(&mut self, data: &mut [u8]) -> Result<(usize, &UdpMetadata), RecvError> {
        let (payload, meta) = self.peek()?;
        let n = payload.len();
        if data.len() < n {
            return Err(RecvError::Truncated);
        }
        let _ = crate::storage::copy_prefix(data, payload);
        Ok((n, meta))
    }
}
