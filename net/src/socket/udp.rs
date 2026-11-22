//! A UDP socket, as smoltcp's `socket::udp::Socket` is used: made on two
//! packet buffers, bound to a port, then `send_slice` and `recv`.
//!
//! The socket is one row of the UDP layer (`fictionet_layer_udp::Socket`):
//! its two packet buffers are the row's queues. A datagram received is
//! copied once, from the frame into the receive queue; a read copies it
//! into the reader's slice. A datagram sent is copied into the send queue
//! and written into the device's buffer at the next poll.
//!
//! What differs from smoltcp: a datagram's source address, when the socket
//! is bound to none, is the interface's first address of the
//! destination's family, chosen at the poll that sends it.

use fictionet_core::Address;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
use fictionet_layer_udp::{Entry, Meta, Queue, Socket as Row};

use crate::phy::PacketMeta;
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
        impl std::error::Error for $t {}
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
}

/// The remote end of an entry, as an endpoint.
const fn endpoint_of(m: &Meta) -> (IpEndpoint, IpAddress) {
    (IpEndpoint::new(ip_of(m.remote), m.port), ip_of(m.local))
}

/// Core's address under smoltcp's name.
const fn ip_of(a: Address) -> IpAddress {
    match a {
        Address::V4(o) => IpAddress::Ipv4(Ipv4Address::from_octets(o)),
        Address::V6(o) => IpAddress::Ipv6(Ipv6Address::from_octets(o)),
    }
}

/// smoltcp's address under core's name.
const fn address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(a) => Address::V4(a.octets()),
        IpAddress::Ipv6(a) => Address::V6(a.octets()),
    }
}

impl<'a> Socket<'a> {
    /// A socket on the two buffers.
    #[must_use]
    pub fn new(rx_buffer: PacketBuffer<'a>, tx_buffer: PacketBuffer<'a>) -> Self {
        Self {
            row: Row {
                port: 0,
                address: None,
                remote: None,
                rx: Queue::new(rx_buffer.meta, rx_buffer.payload),
                tx: Queue::new(tx_buffer.meta, tx_buffer.payload),
            },
            hop_limit: None,
        }
    }

    /// Binds the socket to `endpoint`.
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
    pub const fn close(&mut self) {
        self.row.close();
    }

    /// Discards the ICMP errors at the front of the receive queue: this
    /// smoltcp-shaped interface reads datagrams only.
    fn skip_errors(&mut self) {
        while let Some(m) = self.row.rx.front() {
            if !matches!(m.entry, Entry::Error(_)) {
                return;
            }
            self.row.rx.pop();
        }
    }

    /// The endpoint the socket is bound to.
    #[must_use]
    pub const fn endpoint(&self) -> IpListenEndpoint {
        IpListenEndpoint {
            addr: None,
            port: self.row.port,
        }
    }

    /// Whether the socket is bound.
    #[must_use]
    pub const fn is_open(&self) -> bool {
        self.row.port != 0
    }

    /// Whether a datagram of one octet would fit the send buffer.
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.row.tx.place(1).is_some()
    }

    /// Whether a datagram waits to be read.
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        self.row.rx.len > 0
    }

    /// The hop limit of datagrams sent, or the interface's.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Sets the hop limit; it is kept but datagrams go with the
    /// interface's.
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        self.hop_limit = hop_limit;
    }

    /// Queues `data` to `meta`'s endpoint.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unbound socket or an unspecified
    /// destination, `BufferFull` when it does not fit.
    pub fn send_slice<T: Into<UdpMetadata>>(
        &mut self,
        data: &[u8],
        meta: T,
    ) -> Result<(), SendError> {
        let meta = meta.into();
        if (self.row.port == 0) | (meta.endpoint.port == 0) | meta.endpoint.addr.is_unspecified() {
            return Err(SendError::Unaddressable);
        }
        let remote = address_of(meta.endpoint.addr);
        // An unspecified local address is the interface's, chosen when the
        // datagram goes (all zeros of the remote's family).
        let local = match (meta.local_address, self.row.address) {
            (Some(a), _) => address_of(a),
            (None, Some(bound)) => bound,
            (None, None) => match remote {
                Address::V4(_) => Address::V4([0; 4]),
                Address::V6(_) => Address::V6([0; 16]),
            },
        };
        if matches!(
            (local, remote),
            (Address::V4(_), Address::V6(_)) | (Address::V6(_), Address::V4(_))
        ) {
            return Err(SendError::Unaddressable);
        }
        if self.row.tx.push(local, remote, meta.endpoint.port, data) {
            Ok(())
        } else {
            Err(SendError::BufferFull)
        }
    }

    /// The first datagram waiting, read in place, and where it came from.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits.
    pub fn peek(&mut self) -> Result<(&[u8], UdpMetadata), RecvError> {
        self.skip_errors();
        let Some(m) = self.row.rx.front() else {
            return Err(RecvError::Exhausted);
        };
        let (endpoint, local) = endpoint_of(&m);
        Ok((
            self.row.rx.front_data(),
            UdpMetadata {
                endpoint,
                local_address: Some(local),
                meta: PacketMeta::default(),
            },
        ))
    }

    /// Copies the first datagram waiting into `data` and takes it.
    ///
    /// # Errors
    ///
    /// `Exhausted` when none waits; `Truncated` when it is longer than
    /// `data` (it is taken all the same, as smoltcp does).
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<(usize, UdpMetadata), RecvError> {
        self.skip_errors();
        let Some(m) = self.row.rx.front() else {
            return Err(RecvError::Exhausted);
        };
        let (endpoint, local) = endpoint_of(&m);
        let payload = self.row.rx.front_data();
        let n = payload.len();
        let fits = n <= data.len();
        if fits {
            data[..n].copy_from_slice(payload);
        }
        self.row.rx.pop();
        if !fits {
            return Err(RecvError::Truncated);
        }
        Ok((
            n,
            UdpMetadata {
                endpoint,
                local_address: Some(local),
                meta: PacketMeta::default(),
            },
        ))
    }
}
