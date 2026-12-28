//! The network: the interface and every socket, and the calls on them.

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

mod builder;
mod error;
mod handles;
mod limits;
mod secrets;
mod storage;
mod view;

use fictionet_core::{Address, Cidr};
use fictionet_stack::sockets::{
    self, Endpoint, ListenEndpoint, Listening, SocketSet, TcpCalls, TcpMemory, TcpSockets,
    UdpMemory, UdpSockets, UdpTo,
};

pub use builder::Builder;
pub use error::{Error, SocketError};
use handles::private::Here;
pub use handles::{
    BootstrapSocket, BoundUdp, Socket, TcpListener, TcpSocket, TcpStream, UdpSocket,
};
pub use limits::Limits;
pub use secrets::Secrets;
pub use view::{Listener, Tcp, Udp, UdpMetadata, UdpTable};

use crate::error::{
    AcceptError, AddressRefused, BindError, BootstrapError, ConnectError, GroupError,
    HardwareAddrRefused, InvalidHandle, ListenError, RouteTableFull, UdpSendError,
};
use crate::phy::Device;
use crate::socket::LocalEndpoint;
use crate::socket::tcp::TcpOptions;
use crate::socket::udp::UdpOptions;
use crate::time::{Duration, Instant};
use crate::wire::{EthernetAddress, HardwareAddress, Ipv4Address};
use crate::{
    PollIngressSingleResult, PollResult, Route,
    iface::InterfaceOf,
    memory::{
        BorrowTcp, BorrowUdp, DefaultAllocator, OwnedTcp, OwnedUdp, STANDARD_MESSAGES,
        STANDARD_REASSEMBLY,
    },
};

/// The interface and every socket: one network. It owns the sockets; the
/// program holds handles to them.
pub struct Net<
    TM: TcpMemory,
    UM: UdpMemory,
    const R: usize = STANDARD_REASSEMBLY,
    const MB: usize = STANDARD_MESSAGES,
> {
    iface: InterfaceOf<R, MB>,
    sockets: SocketSet<TM, UM>,
}

impl<TM: TcpMemory, UM: UdpMemory, const R: usize, const MB: usize> Clone for Net<TM, UM, R, MB>
where
    SocketSet<TM, UM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            iface: self.iface.clone(),
            sockets: self.sockets.clone(),
        }
    }
}

/// Shows the interface's own addresses, and nothing of the sockets.
impl<TM: TcpMemory, UM: UdpMemory, const R: usize, const MB: usize> core::fmt::Debug
    for Net<TM, UM, R, MB>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Net")
            .field("interface", &self.iface)
            .finish_non_exhaustive()
    }
}

/// A network on memory it owns, from the allocator `A`: [`Builder::build`].
pub type OwnedNet<A = DefaultAllocator> = Net<OwnedTcp<A>, OwnedUdp<false, A>>;
/// A network on memory borrowed for `'a`: [`Builder::build_in`].
pub type BorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, false>>;
/// A network on memory it owns whose UDP sockets may acquire the
/// interface's IPv4 address: [`Builder::acquiring`], then
/// [`Builder::build`].
pub type AcquiringOwnedNet<A = DefaultAllocator> = Net<OwnedTcp<A>, OwnedUdp<true, A>>;
/// A network on memory borrowed for `'a` whose UDP sockets may acquire the
/// interface's IPv4 address: [`Builder::acquiring`], then
/// [`Builder::build_in`].
pub type AcquiringBorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, true>>;

impl BorrowedNet<'_> {
    /// A network to make on an interface of address `hardware`, with
    /// `secrets` the program drew and the sockets `limits` allows. Then come
    /// the optional settings, and [`Builder::build`] or
    /// [`Builder::build_in`].
    pub const fn builder(hardware: HardwareAddress, secrets: Secrets, limits: Limits) -> Builder {
        Builder::new(hardware, secrets, limits)
    }
}

/// The limited broadcast address a bootstrap send goes to, from 0.0.0.0.
const fn broadcast(port: u16) -> UdpTo {
    UdpTo {
        remote: Endpoint {
            address: Address::V4([255; 4]),
            port,
        },
        local: Some(Address::V4([0; 4])),
    }
}

impl<TM: TcpMemory, UM: UdpMemory, const R: usize, const MB: usize> Net<TM, UM, R, MB> {
    /// Brings the interface and every socket to `now`: runs maintenance,
    /// takes every frame `device` received, and sends every frame owed.
    #[inline]
    pub fn poll<D: Device + ?Sized>(&mut self, now: Instant, device: &mut D) -> PollResult {
        self.iface.poll(now, device, &mut self.sockets)
    }

    /// When the network next needs a poll, `None` for never.
    pub fn poll_at(&mut self, now: Instant) -> Option<Instant> {
        self.iface.poll_at(now, &self.sockets)
    }

    /// How long until the network next needs a poll, `None` for never.
    pub fn poll_delay(&mut self, now: Instant) -> Option<Duration> {
        self.iface.poll_delay(now, &self.sockets)
    }

    /// Takes at most one frame `device` received, and sends none.
    pub fn poll_ingress_single<D: Device + ?Sized>(
        &mut self,
        now: Instant,
        device: &mut D,
    ) -> PollIngressSingleResult {
        self.iface
            .poll_ingress_single(now, device, &mut self.sockets)
    }

    /// Sends every frame owed, and receives none.
    pub fn poll_egress<D: Device + ?Sized>(&mut self, now: Instant, device: &mut D) -> PollResult {
        self.iface.poll_egress(now, device, &mut self.sockets)
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.iface.hardware_addr()
    }

    /// Changes the hardware address.
    ///
    /// # Errors
    ///
    /// With nothing changed, for an address of another medium, or on
    /// Ethernet an all-zero or multicast one.
    pub const fn set_hardware_addr(
        &mut self,
        addr: HardwareAddress,
    ) -> Result<(), HardwareAddrRefused> {
        self.iface.set_hardware_addr(addr)
    }

    /// The addresses given, an IPv6 one included before the host holds
    /// it ([`Self::set_ip_addrs`]).
    #[must_use]
    pub fn ip_addrs(&self) -> &[Cidr] {
        self.iface.ip_addrs()
    }

    /// Replaces the addresses with `cidrs`. An IPv4 address is the host's
    /// from this call. An IPv6 address is the host's from this call on a link
    /// with no address test (a bare IP medium), and from the poll at which
    /// its Duplicate Address Detection passes on Ethernet (RFC 4862 section
    /// 5.4). Until then a send naming it as the source is refused
    /// (`Unaddressable`) and a bind to it is refused (`NotLocal`), as Linux
    /// refuses an address still tentative (`EINVAL`, `EADDRNOTAVAIL`).
    ///
    /// # Errors
    ///
    /// With the addresses as they were, for more than half of
    /// [`IFACE_MAX_ADDR_COUNT`](crate::IFACE_MAX_ADDR_COUNT) in one
    /// family, or an address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7): an IPv4 address in 0/8, 127/8 or 224/4 and
    /// above, or a directed broadcast of the list; an IPv6 multicast, `::`
    /// or `::1` address; or any IPv6 address on a link whose IP MTU is under
    /// 1280, which carries no IPv6 (RFC 8200 section 5).
    pub fn set_ip_addrs(&mut self, cidrs: &[Cidr]) -> Result<(), AddressRefused> {
        self.iface.set_ip_addrs(cidrs, &mut self.sockets)
    }

    /// The routes.
    #[must_use]
    pub fn routes(&self) -> crate::RouteList {
        self.iface.routes()
    }

    /// Replaces the routes with `routes`; the change takes effect at the
    /// next poll.
    ///
    /// Of several default routes the first is used, and the next when its
    /// router does not answer.
    ///
    /// # Errors
    ///
    /// With the routes as they were, for more than
    /// [`IFACE_MAX_ROUTE_COUNT`](crate::IFACE_MAX_ROUTE_COUNT), or a
    /// loopback or multicast gateway or the IPv6 unspecified address.
    pub fn set_routes(&mut self, routes: &[Route]) -> Result<(), RouteTableFull> {
        self.iface.set_routes(routes)
    }

    /// The source for `destination`, of the addresses the host holds now:
    /// one on its network, else the best of its family (RFC 6724 for IPv6).
    /// An IPv6 address under test or found to be a duplicate is not held
    /// (RFC 4862 sections 5.4 and 5.4.5).
    #[must_use]
    pub fn source_address(&self, destination: Address) -> Option<Address> {
        self.iface.get_source_address(&destination)
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the membership report.
    ///
    /// # Errors
    ///
    /// When the interface has not joined it, as an IPv6 group on a link whose
    /// MTU is under 1280 (RFC 8200 section 5).
    pub fn join_multicast_group(&mut self, addr: impl Into<Address>) -> Result<(), GroupError> {
        if self.iface.join_multicast_group(addr) {
            Ok(())
        } else {
            Err(GroupError)
        }
    }

    /// Leaves a multicast group the interface joined.
    ///
    /// # Errors
    ///
    /// When it had not joined it.
    pub fn leave_multicast_group(&mut self, addr: impl Into<Address>) -> Result<(), GroupError> {
        if self.iface.leave_multicast_group(addr) {
            Ok(())
        } else {
            Err(GroupError)
        }
    }

    /// Whether the interface joined the multicast group `addr`.
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<Address>) -> bool {
        self.iface.has_multicast_group(addr)
    }

    /// Turns `any_ip` on or off: with it on, the interface takes a unicast
    /// packet for an address it does not hold when the longest-prefix route
    /// to that address goes through one of its own addresses. It is
    /// outside the RFC host model (RFC 1122 section 3.2.1.3).
    pub fn set_any_ip(&mut self, any_ip: bool) {
        self.iface.set_any_ip(any_ip, &mut self.sockets);
    }

    /// Whether `any_ip` is on.
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.iface.any_ip()
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.iface.receive_limit()
    }

    /// Sets the longest frame the interface takes.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.iface.set_receive_limit(limit);
    }

    /// The packet reassembly timeout.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        self.iface.reassembly_timeout()
    }

    /// Sets the packet reassembly timeout.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.iface.set_reassembly_timeout(timeout);
    }

    /// Learns that the neighbor `address` is at `link` (RFC 826's merge,
    /// as for an ARP packet from it): a DHCP server's reply to the address
    /// it gives a client that cannot answer ARP for it yet (RFC 2131
    /// section 4.1).
    pub fn learn_neighbour4(&mut self, address: Ipv4Address, link: EthernetAddress) {
        self.iface
            .learn_neighbour4(address, link, &mut self.sockets);
    }

    /// The receive and send message size limits IP gives a UDP datagram
    /// between `local` and `remote`, UDP header included.
    #[must_use]
    pub fn udp_max_sizes(&self, local: Address, remote: Address, tos: u8) -> (usize, usize) {
        self.iface.udp_max_sizes(local, remote, tos)
    }

    /// The interface and the socket set, for this crate's tests of the set.
    #[cfg(test)]
    pub(crate) const fn split(&mut self) -> (&mut InterfaceOf<R, MB>, &mut SocketSet<TM, UM>) {
        (&mut self.iface, &mut self.sockets)
    }

    /// A TCP socket listening on `local`: a port, `(address, port)` or an
    /// endpoint (smoltcp's `listen`; lwIP's `tcp_new`, `tcp_bind` and
    /// `tcp_listen`). It holds one TCP row.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free, `Unaddressable` for port 0; the row is
    /// free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn listen(&mut self, local: impl Into<ListenEndpoint>) -> Result<TcpListener, ListenError> {
        self.listen_with(local, TcpOptions::new())
    }

    /// The same as [`Self::listen`], with `options`; every connection it
    /// takes has them.
    ///
    /// ```
    /// # use fictionet_net::phy::{Loopback, Medium};
    /// # use fictionet_net::wire::HardwareAddress;
    /// # use fictionet_net::{Error, Limits, Net, Secrets};
    /// use fictionet_net::socket::tcp::TcpOptions;
    /// use fictionet_net::time::{Duration, Instant};
    ///
    /// # fn main() -> Result<(), Error> {
    /// # let mut device = Loopback::new(Medium::Ip);
    /// # let secrets = Secrets {
    /// #     tcp_sequence_numbers: [1; 32],
    /// #     tcp_ports: [2; 32],
    /// #     udp_ports: [3; 32],
    /// #     ipv4_identifications: [4; 32],
    /// #     neighbor_times: [5; 32],
    /// #     duplicate_address_nonces: [6; 32],
    /// # };
    /// # let limits = Limits::new().tcp_sockets(1);
    /// # let mut net = Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
    /// let options = TcpOptions::new()
    ///     .keep_alive(Some(Duration::from_secs(30)))
    ///     .nagle(false);
    /// let listener = net.listen_with(443, options)?;
    /// # let _ = listener;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`Self::listen`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn listen_with(
        &mut self,
        local: impl Into<ListenEndpoint>,
        options: TcpOptions,
    ) -> Result<TcpListener, ListenError> {
        let local = local.into();
        let Ok(h) = self.sockets.add_tcp() else {
            return Err(ListenError::Full);
        };
        let set = self.sockets.tcp_mut().set_options(h, &options);
        // The row is new, so its handle and its state are not refused.
        let refused = match set {
            Ok(()) => match self.sockets.tcp_mut().listen(h, local) {
                Ok(()) => {
                    return Ok(TcpListener {
                        listening: Listening {
                            row: Some(h),
                            local,
                            options,
                        },
                    });
                }
                Err(_) => ListenError::Unaddressable,
            },
            Err(_) => ListenError::InvalidOption,
        };
        let _ = self.sockets.remove_tcp(h);
        Err(refused)
    }

    /// A TCP connection to `remote`, from `local`:
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any) for a free port, a
    /// port, or either with an address. Only the SYN is queued: it goes at the
    /// next poll, and `status()?.may_send` says when the handshake is done.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free, `Unaddressable` for port 0 and for an
    /// unspecified, loopback, broadcast or unreachable remote, as an IPv6 one
    /// is on a link whose MTU is under 1280 (RFC 8200 section 5),
    /// `InvalidState` when there is a connection between these ends already;
    /// the row is free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn connect(
        &mut self,
        remote: impl Into<Endpoint>,
        local: impl Into<LocalEndpoint>,
    ) -> Result<TcpStream, ConnectError> {
        self.connect_with(remote, local, TcpOptions::new())
    }

    /// The same as [`Self::connect`], with `options`.
    ///
    /// # Errors
    ///
    /// As [`Self::connect`], and `InvalidOption` for a hop limit of
    /// zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn connect_with(
        &mut self,
        remote: impl Into<Endpoint>,
        local: impl Into<LocalEndpoint>,
        options: TcpOptions,
    ) -> Result<TcpStream, ConnectError> {
        let remote = remote.into();
        let local = local.into();
        let Ok(h) = self.sockets.add_tcp() else {
            return Err(ConnectError::Full);
        };
        let set = self.sockets.tcp_mut().set_options(h, &options);
        // The row is new: `InvalidState` is of the ends, not of the row.
        let refused = match (set, local.for_stack()) {
            (Err(_), _) => ConnectError::InvalidOption,
            (Ok(()), None) => ConnectError::Unaddressable,
            (Ok(()), Some(local)) => {
                match self
                    .sockets
                    .tcp_mut()
                    .connect(h, self.iface.core_mut(), remote, local)
                {
                    Ok(()) => return Ok(TcpStream { h }),
                    Err(sockets::ConnectError::InvalidState) => ConnectError::InvalidState,
                    Err(_) => ConnectError::Unaddressable,
                }
            }
        };
        let _ = self.sockets.remove_tcp(h);
        Err(refused)
    }

    /// A UDP socket bound to `local`:
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any) for a free port, a
    /// port, or either with an address. It holds one UDP row.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free (a closed socket keeps its row while its
    /// datagrams wait to go: see [`Self::close`]), `InUse` when another
    /// socket holds the port for the address, `NotLocal` for an address the
    /// interface does not hold, `Unaddressable` for port 0 and when no port
    /// is free for `LocalPort::Any`; the row is free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn bind_udp(&mut self, local: impl Into<LocalEndpoint>) -> Result<UdpSocket, BindError> {
        self.bind_udp_with(local, UdpOptions::new())
    }

    /// The same as [`Self::bind_udp`], with `options`.
    ///
    /// # Errors
    ///
    /// As [`Self::bind_udp`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn bind_udp_with(
        &mut self,
        local: impl Into<LocalEndpoint>,
        options: UdpOptions,
    ) -> Result<UdpSocket, BindError> {
        let local = local.into();
        let Ok(h) = self.sockets.add_udp() else {
            return Err(BindError::Full);
        };
        let set = self.sockets.udp_mut().set_options(h, &options);
        let refused = match (set, local.for_stack()) {
            (Err(_), _) => BindError::InvalidOption,
            (Ok(()), None) => BindError::Unaddressable,
            (Ok(()), Some(local)) => {
                match self.iface.core().bind_udp(&mut self.sockets, h, local) {
                    Ok(()) => return Ok(UdpSocket { h }),
                    Err(sockets::BindError::InUse) => BindError::InUse,
                    Err(sockets::BindError::NotLocal) => BindError::NotLocal,
                    Err(_) => BindError::Unaddressable,
                }
            }
        };
        let _ = self.sockets.remove_udp(h);
        Err(refused)
    }

    /// The connection the listener took, once its handshake is done.
    ///
    /// While the listener's row is in LISTEN or SYN-RECEIVED this gives
    /// `Ok(None)`, and so while the row's own SYN is not acknowledged; a
    /// handshake the peer reset puts the same row back in LISTEN. Once the
    /// connection is past the handshake the row is handed
    /// over as the [`TcpStream`], also when the peer has closed or reset it
    /// since: what it sent is read first, then the end, as on Linux. Only a
    /// connection that timed out with nothing unread is not handed over.
    /// The listener listens again on a fresh row, with the same settings:
    /// now, or at a later call when no row is free (`Ok(None)` until then).
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the listener's row names no live socket of this
    /// network.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn accept(&mut self, listener: &mut TcpListener) -> Result<Option<TcpStream>, AcceptError> {
        let accepted = self.sockets.accept(&mut listener.listening)?;
        Ok(accepted.map(|h| TcpStream { h }))
    }

    /// The connection `stream`, to read: its status, settings and ready
    /// octets. Each call refuses a stale handle with
    /// `InvalidHandle`.
    #[inline]
    pub const fn tcp(&self, stream: &TcpStream) -> Tcp<&TcpSockets<TM>> {
        Tcp {
            table: self.sockets.tcp(),
            h: stream.h,
        }
    }

    /// The connection `stream`, for every call: the reads of
    /// [`Self::tcp`], and sends, receives, settings and shutdown.
    ///
    /// Drive a byte stream with `transport.drive(&mut net.tcp_mut(&stream), &mut buffers)`.
    /// After the transport finishes or aborts, give up the handle with
    /// [`Self::close`].
    #[inline]
    pub const fn tcp_mut(&mut self, stream: &TcpStream) -> Tcp<TcpCalls<&mut TcpSockets<TM>>> {
        Tcp {
            table: self.sockets.tcp_mut(),
            h: stream.h,
        }
    }

    /// The UDP socket `socket`, a [`UdpSocket`] or a [`BootstrapSocket`],
    /// to read: its status, settings and the oldest datagram. Each call
    /// refuses a stale handle with `InvalidHandle`.
    #[inline]
    pub fn udp(&self, socket: &impl BoundUdp) -> Udp<&UdpSockets<UM>> {
        Udp {
            table: self.sockets.udp(),
            h: socket.handle(Here(())),
        }
    }

    /// The UDP socket `socket`, for every call: the reads of [`Self::udp`],
    /// and sends, receives and settings.
    #[inline]
    pub fn udp_mut(&mut self, socket: &impl BoundUdp) -> Udp<UdpTable<'_, UM, R, MB>> {
        let table = UdpTable {
            sockets: self.sockets.udp_mut(),
            iface: self.iface.core(),
        };
        Udp {
            table,
            h: socket.handle(Here(())),
        }
    }

    /// The listener `listener`, to read: the status of the row it listens
    /// on, and its settings.
    #[inline]
    pub const fn listener<'a>(
        &'a self,
        listener: &'a TcpListener,
    ) -> Listener<&'a TcpListener, &'a TcpSockets<TM>> {
        Listener {
            handle: listener,
            table: self.sockets.tcp(),
        }
    }

    /// The listener `listener`, for every call: the reads of
    /// [`Self::listener`], and its settings changed.
    #[inline]
    pub const fn listener_mut<'a>(
        &'a mut self,
        listener: &'a mut TcpListener,
    ) -> Listener<&'a mut TcpListener, TcpCalls<&'a mut TcpSockets<TM>>> {
        Listener {
            handle: listener,
            table: self.sockets.tcp_mut(),
        }
    }

    /// Closes the socket and gives its handle up. A stream closes
    /// gracefully: the FIN goes after the queued data at a later poll, and
    /// its row is free once the connection has closed, which takes further
    /// polls. A listener is removed at once.
    ///
    /// A UDP socket's port is free at once, and what it received and had not
    /// been read is gone. The datagrams it queued are not sent here and not
    /// dropped: the following polls send them in order, after the neighbor's
    /// address is known as for an open socket. Its row is free once each has
    /// gone or been refused (at once when there are none), so until then
    /// [`Self::bind_udp`] may answer `Full`: give [`Limits::udp_sockets`] one more
    /// when a program closes a socket and opens the next before it polls. No
    /// one is told of a datagram refused after the close, or of an ICMP
    /// error about one. A datagram [`Self::send_broadcast`] queued from
    /// 0.0.0.0 is refused once its [`BootstrapSocket`] is closed: poll
    /// before closing it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a socket already closed through a clone of its
    /// handle. The handle comes back in [`SocketError`]. `?` makes an
    /// [`Error`](crate::Error) of it; a program that wants the handle back
    /// takes it out:
    ///
    /// ```
    /// use fictionet_net::{OwnedNet, TcpStream};
    ///
    /// /// Closes the stream, or gives the handle back when it is closed already.
    /// fn close(net: &mut OwnedNet, stream: TcpStream) -> Result<(), TcpStream> {
    ///     net.close(stream).map_err(|refused| refused.into_socket())
    /// }
    /// ```
    pub fn close<S: Socket>(&mut self, socket: S) -> Result<(), SocketError<S, InvalidHandle>> {
        match socket.give_up(Here(()), &mut self.sockets) {
            Ok(()) => Ok(()),
            Err(error) => Err(SocketError::new(socket, error)),
        }
    }

    /// Resets the socket and gives its handle up. A stream's peer gets a
    /// reset, and so does the peer of a connection a listener was taking
    /// (in SYN-RECEIVED); the row is free once the reset is sent or queued.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a socket already closed through a clone of its
    /// handle, which comes back in [`SocketError`]: `net.abort(stream)?` where the function returns an
    /// [`Error`](crate::Error), and `into_socket` for the handle, as for
    /// [`Self::close`].
    pub fn abort<S: TcpSocket>(&mut self, socket: S) -> Result<(), SocketError<S, InvalidHandle>> {
        match socket.reset(Here(()), &mut self.sockets) {
            Ok(()) => Ok(()),
            Err(error) => Err(SocketError::new(socket, error)),
        }
    }

    /// Lets the UDP socket acquire an IPv4 address: as a
    /// [`BootstrapSocket`] it can send from 0.0.0.0 to the limited
    /// broadcast address, and receive replies to an address the interface
    /// does not hold yet (on Ethernet). The socket must be bound to a port
    /// alone, with no address, on a network built
    /// [`acquiring`](Builder::acquiring).
    ///
    /// # Errors
    ///
    /// `NotAcquiring`, `NotAnyIpv4`, `PortShared`, `NotBound` or
    /// `InvalidHandle`; the socket comes back in [`SocketError`].
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn start_bootstrap(
        &mut self,
        socket: UdpSocket,
    ) -> Result<BootstrapSocket, SocketError<UdpSocket, BootstrapError>> {
        match self.sockets.permit_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(BootstrapSocket { h: socket.h }),
            Err(e) => Err(SocketError::new(socket, e)),
        }
    }

    /// Ends IPv4 acquisition: the socket is an ordinary [`UdpSocket`] again,
    /// its binding and queues kept.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle, which comes back in
    /// [`SocketError`].
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn end_bootstrap(
        &mut self,
        socket: BootstrapSocket,
    ) -> Result<UdpSocket, SocketError<BootstrapSocket, InvalidHandle>> {
        match self.sockets.end_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(UdpSocket { h: socket.h }),
            Err(e) => Err(SocketError::new(socket, e)),
        }
    }

    /// Queues `data` from 0.0.0.0 to 255.255.255.255, port `port`.
    ///
    /// # Errors
    ///
    /// As [`Udp::send_to`].
    pub fn send_broadcast(
        &mut self,
        socket: &BootstrapSocket,
        port: u16,
        data: &[u8],
    ) -> Result<(), UdpSendError> {
        self.sockets
            .udp_mut()
            .send_slice(self.iface.core(), socket.h, data, &broadcast(port))
    }

    /// Lends `fill` the `len` octets of a datagram from 0.0.0.0 to
    /// 255.255.255.255, port `port`: `Some` queues it, `None` queues
    /// nothing.
    ///
    /// # Errors
    ///
    /// As [`Udp::send_to`].
    pub fn send_broadcast_with<R2>(
        &mut self,
        socket: &BootstrapSocket,
        port: u16,
        len: usize,
        fill: impl FnOnce(&mut [u8]) -> Option<R2>,
    ) -> Result<Option<R2>, UdpSendError> {
        let (mut udp, iface) = (self.sockets.udp_mut(), self.iface.core());
        view::udp_send_with(&mut udp, iface, socket.h, len, &broadcast(port), fill)
    }
}
