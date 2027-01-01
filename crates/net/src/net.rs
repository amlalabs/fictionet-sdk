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
mod view;

use fictionet_block::Borrowed;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_layer_ip::Memory as IpMemory;
use fictionet_stack::sockets::{
    self, ListenEndpoint, OpenError, SocketSet, TcpCalls, TcpMemory, TcpSockets, UdpMemory,
    UdpSockets, UdpTo, queue_sizes, tcp_fits,
};

pub use builder::{Builder, Capacity};
pub use error::{Error, SocketError};
use handles::private::Here;
pub use handles::{
    BootstrapSocket, BoundUdp, Socket, TcpListener, TcpSocket, TcpStream, UdpSocket,
};
pub use limits::{Layout, Limits};
pub use secrets::Secrets;
pub use view::{Listener, Tcp, Udp, UdpMetadata, UdpTable};

use crate::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use crate::error::{
    AcceptError, AddressRefused, BindError, BootstrapError, ConnectError, GroupError,
    HardwareAddrRefused, InvalidHandle, ListenError, RouteTableFull, UdpSendError,
};
use crate::phy::Device;
use crate::socket::LocalEndpoint;
use crate::socket::tcp::{TcpBuffers, TcpOptions};
use crate::socket::udp::{UdpBuffers, UdpOptions};
use crate::time::{Duration, Instant};
use crate::{
    PollIngressSingleResult, PollResult, Route,
    iface::InterfaceOf,
    memory::{DefaultAllocator, LinkMemory, NoHeap, OwnedIp, OwnedLink, OwnedTcp, OwnedUdp},
};

/// A network of your own: its addresses, its routes and all its sockets.
///
/// [`Net::builder`] makes one, and the [front page](crate) has a first program. The
/// calls that open a socket give you a handle, such as a [`TcpStream`]. To use the socket,
/// give the handle back: `net.tcp_mut(&stream).send(b"hello")`. Nothing moves until you
/// call [`poll`](Self::poll).
///
/// You write its type as [`OwnedNet`]. The type parameters say where its memory is.
pub struct Net<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> {
    iface: InterfaceOf<LM, IM>,
    sockets: SocketSet<TM, UM>,
}

impl<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> Clone for Net<TM, UM, LM, IM>
where
    SocketSet<TM, UM>: Clone,
    InterfaceOf<LM, IM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            iface: self.iface.clone(),
            sockets: self.sockets.clone(),
        }
    }
}

/// Shows the interface's own addresses, and nothing of the sockets.
impl<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> core::fmt::Debug
    for Net<TM, UM, LM, IM>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Net")
            .field("interface", &self.iface)
            .finish_non_exhaustive()
    }
}

/// A network on memory it owns, from the allocator `A`: [`Builder::build`].
pub type OwnedNet<A = DefaultAllocator> =
    Net<OwnedTcp<A>, OwnedUdp<false, A>, OwnedLink<A>, OwnedIp<A>>;
/// A network on memory borrowed for `'a`: [`Builder::build_in`]. The guide
/// [Without a heap](crate::guide::no_heap) shows how to make one.
pub type BorrowedNet<'a> = Net<
    OwnedTcp<Borrowed<'a>, NoHeap>,
    OwnedUdp<false, Borrowed<'a>, NoHeap>,
    OwnedLink<Borrowed<'a>>,
    OwnedIp<Borrowed<'a>>,
>;
/// An [`OwnedNet`] that can ask for its own IPv4 address, with
/// [`Net::start_bootstrap`]: [`Builder::acquiring`], then [`Builder::build`].
pub type AcquiringOwnedNet<A = DefaultAllocator> =
    Net<OwnedTcp<A>, OwnedUdp<true, A>, OwnedLink<A>, OwnedIp<A>>;
/// A [`BorrowedNet`] that can ask for its own IPv4 address, with
/// [`Net::start_bootstrap`]: [`Builder::acquiring`], then [`Builder::build_in`].
pub type AcquiringBorrowedNet<'a> = Net<
    OwnedTcp<Borrowed<'a>, NoHeap>,
    OwnedUdp<true, Borrowed<'a>, NoHeap>,
    OwnedLink<Borrowed<'a>>,
    OwnedIp<Borrowed<'a>>,
>;

impl BorrowedNet<'_> {
    /// Starts to make a network on memory from an allocator. [`Builder::build`] finishes it.
    ///
    /// `hardware` is the address of your network card, or
    /// [`HardwareAddress::Ip`] for a device without one. `secrets` are random values, new
    /// for each network. The other settings are optional, and are calls of the [`Builder`].
    pub const fn builder(hardware: HardwareAddress, secrets: Secrets) -> Builder {
        Builder::new(hardware, secrets, Capacity::NEW)
    }

    /// Starts to make a network in memory that you declare: without a heap.
    /// [`Builder::build_in`] finishes it.
    ///
    /// `hardware` and `secrets` are as for [`builder`](Self::builder). `limits` says how many
    /// sockets of each size there are.
    pub const fn builder_in(
        hardware: HardwareAddress,
        secrets: Secrets,
        limits: Limits<'_>,
    ) -> Builder<false, Limits<'_>> {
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

impl<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> Net<TM, UM, LM, IM> {
    /// Takes the packets that have arrived at `device`, and sends those that are due.
    ///
    /// Nothing moves without it. Call it in a loop, work on your sockets after each
    /// call, and then sleep as [`poll_at`](Self::poll_at) says.
    /// [The main loop](crate::guide::main_loop) shows how.
    ///
    /// `now` is the time of your clock. An earlier time than before does no harm.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::time::Instant;
    ///
    /// let start = std::time::Instant::now();
    /// # for _ in 0..2 {
    /// let now = Instant::from_micros(start.elapsed().as_micros() as i64);
    /// net.poll(now, &mut device);
    /// // Work on the sockets here.
    /// # }
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub fn poll<D: Device + ?Sized>(&mut self, now: Instant, device: &mut D) -> PollResult {
        self.iface.poll(now, device, &mut self.sockets)
    }

    /// When to call [`poll`](Self::poll) next, if no packet arrives before.
    ///
    /// `now` or earlier means at once: there is something to send. `None` means that
    /// nothing happens until a packet arrives or you use a socket.
    ///
    /// If you poll later than that, what was due goes out late. One poll counts a timer
    /// once, however late it is. So a connection that gets no answer, which ends after about
    /// three minutes if you poll in time, can try again at three late polls and end only at
    /// the fourth, even if they are days apart.
    ///
    /// Ask after you have worked on your sockets, since that changes the answer.
    /// [The main loop](crate::guide::main_loop#what-poll_at-tells-you) lists what it
    /// does not know, such as packets that wait in the device.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::LocalPort;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    /// use fictionet_net::time::Instant;
    ///
    /// let now = Instant::ZERO;
    /// net.poll(now, &mut device);
    /// assert_eq!(net.poll_at(now), None);
    ///
    /// let socket = net.bind_udp(LocalPort::Any, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to(b"hello", (ADDRESS, 9))?;
    /// assert_eq!(net.poll_at(now), Some(now)); // a datagram wants to go
    /// # Ok(())
    /// # }
    /// ```
    pub fn poll_at(&mut self, now: Instant) -> Option<Instant> {
        self.iface.poll_at(now, &self.sockets)
    }

    /// How long to sleep before the next [`poll`](Self::poll), if no packet arrives
    /// before.
    ///
    /// It is [`poll_at`](Self::poll_at) as the time left from `now`. `None` means that
    /// nothing happens until a packet arrives or you use a socket.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::time::{Duration, Instant};
    ///
    /// let now = Instant::from_millis(500);
    /// net.poll(now, &mut device);
    /// let sleep = net.poll_delay(now).unwrap_or(Duration::from_secs(60));
    /// # assert_eq!(sleep, Duration::from_secs(60));
    /// # Ok(())
    /// # }
    /// ```
    pub fn poll_delay(&mut self, now: Instant) -> Option<Duration> {
        self.iface.poll_delay(now, &self.sockets)
    }

    /// Takes one packet from `device`, if one has arrived, and sends nothing.
    ///
    /// For a program that wants to look at its sockets after every single packet. Most
    /// programs call [`poll`](Self::poll) instead. Call this until it answers
    /// [`None`](PollIngressSingleResult::None), and then
    /// [`poll_egress`](Self::poll_egress) to send, each time round.
    pub fn poll_ingress_single<D: Device + ?Sized>(
        &mut self,
        now: Instant,
        device: &mut D,
    ) -> PollIngressSingleResult {
        self.iface
            .poll_ingress_single(now, device, &mut self.sockets)
    }

    /// Sends the packets that are due, and takes none.
    ///
    /// The other half of [`poll_ingress_single`](Self::poll_ingress_single).
    pub fn poll_egress<D: Device + ?Sized>(&mut self, now: Instant, device: &mut D) -> PollResult {
        self.iface.poll_egress(now, device, &mut self.sockets)
    }

    /// The hardware address of this network.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.iface.hardware_addr()
    }

    /// Changes the hardware address of this network.
    ///
    /// # Errors
    ///
    /// [`HardwareAddrRefused`]: the address is of the other kind than the device, or on
    /// Ethernet it is all zeros or a multicast one. The old address stays.
    pub const fn set_hardware_addr(
        &mut self,
        addr: HardwareAddress,
    ) -> Result<(), HardwareAddrRefused> {
        self.iface.set_hardware_addr(addr)
    }

    /// The IP addresses that [`set_ip_addrs`](Self::set_ip_addrs) gave this network.
    ///
    /// On Ethernet, an IPv6 address is listed here before it can be used.
    #[must_use]
    pub fn ip_addrs(&self) -> &[Cidr] {
        self.iface.ip_addrs()
    }

    /// Gives this network its IP addresses, in place of those it had.
    ///
    /// Each comes with the length of its prefix: `10.0.0.1/24` also says that every
    /// address that starts with 10.0.0 is on the network's own cable. For all others,
    /// [`set_routes`](Self::set_routes) names a router.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_core::{Address, Cidr};
    /// use std::net::Ipv6Addr;
    ///
    /// let v4 = Address::V4([10, 0, 0, 1]);
    /// let v6 = Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    /// net.set_ip_addrs(&[Cidr::new(v4, 24)?, Cidr::new(v6, 64)?])?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// An IPv4 address can be used at once. So can an IPv6 one, except on Ethernet: there
    /// the network first asks for about a second whether another machine has it. Until
    /// then, sending from it answers `Unaddressable` and binding to it `NotLocal`.
    ///
    /// # Errors
    ///
    /// [`AddressRefused`], and the old addresses stay:
    ///
    /// - there are more than four addresses of one family;
    /// - one is not the address of a single machine, such as a multicast or broadcast
    ///   address, or is one of the loopback addresses, such as 127.0.0.1;
    /// - one is an IPv6 address, and the device takes less than 1280 bytes.
    ///
    /// # RFCs
    ///
    /// RFC 1122 section 3.2.1.3 and RFC 4291 sections 2.5 and 2.7 say which addresses a
    /// host may have, RFC 4862 section 5.4 describes the question on Ethernet, and RFC
    /// 8200 section 5 sets the 1280 bytes.
    pub fn set_ip_addrs(&mut self, cidrs: &[Cidr]) -> Result<(), AddressRefused> {
        self.iface.set_ip_addrs(cidrs, &mut self.sockets)
    }

    /// The routes of this network.
    #[must_use]
    pub fn routes(&self) -> crate::RouteList {
        self.iface.routes()
    }

    /// Says which routers lead to addresses outside this network's own cable, in place of
    /// the routes it had.
    ///
    /// [`Route`] has an example. The routes count at once, also for what already waits to
    /// be sent: it stays, and goes by them at the next [`poll`](Self::poll). When there are
    /// several routes to everything, the first is used, and the next one if its router does
    /// not answer. A route through 0.0.0.0 leads nowhere: the others are used as if it were
    /// not there.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_core::Address;
    /// use fictionet_net::Route;
    /// use std::net::Ipv4Addr;
    ///
    /// let router = Ipv4Addr::new(10, 0, 0, 254);
    /// net.set_routes(&[Route::new_ipv4_gateway(router)])?;
    ///
    /// let far = Address::V4([192, 0, 2, 1]);
    /// assert_eq!(net.source_address(far), Some(ADDRESS));
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`RouteTableFull`], and the old routes stay: there are more than
    /// [`IFACE_MAX_ROUTE_COUNT`](crate::IFACE_MAX_ROUTE_COUNT), or a router's address is a
    /// loopback, multicast or IPv6 unspecified one.
    pub fn set_routes(&mut self, routes: &[Route]) -> Result<(), RouteTableFull> {
        self.iface.set_routes(routes, &mut self.sockets)
    }

    /// Which of its own addresses this network would send from to reach `destination`.
    ///
    /// `None`: it has no address of that family that can be used now. An answer does not say
    /// that `destination` can be reached: routes don't count here.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// assert_eq!(net.source_address(fictionet_core::Address::V4([10, 0, 0, 7])), Some(ADDRESS));
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn source_address(&self, destination: Address) -> Option<Address> {
        self.iface.get_source_address(&destination)
    }

    /// Starts to receive what is sent to the multicast group `addr`.
    ///
    /// A UDP socket bound to the port, without an address, then gets the datagrams. The
    /// next polls tell the routers of the group.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// let group = std::net::Ipv4Addr::new(224, 0, 0, 251);
    /// net.join_multicast_group(group)?;
    /// assert!(net.has_multicast_group(group));
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`GroupError`]: the network did not join, because
    ///
    /// - `addr` is no multicast group, or one that every machine is in already;
    /// - it is an IPv6 group and the device takes less than 1280 bytes;
    /// - the network is in 8 groups of that family;
    /// - together with the groups that it left since the last poll, it would be 17. The next
    ///   poll with room in the device tells the routers of those, and then it can join.
    pub fn join_multicast_group(&mut self, addr: impl Into<Address>) -> Result<(), GroupError> {
        if self.iface.join_multicast_group(addr) {
            Ok(())
        } else {
            Err(GroupError)
        }
    }

    /// Stops receiving what is sent to the multicast group `addr`.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// let group = fictionet_core::Address::V4([239, 1, 2, 3]);
    /// net.join_multicast_group(group)?;
    /// assert!(net.has_multicast_group(group));
    /// net.leave_multicast_group(group)?;
    /// assert!(!net.has_multicast_group(group));
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`GroupError`]: the network had not joined it.
    pub fn leave_multicast_group(&mut self, addr: impl Into<Address>) -> Result<(), GroupError> {
        if self.iface.leave_multicast_group(addr) {
            Ok(())
        } else {
            Err(GroupError)
        }
    }

    /// Whether this network has joined the multicast group `addr`.
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<Address>) -> bool {
        self.iface.has_multicast_group(addr)
    }

    /// Lets this network answer for addresses that it does not have. It is off at first.
    ///
    /// When it is on, the network takes a packet for any address whose route goes through one
    /// of its own addresses. Of several routes to an address, the one that is used counts: see
    /// [`set_routes`](Self::set_routes). Use it to stand in for a whole range of addresses. An
    /// ordinary machine never does this (RFC 1122 section 3.2.1.3).
    pub fn set_any_ip(&mut self, any_ip: bool) {
        self.iface.set_any_ip(any_ip, &mut self.sockets);
    }

    /// Whether [`set_any_ip`](Self::set_any_ip) is on.
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.iface.any_ip()
    }

    /// The longest packet this network takes, in bytes: see
    /// [`Builder::receive_limit`].
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.iface.receive_limit()
    }

    /// Drops received packets longer than `limit` bytes: see
    /// [`Builder::receive_limit`].
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.iface.set_receive_limit(limit);
    }

    /// How long this network waits for the missing pieces of a packet that was cut.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        self.iface.reassembly_timeout()
    }

    /// Sets how long this network waits for the missing pieces of a packet that was cut.
    /// After that it drops the pieces it has. The default is 60 seconds.
    ///
    /// This is for IPv4. For IPv6 it is always 60 seconds (RFC 8200 section 4.5). A time
    /// under a millisecond changes nothing.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::time::Duration;
    ///
    /// net.set_reassembly_timeout(Duration::from_secs(5));
    /// assert_eq!(net.reassembly_timeout(), Duration::from_secs(5));
    /// # Ok(())
    /// # }
    /// ```
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.iface.set_reassembly_timeout(timeout);
    }

    /// Tells this network that the machine at `neighbor` has the network card `link`.
    ///
    /// The network normally finds that out by asking on the cable. A DHCP server needs
    /// this call: it has to answer a client that has no address yet, and so can't be asked
    /// (RFC 2131 section 4.1). Call it before each answer.
    ///
    /// No call says which card a datagram came from. A DHCP client writes its own into
    /// the request.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::address::EthernetAddress;
    ///
    /// // From the client's request: its card, and the address you give it.
    /// let card = EthernetAddress([2, 0, 0, 0, 0, 7]);
    /// let given = [10, 0, 0, 7].into();
    /// net.learn_neighbor(given, card);
    /// # Ok(())
    /// # }
    /// ```
    pub fn learn_neighbor(&mut self, neighbor: Ipv4Address, link: EthernetAddress) {
        self.iface.learn_neighbor(neighbor, link, &mut self.sockets);
    }

    /// The longest UDP datagram this network can receive and send between two addresses, in
    /// that order.
    ///
    /// Both count the 8 bytes of the UDP header, so the data is 8 bytes less.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// let other = fictionet_core::Address::V4([10, 0, 0, 7]);
    /// let (_, send) = net.udp_max_sizes(ADDRESS, other, 0);
    /// let most_data = send - 8;
    /// assert_eq!(most_data, 1472); // on a network of 1500 bytes
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn udp_max_sizes(&self, local: Address, remote: Address, tos: u8) -> (usize, usize) {
        self.iface.udp_max_sizes(local, remote, tos)
    }

    /// The interface and the socket set, for this crate's tests of the set.
    #[cfg(test)]
    pub(crate) const fn split(&mut self) -> (&mut InterfaceOf<LM, IM>, &mut SocketSet<TM, UM>) {
        (&mut self.iface, &mut self.sockets)
    }

    /// Opens a TCP port. [`accept`](Self::accept) then gives you the clients that connect
    /// to it.
    ///
    /// `local` is a port, or an address of this network and a port. The address is not
    /// checked: with one that the network does not have, no client ever comes.
    ///
    /// `backlog` is how many clients can wait until you accept them. One that comes when so
    /// many wait is refused. Each of them has its own socket, with buffers of the sizes
    /// `buffers`, and all of that memory is taken here: clients that come take none.
    ///
    /// Every connection made to the port has these buffers and the settings `options`.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    /// use fictionet_net::time::Duration;
    ///
    /// let mut http = net.listen(80, 16, TcpBuffers::new(), TcpOptions::new())?;
    ///
    /// let small = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
    /// let options = TcpOptions::new().keep_alive(Some(Duration::from_secs(30)));
    /// let mut local_only = net.listen((ADDRESS, 8080), 1, small, options)?;
    /// # net.accept(&mut http)?;
    /// # net.accept(&mut local_only)?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// Every socket is then as it was. A table that grew for the call stays grown.
    ///
    /// - [`ListenError::Full`]: there is no memory for one of the `backlog` sockets. The
    ///   allocator refused it, or fewer sockets of the [`Limits`] are free and large enough.
    /// - [`ListenError::Unaddressable`]: the port is 0.
    /// - [`ListenError::InvalidOption`]: the backlog or the hop limit is 0, or a buffer is
    ///   longer than half of `usize::MAX`.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn listen(
        &mut self,
        local: impl Into<ListenEndpoint>,
        backlog: usize,
        buffers: TcpBuffers,
        options: TcpOptions,
    ) -> Result<TcpListener, ListenError> {
        match self
            .sockets
            .listen(local.into(), backlog, &buffers, &options)
        {
            Ok(listening) => Ok(TcpListener { listening }),
            Err(OpenError::Full) => Err(ListenError::Full),
            Err(OpenError::Unaddressable) => Err(ListenError::Unaddressable),
            Err(OpenError::InvalidOption) => Err(ListenError::InvalidOption),
        }
    }

    /// Starts a TCP connection to `remote`, and returns before the other side has answered.
    ///
    /// You can [`send`](Tcp::send) at once: the data waits until the connection is open. If
    /// the other side refuses, [`recv`](Tcp::recv) tells you.
    ///
    /// `local` is the port on this side. A client lets the network choose:
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any). The connection has buffers of the
    /// sizes `buffers` until it has ended.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::LocalPort;
    /// use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    /// use fictionet_net::time::Duration;
    ///
    /// let server = ADDRESS;
    /// let options = TcpOptions::new().timeout(Some(Duration::from_secs(5)));
    /// let stream = net.connect((server, 80), LocalPort::Any, TcpBuffers::new(), options)?;
    /// net.tcp_mut(&stream).send(b"GET / HTTP/1.0\r\n\r\n")?;
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// Don't close the connection before the other side has answered: that drops the data. It
    /// is open when [`TcpStatus::may_send`](crate::socket::tcp::TcpStatus::may_send) is true.
    ///
    /// # Errors
    ///
    /// These come at once, and every socket is then as it was. A table that grew for the
    /// call stays grown. That the other side refuses, or never answers, is no error of this
    /// call.
    ///
    /// - [`ConnectError::Full`]: there is no memory for the socket. The allocator refused it,
    ///   or no socket of the [`Limits`] is free and large enough.
    /// - [`ConnectError::Unaddressable`]: a port is 0, `remote` is not the address of a
    ///   single machine or is a loopback address such as 127.0.0.1, this network has no
    ///   address of its family, or no route leads there.
    /// - [`ConnectError::InvalidState`]: there already is a connection between the same two
    ///   addresses and ports.
    /// - [`ConnectError::InvalidOption`]: the hop limit is 0, or a buffer is longer than half
    ///   of `usize::MAX`.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn connect(
        &mut self,
        remote: impl Into<Endpoint>,
        local: impl Into<LocalEndpoint>,
        buffers: TcpBuffers,
        options: TcpOptions,
    ) -> Result<TcpStream, ConnectError> {
        let remote = remote.into();
        let local = local.into();
        if !tcp_fits(&buffers) {
            return Err(ConnectError::InvalidOption);
        }
        let Ok(h) = self.sockets.add_tcp(&buffers) else {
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

    /// Opens a UDP socket. It can send to any address, and receives what is sent to its
    /// port, also when it was sent to every machine on the cable.
    ///
    /// A server names its port. A client lets the network choose one:
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any). The socket has queues of the sizes
    /// `buffers` until it is closed.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::LocalPort;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    /// # use fictionet_net::time::Instant;
    ///
    /// let many = UdpBuffers::new().datagrams(64);
    /// let server = net.bind_udp(7000, many, UdpOptions::new())?;
    /// let neighbors_only = UdpOptions::new().hop_limit(Some(1));
    /// let client = net.bind_udp(LocalPort::Any, UdpBuffers::new(), neighbors_only)?;
    /// net.udp_mut(&client).send_to(b"hello", (ADDRESS, 7000))?;
    /// # net.poll(Instant::ZERO, &mut device);
    /// # net.poll(Instant::ZERO, &mut device);
    /// # assert_eq!(net.udp_mut(&server).recv_from(&mut [0; 9])?.0, 5);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// Every socket is then as it was. A table that grew for the call stays grown.
    ///
    /// - [`BindError::Full`]: there is no memory for the socket. The allocator refused it, or
    ///   no socket of the [`Limits`] is free and large enough. A closed socket counts until
    ///   its last datagrams have gone.
    /// - [`BindError::InUse`]: another socket has the port.
    /// - [`BindError::NotLocal`]: this network does not have the address. So it answers for
    ///   0.0.0.0 too: to receive on every address, give the port alone.
    /// - [`BindError::Unaddressable`]: the port is 0, or no port is free.
    /// - [`BindError::InvalidOption`]: the hop limit is 0, or a size is one that
    ///   [`UdpBuffers`] does not allow.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn bind_udp(
        &mut self,
        local: impl Into<LocalEndpoint>,
        buffers: UdpBuffers,
        options: UdpOptions,
    ) -> Result<UdpSocket, BindError> {
        let local = local.into();
        if !queue_sizes(&buffers).fit() {
            return Err(BindError::InvalidOption);
        }
        let Ok(h) = self.sockets.add_udp(&buffers) else {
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

    /// Gives you the next client that has connected to `listener`, or `None` when there is
    /// none.
    ///
    /// Call it after each [`poll`](Self::poll) until it gives `None`. It never waits. Each
    /// client you take makes room for another.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// # use fictionet_net::socket::LocalPort;
    /// # use fictionet_net::time::Instant;
    /// # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    /// # let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    /// let mut listener = net.listen(80, 1, buffers, options)?;
    /// # let client = net.connect((ADDRESS, 80), LocalPort::Any, buffers, options)?;
    /// # for ms in 0..5 { net.poll(Instant::from_millis(ms), &mut device); }
    ///
    /// // After each poll:
    /// if let Some(stream) = net.accept(&mut listener)? {
    ///     net.tcp_mut(&stream).send(b"welcome")?;
    /// #   assert!(net.tcp(&client).status()?.may_send);
    /// #   return Ok(());
    /// }
    /// # unreachable!();
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// A client may have sent something and left again before you take it. You still get
    /// the connection, can read what it sent, and then see the end. Only a connection that
    /// timed out with nothing to read is not given to you.
    ///
    /// The connection keeps the socket that the listener had, and the listener takes a new
    /// one. When there is no memory for that, fewer clients can wait until there is some and
    /// you call `accept` again.
    ///
    /// # Errors
    ///
    /// - [`AcceptError::InvalidHandle`]: the listener was closed.
    /// - [`AcceptError::InvalidState`]: no client waits, and a place whose client is gone
    ///   cannot take another, since this network has opened as many connections as it can
    ///   number.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn accept(&mut self, listener: &mut TcpListener) -> Result<Option<TcpStream>, AcceptError> {
        let accepted = self.sockets.accept(&mut listener.listening)?;
        Ok(accepted.map(|h| TcpStream { h }))
    }

    /// Looks at a TCP connection: its status, its settings, and the data that has arrived.
    ///
    /// To send, receive or change something, use [`tcp_mut`](Self::tcp_mut).
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// let status = net.tcp(&client).status()?;
    /// assert!(status.may_send);
    /// # let _ = (&mut net, &mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub const fn tcp(&self, stream: &TcpStream) -> Tcp<&TcpSockets<TM>> {
        Tcp {
            table: self.sockets.tcp(),
            h: stream.h,
        }
    }

    /// Uses a TCP connection: every call of [`Tcp`] is on what this gives.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// let mut tcp = net.tcp_mut(&client);
    /// tcp.send(b"hello")?;
    /// tcp.shutdown()?; // nothing more to send, but we still read
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub const fn tcp_mut(&mut self, stream: &TcpStream) -> Tcp<TcpCalls<&mut TcpSockets<TM>>> {
        Tcp {
            table: self.sockets.tcp_mut(),
            h: stream.h,
        }
    }

    /// Looks at a UDP socket: its status, its settings, and the oldest datagram.
    ///
    /// To send or receive, use [`udp_mut`](Self::udp_mut).
    #[inline]
    pub fn udp(&self, socket: &impl BoundUdp) -> Udp<&UdpSockets<UM>> {
        Udp {
            table: self.sockets.udp(),
            h: socket.handle(Here(())),
        }
    }

    /// Uses a UDP socket: every call of [`Udp`] is on what this gives.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// # use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// let mut udp = net.udp_mut(&socket);
    /// udp.send_to(b"hello", (ADDRESS, 9000))?;
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub fn udp_mut(&mut self, socket: &impl BoundUdp) -> Udp<UdpTable<'_, UM, LM, IM>> {
        let table = UdpTable {
            sockets: self.sockets.udp_mut(),
            iface: self.iface.core(),
        };
        Udp {
            table,
            h: socket.handle(Here(())),
        }
    }

    /// Looks at a listener: whether it can take a client now, and its settings.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    /// let listener = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new())?;
    /// if !net.listener(&listener).is_listening()? {
    ///     println!("busy: the next client is refused");
    /// }
    /// # Ok(())
    /// # }
    /// ```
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

    /// Uses a listener: this is where you change its settings.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
    /// use fictionet_net::time::Duration;
    ///
    /// let mut listener = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new())?;
    /// // Each connection made to this port ends when its client is silent for too long.
    /// net.listener_mut(&mut listener).set_options(
    ///     TcpOptions::new()
    ///         .keep_alive(Some(Duration::from_secs(30)))
    ///         .timeout(Some(Duration::from_secs(60))),
    /// )?;
    /// # Ok(())
    /// # }
    /// ```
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

    /// Closes a socket and takes its handle.
    ///
    /// - **A connection** first sends what is waiting, then tells the other side that no
    ///   more comes. You can't read from it any more. To go on reading, call
    ///   [`shutdown`](Tcp::shutdown) instead.
    /// - **A listener** stops at once.
    /// - **A UDP socket** gives its port back at once. Datagrams that wait to be sent
    ///   still go. Those you have not read are lost.
    ///
    /// All that is sent at the next polls, so keep polling. While the other side has not
    /// answered [`connect`](Self::connect), this gives the connection up and drops the data
    /// that waits. RFC 9293 section 3.10.4 asks for that, and for an error too, which no call
    /// gives you. So wait until [`may_send`](crate::socket::tcp::TcpStatus::may_send) is true.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// net.tcp_mut(&client).send(b"goodbye")?;
    /// net.close(client)?;
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// The socket is free for another use only after the end:
    /// [the TCP guide](crate::guide::tcp#how-a-connection-ends) says when. A UDP socket is
    /// free once its last datagram has gone.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed before, through a clone of its handle.
    /// [`SocketError`] gives you the handle back.
    ///
    /// # UDP datagrams after the close
    ///
    /// Nothing tells you when one of them can't be sent. Those of
    /// [`send_broadcast`](Self::send_broadcast) are lost: poll before you close a
    /// [`BootstrapSocket`].
    pub fn close<S: Socket>(&mut self, socket: S) -> Result<(), SocketError<S, InvalidHandle>> {
        match socket.give_up(Here(()), &mut self.sockets) {
            Ok(()) => Ok(()),
            Err(error) => Err(SocketError::new(socket, error)),
        }
    }

    /// Cuts a TCP connection at once and takes its handle.
    ///
    /// Data that waits is dropped, and the other side gets
    /// [`RecvError::Reset`](crate::error::RecvError::Reset). For a normal end, use
    /// [`close`](Self::close).
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// use fictionet_net::error::RecvError;
    /// use fictionet_net::time::Instant;
    ///
    /// net.abort(client)?;
    /// # for ms in 5..9 {
    /// net.poll(Instant::from_millis(ms), &mut device);
    /// # }
    ///
    /// let mut buffer = [0; 64];
    /// assert_eq!(net.tcp_mut(&server).recv(&mut buffer), Err(RecvError::Reset));
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// A listener stops, and a client it was just taking is cut off.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed before, through a clone of its handle.
    /// [`SocketError`] gives you the handle back.
    pub fn abort<S: TcpSocket>(&mut self, socket: S) -> Result<(), SocketError<S, InvalidHandle>> {
        match socket.reset(Here(()), &mut self.sockets) {
            Ok(()) => Ok(()),
            Err(error) => Err(SocketError::new(socket, error)),
        }
    }

    /// Lets a UDP socket ask for this network's own IPv4 address, as a DHCP client does.
    ///
    /// DHCP is how a machine that has just started gets its address: it asks every machine
    /// on the cable, and a server answers with an address to use. This call lets the
    /// question out and the answer in. The messages, and the call of
    /// [`set_ip_addrs`](Self::set_ip_addrs) with the answer, are up to you.
    ///
    /// The [`BootstrapSocket`] can send to every machine on the cable while the network has
    /// no address, with [`send_broadcast`](Self::send_broadcast). On Ethernet it also
    /// receives answers to an address that the network does not have yet.
    ///
    /// The socket has to be bound to a port without an address, and the network built with
    /// [`acquiring`](Builder::acquiring).
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # use fictionet_net::phy::{Loopback, Medium};
    /// # use fictionet_net::time::Instant;
    /// # use fictionet_net::address::{EthernetAddress, HardwareAddress};
    /// # use fictionet_net::Net;
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut device = Loopback::new(Medium::Ethernet);
    /// # let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1]));
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let mut net = Net::builder(hardware, secrets()?)
    ///     .acquiring()
    ///     .build(&mut device, Instant::ZERO)?;
    ///
    /// let socket = net.bind_udp(68, UdpBuffers::new(), UdpOptions::new())?;
    /// let socket = net.start_bootstrap(socket)?;
    /// net.send_broadcast(&socket, 67, b"a DHCP request")?;
    /// // Poll, read the answer, and call `set_ip_addrs` with the address. Then:
    /// let socket = net.end_bootstrap(socket)?;
    /// # net.close(socket)?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`BootstrapError`] says what is missing. [`SocketError`] gives you the socket back.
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

    /// Makes an ordinary [`UdpSocket`] of a [`BootstrapSocket`] again. It keeps its port
    /// and the datagrams that wait in it.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed before, through a clone of its handle.
    /// [`SocketError`] gives you the handle back.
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

    /// Sends `data` to port `port` of every machine on the cable, while this network has no
    /// address of its own. It works when the network has one, too.
    ///
    /// It goes from 0.0.0.0 to 255.255.255.255. Through a clone of the handle after
    /// [`end_bootstrap`](Self::end_bootstrap) it goes from this network's own address, and is
    /// [`UdpSendError::Unaddressable`] while the network has none.
    /// [`start_bootstrap`](Self::start_bootstrap) has an example.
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

    /// As [`send_broadcast`](Self::send_broadcast), but `fill` writes the `len` bytes of the
    /// datagram where they are sent from, without a copy.
    ///
    /// When `fill` answers `None`, nothing is sent.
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
