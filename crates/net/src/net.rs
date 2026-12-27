//! Sockets on a network you poll, in the shape of smoltcp and lwIP.
//!
//! One [`Net`] holds the interface and every socket, and the program holds
//! small handles that name them. Every call is on the network:
//! `net.listen(..)`, `net.accept(&mut listener)`,
//! `net.tcp_mut(&stream).send(..)`, `net.tcp(&stream).status()`,
//! `net.close(stream)`.
//!
//! # A network
//!
//! [`Net::builder`] starts a network from a [`Config`], which holds the
//! hardware address and the secret entropy sources, each drawn by the
//! program from its platform's randomness. The [`Builder`] says how many
//! sockets and how large their buffers (`.tcp(..)`, `.udp(..)`, or a whole
//! [`Limits`]), then makes the network: `.build(..)` allocates the memory
//! once; `.build_in(..)` takes memory the program hands in, which
//! [`net_storage!`](crate::net_storage) declares. Nothing is allocated
//! after, and no table grows.
//!
//! Every socket takes one row of its table: `.tcp(4, ..)` is
//! four TCP rows, shared by listeners and connections. A listener holds a
//! row while it listens, and each accepted connection takes the row it
//! was accepted on, so a server with one listener and four open
//! connections needs five TCP rows.
//!
//! # Handles
//!
//! [`TcpListener`], [`TcpStream`], [`UdpSocket`] and [`BootstrapSocket`]
//! each name one socket the network owns. They carry no lifetime. Each is a
//! place in its own network's table with the row's generation: a handle
//! whose socket was closed is refused with [`Error::InvalidHandle`] and never
//! reaches the row's next socket. Using a handle on another network is the
//! program's mistake, as in smoltcp: it names whatever socket has that place
//! there.
//!
//! **A socket stays open until `net.close(handle)`.** Dropping a handle
//! does not close its socket; the compiler warns on a handle left unused.
//! [`Net::close`] takes the handle: a stream closes gracefully, its FIN
//! sent after the queued data at a later poll, and its row is free once
//! the connection has closed, which takes further polls; a listener is
//! removed at once. A UDP socket's port is free at once; the datagrams it
//! queued go at the following polls, and its row is free once each has gone
//! or been refused, at once when there are none. [`Net::abort`] resets a
//! stream. A refused close gives the handle back in [`SocketError`].
//!
//! Dropping the `Net` drops every socket with it and sends nothing: no FIN
//! and no reset leave, so a peer learns of it only by its own timeouts.
//! Close the streams and poll until they have closed first.
//!
//! # A copy of a network
//!
//! `net.clone()` copies a network on memory it owns ([`OwnedNet`]), at any
//! moment, open connections included. The two are separate: nothing done to
//! one changes the other, and the same calls give the same results on both.
//! A handle made before the copy names the same socket in each. The clone
//! allocates memory of its own.
//!
//! - **Handles.** A handle has `clone` as well, so that each copy of the
//!   network has its own handle: the clone names the same socket. Two clones
//!   of one listener used on the same network can both accept the same
//!   connection.
//! - **Randomness.** The keys and random streams are copied too, so both
//!   draw the same values next: sequence numbers, ephemeral ports, neighbour
//!   discovery's delays. Put both on one real network and an outsider who
//!   sees one can predict the other.
//! - **Frames outside the network.** Frames the device holds are not the
//!   network's. A [`Loopback`](crate::phy::Loopback) has `clone` as well:
//!   copy it at the same moment and the frames on their way are in both.
//!
//! A network on memory the program hands it ([`BorrowedNet`]) has no
//! `clone`: there is no second memory to copy into.
//!
//! # Errors
//!
//! Every call returns [`Error`] (or [`SocketError`], which `?` turns into
//! `Error`). `Error` prints a short sentence with `{}` and is a
//! [`core::error::Error`]. [`UdpMetadata`], [`IpEndpoint`] and
//! [`IpAddress`] print with `{}`; the stack's own `Endpoint` (the ends in
//! a `TcpStatus`) prints as one with `IpEndpoint::from(e)`.
//!
//! # Questions every port asks
//!
//! - **An empty receive.** On a connection with nothing ready, also before
//!   its handshake is done (RFC 9293 section 3.10.3), TCP `recv` and
//!   `peek_slice` give `Ok(0)` and `peek` an empty slice; the in-place
//!   `recv_with` and `fill_buf` give `Err(WouldBlock)`. UDP
//!   `recv_from`, `recv_from_with` and `peek` give `Err(WouldBlock)` when no
//!   datagram waits.
//! - **The end of a connection.** What was received in order stays readable
//!   until it is read or the handle is given up, also once `status()?.state`
//!   is [`State::Closed`](crate::socket::tcp::State::Closed). After it
//!   every read gives the end, the same each time: `Err(Finished)` when the
//!   peer closed its side, else `Err(Reset)`, `Err(Refused)` or
//!   `Err(TimedOut)`. Linux's `recv` gives such an error once and then 0.
//! - **When a connection is open.** `status()?.may_send` turns true when
//!   the handshake is done (`state` is then
//!   [`State::Established`](crate::socket::tcp::State::Established)), as in
//!   smoltcp; `can_send` adds that the send buffer has room.
//! - **A refused or failed connect.** `connect` only queues the SYN. A
//!   reset from the peer leaves `status()?.state` at
//!   [`State::Closed`](crate::socket::tcp::State::Closed)
//!   with `may_send` never set, and a read gives `Err(Refused)`; an ICMP
//!   error is in `take_error()`, and with a user timeout set
//!   (`options.timeout`) the connection closes when it runs out
//!   (`Err(TimedOut)`). The handle stays valid: close it.
//! - **Port 0.** `connect(remote, 0)` and `bind_udp(0)` take an ephemeral
//!   local port; `listen(0)` is refused with `Unaddressable`.
//! - **A UDP port in use.** A second `bind_udp` on a port another socket
//!   holds for the address is `InUse`, and one to an address the interface
//!   does not hold `NotLocal`, as Linux answers.
//! - **Short writes.** TCP `send` queues what fits and gives the count,
//!   zero when the buffer is full. `send_queue` in the status counts octets
//!   sent and not yet acknowledged as well as those not yet sent.
//!
//! # Example: an echo server
//!
//! An accept loop that echoes each line and closes the connections the
//! client finished, with a client on the same network to talk to it.
//!
//! ```
//! use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
//! use fictionet_net::{Error, Net, Config, TcpStream};
//!
//! fn main() -> Result<(), Error> {
//!     let mut device = Loopback::new(Medium::Ip);
//!     // Draw each source from your platform's secure randomness.
//!     let config = Config::new(
//!         HardwareAddress::Ip,
//!         IsnKey::new([1; 32]),
//!         PortSource::new([2; 32]),
//!         LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//!         Ipv4IdKey::new([6; 32]),
//!     );
//!     // The listener, one connection, and the client: three rows.
//!     let mut net = Net::builder(config).tcp(3, 4096, 4096).build(&mut device, Instant::ZERO)?;
//!     let address = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)?;
//!     net.set_ip_addrs(&[address])?;
//!
//!     let mut listener = net.listen(7)?;
//!     let mut conns: Vec<TcpStream> = Vec::new();
//!     let client = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 7), 0)?;
//!     let (mut sent, mut echoed, mut client_closed) = (false, Vec::new(), false);
//!     let mut scratch = [0; 512];
//!
//!     for ms in 0..200 {
//!         net.poll(Instant::from_millis(ms), &mut device);
//!
//!         // The server: take each new connection, echo, close finished ones.
//!         if let Some(conn) = net.accept(&mut listener)? {
//!             conns.push(conn);
//!         }
//!         let mut i = 0;
//!         while i < conns.len() {
//!             let mut tcp = net.tcp_mut(&conns[i]);
//!             // One run of the ready octets: `consume` takes no more.
//!             let n = match tcp.fill_buf() {
//!                 Ok(data) => {
//!                     let n = data.len().min(scratch.len());
//!                     scratch[..n].copy_from_slice(&data[..n]);
//!                     n
//!                 }
//!                 Err(_) => 0,
//!             };
//!             let sent = tcp.send(&scratch[..n])?;
//!             tcp.consume(sent)?;
//!             let status = tcp.status()?;
//!             if status.may_recv || status.send_queue > 0 {
//!                 i += 1;
//!             } else {
//!                 // The client closed and everything was echoed.
//!                 net.close(conns.swap_remove(i))?;
//!             }
//!         }
//!
//!         // The client: one line, read the echo, then close.
//!         let mut c = net.tcp_mut(&client);
//!         if !sent && c.status()?.may_send {
//!             sent = c.send(b"hello\n")? == 6;
//!         }
//!         if sent {
//!             match c.recv(&mut scratch) {
//!                 Ok(n) => echoed.extend_from_slice(&scratch[..n]),
//!                 Err(Error::Finished) => {} // the server closed its side
//!                 Err(e) => return Err(e),
//!             }
//!         }
//!         if echoed == b"hello\n" && !client_closed {
//!             c.shutdown()?;
//!             client_closed = true;
//!         }
//!         if client_closed && conns.is_empty() {
//!             break;
//!         }
//!     }
//!     assert_eq!(echoed, b"hello\n");
//!     assert!(conns.is_empty(), "the finished connection was closed");
//!     net.close(client)?;
//!     net.close(listener)?;
//!     Ok(())
//! }
//! ```
//!
//! # What the compiler refuses
//!
//! A closed handle is gone:
//!
//! ```compile_fail,E0382
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::{HardwareAddress, IpAddress, IpEndpoint};
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # );
//! # let mut net = Net::builder(config).tcp(1, 2048, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80), 0).unwrap();
//! net.close(s).unwrap();
//! let _ = net.tcp_mut(&s).send(b"x"); // refused: `s` moved into close
//! ```
//!
//! A listener is not a stream:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # );
//! # let mut net = Net::builder(config).tcp(1, 2048, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let l = net.listen(80).unwrap();
//! let _ = net.tcp_mut(&l).send(b"x"); // refused: a listener is not a stream
//! ```
//!
//! Only a [`BootstrapSocket`] sends from 0.0.0.0:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let mut net = Net::builder(config).udp(1, 2, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let u = net.bind_udp(68).unwrap();
//! let _ = net.send_broadcast(&u, 67, b"x"); // refused: needs a BootstrapSocket
//! ```
//!
//! A view that reads cannot send:
//!
//! ```compile_fail,E0599
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::{HardwareAddress, IpAddress, IpEndpoint};
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # );
//! # let mut net = Net::builder(config).tcp(1, 2048, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80), 0).unwrap();
//! let _ = net.tcp(&s).send(b"x"); // refused: `tcp` reads; `tcp_mut` sends
//! ```
//!
//! Nor change a listener's settings:
//!
//! ```compile_fail,E0599
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # );
//! # let mut net = Net::builder(config).tcp(1, 2048, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let l = net.listen(80).unwrap();
//! let o = net.listener(&l).options().unwrap();
//! let _ = net.listener(&l).set_options(&o); // refused: `listener_mut` changes it
//! ```
//!
//! A view lends the socket's buffers in place, so the network cannot poll
//! while a borrow of them lives:
//!
//! ```compile_fail,E0502
//! # use fictionet_net::{Net, Config};
//! # use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::{HardwareAddress, IpAddress, IpEndpoint};
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # );
//! # let mut net = Net::builder(config).tcp(1, 2048, 2048).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80), 0).unwrap();
//! let tcp = net.tcp(&s);
//! let data = tcp.peek(64).unwrap();
//! net.poll(Instant::ZERO, &mut device); // refused: `data` borrows the network
//! let _ = data.len();
//! ```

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
mod config;
mod error;
mod handles;
mod limits;
mod storage;
mod view;

use fictionet_stack::sockets::{
    Endpoint, ListenEndpoint, Listening, SocketSet, TcpHandle, TcpMemory, TcpSockets, UdpHandle,
    UdpMemory, UdpSockets, UdpTo,
};

pub use builder::Builder;
pub use config::Config;
pub use error::{Error, SocketError};
use handles::private::Here;
pub use handles::{
    BootstrapSocket, BoundUdp, Socket, TcpListener, TcpSocket, TcpStream, UdpSocket,
};
pub use limits::Limits;
pub use view::{Listener, Tcp, Udp, UdpMetadata, UdpTable};

use crate::iface::{
    BorrowTcp, BorrowUdp, Config as InterfaceConfig, InterfaceOf, PollIngressSingleResult,
    PollResult, Route, STANDARD_MESSAGES, STANDARD_REASSEMBLY, SetKeys, UdpPortSource,
};
#[cfg(feature = "alloc")]
use crate::iface::{OwnedTcp, OwnedUdp};
use crate::phy::Device;
use crate::socket::tcp::TcpOptions;
use crate::socket::udp::UdpOptions;
use crate::time::{Duration, Instant};
use crate::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, IpListenEndpoint, Ipv4Address,
};

/// Runs its closure when dropped: gives a row just taken back when the
/// caller's settings closure panics. Forgotten once that closure has returned.
struct OnUnwind<F: FnMut()>(F);

impl<F: FnMut()> Drop for OnUnwind<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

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

/// A network on memory it owns: [`Builder::build`].
#[cfg(feature = "alloc")]
pub type OwnedNet = Net<OwnedTcp, OwnedUdp<false>>;
/// A network on memory borrowed for `'a`: [`Builder::build_in`].
pub type BorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, false>>;
/// A network on memory it owns whose UDP sockets may acquire the
/// interface's IPv4 address: [`Builder::acquiring`], then
/// [`Builder::build`].
#[cfg(feature = "alloc")]
pub type AcquiringOwnedNet = Net<OwnedTcp, OwnedUdp<true>>;
/// A network on memory borrowed for `'a` whose UDP sockets may acquire the
/// interface's IPv4 address: [`Builder::acquiring`], then
/// [`Builder::build_in`].
pub type AcquiringBorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, true>>;

impl BorrowedNet<'_> {
    /// A network to make with the settings `config`: say how many sockets
    /// it holds, then [`Builder::build`] or [`Builder::build_in`].
    pub const fn builder(config: Config) -> Builder {
        Builder::new(config)
    }
}

/// The interface of `config` on `device`, and the sockets' secrets,
/// checked against `limits`.
fn interface<D: Device + ?Sized, const R: usize, const MB: usize>(
    config: Config,
    limits: &Limits,
    device: &mut D,
    now: Instant,
) -> Result<(InterfaceOf<R, MB>, SetKeys), Error> {
    let udp_ports = match config.udp_ports {
        Some(p) => p,
        // No UDP socket draws a port.
        None if limits.udp.sockets == 0 => UdpPortSource::new([0; 32]),
        None => return Err(Error::NoUdpPorts),
    };
    let keys = SetKeys {
        isn: config.isn_key,
        cookie: config.cookie_key,
        udp_ports,
    };
    let config = InterfaceConfig {
        hardware_addr: config.hardware,
        receive_limit: config.receive_limit,
        ports: config.ports,
        link_sources: config.link,
        ipv4_ids: config.ipv4_ids,
    };
    Ok((InterfaceOf::new(config, device, now)?, keys))
}

/// The limited broadcast address a bootstrap send goes to, from 0.0.0.0.
const fn broadcast(port: u16) -> UdpTo {
    UdpTo {
        remote: Endpoint {
            address: fictionet_core::Address::V4([255; 4]),
            port,
        },
        local: Some(fictionet_core::Address::V4([0; 4])),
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

    /// Runs the interface's maintenance at `now` and nothing else: moves
    /// the clock, applies the routes set, and tells the sockets what the
    /// layers below owe them.
    pub fn poll_maintenance(&mut self, now: Instant) {
        self.iface.poll_maintenance(now, &mut self.sockets);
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
    /// `HardwareAddress`, with nothing changed, for an address of another
    /// medium, or on Ethernet an all-zero or multicast one.
    pub fn set_hardware_addr(&mut self, addr: HardwareAddress) -> Result<(), Error> {
        Ok(self.iface.set_hardware_addr(addr)?)
    }

    /// The addresses given, an IPv6 one included before the host holds
    /// it ([`Self::set_ip_addrs`]).
    #[must_use]
    pub fn ip_addrs(&self) -> crate::iface::IpAddrs {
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
    /// `Address`, with the addresses as they were, for more than half of
    /// [`IFACE_MAX_ADDR_COUNT`](crate::iface::IFACE_MAX_ADDR_COUNT) in one
    /// family, or an address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7): an IPv4 address in 0/8, 127/8 or 224/4 and
    /// above, or a directed broadcast of the list; an IPv6 multicast, `::`
    /// or `::1` address; or any IPv6 address on a link whose IP MTU is under
    /// 1280, which carries no IPv6 (RFC 8200 section 5).
    pub fn set_ip_addrs(&mut self, cidrs: &[IpCidr]) -> Result<(), Error> {
        self.iface.set_ip_addrs(cidrs, &mut self.sockets)?;
        self.iface
            .poll_maintenance(Instant::from_micros(0), &mut self.sockets);
        Ok(())
    }

    /// The routes.
    #[must_use]
    pub fn routes(&self) -> crate::iface::RouteList {
        self.iface.routes()
    }

    /// Replaces the routes with `routes`; the change takes effect at the
    /// next poll.
    ///
    /// # Errors
    ///
    /// `RouteTableFull`, with the routes as they were, for more than
    /// [`IFACE_MAX_ROUTE_COUNT`](crate::iface::IFACE_MAX_ROUTE_COUNT), or a
    /// loopback or multicast gateway or the IPv6 unspecified address.
    pub fn set_routes(&mut self, routes: &[Route]) -> Result<(), Error> {
        Ok(self.iface.set_routes(routes)?)
    }

    /// The source for `destination`, of the addresses the host holds now:
    /// one on its network, else the best of its family (RFC 6724 for IPv6).
    /// An IPv6 address under test or found to be a duplicate is not held
    /// (RFC 4862 sections 5.4 and 5.4.5).
    #[must_use]
    pub fn source_address(&self, destination: IpAddress) -> Option<IpAddress> {
        self.iface.get_source_address(&destination)
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the membership report; whether it is joined. An IPv6
    /// group is not on a link whose MTU is under 1280 (RFC 8200 section 5).
    pub fn join_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        self.iface.join_multicast_group(addr)
    }

    /// Leaves a multicast group the interface joined; whether it had.
    pub fn leave_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        self.iface.leave_multicast_group(addr)
    }

    /// Whether the interface joined the multicast group `addr`.
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<IpAddress>) -> bool {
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
    pub fn udp_max_sizes(&self, local: IpAddress, remote: IpAddress, tos: u8) -> (usize, usize) {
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
    pub fn listen(&mut self, local: impl Into<IpListenEndpoint>) -> Result<TcpListener, Error> {
        let local = local.into().into();
        let (h, options) = self.new_tcp()?;
        self.listen_row(h, local, options)
    }

    /// The same as [`Self::listen`], its settings first changed by
    /// `change`; every connection it takes has them.
    ///
    /// # Errors
    ///
    /// As [`Self::listen`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn listen_with(
        &mut self,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut TcpOptions),
    ) -> Result<TcpListener, Error> {
        let local = local.into().into();
        let (h, mut options) = self.new_tcp()?;
        let back = OnUnwind(|| {
            let _ = self.sockets.remove_tcp(h);
        });
        change(&mut options);
        core::mem::forget(back);
        self.listen_row(h, local, options)
    }

    /// A free TCP row and the options it starts with.
    fn new_tcp(&mut self) -> Result<(TcpHandle, TcpOptions), Error> {
        let h = self.sockets.add_tcp()?;
        match self.sockets.tcp().options(h) {
            Ok(options) => Ok((h, options)),
            Err(e) => {
                let _ = self.sockets.remove_tcp(h);
                Err(e.into())
            }
        }
    }

    /// Row `h`, just added, listening on `local` with `options`; free again
    /// when it refuses them.
    fn listen_row(
        &mut self,
        h: TcpHandle,
        local: ListenEndpoint,
        options: TcpOptions,
    ) -> Result<TcpListener, Error> {
        let tcp = self.sockets.tcp_mut();
        let refused = match tcp.set_options(h, &options) {
            Ok(()) => match tcp.listen(h, local) {
                Ok(()) => {
                    return Ok(TcpListener {
                        listening: Listening {
                            row: Some(h),
                            local,
                            options,
                        },
                    });
                }
                Err(e) => e.into(),
            },
            Err(e) => e.into(),
        };
        let _ = self.sockets.remove_tcp(h);
        Err(refused)
    }

    /// Row `h`, just added, connecting to `remote` from `local` with
    /// `options`; free again when it refuses them.
    fn connect_row(
        &mut self,
        h: TcpHandle,
        remote: Endpoint,
        local: ListenEndpoint,
        options: &TcpOptions,
    ) -> Result<TcpStream, Error> {
        let tcp = self.sockets.tcp_mut();
        let refused = match tcp.set_options(h, options) {
            Ok(()) => {
                let (cx, stack) = self.iface.context_and_stack();
                match tcp.connect(h, cx, stack, remote, local) {
                    Ok(()) => return Ok(TcpStream { h }),
                    Err(e) => e.into(),
                }
            }
            Err(e) => e.into(),
        };
        let _ = self.sockets.remove_tcp(h);
        Err(refused)
    }

    /// A free UDP row and the options it starts with.
    fn new_udp(&mut self) -> Result<(UdpHandle, UdpOptions), Error> {
        let h = self.sockets.add_udp()?;
        match self.sockets.udp().options(h) {
            Ok(options) => Ok((h, options)),
            Err(e) => {
                let _ = self.sockets.remove_udp(h);
                Err(e.into())
            }
        }
    }

    /// Row `h`, just added, bound to `local` with `options`; free again
    /// when it refuses them.
    fn bind_row(
        &mut self,
        h: UdpHandle,
        local: ListenEndpoint,
        options: UdpOptions,
    ) -> Result<UdpSocket, Error> {
        let refused = match self.sockets.udp_mut().set_options(h, &options) {
            Ok(()) => match self.iface.core().bind_udp(&mut self.sockets, h, local) {
                Ok(()) => return Ok(UdpSocket { h }),
                Err(e) => e.into(),
            },
            Err(e) => e.into(),
        };
        let _ = self.sockets.remove_udp(h);
        Err(refused)
    }

    /// A TCP connection to `remote`, from `local` (a port; 0 takes an
    /// ephemeral one). Only the SYN is queued: it goes at the next poll,
    /// and `status()?.may_send` says when the handshake is done.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free, `Unaddressable` for an unspecified,
    /// loopback, broadcast or unreachable remote, as an IPv6 one is on a
    /// link whose MTU is under 1280 (RFC 8200 section 5); the row is free
    /// again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn connect(
        &mut self,
        remote: impl Into<IpEndpoint>,
        local: impl Into<IpListenEndpoint>,
    ) -> Result<TcpStream, Error> {
        let remote = remote.into().into();
        let local = local.into().into();
        let (h, options) = self.new_tcp()?;
        self.connect_row(h, remote, local, &options)
    }

    /// The same as [`Self::connect`], its settings first changed by
    /// `change`.
    ///
    /// # Errors
    ///
    /// As [`Self::connect`], and `InvalidOption` for a hop limit of
    /// zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn connect_with(
        &mut self,
        remote: impl Into<IpEndpoint>,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut TcpOptions),
    ) -> Result<TcpStream, Error> {
        let remote = remote.into().into();
        let local = local.into().into();
        let (h, mut options) = self.new_tcp()?;
        let back = OnUnwind(|| {
            let _ = self.sockets.remove_tcp(h);
        });
        change(&mut options);
        core::mem::forget(back);
        self.connect_row(h, remote, local, &options)
    }

    /// A UDP socket bound to `local`: a port, `(address, port)` or an
    /// endpoint; port 0 takes an ephemeral one (RFC 6056). It holds one UDP
    /// row.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free (a closed socket keeps its row while its
    /// datagrams wait to go: see [`Self::close`]), `InUse` when another
    /// socket holds the port for the address, `NotLocal` for an address the
    /// interface does not hold, `Unaddressable` when no ephemeral port is
    /// free; the row is free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn bind_udp(&mut self, local: impl Into<IpListenEndpoint>) -> Result<UdpSocket, Error> {
        let local = local.into().into();
        let (h, options) = self.new_udp()?;
        self.bind_row(h, local, options)
    }

    /// The same as [`Self::bind_udp`], its settings first changed by
    /// `change`.
    ///
    /// # Errors
    ///
    /// As [`Self::bind_udp`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn bind_udp_with(
        &mut self,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut UdpOptions),
    ) -> Result<UdpSocket, Error> {
        let local = local.into().into();
        let (h, mut options) = self.new_udp()?;
        let back = OnUnwind(|| {
            let _ = self.sockets.remove_udp(h);
        });
        change(&mut options);
        core::mem::forget(back);
        self.bind_row(h, local, options)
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
    pub fn accept(&mut self, listener: &mut TcpListener) -> Result<Option<TcpStream>, Error> {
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
    #[inline]
    pub const fn tcp_mut(&mut self, stream: &TcpStream) -> Tcp<&mut TcpSockets<TM>> {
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
            stack: self.iface.core().stack(),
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
    ) -> Listener<&'a mut TcpListener, &'a mut TcpSockets<TM>> {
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
    /// [`Self::bind_udp`] may answer `Full`: give [`Limits::udp`] a row more
    /// when a program closes a socket and opens the next before it polls. No
    /// one is told of a datagram refused after the close, or of an ICMP
    /// error about one. A datagram [`Self::send_broadcast`] queued from
    /// 0.0.0.0 is refused once its [`BootstrapSocket`] is closed: poll
    /// before closing it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale handle, which comes back in
    /// [`SocketError`].
    pub fn close<S: Socket>(&mut self, socket: S) -> Result<(), SocketError<S>> {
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
    /// `InvalidHandle` for a stale handle, which comes back in
    /// [`SocketError`].
    pub fn abort<S: TcpSocket>(&mut self, socket: S) -> Result<(), SocketError<S>> {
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
    ) -> Result<BootstrapSocket, SocketError<UdpSocket>> {
        match self.sockets.permit_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(BootstrapSocket { h: socket.h }),
            Err(e) => Err(SocketError::new(socket, e.into())),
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
    ) -> Result<UdpSocket, SocketError<BootstrapSocket>> {
        match self.sockets.end_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(UdpSocket { h: socket.h }),
            Err(e) => Err(SocketError::new(socket, e.into())),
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
    ) -> Result<(), Error> {
        Ok(self.sockets.udp_mut().send_slice(
            self.iface.core().stack(),
            socket.h,
            data,
            &broadcast(port),
        )?)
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
    ) -> Result<Option<R2>, Error> {
        let (udp, stack) = (self.sockets.udp_mut(), self.iface.core().stack());
        view::udp_send_with(udp, stack, socket.h, len, &broadcast(port), fill)
    }
}
