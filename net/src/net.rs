//! Sockets on a network you poll, in the shape of smoltcp and lwIP.
//!
//! One [`Net`] holds the interface and every socket, and the program holds
//! small handles that name them. Every call is on the network:
//! `net.tcp_listen(..)`, `net.accept(&mut listener)`,
//! `net.tcp(&stream).send_slice(..)`, `net.close(stream)`.
//!
//! # A network
//!
//! [`Limits`] says how many sockets and how large their buffers;
//! [`NetConfig`] holds the hardware address and the secret entropy sources,
//! each drawn by the program from its platform's randomness. `Net::owned`
//! allocates the memory once; [`Net::borrowed`] takes memory the program
//! hands in, which [`socket_storage!`](crate::socket_storage) declares.
//! Nothing is allocated after, and no table grows.
//!
//! Every socket takes one row of its table: `Limits::new().tcp(4, ..)` is
//! four TCP rows, shared by listeners and connections. A listener holds a
//! row while it listens, and each accepted connection takes the row it
//! was accepted on, so a server with one listener and four open
//! connections needs five TCP rows.
//!
//! # Handles
//!
//! [`TcpListener`], [`TcpStream`], [`UdpSocket`] and [`BootstrapSocket`]
//! each name one socket the network owns. They are move-only and carry no
//! lifetime. Each carries the network's identity and its row's generation:
//! a handle whose socket was closed, or that belongs to another network, is
//! refused with [`Error::InvalidHandle`] and never reaches another socket.
//!
//! **A socket stays open until `net.close(handle)`.** Dropping a handle
//! does not close its socket; the compiler warns on a handle left unused.
//! [`Net::close`] takes the handle: a stream closes gracefully, its FIN
//! sent after the queued data at a later poll, and its row is free once
//! the connection has closed, which takes further polls; a listener or a
//! UDP socket is removed at once. [`Net::abort`] resets a stream. A
//! refused close gives the handle back in [`Moved`].
//!
//! Dropping the `Net` drops every socket with it and sends nothing: no FIN
//! and no reset leave, so a peer learns of it only by its own timeouts.
//! Close the streams and poll until they have closed first.
//!
//! # Errors
//!
//! Every call returns [`Error`] (or [`Moved`], which `?` turns into
//! `Error`). `Error` prints a short sentence with `{}` and is a
//! [`core::error::Error`]. [`UdpMetadata`], [`IpEndpoint`] and
//! [`IpAddress`](crate::wire::IpAddress) print with `{}`; the stack's own `Endpoint` (the ends in
//! a `TcpStatus`) prints as one with `IpEndpoint::from(e)`.
//!
//! # Questions every port asks
//!
//! - **An empty receive.** On an open connection with nothing ready, TCP
//!   `recv_slice` and `peek_slice` give `Ok(0)`, `peek` an empty slice;
//!   the in-place `recv` and `readable` give `Err(WouldBlock)`. Before the
//!   handshake is done (SYN-SENT) and after the connection is gone they
//!   give `Err(InvalidState)`; once the peer closed and every octet was
//!   read, `Err(Finished)`. UDP
//!   `recv`, `recv_slice` and `peek` give `Err(WouldBlock)` when no
//!   datagram waits.
//! - **When a connection is open.** `status()?.may_send` turns true when
//!   the handshake is done (`state` is then
//!   [`State::Established`]), as in
//!   smoltcp; `can_send` adds that the send buffer has room.
//! - **A refused or failed connect.** `tcp_connect` only queues the SYN. A
//!   reset from the peer leaves `status()?.state` at
//!   [`State::Closed`] with `may_send`
//!   never set; an ICMP error is in `take_icmp_error()`, and with a user
//!   timeout set (`options.timeout`) the connection closes when it runs out.
//!   The handle stays valid: close it.
//! - **Port 0.** `tcp_connect(remote, 0)` takes an ephemeral local port;
//!   `tcp_listen(0)` and `udp_bind(0)` are refused with `Unaddressable`.
//! - **Short writes.** `send_slice` queues what fits and gives the count,
//!   zero when the buffer is full. `send_queue` in the status counts octets
//!   sent and not yet acknowledged as well as those not yet sent.
//!
//! # Example: an echo server
//!
//! An accept loop that echoes each line and closes the connections the
//! client finished, with a client on the same network to talk to it.
//!
//! ```
//! use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
//! use fictionet_net::{Error, Limits, Net, NetConfig, TcpStream};
//!
//! fn main() -> Result<(), Error> {
//!     let mut device = Loopback::new(Medium::Ip);
//!     // Draw each source from your platform's secure randomness.
//!     let config = NetConfig::new(
//!         HardwareAddress::Ip,
//!         IsnKey::new([1; 32]),
//!         PortSource::new([2; 32]),
//!         LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//!     );
//!     // The listener, one connection, and the client: three rows.
//!     let limits = Limits::new().tcp(3, 4096, 4096);
//!     let mut net = Net::owned(config, limits, &mut device, Instant::ZERO)?;
//!     let address = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)?;
//!     net.iface_mut().update_ip_addrs(|a| {
//!         let _ = a.push(address);
//!     })?;
//!
//!     let mut listener = net.tcp_listen(7)?;
//!     let mut conns: Vec<TcpStream> = Vec::new();
//!     let client = net.tcp_connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 7), 0)?;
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
//!             let mut tcp = net.tcp(&conns[i]);
//!             let n = tcp.peek_slice(&mut scratch).unwrap_or(0);
//!             let sent = tcp.send_slice(&scratch[..n])?;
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
//!         let mut c = net.tcp(&client);
//!         if !sent && c.status()?.may_send {
//!             sent = c.send_slice(b"hello\n")? == 6;
//!         }
//!         if sent {
//!             match c.recv_slice(&mut scratch) {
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
//! # use fictionet_net::{Limits, Net, NetConfig};
//! # use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::{HardwareAddress, IpAddress, IpEndpoint};
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = NetConfig::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! # );
//! # let mut net = Net::owned(config, Limits::new().tcp(1, 2048, 2048), &mut device, Instant::ZERO).unwrap();
//! let s = net.tcp_connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80), 0).unwrap();
//! net.close(s).unwrap();
//! let _ = net.tcp(&s).send_slice(b"x"); // refused: `s` moved into close
//! ```
//!
//! A listener is not a stream:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Limits, Net, NetConfig};
//! # use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = NetConfig::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! # );
//! # let mut net = Net::owned(config, Limits::new().tcp(1, 2048, 2048), &mut device, Instant::ZERO).unwrap();
//! let l = net.tcp_listen(80).unwrap();
//! let _ = net.tcp(&l).send_slice(b"x"); // refused: a listener is not a stream
//! ```
//!
//! Only a [`BootstrapSocket`] sends from 0.0.0.0:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Limits, Net, NetConfig};
//! # use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = NetConfig::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let mut net = Net::owned(config, Limits::new().udp(1, 2, 2048), &mut device, Instant::ZERO).unwrap();
//! let u = net.udp_bind(68).unwrap();
//! let _ = net.send_broadcast(&u, 67, b"x"); // refused: needs a BootstrapSocket
//! ```
//!
//! A view lends the socket's buffers in place, so the network cannot poll
//! while a borrow of them lives:
//!
//! ```compile_fail,E0499
//! # use fictionet_net::{Limits, Net, NetConfig};
//! # use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::{HardwareAddress, IpAddress, IpEndpoint};
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = NetConfig::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([1; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! # );
//! # let mut net = Net::owned(config, Limits::new().tcp(1, 2048, 2048), &mut device, Instant::ZERO).unwrap();
//! let s = net.tcp_connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80), 0).unwrap();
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

mod config;
mod error;
mod handles;
mod limits;
mod storage;
mod view;

use fictionet_stack::sockets::{
    Endpoint, ListenEndpoint, SocketSet, TcpHandle, TcpMemory, UdpMemory, UdpTo,
};

pub use config::{DRAWN_IDS, NetConfig};
pub use error::{Error, Moved};
pub use handles::{BootstrapSocket, BoundUdp, Socket, TcpListener, TcpStream, UdpSocket};
pub use limits::Limits;
pub use view::{Tcp, Udp, UdpMetadata};

use crate::iface::{
    BorrowTcp, BorrowUdp, InterfaceOf, PollResult, STANDARD_MESSAGES, STANDARD_REASSEMBLY,
    SocketArenas, UdpPortSource, acquiring_socket_set, socket_set,
};
#[cfg(feature = "alloc")]
use crate::iface::{OwnedTcp, OwnedUdp, acquiring_owned_socket_set, owned_socket_set};
use crate::phy::Device;
use crate::socket::tcp::{State, TcpOptions};
use crate::socket::udp::UdpOptions;
use crate::time::{Duration, Instant};
use crate::wire::{IpEndpoint, IpListenEndpoint};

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
    /// The set's identity, as its handles carry it.
    id: u32,
}

/// A network on memory it owns, made by `Net::owned`.
#[cfg(feature = "alloc")]
pub type OwnedNet = Net<OwnedTcp, OwnedUdp<false>>;
/// A network on memory borrowed for `'a`, made by [`Net::borrowed`].
pub type BorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, false>>;
/// A network on memory it owns whose UDP sockets may acquire the
/// interface's IPv4 address, made by `Net::owned_acquiring`.
#[cfg(feature = "alloc")]
pub type AcquiringOwnedNet = Net<OwnedTcp, OwnedUdp<true>>;
/// A network on memory borrowed for `'a` whose UDP sockets may acquire the
/// interface's IPv4 address, made by [`Net::borrowed_acquiring`].
pub type AcquiringBorrowedNet<'a> = Net<BorrowTcp<'a>, BorrowUdp<'a, true>>;

#[cfg(feature = "alloc")]
impl OwnedNet {
    /// A network on `device` with the settings `config`, holding the
    /// sockets `limits` allows, on memory it allocates now and never after.
    ///
    /// # Errors
    ///
    /// `Device` for a device the stack refuses, `Init` for limits with no
    /// layout, `NoUdpPorts`, and the identity's errors.
    pub fn owned<D: Device + ?Sized>(
        config: NetConfig,
        limits: Limits,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, Error> {
        let (iface, ports, id) = interface(config, &limits, device, now)?;
        let sockets = owned_socket_set(&limits.config(id), &iface, ports)?;
        Ok(Self { iface, sockets, id })
    }
}

#[cfg(feature = "alloc")]
impl AcquiringOwnedNet {
    /// The same as `Net::owned`, for a network whose UDP sockets may
    /// acquire the interface's IPv4 address
    /// ([`Net::begin_ipv4_bootstrap`]).
    ///
    /// # Errors
    ///
    /// As `Net::owned`.
    pub fn owned_acquiring<D: Device + ?Sized>(
        config: NetConfig,
        limits: Limits,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, Error> {
        let (iface, ports, id) = interface(config, &limits, device, now)?;
        let sockets = acquiring_owned_socket_set(&limits.config(id), &iface, ports)?;
        Ok(Self { iface, sockets, id })
    }
}

impl<'a> BorrowedNet<'a> {
    /// A network on `device` with the settings `config`, holding the
    /// sockets `limits` allows, on `arenas`, each at least as long as
    /// [`Limits::layout`] says. It allocates nothing.
    ///
    /// # Errors
    ///
    /// As `Net::owned`; an arena too short is `Init(TooSmall)`, and nothing
    /// is written then.
    pub fn borrowed<D: Device + ?Sized>(
        config: NetConfig,
        limits: Limits,
        arenas: SocketArenas<'a>,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, Error> {
        let (iface, ports, id) = interface(config, &limits, device, now)?;
        let sockets = socket_set(&limits.config(id), arenas, &iface, ports)?;
        Ok(Self { iface, sockets, id })
    }
}

impl<'a> AcquiringBorrowedNet<'a> {
    /// The same as [`Net::borrowed`], for a network whose UDP sockets may
    /// acquire the interface's IPv4 address.
    ///
    /// # Errors
    ///
    /// As [`Net::borrowed`].
    pub fn borrowed_acquiring<D: Device + ?Sized>(
        config: NetConfig,
        limits: Limits,
        arenas: SocketArenas<'a>,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, Error> {
        let (iface, ports, id) = interface(config, &limits, device, now)?;
        let sockets = acquiring_socket_set(&limits.config(id), arenas, &iface, ports)?;
        Ok(Self { iface, sockets, id })
    }
}

/// The interface of `config` on `device`, the UDP port source and the
/// set's identity, checked against `limits`.
fn interface<D: Device + ?Sized, const R: usize, const MB: usize>(
    config: NetConfig,
    limits: &Limits,
    device: &mut D,
    now: Instant,
) -> Result<(InterfaceOf<R, MB>, UdpPortSource, u32), Error> {
    let (config, ports, id) = config.interface();
    let ports = match ports {
        Some(p) => p,
        // No UDP socket draws a port.
        None if limits.udp.sockets == 0 => UdpPortSource::new([0; 32]),
        None => return Err(Error::NoUdpPorts),
    };
    let id = config::set_id(id)?;
    Ok((InterfaceOf::new(config, device, now)?, ports, id))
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

    /// The interface: its addresses, routes, groups and settings.
    #[must_use]
    pub const fn iface(&self) -> &InterfaceOf<R, MB> {
        &self.iface
    }

    /// The interface, to change: `update_ip_addrs`, `update_routes`,
    /// `set_hardware_addr` and the rest.
    pub const fn iface_mut(&mut self) -> &mut InterfaceOf<R, MB> {
        &mut self.iface
    }

    /// The interface and the stack's socket set: the partial polls
    /// (`poll_egress` and the others) and the set's own calls. A socket the
    /// set's calls remove leaves its handle refused here.
    pub const fn split(&mut self) -> (&mut InterfaceOf<R, MB>, &mut SocketSet<TM, UM>) {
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
    pub fn tcp_listen(&mut self, local: impl Into<IpListenEndpoint>) -> Result<TcpListener, Error> {
        self.tcp_listen_with(local, |_| {})
    }

    /// The same as [`Self::tcp_listen`], its settings first changed by
    /// `change`; every connection it takes has them.
    ///
    /// # Errors
    ///
    /// As [`Self::tcp_listen`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn tcp_listen_with(
        &mut self,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut TcpOptions),
    ) -> Result<TcpListener, Error> {
        let local: ListenEndpoint = local.into().into();
        let h = self.sockets.add_tcp()?;
        let opened = match self.sockets.tcp().options(h) {
            Ok(mut options) => {
                change(&mut options);
                self.listen_on(h, local, &options).map(|()| options)
            }
            Err(e) => Err(e.into()),
        };
        match opened {
            Ok(options) => Ok(TcpListener {
                net: self.id,
                row: Some(h),
                local,
                options,
            }),
            Err(e) => {
                let _ = self.sockets.remove_tcp(h);
                Err(e)
            }
        }
    }

    /// Puts the row `h` in LISTEN on `local` with `options`.
    fn listen_on(
        &mut self,
        h: TcpHandle,
        local: ListenEndpoint,
        options: &TcpOptions,
    ) -> Result<(), Error> {
        let tcp = self.sockets.tcp_mut();
        tcp.set_options(h, options)?;
        Ok(tcp.listen(h, local)?)
    }

    /// A fresh row listening on `local` with `options`, or the refusal with
    /// the row free again.
    fn listen_fresh(
        &mut self,
        local: ListenEndpoint,
        options: &TcpOptions,
    ) -> Result<TcpHandle, Error> {
        let h = self.sockets.add_tcp()?;
        match self.listen_on(h, local, options) {
            Ok(()) => Ok(h),
            Err(e) => {
                let _ = self.sockets.remove_tcp(h);
                Err(e)
            }
        }
    }

    /// A TCP connection to `remote`, from `local` (a port; 0 takes an
    /// ephemeral one). Only the SYN is queued: it goes at the next poll,
    /// and `status()?.may_send` says when the handshake is done.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free, `Unaddressable` for an unspecified,
    /// broadcast or unreachable remote; the row is free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn tcp_connect(
        &mut self,
        remote: impl Into<IpEndpoint>,
        local: impl Into<IpListenEndpoint>,
    ) -> Result<TcpStream, Error> {
        self.tcp_connect_with(remote, local, |_| {})
    }

    /// The same as [`Self::tcp_connect`], its settings first changed by
    /// `change`.
    ///
    /// # Errors
    ///
    /// As [`Self::tcp_connect`], and `InvalidOption` for a hop limit of
    /// zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn tcp_connect_with(
        &mut self,
        remote: impl Into<IpEndpoint>,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut TcpOptions),
    ) -> Result<TcpStream, Error> {
        let h = self.sockets.add_tcp()?;
        let opened = match self.sockets.tcp().options(h) {
            Ok(mut options) => {
                change(&mut options);
                let tcp = self.sockets.tcp_mut();
                match tcp.set_options(h, &options) {
                    Ok(()) => tcp
                        .connect(
                            h,
                            self.iface.context(),
                            remote.into().into(),
                            local.into().into(),
                        )
                        .map_err(Error::from),
                    Err(e) => Err(e.into()),
                }
            }
            Err(e) => Err(e.into()),
        };
        match opened {
            Ok(()) => Ok(TcpStream { h }),
            Err(e) => {
                let _ = self.sockets.remove_tcp(h);
                Err(e)
            }
        }
    }

    /// A UDP socket bound to `local`: a port, `(address, port)` or an
    /// endpoint. It holds one UDP row.
    ///
    /// # Errors
    ///
    /// `Full` when no row is free, `Unaddressable` for port 0; the row is
    /// free again then.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn udp_bind(&mut self, local: impl Into<IpListenEndpoint>) -> Result<UdpSocket, Error> {
        self.udp_bind_with(local, |_| {})
    }

    /// The same as [`Self::udp_bind`], its settings first changed by
    /// `change`.
    ///
    /// # Errors
    ///
    /// As [`Self::udp_bind`], and `InvalidOption` for a hop limit of zero.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn udp_bind_with(
        &mut self,
        local: impl Into<IpListenEndpoint>,
        change: impl FnOnce(&mut UdpOptions),
    ) -> Result<UdpSocket, Error> {
        let h = self.sockets.add_udp()?;
        let udp = self.sockets.udp_mut();
        let opened = match udp.options(h) {
            Ok(mut options) => {
                change(&mut options);
                match udp.set_options(h, &options) {
                    Ok(()) => udp.bind(h, local.into().into()).map_err(Error::from),
                    Err(e) => Err(e.into()),
                }
            }
            Err(e) => Err(e.into()),
        };
        match opened {
            Ok(()) => Ok(UdpSocket { h }),
            Err(e) => {
                let _ = self.sockets.remove_udp(h);
                Err(e)
            }
        }
    }

    /// The connection the listener took, once its handshake is done.
    ///
    /// While the listener's row is in LISTEN or SYN-RECEIVED this gives
    /// `Ok(None)`; a handshake the peer reset puts the same row back in
    /// LISTEN. Once the connection is past the handshake (whatever came
    /// after it) the row is handed over as the [`TcpStream`], and the
    /// listener listens again on a fresh row, with the same settings: now,
    /// or at a later call when no row is free (`Ok(None)` until then).
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for another network's listener.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn accept(&mut self, listener: &mut TcpListener) -> Result<Option<TcpStream>, Error> {
        let Some(h) = listener.row else {
            if listener.net != self.id {
                return Err(Error::InvalidHandle);
            }
            listener.row = match self.listen_fresh(listener.local, &listener.options) {
                Ok(fresh) => Some(fresh),
                Err(Error::Full) => None,
                Err(e) => return Err(e),
            };
            return Ok(None);
        };
        match self.sockets.tcp().status(h)?.state {
            State::Listen | State::SynReceived => Ok(None),
            State::Closed => {
                self.sockets.tcp_mut().listen(h, listener.local)?;
                Ok(None)
            }
            _ => {
                // The stream is handed over whatever the new row does.
                listener.row = self.listen_fresh(listener.local, &listener.options).ok();
                Ok(Some(TcpStream { h }))
            }
        }
    }

    /// Whether the listener has a row listening now: `false` while it waits
    /// for a free row.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for another network's listener.
    pub fn is_listening(&self, listener: &TcpListener) -> Result<bool, Error> {
        match listener.row {
            Some(h) => Ok(matches!(
                self.sockets.tcp().status(h)?.state,
                State::Listen | State::SynReceived
            )),
            None if listener.net == self.id => Ok(false),
            None => Err(Error::InvalidHandle),
        }
    }

    /// The connection `stream`, for its calls. Each refuses a stale or
    /// foreign handle with `InvalidHandle`.
    #[inline]
    pub const fn tcp(&mut self, stream: &TcpStream) -> Tcp<'_, TM> {
        Tcp::new(self.sockets.tcp_mut(), stream.h)
    }

    /// The UDP socket `socket`, a [`UdpSocket`] or a [`BootstrapSocket`],
    /// for its calls. Each refuses a stale or foreign handle with
    /// `InvalidHandle`.
    #[inline]
    pub fn udp(&mut self, socket: &impl BoundUdp) -> Udp<'_, UM> {
        Udp::new(self.sockets.udp_mut(), socket.handle())
    }

    /// Closes the socket and gives its handle up. A stream closes
    /// gracefully: the FIN goes after the queued data at a later poll, and
    /// its row is free once the connection has closed, which takes further
    /// polls. A listener or UDP socket is removed at once.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle, which comes back in
    /// [`Moved`].
    pub fn close<S: Socket>(&mut self, socket: S) -> Result<(), Moved<S>> {
        match socket.give_up(self.id, &mut self.sockets) {
            Ok(()) => Ok(()),
            Err(error) => Err(Moved { socket, error }),
        }
    }

    /// Resets the connection and gives its handle up: the peer gets a
    /// reset, and the row is free once the reset is sent or queued.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle, which comes back in
    /// [`Moved`].
    pub fn abort(&mut self, stream: TcpStream) -> Result<(), Moved<TcpStream>> {
        match self.sockets.remove_tcp(stream.h) {
            Ok(()) => Ok(()),
            Err(e) => Err(Moved {
                socket: stream,
                error: e.into(),
            }),
        }
    }

    /// Lets the UDP socket acquire an IPv4 address: as a
    /// [`BootstrapSocket`] it can send from 0.0.0.0 to the limited
    /// broadcast address, and receive replies to an address the interface
    /// does not hold yet (on Ethernet). The socket must be bound to a port
    /// alone, with no address, on a network made by `Net::owned_acquiring`
    /// or [`Net::borrowed_acquiring`].
    ///
    /// # Errors
    ///
    /// `NotAcquiring`, `NotAnyIpv4`, `PortShared`, `NotBound` or
    /// `InvalidHandle`; the socket comes back in [`Moved`].
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn begin_ipv4_bootstrap(
        &mut self,
        socket: UdpSocket,
    ) -> Result<BootstrapSocket, Moved<UdpSocket>> {
        match self.sockets.permit_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(BootstrapSocket { h: socket.h }),
            Err(e) => Err(Moved {
                socket,
                error: e.into(),
            }),
        }
    }

    /// Ends IPv4 acquisition: the socket is an ordinary [`UdpSocket`] again,
    /// its binding and queues kept.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale or foreign handle, which comes back in
    /// [`Moved`].
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn end_ipv4_bootstrap(
        &mut self,
        socket: BootstrapSocket,
    ) -> Result<UdpSocket, Moved<BootstrapSocket>> {
        match self.sockets.end_ipv4_bootstrap(socket.h) {
            Ok(()) => Ok(UdpSocket { h: socket.h }),
            Err(e) => Err(Moved {
                socket,
                error: e.into(),
            }),
        }
    }

    /// Queues `data` from 0.0.0.0 to 255.255.255.255, port `port`.
    ///
    /// # Errors
    ///
    /// As [`Udp::send_slice`].
    pub fn send_broadcast(
        &mut self,
        socket: &BootstrapSocket,
        port: u16,
        data: &[u8],
    ) -> Result<(), Error> {
        Ok(self
            .sockets
            .udp_mut()
            .send_slice(socket.h, data, &broadcast(port))?)
    }

    /// Lends `fill` the `len` octets of a datagram from 0.0.0.0 to
    /// 255.255.255.255, port `port`: `Some` queues it, `None` queues
    /// nothing.
    ///
    /// # Errors
    ///
    /// As [`Udp::send_slice`].
    pub fn send_broadcast_with<R2>(
        &mut self,
        socket: &BootstrapSocket,
        port: u16,
        len: usize,
        fill: impl FnOnce(&mut [u8]) -> Option<R2>,
    ) -> Result<Option<R2>, Error> {
        let udp = self.sockets.udp_mut();
        let room = udp.send_room(socket.h, len, &broadcast(port))?;
        match fill(room) {
            Some(r) => {
                udp.send_written(socket.h)?;
                Ok(Some(r))
            }
            None => Ok(None),
        }
    }
}
