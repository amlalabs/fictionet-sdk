#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(fictionet_model, feature(allocator_api))]
//! A TCP/IP stack for programs that own their memory, clock and
//! randomness, as lwIP's `NO_SYS` users do.
//!
//! Start with [`Net`]: one network, the interface and every socket, and the
//! program holds small handles that name them. Every call is on the network:
//! `net.listen(..)`, `net.accept(&mut listener)`,
//! `net.tcp_mut(&stream).send(..)`, `net.tcp(&stream).status()`,
//! `net.close(stream)`. [`porting`] maps smoltcp's and lwIP's calls to it.
//!
//! A `Net` lends neither its interface nor its sockets: every call goes
//! through it. Underneath are four layers, each its own crate: link, IP, TCP
//! and UDP (`fictionet_layer_*`), joined by the stack's poll.
//!
//! More programs are in the crate's `examples/` folder: a TCP echo, a UDP
//! request and reply, IPv6, several connections on one port, a network on
//! declared memory, and a packet capture. Run one with
//! `cargo run -p fictionet-net --example tcp_echo`.
//!
//! # Example
//!
//! A TCP server and a client on one network, over a loopback device. You
//! own the loop: each `poll` takes the device and the current time.
//! [`Secrets`] holds the secret random values, one for each use.
//!
//! ```
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::socket::{Endpoint, LocalPort};
//! use fictionet_net::wire::HardwareAddress;
//! use fictionet_net::{Error, Limits, Net, Secrets};
//!
//! fn main() -> Result<(), Error> {
//!     // A device that receives every frame it sends.
//!     let mut device = Loopback::new(Medium::Ip);
//!     // Read each secret from your platform's secure random source.
//!     let secrets = Secrets {
//!         tcp_sequence_numbers: [1; 32],
//!         tcp_ports: [2; 32],
//!         udp_ports: [3; 32],
//!         ipv4_identifications: [4; 32],
//!         neighbor_times: [5; 32],
//!         duplicate_address_nonces: [6; 32],
//!     };
//!     // Three TCP sockets: the listener, the connection it accepts and the
//!     // client. Allocated now, never after.
//!     let limits = Limits::new().tcp_sockets(3);
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
//!     let address = Cidr::new(Address::V4([10, 0, 0, 1]), 24)?;
//!     net.set_ip_addrs(&[address])?;
//!
//!     let mut listener = net.listen(7)?;
//!     let client = net.connect(Endpoint::new(Address::V4([10, 0, 0, 1]), 7), LocalPort::Any)?;
//!     let (mut server, mut sent, mut received) = (None, false, Vec::new());
//!     for ms in 0..100 {
//!         net.poll(Instant::from_millis(ms), &mut device);
//!         if server.is_none() {
//!             server = net.accept(&mut listener)?;
//!         }
//!         if !sent && net.tcp(&client).status()?.may_send {
//!             sent = net.tcp_mut(&client).send(b"hello")? == 5;
//!         }
//!         if let Some(stream) = &server {
//!             let mut buf = [0; 64];
//!             let n = net.tcp_mut(stream).recv(&mut buf)?;
//!             received.extend_from_slice(&buf[..n]);
//!         }
//!     }
//!     assert_eq!(received, b"hello");
//!
//!     net.close(client)?;
//!     net.close(listener)?;
//!     if let Some(stream) = server {
//!         net.close(stream)?;
//!     }
//!     Ok(())
//! }
//! ```
//!
//! # A network
//!
//! [`Net::builder`] starts a network from its hardware address, its
//! [`Secrets`], each drawn by the program from its platform's randomness,
//! and its [`Limits`]: how many sockets and how large their buffers. The
//! [`Builder`] takes the optional settings and makes the network:
//! `.build(..)` takes the memory once from an allocator, the global one or
//! the one given to [`.allocator(..)`](Builder::allocator), and gives an error
//! when it is refused; `.build_in(..)` takes memory the program hands in, which
//! [`net_storage!`](crate::net_storage) declares. Nothing is allocated
//! after, and no table grows.
//!
//! Every socket takes one row of its table: `.tcp_sockets(4)` is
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
//! whose socket was closed is refused with `InvalidHandle` and never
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
//! has memory of its own, from a clone of the allocator.
//!
//! `clone` is the one call that can end the program when memory runs out: it
//! has no way to return an error, and then calls
//! [`handle_alloc_error`](alloc::alloc::handle_alloc_error), as the `clone`
//! of a `Vec` does. It needs the feature `alloc`.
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
//! Each kind of call has an error type with the cases it can give, in
//! [`error`]: `connect` gives a [`ConnectError`](error::ConnectError), a TCP
//! `recv` a [`RecvError`](error::RecvError). A call that takes a handle gives
//! it back in [`SocketError`]. A function that makes several kinds of call
//! returns [`Error`], the sum of them, and `?` makes it. All of them print a
//! short sentence with `{}` and are a [`core::error::Error`].
//!
//! [`UdpMetadata`], [`Endpoint`](socket::Endpoint) and
//! [`Address`](fictionet_core::Address) print with `{}`.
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
//!   ([`TcpOptions::timeout`](crate::socket::tcp::TcpOptions::timeout)) the connection closes when it runs out
//!   (`Err(TimedOut)`). The handle stays valid: close it.
//! - **A local port of the network's choice.** `connect(remote,
//!   LocalPort::Any)` and `bind_udp(LocalPort::Any)` take a free one
//!   ([`LocalPort`](socket::LocalPort)). Port 0 is refused with
//!   `Unaddressable`, by `listen` too.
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
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::error::RecvError;
//! use fictionet_net::socket::{Endpoint, LocalPort};
//! use fictionet_net::wire::HardwareAddress;
//! use fictionet_net::{Error, Limits, Net, Secrets, TcpStream};
//!
//! fn main() -> Result<(), Error> {
//!     let mut device = Loopback::new(Medium::Ip);
//!     // Draw each source from your platform's secure randomness.
//!     let secrets = Secrets {
//!         tcp_sequence_numbers: [1; 32],
//!         tcp_ports: [2; 32],
//!         udp_ports: [3; 32],
//!         ipv4_identifications: [4; 32],
//!         neighbor_times: [5; 32],
//!         duplicate_address_nonces: [6; 32],
//!     };
//!     // The listener, one connection, and the client: three rows.
//!     let limits = Limits::new().tcp_sockets(3);
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
//!     let address = Cidr::new(Address::V4([10, 0, 0, 1]), 24)?;
//!     net.set_ip_addrs(&[address])?;
//!
//!     let mut listener = net.listen(7)?;
//!     let mut conns: Vec<TcpStream> = Vec::new();
//!     let client = net.connect(Endpoint::new(Address::V4([10, 0, 0, 1]), 7), LocalPort::Any)?;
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
//!                 Err(RecvError::Finished) => {} // the server closed its side
//!                 Err(e) => return Err(e.into()),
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

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(all(test, feature = "std"))]
extern crate std;

#[cfg(doctest)]
mod closed;
pub mod error;
mod iface;
pub mod memory;
mod net;
pub mod phy;
#[doc = include_str!("../docs/porting.md")]
pub mod porting {}
#[cfg(doctest)]
mod refused;
#[cfg(all(test, feature = "std"))]
mod set_tests;
pub mod socket;
pub mod time;
pub mod wire;

/// What a poll did.
pub use fictionet_stack::iface::{PollIngressSingleResult, PollResult};
pub use iface::types::{IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Route, RouteList};
pub use net::{
    AcquiringBorrowedNet, AcquiringOwnedNet, BootstrapSocket, BorrowedNet, BoundUdp, Builder,
    Error, Limits, Listener, Net, OwnedNet, Secrets, Socket, SocketError, Tcp, TcpListener,
    TcpSocket, TcpStream, Udp, UdpMetadata, UdpSocket, UdpTable,
};
