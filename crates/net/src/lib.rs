#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(fictionet_model, feature(allocator_api))]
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
//! TCP and UDP sockets for programs that bring their own network card.
//!
//! The operating system is not involved: you give a [`Net`] the packets that
//! arrive and the current time, and it gives you sockets and the packets to
//! send. It needs no threads, no async runtime and, if you like, no heap.
//!
//! ```toml
//! [dependencies]
//! fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! getrandom = "0.4" # for the secrets below
//! ```
//!
//! It needs Rust 1.100 or later.
//!
//! If you depend on the one crate `fictionet` instead, write `fictionet::net`
//! for `fictionet_net` and `fictionet` for `fictionet_core`.
//!
//! # A first program
//!
//! A client says hello to a server. Both are on one network, over a device
//! that hands back everything it is given, so this runs anywhere.
//!
//! ```
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! use fictionet_core::Time;
//! use fictionet_net::address::HardwareAddress;
//! use fictionet_net::{Net, Secrets};
//!
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     let mut device = Loopback::new(Medium::Ip);
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets()?)
//!         .build(&mut device, Time::ZERO)?;
//!     let address = Address::V4([10, 0, 0, 1]);
//!     net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
//!
//!     // At most 16 clients can wait until we accept them.
//!     let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
//!     let mut listener = net.listen(80, 16, buffers, options)?;
//!     let client = net.connect((address, 80), LocalPort::Any, buffers, options)?;
//!     net.tcp_mut(&client).send(b"hello")?;
//!
//!     // Nothing has moved yet. Each poll takes the packets that have arrived
//!     // and sends those that are due.
//!     let mut server = None;
//!     let start = std::time::Instant::now();
//!     for _ in 0..100 {
//!         net.poll(Time::ZERO + start.elapsed(), &mut device);
//!         if let Some(stream) = net.accept(&mut listener)? {
//!             server = Some(stream);
//!         }
//!     }
//!
//!     let server = server.ok_or("the client did not get through")?;
//!     let mut buffer = [0; 64];
//!     let n = net.tcp_mut(&server).recv(&mut buffer)?;
//!     assert_eq!(&buffer[..n], b"hello");
//!     Ok(())
//! }
//!
//! /// Random values that others must not guess, new at every start.
//! fn secrets() -> Result<Secrets, getrandom::Error> {
//!     let random = || {
//!         let mut bytes = [0; 32];
//!         getrandom::fill(&mut bytes).map(|()| bytes)
//!     };
//!     Ok(Secrets {
//!         tcp_sequence_numbers: random()?,
//!         tcp_ports: random()?,
//!         udp_ports: random()?,
//!         ipv4_identifications: random()?,
//!         neighbor_times: random()?,
//!         duplicate_address_nonces: random()?,
//!     })
//! }
//! ```
//!
//! # How it differs from `std::net`
//!
//! - **You poll.** Packets move only inside [`Net::poll`]. A program calls it
//!   in a loop, works on its sockets after each call, and then sleeps until
//!   there is more to do. [The main loop](guide::main_loop) shows how.
//! - **Nothing blocks.** A call does what it can do now, and answers
//!   `WouldBlock` when there is nothing to read or no room to send.
//!   [`send`](Tcp::send) takes the bytes there is room for and says how many;
//!   [`recv`](Tcp::recv) gives the bytes that have arrived.
//! - **The network owns the sockets.** [`listen`](Net::listen),
//!   [`connect`](Net::connect) and [`bind_udp`](Net::bind_udp) give you a small
//!   handle, and you name a socket by it: `net.tcp_mut(&stream).send(..)`.
//!   Dropping the handle does not close the socket. [`Net::close`] does.
//! - **You choose the buffers.** Each call that opens a socket is told how large
//!   its buffers are, and takes their memory then. A [`poll`](Net::poll) takes
//!   memory only for a TCP connection with many small packets on their way, up to
//!   twice as many octets as its send buffer has, and for ICMP messages that wait
//!   when their room is full. It goes on without if it is refused. The memory comes from the global allocator, from
//!   [one of yours](Builder::allocator), or from [an array](guide::no_heap), and
//!   running out is an error, not a panic.
//!
//! # Guides
//!
//! - [The main loop](guide::main_loop): when to poll and how long to sleep.
//! - [TCP](guide::tcp): a client, a server for many clients, how connections
//!   end.
//! - [UDP](guide::udp): questions and answers, with a time limit.
//! - [Devices](guide::devices): joining a real network, Ethernet or not, routes
//!   and packet sizes.
//! - [Copies](guide::copies): copying a network with its open connections.
//! - [Without a heap](guide::no_heap): a network in an array that you set aside.
//! - [Coming from smoltcp or lwIP](guide::porting): each of their calls and the
//!   one here.
//!
//! # Features
//!
//! | Feature | Default | What it does |
//! |---|---|---|
//! | `std` | yes | Turns on `alloc`. |
//! | `alloc` | yes | Uses the global allocator when you give no [`allocator`](Builder::allocator), and adds `clone` for a network and [`Loopback`](phy::Loopback). |
//! | `socket-tcp-cubic` | yes | Adds [`Algorithm::Cubic`](socket::tcp::Algorithm::Cubic). The proofs are about the build with it. |
//! | `small` | no | Makes the code smaller, and keeps 4 [`icmp_messages`](Limits::icmp_messages) by default instead of 16. |
//!
//! With `default-features = false` the crate needs neither the standard library
//! nor a heap: see [Without a heap](guide::no_heap).

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(all(test, feature = "std"))]
extern crate std;

pub mod address;
#[cfg(doctest)]
mod closed;
pub mod error;
pub mod guide;
mod iface;
pub mod memory;
mod net;
pub mod phy;
#[cfg(doctest)]
mod refused;
#[cfg(all(test, feature = "std"))]
mod set_tests;
pub mod socket;

pub use fictionet_stack::iface::{PollIngressSingleResult, PollResult};
pub use iface::{IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Route, RouteList};
pub use net::{
    AcquiringBorrowedNet, AcquiringOwnedNet, BootstrapSocket, BorrowedNet, BoundUdp, Builder,
    Error, Limits, Listener, Net, OwnedNet, Secrets, Socket, SocketError, Tcp, TcpListener,
    TcpSocket, TcpStream, Udp, UdpMetadata, UdpSocket, UdpTable,
};
