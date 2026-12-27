#![no_std]
#![forbid(unsafe_code)]
//! A TCP/IP stack for programs that own their memory, clock and
//! randomness, as lwIP's `NO_SYS` users do.
//!
//! Start with [`Net`]: one network, the interface and every socket, in the
//! shape of smoltcp and lwIP. The [`net`] module says how to use it, with
//! an echo server, and [`porting`] maps smoltcp's and lwIP's calls to it.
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
//! [`Config::new`] takes the secret random values, one for each use.
//!
//! ```
//! use fictionet_net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
//! use fictionet_net::{Config, Error, Net};
//!
//! fn main() -> Result<(), Error> {
//!     // A device that receives every frame it sends.
//!     let mut device = Loopback::new(Medium::Ip);
//!     // Read each secret from your platform's secure random source.
//!     let config = Config::new(
//!         HardwareAddress::Ip,
//!         IsnKey::new([1; 32]),
//!         PortSource::new([2; 32]),
//!         LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//!         Ipv4IdKey::new([6; 32]),
//!     );
//!     // Three TCP sockets (the listener, the connection it accepts and the
//!     // client), each with 4096-octet buffers. Allocated now, never after.
//!     let mut net = Net::builder(config)
//!         .tcp(3, 4096, 4096)
//!         .build(&mut device, Instant::ZERO)?;
//!     let address = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)?;
//!     net.set_ip_addrs(&[address])?;
//!
//!     let mut listener = net.listen(7)?;
//!     let client = net.connect(IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 7), 0)?;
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
//! # Joining layers
//!
//! The layers join only in an order that works, and the compiler rejects
//! any other. IP under TCP and UDP compiles:
//!
//! ```
//! use fictionet_core::layer::{Chain, Pair};
//! use fictionet_layer_ip::{Cidr4, Cidr6, Ip, Message, Route4, Route6, Slot};
//! use fictionet_layer_tcp::{Conn, Memory, Owed, Run, Tcp};
//! use fictionet_layer_udp::{Meta, Socket, Udp};
//!
//! struct Packets;
//! impl fictionet_layer_ip::Memory for Packets {
//!     type Addresses4 = Vec<Cidr4>;
//!     type Addresses6 = Vec<Cidr6>;
//!     type Routes4 = Vec<Route4>;
//!     type Routes6 = Vec<Route6>;
//!     type Slots = Vec<Slot>;
//!     type Reassembly = Vec<u8>;
//!     type Messages = Vec<Message>;
//!     type MessageBytes = Vec<u8>;
//!     type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
//!     type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
//! }
//! struct Streams;
//! impl Memory for Streams {
//!     type Buffer = Vec<u8>;
//!     type Runs = Vec<Run>;
//!     type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
//!     type Owed = Vec<Owed>;
//! }
//! struct Datagrams;
//! impl fictionet_layer_udp::Memory for Datagrams {
//!     type Meta = Vec<Meta>;
//!     type Payload = Vec<u8>;
//!     type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
//!     type Addresses = fictionet_layer_udp::Addresses;
//!     const BOOTSTRAP: fictionet_layer_udp::Bootstrap = fictionet_layer_udp::Bootstrap::Acquiring;
//! }
//!
//! type Transports = Pair<Tcp<Streams>, Udp<Datagrams>>;
//! fn stack(_: Chain<Ip<Packets>, Transports>) {}
//! ```
//!
//! UDP under IP does not:
//!
//! ```compile_fail,E0271
//! use fictionet_core::layer::Chain;
//! use fictionet_layer_ip::{Cidr4, Cidr6, Ip, Message, Route4, Route6, Slot};
//! use fictionet_layer_udp::{Memory, Meta, Socket, Udp};
//!
//! struct Packets;
//! impl fictionet_layer_ip::Memory for Packets {
//!     type Addresses4 = Vec<Cidr4>;
//!     type Addresses6 = Vec<Cidr6>;
//!     type Routes4 = Vec<Route4>;
//!     type Routes6 = Vec<Route6>;
//!     type Slots = Vec<Slot>;
//!     type Reassembly = Vec<u8>;
//!     type Messages = Vec<Message>;
//!     type MessageBytes = Vec<u8>;
//!     type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
//!     type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
//! }
//! struct Heap;
//! impl Memory for Heap {
//!     type Meta = Vec<Meta>;
//!     type Payload = Vec<u8>;
//!     type Rows = Vec<Socket<Vec<Meta>, Vec<u8>>>;
//!     type Addresses = fictionet_layer_udp::Addresses;
//!     const BOOTSTRAP: fictionet_layer_udp::Bootstrap = fictionet_layer_udp::Bootstrap::Acquiring;
//! }
//!
//! type Datagrams = Udp<Heap>;
//! fn stack(udp: Datagrams, ip: Ip<Packets>) {
//!     let _ = Chain::new(udp, ip);
//! }
//! ```

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(all(test, feature = "std"))]
extern crate std;

#[cfg(doctest)]
mod closed;
pub mod iface;
pub mod net;
pub mod phy;
#[doc = include_str!("../docs/porting.md")]
pub mod porting {}
#[cfg(all(test, feature = "std"))]
mod set_tests;
pub mod socket;
pub mod time;
pub mod wire;

pub use net::{
    AcquiringBorrowedNet, BootstrapSocket, BorrowedNet, BoundUdp, Builder, Config, Error, Limits,
    Listener, Net, Socket, SocketError, Tcp, TcpListener, TcpSocket, TcpStream, Udp, UdpMetadata,
    UdpSocket, UdpTable,
};
#[cfg(feature = "alloc")]
pub use net::{AcquiringOwnedNet, OwnedNet};
