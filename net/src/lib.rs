#![no_std]
//! Fictionet's stack behind smoltcp's interface.
//!
//! A program written against smoltcp 0.14 (`iface::{Interface, Config,
//! SocketSet}`, `phy::Device`, `socket::{tcp, udp}`, `time`, `wire`) runs on
//! this crate with its imports changed. Underneath is Fictionet's fused
//! stack: the link, IP, TCP and UDP layers (`fictionet_layer_*`), each
//! written alone, joined by core's `Chain` and `Pair` and fused by the
//! compiler into one pass per frame. This crate is a shell: it moves frames
//! between the device and the stack, and translates smoltcp's calls into
//! the rows' own. What differs from smoltcp is listed in [`iface`],
//! [`socket::tcp`] and [`socket::udp`].

//! Two layers in the wrong order are no chain, and the compiler says so
//! where the chain is written: `Chain` and `Pair` carry the bounds that make
//! the upper layer take what the lower hands up. IP under TCP and UDP is a
//! stack:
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
//!     type Groups4 = Vec<u32>;
//!     type Groups6 = Vec<u128>;
//!     type Peers = Vec<fictionet_layer_ip::Peer>;
//! }
//! struct Streams;
//! impl Memory for Streams {
//!     type Buffer = Vec<u8>;
//!     type Runs = Vec<Run>;
//!     type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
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
//! UDP under IP is not:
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
//!     type Groups4 = Vec<u32>;
//!     type Groups6 = Vec<u128>;
//!     type Peers = Vec<fictionet_layer_ip::Peer>;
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
//! fn stack(_: Chain<Datagrams, Ip<Packets>>) {}
//! ```

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod iface;
pub mod phy;
pub mod socket;
pub mod storage;
pub mod time;
pub mod wire;
