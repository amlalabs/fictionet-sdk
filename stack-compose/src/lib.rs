#![no_std]
//! Separability of Fictionet's fused stack, enforced by the build.
//!
//! Each layer under `layers/` is written alone and names only the shared
//! records of `interfaces/`, so a stack is whatever core's `Chain` and
//! `Pair` join. The tests in `tests/swap.rs` build stacks with a layer
//! swapped and run traffic through each:
//!
//! 1. the real stack, link, IP, TCP and UDP, joined generically;
//! 2. UDP swapped for core-examples' RFC 863 Discard service;
//! 3. the Ethernet link swapped for a pass-through link written in the test;
//! 4. UDP alone over a network layer written in the test.
//!
//! The examples below are the other half: the compiler rejects layers
//! joined where one does not take what the other hands it. Each rejected
//! example differs from the accepted one only in the order of the layers.
//!
//! The link under IP, and TCP beside UDP, are stacks:
//!
//! ```
//! use fictionet_core::layer::{Chain, Pair};
//! use fictionet_layer_ip::{Cidr4, Cidr6, Ip, Message, Route4, Route6, Slot};
//! use fictionet_layer_link::{Arrays, Link};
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
//! fn lower(_: Chain<Link<Arrays>, Ip<Packets>>) {}
//! fn transports(_: Pair<Tcp<Streams>, Udp<Datagrams>>) {}
//! ```
//!
//! TCP straight over the link is not: TCP takes IP's datagrams
//! (`interfaces/datagrams`' `Up`), and the link hands up packets
//! (`interfaces/packets`' `IpInput`).
//!
//! ```compile_fail,E0271
//! use fictionet_core::layer::Chain;
//! use fictionet_layer_link::{Arrays, Link};
//! use fictionet_layer_tcp::{Conn, Memory, Owed, Run, Tcp};
//!
//! struct Streams;
//! impl Memory for Streams {
//!     type Buffer = Vec<u8>;
//!     type Runs = Vec<Run>;
//!     type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
//!     type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
//!     type Owed = Vec<Owed>;
//! }
//!
//! fn stack(_: Chain<Link<Arrays>, Tcp<Streams>>) {}
//! ```
//!
//! Nor is IP beside TCP, as if it were a transport: the two of a pair take
//! the same record, and IP takes packets, not datagrams.
//!
//! ```compile_fail,E0271
//! use fictionet_core::layer::Pair;
//! use fictionet_layer_ip::{Cidr4, Cidr6, Ip, Message, Route4, Route6, Slot};
//! use fictionet_layer_tcp::{Conn, Memory, Owed, Run, Tcp};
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
//!
//! fn transports(_: Pair<Tcp<Streams>, Ip<Packets>>) {}
//! ```
