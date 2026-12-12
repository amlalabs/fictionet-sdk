#![no_std]
//! A TCP/IP stack with the API of smoltcp 0.14.
//!
//! A program written for smoltcp (`iface::{Interface, Config, SocketSet}`,
//! `phy::Device`, `socket::{tcp, udp}`, `time`, `wire`) runs on this crate
//! once you change the imports. Underneath are four layers, each its own
//! crate: link, IP, TCP and UDP (`fictionet_layer_*`). This crate passes
//! frames between your device and those layers. Where the behavior differs
//! from smoltcp is listed in [`iface`], [`socket::tcp`] and
//! [`socket::udp`].
//!
//! # Example
//!
//! Two interfaces connected in memory, with a TCP server on one and a
//! client on the other. You own every buffer, the clock and the random
//! values: `poll` takes the current time, and
//! [`iface::Config::new`] takes five secret random values, one
//! for each use. Read each from your system's secure random source; the
//! fixed values here only keep the example short.
//!
//! ```
//! use std::cell::RefCell;
//! use std::collections::VecDeque;
//! use std::rc::Rc;
//!
//! use fictionet_net::iface::{
//!     Config, DadSource, DhcpSource, DnsSource, Interface, IsnKey, LinkSources, NdSource,
//!     PortSource, SocketSet,
//! };
//! use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
//! use fictionet_net::socket::tcp;
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr};
//!
//! // A device is a queue of frames each way. Here the frames are IP
//! // packets passed in memory.
//! type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;
//! struct Link { rx: Queue, tx: Queue }
//! struct Rx(Vec<u8>);
//! struct Tx(Queue);
//! impl RxToken for Rx {
//!     fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R { f(&self.0) }
//! }
//! impl TxToken for Tx {
//!     fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
//!         let mut frame = vec![0; len];
//!         let r = f(&mut frame);
//!         self.0.borrow_mut().push_back(frame);
//!         r
//!     }
//! }
//! impl Device for Link {
//!     type RxToken<'a> = Rx;
//!     type TxToken<'a> = Tx;
//!     fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
//!         let frame = self.rx.borrow_mut().pop_front()?;
//!         Some((Rx(frame), Tx(self.tx.clone())))
//!     }
//!     fn transmit(&mut self, _: Instant) -> Option<Tx> { Some(Tx(self.tx.clone())) }
//!     fn capabilities(&self) -> DeviceCapabilities {
//!         let mut caps = DeviceCapabilities::default();
//!         caps.medium = Medium::Ip;
//!         caps.max_transmission_unit = 1500;
//!         caps
//!     }
//! }
//!
//! fn interface(device: &mut Link, host: u8) -> Interface {
//!     let secret = |use_: u8| [host ^ use_; 32]; // Use real randomness.
//!     let config = Config::new(
//!         HardwareAddress::Ip,
//!         IsnKey::new(secret(1)),
//!         PortSource::new(secret(2)),
//!         LinkSources {
//!             nd: NdSource::new(secret(3)),
//!             dad: DadSource::new(secret(6)),
//!         },
//!         DhcpSource::new(secret(4)),
//!         DnsSource::new(secret(5)),
//!     );
//!     let mut iface = Interface::new(config, device, Instant::from_millis(0));
//!     iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, host), 24)).unwrap());
//!     iface
//! }
//!
//! let (ab, ba): (Queue, Queue) = Default::default();
//! let mut a = Link { rx: ba.clone(), tx: ab.clone() };
//! let mut b = Link { rx: ab, tx: ba };
//! let mut client_iface = interface(&mut a, 1);
//! let mut server_iface = interface(&mut b, 2);
//!
//! let socket = || tcp::Socket::new(
//!     tcp::SocketBuffer::new(vec![0; 4096]),
//!     tcp::SocketBuffer::new(vec![0; 4096]),
//! );
//! let mut server_sockets = SocketSet::new(vec![]);
//! let mut server = socket();
//! server.listen(80).unwrap();
//! let server = server_sockets.add(server);
//!
//! let mut client_sockets = SocketSet::new(vec![]);
//! let mut client = socket();
//! client.connect(client_iface.context(), (IpAddress::v4(10, 0, 0, 2), 80), 49152).unwrap();
//! let client = client_sockets.add(client);
//!
//! let (mut sent, mut received) = (false, Vec::new());
//! for ms in 0..1000 {
//!     let now = Instant::from_millis(ms);
//!     client_iface.poll(now, &mut a, &mut client_sockets);
//!     server_iface.poll(now, &mut b, &mut server_sockets);
//!     let c = client_sockets.get_mut::<tcp::Socket>(client);
//!     if c.may_send() && !sent {
//!         sent = c.send_slice(b"hello") == Ok(5);
//!     }
//!     let s = server_sockets.get_mut::<tcp::Socket>(server);
//!     let mut buf = [0; 16];
//!     if let Ok(n) = s.recv_slice(&mut buf) {
//!         received.extend_from_slice(&buf[..n]);
//!     }
//!     if received == b"hello" {
//!         break;
//!     }
//! }
//! assert_eq!(received, b"hello");
//! ```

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
#[cfg(feature = "std")]
extern crate std;

pub mod iface;
pub mod phy;
pub mod socket;
pub mod storage;
pub mod time;
pub mod wire;
