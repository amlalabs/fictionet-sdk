#![no_std]
#![forbid(unsafe_code)]
//! A TCP/IP stack for programs that own their memory, clock and
//! randomness, as lwIP's `NO_SYS` users do.
//!
//! Start with [`Net`]: one network, the interface and every socket, in the
//! shape of smoltcp and lwIP. The [`net`] module says how to use it, with
//! an echo server, and [`porting`] maps smoltcp's and lwIP's calls to it.
//!
//! Underneath it, an [`iface::Interface`] runs the stack on a [`phy::Device`]; a
//! [`iface::SocketSet`] holds a TCP table and a UDP table on memory the
//! caller hands in once, as typed arenas whose lengths
//! [`iface::socket_layout`] computes from the limits the caller sets.
//! Underneath are four layers, each its own crate: link, IP, TCP and UDP
//! (`fictionet_layer_*`), joined by the stack's poll.
//!
//! # Example
//!
//! A TCP server and a client on one network, over a loopback device. You
//! own the loop: each `poll` takes the device and the current time.
//! [`Config::new`] takes the secret random values, one for each use.
//!
//! ```
//! use fictionet_net::iface::{DadSource, IsnKey, LinkSources, NdSource, PortSource};
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
//! use fictionet_net::{Config, Error, Limits, Net};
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
//!     );
//!     // Three TCP sockets (the listener, the connection it accepts and the
//!     // client), each with 4096-octet buffers. Allocated now, never after.
//!     let limits = Limits::new().tcp(3, 4096, 4096);
//!     let mut net = Net::builder(config).limits(limits).build(&mut device, Instant::ZERO)?;
//!     let address = IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)?;
//!     net.iface_mut().update_ip_addrs(|a| {
//!         let _ = a.push(address);
//!     })?;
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
//! # The interface and the socket set without `Net`
//!
//! The interface and the socket set on their own: two interfaces connected
//! in memory, with a TCP server on one and a
//! client on the other. You own every buffer, the clock and the random
//! values: `poll` takes the current time, and [`iface::Config::new`]
//! takes the secret random values, one for each use. Read each from your
//! system's secure random source; the fixed values here only keep the
//! example short.
//!
//! ```
//! use std::cell::RefCell;
//! use std::collections::VecDeque;
//! use std::rc::Rc;
//!
//! use fictionet_net::iface::{
//!     Config, DadSource, DhcpSource, DnsSource, Interface, IsnKey, LinkSources, NdSource,
//!     PortSource, SocketArenas, SocketConfig, TcpEntry, UdpEntry, UdpPortSource, socket_layout,
//!     socket_set, tcp_row, udp_row,
//! };
//! use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
//! use fictionet_net::time::Instant;
//! use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
//!
//! // A device is a queue of frames each way. Here the frames are IP
//! // packets passed in memory. The device lends the interface the bytes
//! // of one frame at a time: one received, or one to fill and send.
//! type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;
//! struct Link { rx: Queue, tx: Queue, frame: Vec<u8> }
//! impl Device for Link {
//!     fn receive(&mut self, _: Instant) -> Option<&[u8]> {
//!         self.frame = self.rx.borrow_mut().pop_front()?;
//!         Some(&self.frame)
//!     }
//!     fn release(&mut self) {}
//!     fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
//!         self.frame = vec![0; len];
//!         Some(&mut self.frame)
//!     }
//!     fn send(&mut self) {
//!         let frame = std::mem::take(&mut self.frame);
//!         self.tx.borrow_mut().push_back(frame);
//!     }
//!     fn capabilities(&self) -> DeviceCapabilities {
//!         DeviceCapabilities { medium: Medium::Ip, max_transmission_unit: 1500, loopback: false }
//!     }
//! }
//!
//! fn interface(device: &mut Link, host: u8) -> Interface {
//!     let secret = |use_: u8| [host ^ use_; 32]; // Use real randomness.
//!     let config = Config::new(
//!         HardwareAddress::Ip,
//!         IsnKey::new(secret(1)),
//!         PortSource::new(secret(2)),
//!         LinkSources { nd: NdSource::new(secret(3)), dad: DadSource::new(secret(6)) },
//!         DhcpSource::new(secret(4)),
//!         DnsSource::new(secret(5)),
//!     );
//!     let mut iface = Interface::new(config, device, Instant::from_millis(0)).unwrap();
//!     iface.update_ip_addrs(|a| a.push(IpCidr::new(IpAddress::v4(10, 0, 0, host), 24).unwrap()).unwrap()).unwrap();
//!     iface
//! }
//!
//! // The limits, chosen at run time, and the memory they need.
//! let tcp = fictionet_layer_tcp::Config {
//!     connections: 1, receive_bytes: 4096, send_bytes: 4096,
//!     runs: 4, early_runs: 4, resets: 4,
//! };
//! let udp = fictionet_layer_udp::Config { sockets: 0, entries: 1, payload_bytes: 1500 };
//! let cfg = |id| SocketConfig { id, tcp, udp };
//! let need = socket_layout(&cfg(0)).unwrap();
//! struct Memory<'a> {
//!     rows: Vec<fictionet_net::iface::TcpRow<'a>>, entries: Vec<TcpEntry>, bytes: Vec<u8>,
//!     runs: Vec<fictionet_layer_tcp::Run>, owed: Vec<fictionet_layer_tcp::Owed>,
//!     udp_rows: Vec<fictionet_net::iface::UdpRow<'a>>, udp_entries: Vec<UdpEntry>,
//!     meta: Vec<fictionet_layer_udp::Meta>, udp_bytes: Vec<u8>,
//! }
//! let memory = || Memory {
//!     rows: (0..need.tcp_rows).map(|_| tcp_row()).collect(),
//!     entries: vec![TcpEntry::EMPTY; need.tcp_entries],
//!     bytes: vec![0; need.tcp_bytes],
//!     runs: vec![fictionet_layer_tcp::Run::EMPTY; need.tcp_runs],
//!     owed: vec![fictionet_layer_tcp::NO_RESET; need.tcp_owed],
//!     udp_rows: (0..need.udp_rows).map(|_| udp_row()).collect(),
//!     udp_entries: vec![UdpEntry::EMPTY; need.udp_entries],
//!     meta: vec![fictionet_layer_udp::Meta::EMPTY; need.udp_meta],
//!     udp_bytes: vec![0; need.udp_bytes],
//! };
//! // The set borrows its memory for its whole life: `'a` on both.
//! fn arenas<'a>(m: &'a mut Memory<'a>) -> SocketArenas<'a> {
//!     SocketArenas {
//!         tcp_rows: &mut m.rows, tcp_entries: &mut m.entries, tcp_bytes: &mut m.bytes,
//!         tcp_runs: &mut m.runs, tcp_owed: &mut m.owed, udp_rows: &mut m.udp_rows,
//!         udp_entries: &mut m.udp_entries, udp_meta: &mut m.meta, udp_bytes: &mut m.udp_bytes,
//!     }
//! }
//!
//! let (ab, ba): (Queue, Queue) = Default::default();
//! let mut a = Link { rx: ba.clone(), tx: ab.clone(), frame: Vec::new() };
//! let mut b = Link { rx: ab, tx: ba, frame: Vec::new() };
//! let mut client_iface = interface(&mut a, 1);
//! let mut server_iface = interface(&mut b, 2);
//!
//! let (mut client_memory, mut server_memory) = (memory(), memory());
//! let mut server_sockets = socket_set(
//!     &cfg(1), arenas(&mut server_memory), &server_iface, UdpPortSource::new([7; 32]),
//! ).unwrap();
//! let mut client_sockets = socket_set(
//!     &cfg(2), arenas(&mut client_memory), &client_iface, UdpPortSource::new([8; 32]),
//! ).unwrap();
//!
//! let server = server_sockets.add_tcp().unwrap();
//! server_sockets.tcp_mut().listen(server, 80.into()).unwrap();
//! let client = client_sockets.add_tcp().unwrap();
//! let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
//! client_sockets
//!     .tcp_mut()
//!     .connect(client, client_iface.context(), remote.into(), 0.into())
//!     .unwrap();
//!
//! let (mut sent, mut received) = (false, Vec::new());
//! for ms in 0..1000 {
//!     let now = Instant::from_millis(ms);
//!     client_iface.poll(now, &mut a, &mut client_sockets);
//!     server_iface.poll(now, &mut b, &mut server_sockets);
//!     let c = client_sockets.tcp_mut();
//!     if c.status(client).unwrap().may_send && !sent {
//!         sent = c.send_slice(client, b"hello") == Ok(5);
//!     }
//!     let mut buf = [0; 16];
//!     if let Ok(n) = server_sockets.tcp_mut().recv_slice(server, &mut buf) {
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
pub mod net;
pub mod phy;
#[doc = include_str!("../docs/porting.md")]
pub mod porting {}
pub mod socket;
pub mod time;
pub mod wire;

pub use net::{
    AcquiringBorrowedNet, BootstrapSocket, BorrowedNet, BoundUdp, Builder, Config, Error, Limits,
    Listener, Net, Socket, SocketError, Tcp, TcpListener, TcpSocket, TcpStream, Udp, UdpMetadata,
    UdpSocket,
};
#[cfg(feature = "alloc")]
pub use net::{AcquiringOwnedNet, OwnedNet};
