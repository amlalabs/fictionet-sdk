//! Every way past [`Net`](crate::Net) to the stack under it, each refused by
//! the compiler. Every one of these compiled before it was closed, so each
//! fails for the one reason its heading gives.
//!
//! The interface, to change (`Net::iface_mut`):
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.iface_mut();
//! ```
//!
//! The interface, to read (`Net::iface`):
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.iface();
//! ```
//!
//! The interface and the socket set (`Net::split`):
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let (_iface, _sockets) = net.split();
//! ```
//!
//! Another network's interface in this one's place:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! core::mem::swap(net.iface_mut(), other.iface_mut());
//! ```
//!
//! Another network's sockets in this one's place:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! core::mem::swap(net.split().1, other.split().1);
//! ```
//!
//! The stack's interface under the interface:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.iface().core().stack();
//! ```
//!
//! What the sockets read of the interface, with the ephemeral port stream:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.iface_mut().context_and_stack();
//! ```
//!
//! A poll of this network's interface over another's sockets:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.iface_mut().poll(Instant::ZERO, &mut device, other.split().1);
//! ```
//!
//! A call on a socket found by its row:
//!
//! ```compile_fail,E0599
//! # use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
//! # use fictionet_net::{Config, Limits, Net};
//! # use fictionet_net::LinkSources;
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::wire::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let config = |n: u8| Config::new(
//! #     HardwareAddress::Ip,
//! #     IsnKey::new([n; 32]),
//! #     PortSource::new([2; 32]),
//! #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
//! #     Ipv4IdKey::new([6; 32]),
//! # ).udp_ports(UdpPortSource::new([5; 32]));
//! # let limits = Limits::new().tcp(2, 2048, 2048).udp(2, 2, 2048);
//! # let mut net = Net::builder(config(1)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! # let mut other = Net::builder(config(2)).limits(limits).build(&mut device, Instant::ZERO).unwrap();
//! let _listener = net.listen(80).unwrap();
//! let (_, sockets) = net.split();
//! let h = sockets.tcp_at(0).unwrap();
//! sockets.remove_tcp(h).unwrap();
//! ```
//!
//! The raw handle in a UDP handle:
//!
//! ```compile_fail,E0061
//! fn raw<S: fictionet_net::BoundUdp>(socket: &S) {
//!     let _ = socket.handle();
//! }
//! ```
//!
//! The set's own close of a handle:
//!
//! ```compile_fail,E0308
//! fn raw<S, T, U>(socket: &S, set: &mut fictionet_stack::sockets::SocketSet<T, U>)
//! where
//!     S: fictionet_net::Socket,
//!     T: fictionet_stack::sockets::TcpMemory,
//!     U: fictionet_stack::sockets::UdpMemory,
//! {
//!     let _ = socket.give_up(0, set);
//! }
//! ```
//!
//! The set's own reset of a handle:
//!
//! ```compile_fail,E0308
//! fn raw<S, T, U>(socket: &S, set: &mut fictionet_stack::sockets::SocketSet<T, U>)
//! where
//!     S: fictionet_net::TcpSocket,
//!     T: fictionet_stack::sockets::TcpMemory,
//!     U: fictionet_stack::sockets::UdpMemory,
//! {
//!     let _ = socket.reset(0, set);
//! }
//! ```
//!
//! The interface without a network:
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::Interface;
//! ```
//!
//! The interface without a network, of any MTU:
//!
//! ```compile_fail,E0603
//! use fictionet_net::iface::InterfaceOf;
//! ```
//!
//! The interface's own settings:
//!
//! ```compile_fail,E0603
//! use fictionet_net::iface::Config;
//! ```
//!
//! The sockets' view of an interface:
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::Context;
//! ```
//!
//! A socket set's type (`SocketSet`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::SocketSet;
//! ```
//!
//! A socket set's type (`AcquiringSocketSet`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::AcquiringSocketSet;
//! ```
//!
//! A socket set's type (`SetOn`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::SetOn;
//! ```
//!
//! A socket set's type (`OwnedSocketSet`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::OwnedSocketSet;
//! ```
//!
//! A socket set's type (`AcquiringOwnedSocketSet`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::AcquiringOwnedSocketSet;
//! ```
//!
//! A socket set's type (`OwnedSetOn`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::OwnedSetOn;
//! ```
//!
//! A socket set without a network (`socket_set`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::socket_set;
//! ```
//!
//! A socket set without a network (`acquiring_socket_set`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::acquiring_socket_set;
//! ```
//!
//! A socket set without a network (`owned_socket_set`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::owned_socket_set;
//! ```
//!
//! A socket set without a network (`acquiring_owned_socket_set`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::acquiring_owned_socket_set;
//! ```
//!
//! A socket set's limits (`SocketConfig`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::SocketConfig;
//! ```
//!
//! A socket set's layout (`socket_layout`):
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::socket_layout;
//! ```
//!
//! A network's limits as a socket set's:
//!
//! ```compile_fail,E0624
//! let _ = fictionet_net::Limits::new().config(0);
//! ```
//!
//! A raw TCP handle:
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::TcpHandle;
//! ```
//!
//! A raw UDP handle:
//!
//! ```compile_fail,E0432
//! use fictionet_net::memory::UdpHandle;
//! ```
//!
//! The TCP table:
//!
//! ```compile_fail,E0432
//! use fictionet_net::socket::tcp::TcpSockets;
//! ```
//!
//! The UDP table:
//!
//! ```compile_fail,E0432
//! use fictionet_net::socket::udp::UdpSockets;
//! ```
//!
//! A handle comes from a network, or from a handle's `clone`, and from
//! nowhere else. Each of these would make, copy or change one. None ever
//! compiled.
//!
//! A `TcpStream` from a raw handle:
//!
//! ```compile_fail,E0451
//! fn forge(h: fictionet_stack::sockets::TcpHandle) -> fictionet_net::TcpStream {
//!     fictionet_net::TcpStream { h }
//! }
//! ```
//!
//! A `UdpSocket` from a raw handle:
//!
//! ```compile_fail,E0451
//! fn forge(h: fictionet_stack::sockets::UdpHandle) -> fictionet_net::UdpSocket {
//!     fictionet_net::UdpSocket { h }
//! }
//! ```
//!
//! A `BootstrapSocket` from a raw handle:
//!
//! ```compile_fail,E0451
//! fn forge(h: fictionet_stack::sockets::UdpHandle) -> fictionet_net::BootstrapSocket {
//!     fictionet_net::BootstrapSocket { h }
//! }
//! ```
//!
//! A listener's row changed:
//!
//! ```compile_fail,E0616
//! fn forge(l: &mut fictionet_net::TcpListener, h: fictionet_stack::sockets::TcpHandle) {
//!     l.row = Some(h);
//! }
//! ```
//!
//! A `TcpStream`'s raw handle changed:
//!
//! ```compile_fail,E0616
//! fn forge(a: &mut fictionet_net::TcpStream, b: &fictionet_net::TcpStream) {
//!     a.h = b.h;
//! }
//! ```
//!
//! A `UdpSocket`'s raw handle changed:
//!
//! ```compile_fail,E0616
//! fn forge(a: &mut fictionet_net::UdpSocket, b: &fictionet_net::UdpSocket) {
//!     a.h = b.h;
//! }
//! ```
//!
//! A `BootstrapSocket`'s raw handle changed:
//!
//! ```compile_fail,E0616
//! fn forge(a: &mut fictionet_net::BootstrapSocket, b: &fictionet_net::BootstrapSocket) {
//!     a.h = b.h;
//! }
//! ```
//!
//! A second `TcpListener` from a first, without `clone`:
//!
//! ```compile_fail,E0277
//! fn copies<T: Copy>() {}
//! copies::<fictionet_net::TcpListener>();
//! ```
//!
//! A `TcpListener` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_net::TcpListener>();
//! ```
//!
//! A second `TcpStream` from a first, without `clone`:
//!
//! ```compile_fail,E0277
//! fn copies<T: Copy>() {}
//! copies::<fictionet_net::TcpStream>();
//! ```
//!
//! A `TcpStream` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_net::TcpStream>();
//! ```
//!
//! A second `UdpSocket` from a first, without `clone`:
//!
//! ```compile_fail,E0277
//! fn copies<T: Copy>() {}
//! copies::<fictionet_net::UdpSocket>();
//! ```
//!
//! A `UdpSocket` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_net::UdpSocket>();
//! ```
//!
//! A second `BootstrapSocket` from a first, without `clone`:
//!
//! ```compile_fail,E0277
//! fn copies<T: Copy>() {}
//! copies::<fictionet_net::BootstrapSocket>();
//! ```
//!
//! A `BootstrapSocket` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_net::BootstrapSocket>();
//! ```
//!
//! A raw `TcpHandle` from integers:
//!
//! ```compile_fail,E0451
//! let _ = fictionet_stack::sockets::TcpHandle { tag: 0, row: 0 };
//! ```
//!
//! A raw `TcpHandle` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_stack::sockets::TcpHandle>();
//! ```
//!
//! A raw `UdpHandle` from integers:
//!
//! ```compile_fail,E0451
//! let _ = fictionet_stack::sockets::UdpHandle { tag: 0, row: 0 };
//! ```
//!
//! A raw `UdpHandle` from nothing:
//!
//! ```compile_fail,E0277
//! fn empty<T: Default>() {}
//! empty::<fictionet_stack::sockets::UdpHandle>();
//! ```
