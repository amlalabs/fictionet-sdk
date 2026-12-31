//! Mistakes in a program that the compiler refuses.
//!
//! A closed handle is gone:
//!
//! ```compile_fail,E0382
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_core::{Address, Endpoint};
//! # use fictionet_net::socket::LocalPort;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(Endpoint::new(Address::V4([10, 0, 0, 2]), 80), LocalPort::Any, TcpBuffers::new(), TcpOptions::new()).unwrap();
//! net.close(s).unwrap();
//! let _ = net.tcp_mut(&s).send(b"x"); // refused: `s` moved into close
//! ```
//!
//! A listener's port is a number:
//!
//! ```compile_fail,E0277
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::socket::LocalPort;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let _ = net.listen(LocalPort::Any, 1, TcpBuffers::new(), TcpOptions::new()); // refused: a peer has to know the port
//! ```
//!
//! A secret left out:
//!
//! ```compile_fail,E0063
//! let _ = fictionet_net::Secrets {
//!     tcp_sequence_numbers: [1; 32],
//!     tcp_ports: [2; 32],
//!     ipv4_identifications: [4; 32],
//!     neighbor_times: [5; 32],
//!     duplicate_address_nonces: [6; 32],
//! };
//! ```
//!
//! A listener is not a stream:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let l = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new()).unwrap();
//! let _ = net.tcp_mut(&l).send(b"x"); // refused: a listener is not a stream
//! ```
//!
//! Only a [`BootstrapSocket`] sends from 0.0.0.0:
//!
//! ```compile_fail,E0308
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let u = net.bind_udp(68, UdpBuffers::new(), UdpOptions::new()).unwrap();
//! let _ = net.send_broadcast(&u, 67, b"x"); // refused: needs a BootstrapSocket
//! ```
//!
//! A view that reads cannot send:
//!
//! ```compile_fail,E0599
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_core::{Address, Endpoint};
//! # use fictionet_net::socket::LocalPort;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(Endpoint::new(Address::V4([10, 0, 0, 2]), 80), LocalPort::Any, TcpBuffers::new(), TcpOptions::new()).unwrap();
//! let _ = net.tcp(&s).send(b"x"); // refused: `tcp` reads; `tcp_mut` sends
//! ```
//!
//! Nor change a listener's settings:
//!
//! ```compile_fail,E0599
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let l = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new()).unwrap();
//! let o = net.listener(&l).options().unwrap();
//! let _ = net.listener(&l).set_options(o); // refused: `listener_mut` changes it
//! ```
//!
//! A view lends the socket's buffers in place, so the network cannot poll
//! while a borrow of them lives:
//!
//! ```compile_fail,E0502
//! # use fictionet_net::{Net, Secrets};
//! # use fictionet_net::phy::{Loopback, Medium};
//! # use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_net::time::Instant;
//! # use fictionet_core::{Address, Endpoint};
//! # use fictionet_net::socket::LocalPort;
//! # use fictionet_net::address::HardwareAddress;
//! # let mut device = Loopback::new(Medium::Ip);
//! # let secrets = Secrets {
//! #     tcp_sequence_numbers: [1; 32],
//! #     tcp_ports: [2; 32],
//! #     udp_ports: [3; 32],
//! #     ipv4_identifications: [4; 32],
//! #     neighbor_times: [5; 32],
//! #     duplicate_address_nonces: [6; 32],
//! # };
//! # let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO).unwrap();
//! let s = net.connect(Endpoint::new(Address::V4([10, 0, 0, 2]), 80), LocalPort::Any, TcpBuffers::new(), TcpOptions::new()).unwrap();
//! let tcp = net.tcp(&s);
//! let data = tcp.peek(64).unwrap();
//! net.poll(Instant::ZERO, &mut device); // refused: `data` borrows the network
//! let _ = data.len();
//! ```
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
