//! Without a heap: a network in memory that you set aside.
//!
//! On a microcontroller there may be no heap, or you may want to know before the
//! program starts how much memory the network takes. Then give the network an ordinary
//! array of bytes. It keeps its sockets and their buffers there and allocates nothing.
//!
//! ```toml
//! [dependencies]
//! fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk", default-features = false, features = ["socket-tcp-cubic"] }
//! fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! ```
//!
//! With the one crate `fictionet`, put both settings on that. `socket-tcp-cubic` needs no
//! heap and is on by default: it adds `Algorithm::Cubic`, a second way for a TCP connection
//! to choose its speed. The proofs are about the build that has it. Without it the program
//! is smaller.
//!
//! # A whole program
//!
//! ```
//! use core::mem::MaybeUninit;
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::phy::{FixedLoopback, Medium};
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! use fictionet_core::Time;
//! use fictionet_net::address::HardwareAddress;
//! use fictionet_net::{Error, Limits, Net, Secrets};
//!
//! const SMALL: TcpBuffers = TcpBuffers::new()
//!     .receive_bytes(2048)
//!     .send_bytes(2048)
//!     .early_runs(8);
//! /// Three TCP sockets: one waits for a client, and two are the ends of a connection.
//! const MAX: Limits = Limits::new().tcp(&[(3, SMALL)]);
//!
//! fn main() -> Result<(), Error> {
//!     let mut memory = [MaybeUninit::uninit(); MAX.memory_bytes()];
//!     let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//!     let mut net = Net::builder_in(HardwareAddress::Ip, secrets(), MAX)
//!         .build_in(&mut memory, &mut device, Time::ZERO)?;
//!
//!     let address = Address::V4([10, 0, 0, 1]);
//!     net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
//!     let mut listener = net.listen(80, 1, SMALL, TcpOptions::new())?;
//!     let client = net.connect((address, 80), LocalPort::Any, SMALL, TcpOptions::new())?;
//!     net.tcp_mut(&client).send(b"hello")?;
//!
//!     let mut server = None;
//!     for ms in 0..100_u64 {
//!         net.poll(Time::from_millis(ms), &mut device);
//!         if let Some(stream) = net.accept(&mut listener)? {
//!             server = Some(stream);
//!         }
//!     }
//!     let server = server.expect("the client did not get through");
//!     let mut buffer = [0; 64];
//!     let n = net.tcp_mut(&server).recv(&mut buffer)?;
//!     assert_eq!(&buffer[..n], b"hello");
//!     Ok(())
//! }
//!
//! /// Fixed, so that this example runs anywhere. Yours come from your chip's random
//! /// number generator, new at every start.
//! fn secrets() -> Secrets {
//!     Secrets {
//!         tcp_sequence_numbers: [1; 32],
//!         tcp_ports: [2; 32],
//!         udp_ports: [3; 32],
//!         ipv4_identifications: [4; 32],
//!         neighbor_times: [5; 32],
//!         duplicate_address_nonces: [6; 32],
//!     }
//! }
//! ```
//!
//! All other calls are the same as with a heap. A socket opened there takes one of the
//! sockets of [`Limits`](crate::Limits): of those that are free and large enough, the one
//! with the smallest buffers. If you set how many pieces of early data it holds
//! ([`TcpBuffers::early_runs`](crate::socket::tcp::TcpBuffers::early_runs)), a socket with fewer is not
//! large enough. The type of the network is
//! [`BorrowedNet`](crate::BorrowedNet), and `MaybeUninit` says that the array needs no
//! values at first.
//!
//! # How much memory
//!
//! [`Limits::memory_bytes`](crate::Limits::memory_bytes) computes the size of the array.
//! In a constant it does so when you compile, and limits that can't be are an error of the
//! compiler. The buffers make up most of it, and their defaults are large, so set them:
//!
//! | Limits | Bytes of the array |
//! |---|---|
//! | One TCP socket with the defaults | about 262,000 |
//! | Each TCP socket of the program above | about 10,100 |
//! | One UDP socket with the defaults | about 136,000 |
//! | One UDP socket with 2 datagrams and 1500 bytes | about 3,900 |
//! | 64 [`neighbors`](crate::Limits::neighbors), the default when there are few sockets | about 16,600 |
//! | 16 [`icmp_messages`](crate::Limits::icmp_messages), the default, and the four places beside them | about 30,600 |
//! | Packets of up to 1500 [`packet_bytes`](crate::Limits::packet_bytes), the default, to put back together | about 7,200 |
//! | Tables of a fixed size, such as the routes and the path MTUs | about 4,700 |
//!
//! The network value itself takes about 8,000 bytes more, wherever you keep it. These
//! numbers are for a 64-bit computer; on a 32-bit chip they are a little smaller.
//!
//! The ICMP messages are answers to `ping`, for example, that wait to be sent. While all
//! places are taken, the next `ping` gets no answer. The network keeps four places more than
//! `icmp_messages`, for the packets it could not put back together: it tells their
//! senders with an ICMP message too. A small device may want fewer than 16. With the feature
//! `small` the default is 4, and the eight places take about 11,600 bytes:
//!
//! ```
//! use fictionet_net::Limits;
//!
//! const SMALL: Limits = Limits::new().icmp_messages(4);
//! assert!(SMALL.memory_bytes() + 18_000 < Limits::new().icmp_messages(16).memory_bytes());
//! ```
//!
//! Making the network needs more stack for a moment, because the value is copied on its way
//! to you: up to 70,000 bytes in a release build, depending on the compiler's flags. Give
//! the thread that makes it as much.
//!
//! # In a `static`
//!
//! An array in `main` is on the stack, which is often small, and so is the network value. To
//! keep both in a `static`, use the crate [`static_cell`](https://docs.rs/static_cell),
//! version 2:
//!
//! ```
//! # use core::mem::MaybeUninit;
//! # use fictionet_net::phy::{FixedLoopback, Medium};
//! # use fictionet_core::Time;
//! # use fictionet_net::address::HardwareAddress;
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::socket::udp::UdpBuffers;
//! use fictionet_net::{BorrowedNet, Limits, Net};
//! use static_cell::{ConstStaticCell, StaticCell};
//!
//! const MAX: Limits = Limits::new().udp(&[(1, UdpBuffers::new().datagrams(2).bytes(1500))]);
//!
//! static MEMORY: ConstStaticCell<[MaybeUninit<u8>; MAX.memory_bytes()]> =
//!     ConstStaticCell::new([MaybeUninit::uninit(); MAX.memory_bytes()]);
//! static NET: StaticCell<BorrowedNet<'static>> = StaticCell::new();
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//! let net = NET.init(
//!     Net::builder_in(HardwareAddress::Ip, secrets()?, MAX)
//!         .build_in(MEMORY.take(), &mut device, Time::ZERO)?,
//! );
//! net.poll(Time::ZERO, &mut device);
//! # Ok(())
//! # }
//! ```
//!
//! `init` gets the network when it is made, so the stack needs room for it once, at the
//! start.
//!
//! # Sizes chosen while the program runs
//!
//! The array sets only the total. The limits can be others than `MAX`, read from a
//! setting for example, as long as they need no more than there is. Memory that one
//! buffer doesn't use is there for any other:
//!
//! ```
//! # use core::mem::MaybeUninit;
//! # use fictionet_net::phy::{FixedLoopback, Medium};
//! # use fictionet_core::Time;
//! # use fictionet_net::address::HardwareAddress;
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::error::BuildError;
//! use fictionet_net::socket::tcp::TcpBuffers;
//! use fictionet_net::{Limits, Net};
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//! let small = TcpBuffers::new().receive_bytes(2048).send_bytes(2048).early_runs(8);
//! let mut memory = [MaybeUninit::uninit(); 110_000];
//!
//! for sockets in [4, 8] {
//!     let groups = [(sockets, small)];
//!     let made = Net::builder_in(HardwareAddress::Ip, secrets()?, Limits::new().tcp(&groups))
//!         .build_in(&mut memory, &mut device, Time::ZERO);
//!     match made {
//!         Ok(_net) => println!("{sockets} sockets fit"),
//!         Err(BuildError::TooSmall { needed }) => println!("{sockets} sockets need {needed} bytes"),
//!         Err(e) => return Err(e.into()),
//!     }
//! }
//! # assert!(Limits::new().tcp(&[(4, small)]).try_memory_bytes()? <= 110_000);
//! # assert!(Limits::new().tcp(&[(8, small)]).try_memory_bytes()? > 110_000);
//! # Ok(())
//! # }
//! ```
//!
//! The loop also shows that the memory is free again when a network is dropped: the next
//! one can use the same array. [`try_memory_bytes`](crate::Limits::try_memory_bytes)
//! gives the size of such limits without making a network.
//!
//! # What is different
//!
//! - `clone` doesn't work: a copy would need memory of its own.
//! - `phy::Loopback` needs a heap. [`FixedLoopback`](crate::phy::FixedLoopback) has a fixed
//!   size.
