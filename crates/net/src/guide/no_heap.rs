//! Without a heap: a network in memory that you set aside.
//!
//! On a microcontroller there may be no heap, or you may want to know before the
//! program starts how much memory the network takes. Then give the network an ordinary
//! array of bytes. It keeps its sockets and their buffers there and allocates nothing.
//!
//! ```toml
//! [dependencies]
//! fictionet-net = { git = "https://github.com/amlalabs/fictionet-sdk", default-features = false }
//! fictionet-core = { git = "https://github.com/amlalabs/fictionet-sdk" }
//! ```
//!
//! With the one crate `fictionet`, put `default-features = false` on that.
//!
//! # A whole program
//!
//! ```
//! use core::mem::MaybeUninit;
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::phy::{FixedLoopback, Medium};
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::time::Instant;
//! use fictionet_net::address::HardwareAddress;
//! use fictionet_net::{Error, Limits, Net, Secrets};
//!
//! /// The most sockets and the largest buffers this program uses.
//! const MAX: Limits = Limits::new()
//!     .tcp_sockets(3)
//!     .tcp_receive_bytes(2048)
//!     .tcp_send_bytes(2048)
//!     .tcp_early_runs(8);
//!
//! fn main() -> Result<(), Error> {
//!     let mut memory = [MaybeUninit::uninit(); MAX.memory_bytes()];
//!     let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets(), MAX)
//!         .build_in(&mut memory, &mut device, Instant::ZERO)?;
//!
//!     let address = Address::V4([10, 0, 0, 1]);
//!     net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
//!     let mut listener = net.listen(80)?;
//!     let client = net.connect((address, 80), LocalPort::Any)?;
//!     net.tcp_mut(&client).send(b"hello")?;
//!
//!     let mut server = None;
//!     for ms in 0..100 {
//!         net.poll(Instant::from_millis(ms), &mut device);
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
//! All other calls are the same as with a heap. The type of the network is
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
//! | Each TCP socket of the program above | about 10,500 |
//! | One UDP socket with the defaults | about 136,000 |
//! | One UDP socket with 2 datagrams and 1500 bytes | about 4,300 |
//! | 64 [`neighbors`](crate::Limits::neighbors), the default when there are few sockets | about 16,600 |
//!
//! The network value itself takes about 46,800 bytes more, wherever you keep it. These
//! numbers are for a 64-bit computer; on a 32-bit chip they are a little smaller.
//!
//! Of the network value, 24,320 bytes are room for 16 ICMP messages, such as answers to
//! `ping`, that wait to be sent. While all places are taken, the next `ping` gets no answer.
//! With room for 4, the least, the value takes about 28,500 bytes.
//!
//! Making the network needs more stack for a moment, because the value is copied on its way
//! to you: 290,000 to 460,000 bytes in a release build, depending on the compiler's flags,
//! and 170,000 to 270,000 with room for 4 messages. Give the thread that makes it as much.
//!
//! To choose the room, write out the type of the network, which has the two sizes in it:
//!
//! ```
//! # use core::mem::MaybeUninit;
//! # use fictionet_net::phy::{FixedLoopback, Medium};
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # use fictionet_net::{Limits, Net};
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::memory::{Borrowed, NoHeap, OwnedLink, OwnedTcp, OwnedUdp};
//! use fictionet_net::memory::{message_arena, reassembly_arena};
//!
//! const PACKETS: usize = reassembly_arena(1500);
//! const MESSAGES: usize = message_arena(1500, 4);
//! type SmallNet<'a> = Net<
//!     OwnedTcp<Borrowed<'a>>,
//!     OwnedUdp<false, Borrowed<'a>, NoHeap>,
//!     OwnedLink<Borrowed<'a>>,
//!     PACKETS,
//!     MESSAGES,
//! >;
//!
//! # const MAX: Limits = Limits::new().udp_sockets(1).udp_datagrams(2).udp_queue_bytes(1500);
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut memory = [MaybeUninit::uninit(); MAX.memory_bytes()];
//! # let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//! let net: SmallNet<'_> = Net::builder(HardwareAddress::Ip, secrets()?, MAX)
//!     .ip_arenas::<PACKETS, MESSAGES>()
//!     .build_in(&mut memory, &mut device, Instant::ZERO)?;
//! # assert!(size_of_val(&net) < 32_000);
//! # Ok(())
//! # }
//! ```
//!
//! A number under 4 or above 16 is an error of the compiler.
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
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::{BorrowedNet, Limits, Net};
//! use static_cell::{ConstStaticCell, StaticCell};
//!
//! const MAX: Limits = Limits::new().udp_sockets(1).udp_datagrams(2).udp_queue_bytes(1500);
//!
//! static MEMORY: ConstStaticCell<[MaybeUninit<u8>; MAX.memory_bytes()]> =
//!     ConstStaticCell::new([MaybeUninit::uninit(); MAX.memory_bytes()]);
//! static NET: StaticCell<BorrowedNet<'static>> = StaticCell::new();
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//! let net = NET.init(
//!     Net::builder(HardwareAddress::Ip, secrets()?, MAX)
//!         .build_in(MEMORY.take(), &mut device, Instant::ZERO)?,
//! );
//! net.poll(Instant::ZERO, &mut device);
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
//! # use fictionet_net::time::Instant;
//! # use fictionet_net::address::HardwareAddress;
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::error::BuildError;
//! use fictionet_net::{Limits, Net};
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let mut device = FixedLoopback::<4, 1500>::new(Medium::Ip);
//! let small = Limits::new().tcp_receive_bytes(2048).tcp_send_bytes(2048).tcp_early_runs(8);
//! let mut memory = [MaybeUninit::uninit(); 60_000];
//!
//! for sockets in [4, 8] {
//!     let made = Net::builder(HardwareAddress::Ip, secrets()?, small.tcp_sockets(sockets))
//!         .build_in(&mut memory, &mut device, Instant::ZERO);
//!     match made {
//!         Ok(_net) => println!("{sockets} sockets fit"),
//!         Err(BuildError::TooSmall { needed }) => println!("{sockets} sockets need {needed} bytes"),
//!         Err(e) => return Err(e.into()),
//!     }
//! }
//! # assert!(small.tcp_sockets(4).try_memory_bytes()? <= 60_000);
//! # assert!(small.tcp_sockets(8).try_memory_bytes()? > 60_000);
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
//! - `default-features = false` also leaves out `Algorithm::Cubic`, a second way for a TCP
//!   connection to choose its speed. The feature `socket-tcp-cubic` adds it again.
