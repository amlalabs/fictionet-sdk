//! UDP: questions and answers, with a time limit.
//!
//! A server binds a port, and answers each datagram to the address it came
//! from. A client binds [`LocalPort::Any`](crate::socket::LocalPort::Any), a free
//! port that the network chooses.
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::error::UdpRecvError;
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
//! # use fictionet_core::Time;
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, mut device) = network()?;
//! # let address = ADDRESS;
//! let server = net.bind_udp(9000, UdpBuffers::new(), UdpOptions::new())?;
//! let client = net.bind_udp(LocalPort::Any, UdpBuffers::new(), UdpOptions::new())?;
//! net.udp_mut(&client).send_to(b"time?", (address, 9000))?;
//!
//! let mut buffer = [0; 1500];
//! let start = std::time::Instant::now();
//! for _ in 0..10 {
//!     net.poll(Time::ZERO + start.elapsed(), &mut device);
//!     match net.udp_mut(&server).recv_from(&mut buffer) {
//!         Ok((_, from)) => net.udp_mut(&server).send_to(b"12:00", from)?,
//!         Err(UdpRecvError::WouldBlock) => {} // nothing has arrived
//!         Err(error) => return Err(error.into()),
//!     }
//! }
//!
//! let (n, from) = net.udp_mut(&client).recv_from(&mut buffer)?;
//! assert_eq!(&buffer[..n], b"12:00");
//! assert_eq!(from.endpoint().port, 9000);
//! # Ok(())
//! # }
//! ```
//!
//! `from` holds the sender, and the address of yours that the datagram came to.
//! Given to `send_to` as it is, it sends the answer back the same way.
//!
//! # Datagrams get lost
//!
//! `Ok` from `send_to` means that the datagram is in the socket's queue. It may
//! still get lost on the way, so a client asks again after a while. Keep the
//! time of the next question yourself, and sleep until it or until
//! [`poll_at`](crate::Net::poll_at), whichever is earlier:
//!
//! ```
//! use fictionet_core::Time;
//!
//! fn wake_at(ask_again_at: Time, poll_at: Option<Time>) -> Time {
//!     poll_at.map_or(ask_again_at, |at| at.min(ask_again_at))
//! }
//! # let (early, late) = (Time::ZERO, Time::from_millis(1_000));
//! # assert_eq!(wake_at(late, Some(early)), early);
//! # assert_eq!(wake_at(late, None), late);
//! ```
//!
//! Anyone can send to your port. A client checks that `from.endpoint()` is the
//! server it asked.
//!
//! Sometimes the network learns why a datagram did not arrive: the port is
//! not open there, or there is no way to the address.
//! [`take_error`](crate::Udp::take_error) gives you the last such news. No news
//! does not mean that it arrived.
//!
//! # A machine without an address
//!
//! A machine can ask for its own address over UDP. That is what DHCP is: a request
//! to every machine on the cable, and a server's answer with an address to use.
//! [`Net::start_bootstrap`](crate::Net::start_bootstrap) has the client's side. A
//! server is an ordinary socket, and needs
//! [`Net::learn_neighbor`](crate::Net::learn_neighbor) to answer.
//!
//! # Sizes
//!
//! A datagram is sent whole or not at all. Over a device for 1500 bytes, IPv4
//! has room for 1472 bytes of data and IPv6 for 1452. The socket's send queue is
//! the other limit: a datagram is never longer than its
//! [`bytes`](crate::socket::udp::UdpBuffers::bytes). `send_to` answers
//! [`TooLarge`](crate::error::UdpSendError::TooLarge) for more than the smaller of
//! the two; the socket's IP options count in both. The default queue has room for any
//! datagram. For a longer one than yours takes, give `bind_udp` more `bytes`.
//!
//! `recv_from` with a buffer that is too small answers
//! [`Truncated`](crate::error::UdpRecvError::Truncated), and the datagram stays. The next call
//! meets it again, so give a larger buffer or drop it with
//! `recv_from_with(|_, _| ())`.
