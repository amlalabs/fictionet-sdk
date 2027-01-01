//! Copies: a network with all its open connections, as it is now.
//!
//! `net.clone()` copies a whole network. The two then go their own way: nothing
//! done to one changes the other. Use it to try what would happen next, more
//! than once, from the same moment.
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_core::Time;
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let (mut net, mut device) = network()?;
//! # let address = ADDRESS;
//! let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
//! let mut listener = net.listen(80, 1, buffers, options)?;
//! let client = net.connect((address, 80), LocalPort::Any, buffers, options)?;
//! net.tcp_mut(&client).send(b"hello")?;
//!
//! // Copy the device too: it holds the packets that are on their way.
//! let (mut other_net, mut other_device) = (net.clone(), device.clone());
//! other_net.tcp_mut(&client).send(b" again")?;
//!
//! let start = std::time::Instant::now();
//! for _ in 0..10 {
//!     let now = Time::ZERO + start.elapsed();
//!     net.poll(now, &mut device);
//!     other_net.poll(now, &mut other_device);
//! }
//! let mut other_listener = listener.clone();
//! let server = net.accept(&mut listener)?.ok_or("no client")?;
//! let other_server = other_net.accept(&mut other_listener)?.ok_or("no client")?;
//!
//! let mut buffer = [0; 64];
//! assert_eq!(net.tcp_mut(&server).recv(&mut buffer)?, 5);
//! assert_eq!(other_net.tcp_mut(&other_server).recv(&mut buffer)?, 11);
//! # Ok(())
//! # }
//! ```
//!
//! - **Handles.** A handle made before the copy names the same socket in both,
//!   as `client` does above. A listener changes when it accepts, so give each
//!   copy its own with `clone`.
//! - **Secrets.** The copy has the same [`Secrets`](crate::Secrets), and picks
//!   the same port numbers next. Do not put both on one real network: whoever
//!   sees one can guess what the other will send.
//! - **Memory.** The copy takes its own, from a clone of the allocator. If there is
//!   not enough, `clone` ends the program, as it does for a `Vec`: it can't return an
//!   error. It needs the feature `alloc`. A network on memory that you declared
//!   ([`BorrowedNet`](crate::BorrowedNet)) can't be cloned.
