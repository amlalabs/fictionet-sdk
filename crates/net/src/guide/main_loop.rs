//! The main loop: when to poll and how long to sleep.
//!
//! A network does nothing by itself. Your program runs it in a loop of three
//! steps:
//!
//! 1. **Poll.** [`Net::poll`](crate::Net::poll) takes the packets the device
//!    received and sends those that are due.
//! 2. **Work.** Use your sockets until they have nothing more for you.
//! 3. **Sleep** until a packet arrives or until the time
//!    [`Net::poll_at`](crate::Net::poll_at) gives, whichever comes first.
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::phy::Device;
//! use fictionet_net::time::{Duration, Instant};
//! use fictionet_net::{Error, OwnedNet};
//!
//! /// Runs `net` until `work` says that it is done.
//! ///
//! /// `wait` sleeps until the device has a packet, but no longer than the time
//! /// it is given. `None` means that only a packet can wake it.
//! fn run<D: Device>(
//!     net: &mut OwnedNet,
//!     device: &mut D,
//!     mut work: impl FnMut(&mut OwnedNet) -> Result<bool, Error>,
//!     mut wait: impl FnMut(&mut D, Option<Duration>),
//! ) -> Result<(), Error> {
//!     let start = std::time::Instant::now();
//!     loop {
//!         let now = Instant::from_micros(start.elapsed().as_micros() as i64);
//!         net.poll(now, device);
//!         if work(net)? {
//!             return Ok(());
//!         }
//!         wait(device, net.poll_delay(now));
//!     }
//! }
//! # fn main() -> Result<(), Error> {
//! #     let (mut net, mut device) = network()?;
//! #     use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
//! #     let server = net.bind_udp(9, UdpBuffers::new(), UdpOptions::new())?;
//! #     let client = net.bind_udp(fictionet_net::socket::LocalPort::Any, UdpBuffers::new(), UdpOptions::new())?;
//! #     net.udp_mut(&client).send_to(b"hi", (ADDRESS, 9))?;
//! #     run(&mut net, &mut device, |net| Ok(net.udp(&server).status()?.can_recv), |_, _| ())
//! # }
//! ```
//!
//! With a file or a socket under the device, `wait` is the system's `poll` or
//! `epoll` with that time limit. On a small machine it is a sleep that the
//! network card's interrupt ends.
//!
//! # What `poll_at` tells you
//!
//! [`poll_at`](crate::Net::poll_at) gives a time, and
//! [`poll_delay`](crate::Net::poll_delay) the time left until then:
//!
//! | Answer | Meaning |
//! |---|---|
//! | the time you passed, or a delay of zero | There is something to send now. Poll again at once. |
//! | a later time | Nothing to do until then, unless a packet arrives. |
//! | `None` | Nothing to do until a packet arrives or you use a socket. |
//!
//! The answer changes when you use a socket, so ask after the work and not
//! before it. Polling early or more often than needed does no harm.
//!
//! Three things it does not know:
//!
//! - **Packets that wait in the device.** Something else has to wake you for
//!   them: that is what `wait` does above.
//! - **Data that waits in your sockets.** If you leave some unread, nothing
//!   reminds you of it. Read until there is no more.
//! - **Your own timers.** Sleep until the earlier of the two times.
//!
//! **Leave the loop before you sleep,** as `run` does above. A closed connection can
//! have a last step to do four minutes later, and a loop that sleeps first ends that
//! late.
//!
//! **Two networks in one loop:** poll both, and sleep for the shorter delay of the
//! two. If you write the cable between them, don't sleep while a packet waits in
//! it.
//!
//! When the device has no room for a packet, `poll_at` says "now" until it has.
//! Wait for the device then, or the loop runs without a pause. But poll again every
//! few seconds while you wait: timers only run when you poll.
//!
//! # With a loopback device
//!
//! A [`Loopback`](crate::phy::Loopback) hands back what you send it. A packet
//! that one poll sends is received by the *next*, so a question and its answer
//! take several. Tests do not sleep. They count the time up themselves, and run
//! the same way each time:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! # use fictionet_net::time::Instant;
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, mut device) = network()?;
//! for ms in 0..100 {
//!     net.poll(Instant::from_millis(ms), &mut device);
//!     // Work on the sockets here.
//! }
//! # Ok(())
//! # }
//! ```
//!
//! A loop that does sleep has to look into the loopback first, since `poll_at`
//! does not know of the packets there. [`queued`](crate::phy::Loopback::queued) says
//! how many there are:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::OwnedNet;
//! use fictionet_net::phy::Loopback;
//! use fictionet_net::time::{Duration, Instant};
//!
//! /// How long to sleep. `None`: nothing will happen until you use a socket.
//! fn delay(net: &mut OwnedNet, device: &Loopback, now: Instant) -> Option<Duration> {
//!     if device.queued() > 0 {
//!         return Some(Duration::ZERO);
//!     }
//!     net.poll_delay(now)
//! }
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, mut device) = network()?;
//! # let now = Instant::ZERO;
//! # use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
//! # let server = net.bind_udp(9, UdpBuffers::new(), UdpOptions::new())?;
//! # net.poll(now, &mut device);
//! # assert_eq!(delay(&mut net, &device, now), None);
//! # net.udp_mut(&server).send_to(b"hi", (ADDRESS, 9))?;
//! # net.poll(now, &mut device);
//! # assert_eq!(delay(&mut net, &device, now), Some(Duration::ZERO));
//! # net.poll(now, &mut device);
//! # assert!(net.udp(&server).status()?.can_recv);
//! # Ok(())
//! # }
//! ```
//!
//! # The clock
//!
//! An [`Instant`](crate::time::Instant) counts microseconds from a start you
//! choose, such as the start of your program. Take it from a clock that never
//! goes back, as `std::time::Instant` does. The network counts in whole
//! milliseconds. [`time`](crate::time) shows how to go from one to the other.
