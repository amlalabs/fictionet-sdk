//! TCP: a client, a server for many clients, and how connections end.
//!
//! The programs here use a loopback device and count the time up themselves.
//! [The main loop](super::main_loop) shows the loop of a real program.
//!
//! # A client
//!
//! [`connect`](crate::Net::connect) returns at once, before the server has
//! answered. You can [`send`](crate::Tcp::send) straight away: the data waits
//! and goes out when the connection is open.
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::error::RecvError;
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! # use fictionet_core::Time;
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, mut device) = network()?;
//! # let server = ADDRESS;
//! let stream = net.connect((server, 80), LocalPort::Any, TcpBuffers::new(), TcpOptions::new())?;
//! net.tcp_mut(&stream).send(b"hello")?;
//! # // Nothing listens there, so the answer is a refusal.
//! # for ms in 0..10 { net.poll(Time::from_millis(ms), &mut device); }
//!
//! // After each poll:
//! let mut buffer = [0; 1024];
//! match net.tcp_mut(&stream).recv(&mut buffer) {
//!     Ok(n) => println!("got {:?}", &buffer[..n]),
//!     Err(RecvError::WouldBlock) => {}              // nothing yet
//!     Err(RecvError::Finished) => println!("the server sends no more"),
//!     Err(error) => println!("it failed: {error}"), // such as Refused
//! }
//! # assert_eq!(net.tcp_mut(&stream).recv(&mut buffer), Err(RecvError::Refused));
//! # Ok(())
//! # }
//! ```
//!
//! No call waits. Where one would have to, it answers `WouldBlock`: nothing has
//! arrived, or there is no room to send. The end is an error too, and not `Ok(0)`
//! as in the standard library:
//! [`RecvError::Finished`](crate::error::RecvError::Finished).
//!
//! `send` takes what the socket's buffer has room for and says how many bytes
//! that was. Keep the rest and send it after a later poll.
//!
//! **Do not close a connection before it is open.** While the other side has not
//! answered, [`shutdown`](crate::Tcp::shutdown) and [`close`](crate::Net::close) give
//! the connection up and drop the data that waits, and no call tells you of it. The
//! connection is open when `net.tcp(&stream).status()?.may_send` is true.
//!
//! # A server for many clients
//!
//! [`listen`](crate::Net::listen) opens a port, and
//! [`accept`](crate::Net::accept) gives you each client's connection.
//!
//! `listen` is told how many clients can wait until you `accept` them, as in the
//! standard library. The next client that tries is refused. Choose as many as may
//! arrive between two polls.
//!
//! This echo server lets four clients wait, and four connect at the same moment:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_core::{Address, Cidr};
//! use fictionet_net::error::RecvError;
//! use fictionet_net::phy::{Loopback, Medium};
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! use fictionet_core::Time;
//! use fictionet_net::address::HardwareAddress;
//! use fictionet_net::{Error, Net, OwnedNet, TcpStream};
//!
//! const CLIENTS: usize = 4;
//!
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     let mut device = Loopback::new(Medium::Ip);
//!     let mut net = Net::builder(HardwareAddress::Ip, secrets()?)
//!         .build(&mut device, Time::ZERO)?;
//!     let address = Address::V4([10, 0, 0, 1]);
//!     net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
//!
//!     let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
//!     let mut listener = net.listen(7, CLIENTS, buffers, options)?;
//!     let mut connections = Vec::new();
//!
//!     let mut clients = Vec::new();
//!     for _ in 0..CLIENTS {
//!         let client = net.connect((address, 7), LocalPort::Any, buffers, options)?;
//!         net.tcp_mut(&client).send(b"hello")?;
//!         clients.push(client);
//!     }
//!
//!     let mut echoed = 0;
//!     let start = std::time::Instant::now();
//!     for _ in 0..100 {
//!         net.poll(Time::ZERO + start.elapsed(), &mut device);
//!
//!         while let Some(stream) = net.accept(&mut listener)? {
//!             connections.push(stream);
//!         }
//!         for stream in std::mem::take(&mut connections) {
//!             match echo(&mut net, &stream) {
//!                 // It waits for the client.
//!                 Ok(()) | Err(Error::WouldBlock) => connections.push(stream),
//!                 // The client is done. What is still to be sent goes first.
//!                 Err(Error::Finished) => net.close(stream)?,
//!                 // The connection failed. The other clients don't notice.
//!                 Err(_) => net.abort(stream)?,
//!             }
//!         }
//!
//!         for client in std::mem::take(&mut clients) {
//!             let mut buffer = [0; 64];
//!             match net.tcp_mut(&client).recv(&mut buffer) {
//!                 Ok(n) => {
//!                     assert_eq!(&buffer[..n], b"hello");
//!                     echoed += 1;
//!                     net.close(client)?;
//!                 }
//!                 Err(RecvError::WouldBlock) => clients.push(client), // no answer yet
//!                 Err(error) => return Err(error.into()),
//!             }
//!         }
//!     }
//!     assert_eq!(echoed, CLIENTS);
//!     assert!(connections.is_empty());
//!     Ok(())
//! }
//!
//! /// Sends back what has arrived, until there is nothing more or no room to send.
//! fn echo(net: &mut OwnedNet, stream: &TcpStream) -> Result<(), Error> {
//!     let mut tcp = net.tcp_mut(stream);
//!     let mut buffer = [0; 1024];
//!     loop {
//!         let n = tcp.peek_slice(&mut buffer)?;
//!         let sent = tcp.send(&buffer[..n])?;
//!         tcp.consume(sent)?; // the rest stays for the next time
//!     }
//! }
//! ```
//!
//! `secrets()` is the function of [the first program](crate#a-first-program).
//!
//! Each client that waits has a socket of its own, and its memory is taken by
//! `listen`. When you accept one, the listener takes another socket in its place. If
//! there is no memory for that, fewer clients can wait until you call `accept` again
//! after some is free. So the [`Limits`](crate::Limits) of a network without a heap
//! need a socket for each client that can wait, and one for each open connection.
//!
//! # How a connection ends
//!
//! | Call | What happens | What you can still do |
//! |---|---|---|
//! | [`shutdown`](crate::Tcp::shutdown) | Sends what is waiting, then tells the other side that no more comes. | Read. The handle stays yours. |
//! | [`close`](crate::Net::close) | The same, and gives the handle back. | Nothing. |
//! | [`abort`](crate::Net::abort) | Drops what is waiting and cuts the connection. | Nothing. |
//!
//! All three only make the packet ready. Keep polling, or it never leaves: a
//! network that is dropped sends nothing more.
//!
//! **Did my data arrive?** Find out before you call `shutdown` or `close`. When `send` has
//! taken all your data, go on polling until `send_queue` in the
//! [`status`](crate::Tcp::status) is 0, and look at the state in that same status. If it is
//! not [`State::Closed`](crate::socket::tcp::State::Closed), the other side has confirmed
//! all of it. Once it is `Closed`, nothing tells you any more: a connection that failed has
//! an empty queue too.
//!
//! "Confirmed" means that the other machine has the data. It does not say that the
//! program there has read it.
//!
//! **When may I stop polling?** After `shutdown`, when the state is one of these two:
//!
//! - [`State::Closed`](crate::socket::tcp::State::Closed): both sides have ended, or the
//!   connection failed.
//! - [`State::TimeWait`](crate::socket::tcp::State::TimeWait): your side ended first, and you
//!   have everything that the other side sent. You lose nothing if you stop. But if your
//!   last confirmation got lost, the other side sends its last packet again, for about
//!   three minutes, and never learns that you have its data. To spare it that, poll for a
//!   few seconds more.
//!
//! If the other side never ends, neither state comes. When you don't want to wait and read
//! any more, call `close`.
//!
//! After `abort`, one poll sends the packet, if the device has room. If that packet is
//! lost, the other side hears of the end when it next sends something, as long as you still
//! poll. Otherwise it notices only by its own [timeout](#when-the-other-machine-is-gone).
//!
//! The socket of a closed connection is free again:
//!
//! - at once, when the other side closed first and has confirmed your data;
//! - four minutes after both sides have closed, when yours closed first, so that
//!   late packets of the old connection can't be taken for a new one. A server
//!   that closes first needs sockets for those connections too;
//! - a minute after `close`, when the other side has confirmed your end and never ends
//!   itself;
//! - never, while the other side is there but does not read data of yours that
//!   still waits. Use `abort` for such a connection.
//!
//! When the connection ended by itself, you can still read what arrived before.
//! After that each `recv` gives the reason:
//!
//! | Error | What happened |
//! |---|---|
//! | [`Finished`](crate::error::RecvError::Finished) | The other side sends no more. You may still send. It stays so when the connection fails later. |
//! | [`Refused`](crate::error::RecvError::Refused) | The port is not open there, or too many clients were waiting. |
//! | [`Reset`](crate::error::RecvError::Reset) | The other side cut the connection. |
//! | [`TimedOut`](crate::error::RecvError::TimedOut) | The other side stopped answering. |
//!
//! Close the handle in each case.
//!
//! # When the other machine is gone
//!
//! Without any settings, `connect` gives up after about three minutes, and so
//! does an open connection whose data is not confirmed. An open connection with
//! nothing to send never notices that the other machine is gone. Two settings
//! change that:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! use fictionet_net::socket::LocalPort;
//! use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
//! use core::time::Duration;
//!
//! # fn main() -> Result<(), fictionet_net::Error> {
//! # let (mut net, _) = network()?;
//! # let server = ADDRESS;
//! let options = TcpOptions::new()
//!     // Give up when the connection does not open, or data is not confirmed,
//!     // in 5 seconds.
//!     .timeout(Some(Duration::from_secs(5)))
//!     // Ask after 30 seconds of silence whether the other machine is there.
//!     .keep_alive(Some(Duration::from_secs(30)));
//! let stream = net.connect((server, 80), LocalPort::Any, TcpBuffers::new(), options)?;
//! # Ok(())
//! # }
//! ```
//!
//! A connection that ends this way gives [`TimedOut`](crate::error::RecvError::TimedOut).
//! With only one of the two:
//!
//! | The other machine | `timeout` | `keep_alive` |
//! |---|---|---|
//! | does not answer `connect`, or does not confirm your data | ends after the timeout, and after about 3 minutes even if the timeout is longer | no change |
//! | is gone, and you have nothing to send | no change | asks 9 times, then ends: after 5 minutes if you ask every 30 seconds |
//!
//! With both, a connection with nothing to send ends sooner: when two questions or
//! more had no answer and the timeout is over.
//!
//! # When the other program does nothing
//!
//! Neither setting ends a connection whose other machine still answers. A client
//! that says nothing, or one that never reads what you send, keeps its socket for as
//! long as it likes. Keep the time yourself, and cut it off:
//!
//! ```
//! # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
//! # use fictionet_net::error::RecvError;
//! use core::time::Duration;
//! use fictionet_core::Time;
//! use fictionet_net::{Error, OwnedNet, TcpStream};
//!
//! const LONGEST_SILENCE: Duration = Duration::from_secs(60);
//!
//! struct Client {
//!     stream: TcpStream,
//!     last_heard: Time,
//! }
//!
//! /// Reads from a client. `None`: it is gone, or we let it go.
//! fn serve(net: &mut OwnedNet, mut client: Client, now: Time) -> Result<Option<Client>, Error> {
//!     let mut buffer = [0; 1024];
//!     match net.tcp_mut(&client.stream).recv(&mut buffer) {
//!         Ok(_) => client.last_heard = now,
//!         Err(RecvError::WouldBlock) if now >= client.last_heard + LONGEST_SILENCE => {
//!             net.abort(client.stream)?;
//!             return Ok(None);
//!         }
//!         Err(RecvError::WouldBlock) => {}
//!         Err(_) => {
//!             net.close(client.stream)?;
//!             return Ok(None);
//!         }
//!     }
//!     Ok(Some(client))
//! }
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let (mut net, mut device, stream, server) = connection()?;
//! # let client = Client { stream: server, last_heard: Time::ZERO };
//! # let client = serve(&mut net, client, Time::from_millis(59_000))?.ok_or("too early")?;
//! # assert!(serve(&mut net, client, Time::from_millis(60_000))?.is_none());
//! # for _ in 0..2 { net.poll(Time::from_millis(60_000), &mut device); }
//! # assert_eq!(net.tcp(&stream).peek(1), Err(RecvError::Reset));
//! # Ok(())
//! # }
//! ```
//!
//! Wake up for it too: sleep until `last_heard + LONGEST_SILENCE` if that is
//! before [`poll_at`](crate::Net::poll_at).
//!
//! # A port that never refuses
//!
//! [`Builder::syn_cookies`](crate::Builder::syn_cookies) is another way to meet
//! clients that come while as many wait as can. While a connection of the port
//! is still open, such a client is told to wait instead of being refused, and
//! takes no socket. It gets in when it next sends and there is room.
//!
//! It does not replace room for more clients in `listen`:
//!
//! - The first clients of a port, before any connection is open, are refused as
//!   before. So are waiting clients when the last connection has ended.
//! - A client that can take only small packets is refused as before: one that offers an
//!   MSS under 536 over IPv4, or under 1,220 over IPv6.
//! - A client that waits for the server to speak first, as in SMTP and SSH,
//!   sends nothing and may wait for ever.
//! - A client that has waited 60 to 120 seconds is refused.
//! - A client that sends more than one packet while it is told to wait has the
//!   later ones refused.
//! - A copy of a client's packet that arrives in that time, after the
//!   connection has ended, opens it again. All SYN cookies have this.
