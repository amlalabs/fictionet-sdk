//! One socket of a net, borrowed: [`Tcp`], [`Udp`] and [`Listener`]. Each
//! call is the set's own call on the socket's handle; making the view looks
//! nothing up. A view from a shared borrow of the net reads; one from a
//! mutable borrow makes every call.

use core::ops::{Deref, DerefMut};
use fictionet_layer_ip::Memory as IpMemory;

use fictionet_core::{Address, Endpoint};
use fictionet_interface_byte_stream::socket::{RecvOutcome, SendOutcome, TcpSocketFacade};
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_layer_link::Memory as LinkMemory;
use fictionet_stack::iface::InterfaceOf;
use fictionet_stack::sockets::{
    TcpCalls, TcpHandle, TcpMemory, TcpSockets, UdpCalls, UdpHandle, UdpMemory, UdpSockets, UdpTo,
};

use super::TcpListener;
use crate::error::{
    CloseError, InvalidHandle, OptionsError, RecvError, SendError, UdpOptionsError, UdpRecvError,
    UdpSendError,
};
use crate::socket::tcp::{State, TcpOptions, TcpStatus};
use crate::socket::udp::{UdpError, UdpOptions, UdpStatus};

/// Who sent a datagram, and which of your addresses it came to.
///
/// [`Udp::recv_from`] gives you one. Hand it to [`Udp::send_to`] as it is, and the
/// answer goes back the same way. `{}` prints the sender. A sender that has no address
/// yet, such as a DHCP client, shows as 0.0.0.0: it can't be answered like that.
///
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// # let (mut net, mut device) = network()?;
/// use fictionet_net::socket::LocalPort;
/// # use fictionet_core::Time;
/// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
///
/// let server = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
/// let client = net.bind_udp(LocalPort::Any, UdpBuffers::new(), UdpOptions::new())?;
/// net.udp_mut(&client).send_to(b"ping", (ADDRESS, 7000))?;
/// # net.poll(Time::ZERO, &mut device);
/// net.poll(Time::ZERO, &mut device);
///
/// let mut buffer = [0; 1500];
/// let (n, from) = net.udp_mut(&server).recv_from(&mut buffer)?;
/// assert_eq!(from.endpoint().address, ADDRESS);
/// net.udp_mut(&server).send_to(&buffer[..n], from)?;
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpMetadata(UdpTo);

impl UdpMetadata {
    /// A datagram to `endpoint`, sent from your address `local`. `None`: from the socket's
    /// own address, or else the one the network chooses.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::UdpMetadata;
    /// use fictionet_core::Endpoint;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// // This network has several addresses, and the answer must come from this one.
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// let to = UdpMetadata::new(Endpoint::new(ADDRESS, 9000), Some(ADDRESS));
    /// net.udp_mut(&socket).send_to(b"hello", to)?;
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub const fn new(endpoint: Endpoint, local: Option<Address>) -> Self {
        Self(UdpTo {
            remote: endpoint,
            local,
        })
    }

    /// The address and port of the other side.
    #[must_use]
    pub const fn endpoint(&self) -> Endpoint {
        self.0.remote
    }

    /// Which of your addresses the datagram came to, or is to go from.
    #[must_use]
    pub const fn local_address(&self) -> Option<Address> {
        self.0.local
    }
}

impl From<Endpoint> for UdpMetadata {
    #[inline]
    fn from(endpoint: Endpoint) -> Self {
        Self::new(endpoint, None)
    }
}

impl<T: Into<Address>> From<(T, u16)> for UdpMetadata {
    #[inline]
    fn from((address, port): (T, u16)) -> Self {
        Endpoint::from((address, port)).into()
    }
}

impl From<UdpTo> for UdpMetadata {
    #[inline]
    fn from(to: UdpTo) -> Self {
        Self(to)
    }
}

impl core::fmt::Display for UdpMetadata {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.endpoint(), f)
    }
}

/// A TCP connection, ready to use. [`Net::tcp_mut`](super::Net::tcp_mut) gives you one
/// for a [`TcpStream`](crate::TcpStream).
///
/// Send with [`send`](Self::send), receive with [`recv`](Self::recv), and say that you
/// have nothing more to send with [`shutdown`](Self::shutdown). No call waits: each does
/// what it can now, and the next [`poll`](super::Net::poll) moves the data.
///
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// # let (mut net, mut device, client, server) = connection()?;
/// # use fictionet_core::Time;
/// net.tcp_mut(&client).send(b"hello")?;
/// # net.poll(Time::from_millis(5), &mut device);
/// net.poll(Time::from_millis(6), &mut device);
///
/// let mut buffer = [0; 1024];
/// let n = net.tcp_mut(&server).recv(&mut buffer)?;
/// assert_eq!(&buffer[..n], b"hello");
/// # Ok(())
/// # }
/// ```
///
/// [`Net::tcp`](super::Net::tcp) gives one that can only look. The type parameter `T` is
/// that difference, and you never need to write it.
///
/// # Without a copy
///
/// `send` and `recv` copy between your buffer and the connection's. To work in the
/// connection's own buffer:
///
/// | | In one call | In two calls |
/// |---|---|---|
/// | send | [`send_with`](Self::send_with) | [`reserve`](Self::reserve), then [`commit`](Self::commit) |
/// | receive | [`recv_with`](Self::recv_with) | [`peek`](Self::peek), then [`consume`](Self::consume) |
///
/// That buffer is a ring, so one call may give you only the part up to its end. The
/// rest comes with the next, once you have consumed or committed that part. So a message
/// that you can only use whole may never come whole with `peek` or `recv_with`: read it
/// with [`peek_slice`](Self::peek_slice).
pub struct Tcp<T> {
    pub(super) table: T,
    pub(super) h: TcpHandle,
}

/// Shows the socket, and nothing of the table.
impl<T> core::fmt::Debug for Tcp<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Tcp")
            .field("handle", &self.h)
            .finish_non_exhaustive()
    }
}

impl<TM: TcpMemory, T: Deref<Target = TcpSockets<TM>>> Tcp<T> {
    /// What state the connection is in, and how much data waits.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// let status = net.tcp(&client).status()?;
    /// assert!(status.may_send); // the connection is open
    /// assert_eq!(status.send_queue, 0); // the other side has confirmed everything
    /// # let _ = (&mut net, &mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the connection was closed with
    /// [`Net::close`](super::Net::close) or [`Net::abort`](super::Net::abort).
    #[inline]
    pub fn status(&self) -> Result<TcpStatus, InvalidHandle> {
        self.table.status(self.h)
    }

    /// The settings of the connection.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the connection was closed.
    #[inline]
    pub fn options(&self) -> Result<TcpOptions, InvalidHandle> {
        self.table.options(self.h)
    }

    /// Shows you the data that has arrived, at most `max` bytes, without a copy, and leaves
    /// it there. [`consume`](Self::consume) then takes as much of it as you have used.
    ///
    /// With a `max` of zero it shows an empty slice while data waits.
    ///
    /// It may show less than has arrived, and shows the same again until you consume it. So
    /// a message may never be seen whole here, however long you wait: see
    /// [`Tcp`](Self#without-a-copy). [`peek_slice`](Self::peek_slice) shows it whole.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// net.tcp_mut(&client).send(b"GET /")?;
    /// # for ms in 5..9 {
    /// net.poll(fictionet_core::Time::from_millis(ms), &mut device);
    /// # }
    /// let mut tcp = net.tcp_mut(&server);
    /// let data = tcp.peek(usize::MAX)?;
    /// if let Some(end) = data.iter().position(|&byte| byte == b' ') {
    ///     assert_eq!(&data[..end], b"GET");
    ///     tcp.consume(end + 1)?;
    /// }
    /// // The rest is still there to be read.
    /// assert_eq!(tcp.peek(usize::MAX)?, b"/");
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`recv`](Self::recv).
    #[inline]
    pub fn peek<'s>(&'s self, max: usize) -> Result<&'s [u8], RecvError>
    where
        TM: 's,
    {
        self.table.peek(self.h, max)
    }
}

impl<TM: TcpMemory, T: DerefMut<Target = TcpSockets<TM>>> TcpSocketFacade for Tcp<TcpCalls<T>> {
    fn recv_ready(&self) -> usize {
        let Ok(status) = self.status() else {
            return 0;
        };
        status.recv_queue
    }

    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        match self.recv(buf) {
            Ok(0) | Err(RecvError::WouldBlock) => RecvOutcome::Empty,
            Ok(n) => RecvOutcome::Data(n),
            Err(RecvError::Finished) => RecvOutcome::Finished,
            Err(_) => RecvOutcome::Reset,
        }
    }

    fn send_data(&mut self, data: &[u8]) -> SendOutcome {
        match self.send(data) {
            Ok(0) | Err(SendError::WouldBlock) => SendOutcome::Full,
            Ok(n) => SendOutcome::Sent(n),
            Err(_) => SendOutcome::Closed,
        }
    }

    fn close(&mut self) {
        let _ = self.shutdown();
    }

    fn abort(&mut self) {
        let _ = self.table.by_ref().abort(self.h);
    }

    fn is_closed(&self) -> bool {
        let Ok(status) = self.status() else {
            return true;
        };
        matches!(status.state, State::Closed)
    }
}

impl<TM: TcpMemory, T: DerefMut<Target = TcpSockets<TM>>> Tcp<TcpCalls<T>> {
    /// Changes the settings of the connection from now on.
    ///
    /// Start from the present ones to change only some:
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// let options = net.tcp(&client).options()?.nagle(false);
    /// net.tcp_mut(&client).set_options(options)?;
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// [`TcpOptions::timestamps`] is agreed when the connection is made, so changing it
    /// later does nothing.
    ///
    /// # Errors
    ///
    /// - [`OptionsError::InvalidHandle`]: the connection was closed.
    /// - [`OptionsError::InvalidOption`]: a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: TcpOptions) -> Result<(), OptionsError> {
        self.table.by_ref().set_options(self.h, &options)
    }

    /// Says that you will send no more. You can still read what the other side sends.
    ///
    /// What waits to be sent goes first, at the next polls. The other side then reads to
    /// the end and gets [`RecvError::Finished`]. The handle stays yours:
    /// [`Net::close`](super::Net::close) takes it when you are done.
    ///
    /// While the other side has not answered [`connect`](super::Net::connect), this gives the
    /// connection up and drops the data that waits. RFC 9293 section 3.10.4 asks for that, and
    /// for an error too, which no call gives you. So wait until
    /// [`may_send`](crate::socket::tcp::TcpStatus::may_send) is true.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// use fictionet_net::error::RecvError;
    /// use fictionet_core::Time;
    ///
    /// let mut tcp = net.tcp_mut(&client);
    /// tcp.send(b"bye")?;
    /// tcp.shutdown()?;
    /// # for ms in 5..9 {
    /// net.poll(Time::from_millis(ms), &mut device);
    /// # }
    ///
    /// let mut buffer = [0; 64];
    /// let mut tcp = net.tcp_mut(&server);
    /// assert_eq!(tcp.recv(&mut buffer), Ok(3));
    /// assert_eq!(tcp.recv(&mut buffer), Err(RecvError::Finished));
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`CloseError::InvalidHandle`]: the connection was closed with
    ///   [`Net::close`](super::Net::close) or [`Net::abort`](super::Net::abort).
    /// - [`CloseError::InvalidState`]: the connection has already ended.
    #[inline]
    pub fn shutdown(&mut self) -> Result<(), CloseError> {
        self.table.by_ref().close(self.h)
    }

    /// Why packets of this connection may not get through, if a machine on the way has said
    /// so. Each report is given once.
    ///
    /// The connection goes on trying in spite of it. When it gives up,
    /// [`recv`](Self::recv) tells you.
    ///
    /// TCP keeps the type and the code of the message. Its `rest` is always zero here.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, _device, client, _server) = connection()?;
    /// if let Some(report) = net.tcp_mut(&client).take_error()? {
    ///     println!("trouble on the way: {report}");
    /// }
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the connection was closed.
    #[inline]
    pub fn take_error(&mut self) -> Result<Option<IcmpMessage>, InvalidHandle> {
        self.table.by_ref().take_icmp_error(self.h)
    }

    /// How many bytes were given up because the other side cut the connection before it was open.
    /// Each is counted once.
    ///
    /// It does not tell whether your data arrived: a connection that was open and then failed
    /// gives 0 here. [The guide](crate::guide::tcp#how-a-connection-ends) says how to find that out.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the connection was closed.
    #[inline]
    pub fn take_abandoned(&mut self) -> Result<u64, InvalidHandle> {
        self.table.by_ref().take_abandoned(self.h)
    }

    /// Takes bytes to send, as many as there is room for, and says how many that was.
    ///
    /// It may be fewer than you gave. Keep the rest, and send it after a later poll.
    ///
    /// You can send before the connection is open. The bytes then wait, and are dropped if you
    /// call [`shutdown`](Self::shutdown) or [`Net::close`](super::Net::close) before the other
    /// side has answered.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// use fictionet_net::error::SendError;
    /// use fictionet_net::{OwnedNet, TcpStream};
    ///
    /// /// Sends what it can of `data`, and leaves the rest there for the next time.
    /// fn send_some(net: &mut OwnedNet, stream: &TcpStream, data: &mut &[u8]) -> Result<(), SendError> {
    ///     match net.tcp_mut(stream).send(data) {
    ///         Ok(sent) => *data = &data[sent..],
    ///         Err(SendError::WouldBlock) => {} // no room now
    ///         Err(error) => return Err(error),
    ///     }
    ///     Ok(())
    /// }
    /// # let mut data = &[7; 100_000][..];
    /// # send_some(&mut net, &client, &mut data)?;
    /// # assert!(data.len() < 100_000 && !data.is_empty());
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// It works before the connection is open: the data waits until it is.
    ///
    /// # Errors
    ///
    /// - [`SendError::WouldBlock`]: the buffer is full.
    /// - [`SendError::InvalidState`]: you have called [`shutdown`](Self::shutdown), or the
    ///   connection has ended. [`recv`](Self::recv) says how it ended, once you have read
    ///   what arrived before.
    /// - [`SendError::InvalidHandle`]: the connection was closed.
    #[inline]
    pub fn send(&mut self, data: &[u8]) -> Result<usize, SendError> {
        self.table.by_ref().send_slice(self.h, data)
    }

    /// Copies bytes that have arrived into `out` and says how many. With an empty `out` it
    /// is `Ok(0)` while data waits.
    ///
    /// The end is an error, and not `Ok(0)` as in [`Read::read`](https://doc.rust-lang.org/std/io/trait.Read.html#tymethod.read):
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// use fictionet_net::error::RecvError;
    ///
    /// let mut buffer = [0; 1024];
    /// match net.tcp_mut(&client).recv(&mut buffer) {
    ///     Ok(n) => println!("{n} bytes"),
    ///     Err(RecvError::WouldBlock) => {} // nothing yet: try again after a later poll
    ///     Err(RecvError::Finished) => println!("the other side sends no more"),
    ///     Err(error) => println!("the connection failed: {error}"),
    /// }
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`RecvError::WouldBlock`]: nothing has arrived.
    ///
    /// You get the next four only after you have read everything that arrived, and then at
    /// every call:
    ///
    /// - [`RecvError::Finished`]: the other side sends no more. You may still send.
    /// - [`RecvError::Reset`]: the other side cut the connection.
    /// - [`RecvError::Refused`]: the other side did not take the connection.
    /// - [`RecvError::TimedOut`]: the other side stopped answering.
    /// - [`RecvError::InvalidState`]: you closed this side before the connection was open.
    /// - [`RecvError::InvalidHandle`]: the connection was closed with
    ///   [`Net::close`](super::Net::close) or [`Net::abort`](super::Net::abort).
    #[inline]
    pub fn recv(&mut self, out: &mut [u8]) -> Result<usize, RecvError> {
        self.table.by_ref().recv_slice(self.h, out)
    }

    /// Lets `fill` write the bytes to send, without a copy.
    ///
    /// `fill` gets free room of the connection's buffer. It writes at the start of it, and
    /// answers how many bytes to send and a result of its own, which this call returns.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// net.tcp_mut(&client).send_with(|room| {
    ///     let n = room.len().min(5);
    ///     room[..n].copy_from_slice(&b"hello"[..n]);
    ///     (n, ())
    /// })?;
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// Nothing is sent then.
    ///
    /// - [`SendError::WouldBlock`]: the buffer is full. `fill` is not called.
    /// - [`SendError::InvalidCount`]: `fill` answered more bytes than it had room for.
    /// - [`SendError::InvalidState`] and [`SendError::InvalidHandle`]: as for
    ///   [`send`](Self::send).
    #[inline]
    pub fn send_with<R>(
        &mut self,
        fill: impl FnOnce(&mut [u8]) -> (usize, R),
    ) -> Result<R, SendError> {
        let room = self.table.by_ref().send_room(self.h)?;
        let (n, r) = fill(room);
        match self.table.by_ref().send_written(self.h, n) {
            Ok(()) => Ok(r),
            Err(e) => {
                // Gives the room up: nothing of it is sent.
                let _ = self.table.by_ref().send_written(self.h, 0);
                Err(e)
            }
        }
    }

    /// Lets `read` look at the bytes that have arrived, without a copy.
    ///
    /// `read` answers how many of them it has used and a result of its own, which this call
    /// returns. The rest stays for the next time. As with [`peek`](Self::peek), a message may
    /// never be seen whole here.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// # use fictionet_core::Time;
    /// # net.tcp_mut(&client).send(b"hello")?;
    /// # net.poll(Time::from_millis(5), &mut device);
    /// # net.poll(Time::from_millis(6), &mut device);
    /// let first = net.tcp_mut(&server).recv_with(|data| (1, data[0]))?;
    /// assert_eq!(first, b'h');
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// Nothing is taken then.
    ///
    /// - [`RecvError::WouldBlock`]: nothing has arrived. `read` is not called, so its
    ///   slice is never empty.
    /// - [`RecvError::InvalidCount`]: `read` answered more bytes than it was given.
    /// - All others as for [`recv`](Self::recv).
    #[inline]
    pub fn recv_with<R>(&mut self, read: impl FnOnce(&[u8]) -> (usize, R)) -> Result<R, RecvError> {
        let ready = self.table.peek(self.h, usize::MAX)?;
        let run = ready.len();
        let (n, r) = read(ready);
        if n > run {
            return Err(RecvError::InvalidCount);
        }
        self.table.by_ref().consume(self.h, n)?;
        Ok(r)
    }

    /// Gives you free room of the connection's buffer to write into, without a copy. Then
    /// say with [`commit`](Self::commit) how much of it to send.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// let mut tcp = net.tcp_mut(&client);
    /// let room = tcp.reserve()?;
    /// room[..5].copy_from_slice(b"hello");
    /// tcp.commit(5)?;
    /// # let _ = (&mut device, server);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`SendError::WouldBlock`]: the buffer is full.
    /// - [`SendError::InvalidState`] and [`SendError::InvalidHandle`]: as for
    ///   [`send`](Self::send).
    #[inline]
    pub fn reserve<'s>(&'s mut self) -> Result<&'s mut [u8], SendError>
    where
        TM: 's,
    {
        self.table.by_ref().send_room(self.h)
    }

    /// Sends the first `n` bytes that you wrote into the room from
    /// [`reserve`](Self::reserve). With 0, nothing is sent.
    ///
    /// # Errors
    ///
    /// - [`SendError::InvalidCount`]: `n` is more than the room, or there was a poll since
    ///   `reserve`.
    /// - [`SendError::InvalidHandle`]: the connection was closed.
    #[inline]
    pub fn commit(&mut self, n: usize) -> Result<(), SendError> {
        self.table.by_ref().send_written(self.h, n)
    }

    /// Copies bytes that have arrived into `out`, as [`recv`](Self::recv) does, and leaves
    /// them there. [`consume`](Self::consume) then takes as many of them as you have used.
    /// With room in `out` it shows all that has arrived, so this is the call for a message
    /// that you can only use whole. With an empty `out` it is `Ok(0)` while data waits.
    ///
    /// [The echo server](crate::guide::tcp#a-server-for-many-clients) uses it to take only
    /// what it could send back.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device, client, server) = connection()?;
    /// # use fictionet_core::Time;
    /// # net.tcp_mut(&client).send(b"hello")?;
    /// # net.poll(Time::from_millis(5), &mut device);
    /// # net.poll(Time::from_millis(6), &mut device);
    /// let mut buffer = [0; 1024];
    /// let mut tcp = net.tcp_mut(&server);
    /// assert_eq!(tcp.peek_slice(&mut buffer)?, 5);
    /// tcp.consume(2)?;
    /// assert_eq!(tcp.recv(&mut buffer)?, 3); // the rest: b"llo"
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`recv`](Self::recv).
    #[inline]
    pub fn peek_slice(&mut self, out: &mut [u8]) -> Result<usize, RecvError> {
        self.table.by_ref().peek_slice(self.h, out)
    }

    /// Takes `n` bytes that you have looked at with [`peek`](Self::peek) or
    /// [`peek_slice`](Self::peek_slice). They are not shown again.
    ///
    /// # Errors
    ///
    /// - [`RecvError::InvalidCount`]: `n` is more than you were shown. Nothing is taken
    ///   then.
    /// - All others as for [`recv`](Self::recv).
    #[inline]
    pub fn consume(&mut self, n: usize) -> Result<(), RecvError> {
        self.table.by_ref().consume(self.h, n)
    }
}

/// A UDP socket, ready to use. [`Net::udp_mut`](super::Net::udp_mut) gives you one for a
/// [`UdpSocket`](crate::UdpSocket).
///
/// Send with [`send_to`](Self::send_to) and receive with
/// [`recv_from`](Self::recv_from). No call waits: each does what it can now, and the next
/// [`poll`](super::Net::poll) moves the datagrams.
/// [The UDP guide](crate::guide::udp) has whole programs.
///
/// [`Net::udp`](super::Net::udp) gives one that can only look. The type parameter `T` is
/// that difference, and you never need to write it.
pub struct Udp<T> {
    pub(super) table: T,
    pub(super) h: UdpHandle,
}

/// Shows the socket, and nothing of the table.
impl<T> core::fmt::Debug for Udp<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Udp")
            .field("handle", &self.h)
            .finish_non_exhaustive()
    }
}

/// The part of a network that sends and receives datagrams: the `T` of the [`Udp`] that
/// [`Net::udp_mut`](super::Net::udp_mut) gives. You never need to write it.
pub type UdpTable<'a, UM, LM, IM> =
    SocketsOn<UdpCalls<&'a mut UdpSockets<UM>>, &'a InterfaceOf<LM, IM>>;

/// The sockets a call works on, and the interface it sends through. Its parts
/// are type parameters because Aeneas returns no borrow through a field
/// that is itself a `&mut`.
pub struct SocketsOn<S, K> {
    pub(super) sockets: S,
    pub(super) iface: K,
}

impl<S: Deref, K> Deref for SocketsOn<S, K> {
    type Target = S::Target;
    #[inline]
    fn deref(&self) -> &S::Target {
        &self.sockets
    }
}

impl<UM: UdpMemory, T: Deref<Target = UdpSockets<UM>>> Udp<T> {
    /// Whether a datagram waits, and how much room there is.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed.
    #[inline]
    pub fn status(&self) -> Result<UdpStatus, InvalidHandle> {
        self.table.status(self.h)
    }

    /// The settings of the socket.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed.
    #[inline]
    pub fn options(&self) -> Result<UdpOptions, InvalidHandle> {
        self.table.options(self.h)
    }

    /// Looks at the oldest datagram that has arrived and its sender, and leaves it there.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// # use fictionet_core::Time;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to(b"hello", (ADDRESS, 7000))?;
    /// # for ms in 0..3 {
    /// net.poll(Time::from_millis(ms), &mut device);
    /// # }
    /// let (data, from) = net.udp(&socket).peek().map(|(data, from)| (data.len(), from))?;
    /// println!("{data} bytes wait from {}", from.endpoint());
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`UdpRecvError::WouldBlock`]: nothing has arrived.
    /// - [`UdpRecvError::InvalidHandle`]: the socket was closed.
    #[inline]
    pub fn peek<'s>(&'s self) -> Result<(&'s [u8], UdpMetadata), UdpRecvError>
    where
        UM: 's,
    {
        match self.table.peek(self.h) {
            Ok((data, to)) => Ok((data, UdpMetadata(to))),
            Err(e) => Err(e),
        }
    }

    /// The IPv4 options of the oldest datagram, the one that [`peek`](Self::peek) shows.
    ///
    /// Hardly any datagram has some, and those of IPv6 never do: the slice is then empty. They
    /// go with the datagram, so look before you take it.
    ///
    /// # Errors
    ///
    /// As [`peek`](Self::peek).
    ///
    /// # RFCs
    ///
    /// They are the bytes as they stood in the header, padding included. RFC 1122 section
    /// 4.1.3.2 asks UDP to pass them on.
    #[inline]
    pub fn peek_options<'s>(&'s self) -> Result<&'s [u8], UdpRecvError>
    where
        UM: 's,
    {
        self.table.peek_options(self.h)
    }

    /// Copies the oldest datagram into `out`, as [`recv_from`](Self::recv_from) does, and
    /// leaves it there.
    ///
    /// # Errors
    ///
    /// As [`recv_from`](Self::recv_from).
    #[inline]
    pub fn peek_slice(&self, out: &mut [u8]) -> Result<(usize, UdpMetadata), UdpRecvError> {
        match self.table.peek_slice(self.h, out) {
            Ok((n, to)) => Ok((n, UdpMetadata(to))),
            Err(e) => Err(e),
        }
    }
}

impl<UM: UdpMemory, S: DerefMut<Target = UdpSockets<UM>>, K> Udp<SocketsOn<UdpCalls<S>, K>> {
    /// Changes the settings of the socket, for the datagrams you send from now on.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).set_options(UdpOptions::new().hop_limit(Some(1)))?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`UdpOptionsError::InvalidHandle`]: the socket was closed.
    /// - [`UdpOptionsError::InvalidOption`]: a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: UdpOptions) -> Result<(), UdpOptionsError> {
        self.table.sockets.by_ref().set_options(self.h, &options)
    }

    /// Why a datagram of yours did not arrive, if the network has learned of it. It is the
    /// last such news, and is given once.
    ///
    /// `None` does not mean that all arrived: most losses are never reported.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_core::Time;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to(b"hello", (ADDRESS, 9999))?; // a closed port
    /// # for ms in 0..5 {
    /// net.poll(Time::from_millis(ms), &mut device);
    /// # }
    /// if let Some(error) = net.udp_mut(&socket).take_error()? {
    ///     println!("lost: {error}");
    /// #   return Ok(());
    /// }
    /// # unreachable!();
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the socket was closed.
    #[inline]
    pub fn take_error(&mut self) -> Result<Option<UdpError>, InvalidHandle> {
        self.table.sockets.by_ref().take_error(self.h)
    }

    /// Takes the oldest datagram that has arrived: copies it into `out`, and gives its length
    /// and its sender.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::error::UdpRecvError;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// # let _ = &mut device;
    /// let mut buffer = [0; 1500];
    /// match net.udp_mut(&socket).recv_from(&mut buffer) {
    ///     Ok((n, from)) => println!("{n} bytes from {from}"),
    ///     Err(UdpRecvError::WouldBlock) => {} // nothing yet
    ///     Err(error) => return Err(error.into()),
    /// }
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`UdpRecvError::WouldBlock`]: nothing has arrived.
    /// - [`UdpRecvError::Truncated`]: the datagram is longer than `out`. It stays, and the
    ///   next call meets it again. Give a larger buffer, or drop it with
    ///   `recv_from_with(|_, _| ())`.
    /// - [`UdpRecvError::InvalidHandle`]: the socket was closed.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop, as the set's own"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_from(&mut self, out: &mut [u8]) -> Result<(usize, UdpMetadata), UdpRecvError> {
        match self.table.sockets.by_ref().recv_slice(self.h, out) {
            Ok((n, to)) => Ok((n, UdpMetadata(to))),
            Err(e) => Err(e),
        }
    }

    /// Takes the oldest datagram and lets `read` look at it and its sender, without a copy.
    /// Gives what `read` answers.
    ///
    /// It takes datagrams of any length.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// # use fictionet_core::Time;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to(b"hello", (ADDRESS, 7000))?; // to itself
    /// # net.poll(Time::ZERO, &mut device);
    /// net.poll(Time::ZERO, &mut device);
    ///
    /// let length = net.udp_mut(&socket).recv_from_with(|data, _from| data.len())?;
    /// assert_eq!(length, 5);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`UdpRecvError::WouldBlock`]: nothing has arrived. `read` is not called.
    /// - [`UdpRecvError::InvalidHandle`]: the socket was closed.
    #[inline]
    pub fn recv_from_with<R>(
        &mut self,
        read: impl FnOnce(&[u8], UdpMetadata) -> R,
    ) -> Result<R, UdpRecvError> {
        match self.table.sockets.by_ref().recv(self.h) {
            Ok((data, to)) => Ok(read(data, UdpMetadata(to))),
            Err(e) => Err(e),
        }
    }
}

/// Room for a datagram of `len` octets to `to`, which `fill` fills: sent
/// when `fill` answers `Some`, else given up.
pub(super) fn udp_send_with<LM: LinkMemory, UM, S, IM: IpMemory, T>(
    sockets: &mut UdpCalls<S>,
    iface: &InterfaceOf<LM, IM>,
    h: UdpHandle,
    len: usize,
    to: &UdpTo,
    fill: impl FnOnce(&mut [u8]) -> Option<T>,
) -> Result<Option<T>, UdpSendError>
where
    UM: UdpMemory,
    S: DerefMut<Target = UdpSockets<UM>>,
{
    let room = sockets.by_ref().send_room(iface, h, len, to)?;
    let filled = fill(room);
    if filled.is_some() {
        sockets.by_ref().send_written(iface, h)?;
    } else if sockets.by_ref().give_up_room(h).is_err() {
        return Err(UdpSendError::InvalidHandle);
    }
    Ok(filled)
}

impl<LM: LinkMemory, UM, S, IM: IpMemory> Udp<SocketsOn<UdpCalls<S>, &InterfaceOf<LM, IM>>>
where
    UM: UdpMemory,
    S: DerefMut<Target = UdpSockets<UM>>,
{
    /// Sends `data` as one datagram to `to`, at the next [`poll`](super::Net::poll).
    ///
    /// `to` is an address and a port, or the [`UdpMetadata`] of a datagram that you answer.
    /// `Ok` means that the datagram waits to be sent, not that it arrives. If the route there
    /// goes away first, it is dropped when its turn to go comes, and
    /// [`take_error`](Self::take_error) tells from then on.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to(b"hello", (ADDRESS, 9000))?;
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`UdpSendError::WouldBlock`]: too many datagrams wait to be sent. Try again after a
    ///   later poll.
    /// - [`UdpSendError::TooLarge`]: the datagram is longer than can be sent whole, or than
    ///   the socket's whole send queue. See [the sizes](crate::guide::udp#sizes).
    /// - [`UdpSendError::Unaddressable`]: the port is 0, the address names no other
    ///   machine (`0.0.0.0`, `127.0.0.1`, `::1`), this network can't send from the address (it
    ///   has none of that kind, or not the one you named), no route leads there, or it is an
    ///   IPv6 address and the socket has
    ///   [IPv4 options](crate::socket::udp::UdpOptions::ip_options).
    /// - [`UdpSendError::InvalidHandle`]: the socket was closed.
    ///
    /// With [`DfMode::Do`](crate::socket::udp::DfMode::Do), `TooLarge` also counts what the
    /// network has learned of the way to that address, as of the last poll.
    #[inline]
    pub fn send_to(&mut self, data: &[u8], to: impl Into<UdpMetadata>) -> Result<(), UdpSendError> {
        let to = to.into();
        self.table
            .sockets
            .by_ref()
            .send_slice(self.table.iface, self.h, data, &to.0)
    }

    /// Sends one datagram of `len` bytes to `to`, which `fill` writes without a copy.
    ///
    /// When `fill` answers `None`, nothing is sent. Otherwise this call returns its answer. A
    /// place from [`reserve`](Self::reserve) is given up in both cases.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// net.udp_mut(&socket).send_to_with(5, (ADDRESS, 9000), |room| {
    ///     room.copy_from_slice(b"hello");
    ///     Some(())
    /// })?;
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`send_to`](Self::send_to).
    #[inline]
    pub fn send_to_with<T>(
        &mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
        fill: impl FnOnce(&mut [u8]) -> Option<T>,
    ) -> Result<Option<T>, UdpSendError> {
        let to = to.into();
        udp_send_with(
            &mut self.table.sockets,
            self.table.iface,
            self.h,
            len,
            &to.0,
            fill,
        )
    }

    /// Gives you the `len` bytes of the next datagram to `to`, to write into without a copy.
    /// Then send it with [`commit`](Self::commit) or give the room back
    /// with [`cancel`](Self::cancel).
    ///
    /// There is one such place. Reserving again or sending something else gives it up. If
    /// this call fails, an earlier place is still there.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let (mut net, mut device) = network()?;
    /// use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
    ///
    /// let socket = net.bind_udp(7000, UdpBuffers::new(), UdpOptions::new())?;
    /// let mut udp = net.udp_mut(&socket);
    /// udp.reserve(5, (ADDRESS, 9000))?.copy_from_slice(b"hello");
    /// udp.commit()?;
    /// # let _ = &mut device;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`send_to`](Self::send_to).
    #[inline]
    pub fn reserve<'s>(
        &'s mut self,
        len: usize,
        to: impl Into<UdpMetadata>,
    ) -> Result<&'s mut [u8], UdpSendError>
    where
        UM: 's,
    {
        let to = to.into();
        self.table
            .sockets
            .by_ref()
            .send_room(self.table.iface, self.h, len, &to.0)
    }

    /// Gives up any datagram reserved on this socket. Queued datagrams stay queued.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`] if the socket is closed.
    #[inline]
    pub fn cancel(&mut self) -> Result<(), InvalidHandle> {
        self.table.sockets.by_ref().give_up_room(self.h)
    }

    /// Sends the datagram that you wrote into the place from [`reserve`](Self::reserve).
    ///
    /// # Errors
    ///
    /// - [`UdpSendError::InvalidCount`]: nothing is reserved.
    /// - All others as for [`send_to`](Self::send_to).
    #[inline]
    pub fn commit(&mut self) -> Result<(), UdpSendError> {
        let iface = self.table.iface;
        self.table.sockets.by_ref().send_written(iface, self.h)
    }
}

/// An open port, ready to look at or to change. [`Net::listener`](super::Net::listener)
/// and [`Net::listener_mut`](super::Net::listener_mut) give you one for a
/// [`TcpListener`].
///
/// You need it only for its settings and its state. To take clients, call
/// [`Net::accept`](super::Net::accept).
pub struct Listener<L, T> {
    pub(super) handle: L,
    pub(super) table: T,
}

/// Shows the listener, and nothing of the table.
impl<L: core::fmt::Debug, T> core::fmt::Debug for Listener<L, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Listener")
            .field("listener", &self.handle)
            .finish_non_exhaustive()
    }
}

impl<TM: TcpMemory, L: Deref<Target = TcpListener>, T: Deref<Target = TcpSockets<TM>>>
    Listener<L, T>
{
    /// The status of a socket that can take a client now or is just taking one, or, when each
    /// has a client that waits for [`accept`](super::Net::accept), of the one that has waited
    /// longest. `None`: the listener has no socket, and waits for memory.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the listener was closed.
    #[inline]
    pub fn status(&self) -> Result<Option<TcpStatus>, InvalidHandle> {
        self.table.listener_status(&self.handle.listening)
    }

    /// Whether the listener can take another client now, or is just taking one.
    ///
    /// `false` does not mean closed: as many clients as its backlog wait for
    /// [`accept`](super::Net::accept), or there is no memory for more.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the listener was closed.
    #[inline]
    pub fn is_listening(&self) -> Result<bool, InvalidHandle> {
        Ok(self
            .status()?
            .is_some_and(|s| matches!(s.state, State::Listen | State::SynReceived)))
    }

    /// The settings that each connection made to this port starts with.
    ///
    /// # Errors
    ///
    /// [`InvalidHandle`]: the listener was closed.
    #[inline]
    pub fn options(&self) -> Result<TcpOptions, InvalidHandle> {
        self.table.listener_options(&self.handle.listening)
    }
}

impl<TM: TcpMemory, L: DerefMut<Target = TcpListener>, T: DerefMut<Target = TcpSockets<TM>>>
    Listener<L, TcpCalls<T>>
{
    /// Changes the settings of the connections that this listener takes from now on, those
    /// that wait for [`accept`](super::Net::accept) included.
    ///
    /// [`TcpOptions::timestamps`] is agreed when a connection is made, so those keep what they
    /// have.
    ///
    /// # Errors
    ///
    /// Nothing changes then.
    ///
    /// - [`OptionsError::InvalidHandle`]: the listener was closed.
    /// - [`OptionsError::InvalidOption`]: a hop limit of zero.
    #[inline]
    pub fn set_options(&mut self, options: TcpOptions) -> Result<(), OptionsError> {
        self.table
            .by_ref()
            .set_listener_options(&mut self.handle.listening, &options)
    }
}
