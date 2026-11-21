#![no_std]

//! Sockets: what the socket layer and the user's code give each other.
//!
//! Down: the user's calls ([`Command`]). Up: what the socket layer tells the
//! user ([`Event`]). The Lean is `Sockets.Command` and `Sockets.Event` in
//! `rfc/sockets/SocketsSpec.lean`, constructor for constructor, written from
//! RFC 9293 3.9.1 and 3.10, RFC 1122 4.1.4 and 4.2.4, and RFC 768's User
//! Interface. Like it, this crate holds types and no rules.
//!
//! A binding is a passive OPEN with a backlog. Each of its connection
//! records has two buffers, the first given with [`Command::Bind`], each
//! further one with [`Command::Listen`], as smoltcp's `Socket::new(rx, tx)`
//! takes them. The socket layer completes connections itself and tells the
//! user with [`Event::NewConnection`]; [`Command::Accept`] gives the user
//! the connection's [`Name`]. An active [`Command::Open`] is named at once.
//! What TCP tells of a connection comes up as the socket layer is stepped.
//! Buffers come back when a connection closes ([`Event::Closed`]), when an
//! unbound binding's record closes ([`Event::Released`]), or in the call
//! that is refused ([`Event::Refused`]).
//!
//! The type parameters: `E` what an OPEN names (RFC 9293 3.9.1.1: local
//! port, remote socket, local IP address), `P` what an opened connection is
//! (its socket pair), `F` a buffer, `B` the owner of a span of octets in a
//! byte-stream command or event, and UDP's own types: `R` the request that
//! creates a receive port, `U` a call on one, `X` what UDP gives one.

pub use fictionet_core::pool::Id as Name;
pub use fictionet_interface_byte_stream as byte_stream;

/// Why a call is answered with an error and not serviced, each in the RFC's
/// words (RFC 9293 3.10), `Sockets.CallError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// "error: connection does not exist" (RFC 9293 3.10.2 to 3.10.6,
    /// CLOSED STATE): the name names no binding, connection or port the user
    /// holds, or the connection was aborted.
    ConnectionDoesNotExist,
    /// "error: connection closing" (RFC 9293 3.10.2, 3.10.4): a SEND after
    /// CLOSE, or a second CLOSE.
    ConnectionClosing,
    /// "error: insufficient resources" (RFC 9293 3.10.1): "If there is no
    /// room to create a new connection".
    InsufficientResources,
    /// "error: remote socket unspecified" (RFC 9293 3.10.1): an active OPEN
    /// without a remote socket.
    RemoteSocketUnspecified,
    /// "error: closing" (RFC 9293 3.10.4, LISTEN STATE: "Any outstanding
    /// RECEIVEs are returned with "error: closing" responses"): an accept
    /// still waiting when its binding is unbound.
    Closing,
}

/// A call of the user, `Sockets.Command`.
pub enum Command<E, F, B, R, U> {
    /// `bind`: a passive OPEN (RFC 9293 3.9.1.1) that holds up to `backlog`
    /// connection records, listening or opened and not yet accepted
    /// ("cloning" of LISTEN-state connections, RFC 1122 4.2.2.18), with the
    /// first record's buffers. Answered with [`Event::Bound`].
    Bind {
        /// `endpoint`: what it listens on.
        endpoint: E,
        /// `backlog`: the most records the binding holds at once.
        backlog: u32,
        /// `receive`: the first record's buffer for octets received.
        receive: F,
        /// `send`: the first record's buffer for octets to send.
        send: F,
    },
    /// `listen`: one more LISTEN record for `binding`, with its buffers
    /// ("multiple passive OPEN calls", RFC 1122 4.2.2.18).
    Listen {
        /// `binding`: the binding.
        binding: Name,
        /// `receive`: the record's buffer for octets received.
        receive: F,
        /// `send`: the record's buffer for octets to send.
        send: F,
    },
    /// `accept`: take the binding's oldest opened connection, now or when
    /// one opens. Answered with [`Event::Accepted`].
    Accept {
        /// `binding`: the binding.
        binding: Name,
    },
    /// `unbind`: CLOSE of the passive OPEN (RFC 9293 3.10.4, LISTEN STATE).
    Unbind {
        /// `binding`: the binding.
        binding: Name,
    },
    /// `open`: an active OPEN (RFC 9293 3.9.1.1), with its buffers.
    /// Answered with [`Event::Opening`].
    Open {
        /// `endpoint`: where to open it.
        endpoint: E,
        /// `receive`: the buffer for octets received.
        receive: F,
        /// `send`: the buffer for octets to send.
        send: F,
    },
    /// `stream`: SEND (`Write`), CLOSE (`FinishWrite`, and `Close`, which
    /// also disposes of the connection) or ABORT (`Abort`) on a connection
    /// (RFC 9293 3.9.1.2, 3.9.1.4, 3.9.1.6).
    Stream {
        /// `connection`: the connection.
        connection: Name,
        /// `command`: the call.
        command: byte_stream::Command<B>,
    },
    /// `udpBind`: create a receive port (RFC 768 User Interface). Answered
    /// with [`Event::UdpBound`].
    UdpBind {
        /// `request`: UDP's request for it.
        request: R,
    },
    /// `udp`: a UDP call on a port: a send, or a call of the IP/transport
    /// interface (RFC 768 User Interface; RFC 1122 4.1.4).
    Udp {
        /// `port`: the port.
        port: Name,
        /// `call`: the call, given to UDP unchanged.
        call: U,
    },
    /// `udpClose`: close a receive port.
    UdpClose {
        /// `port`: the port.
        port: Name,
    },
}

/// What the socket layer tells the user, `Sockets.Event`.
pub enum Event<E, P, F, B, R, U, X> {
    /// `bound`: the name of a binding, the answer to [`Command::Bind`].
    Bound {
        /// `binding`: its name.
        binding: Name,
    },
    /// `refused`: the call, not serviced, and why. Its buffers come back in
    /// it.
    Refused {
        /// `command`: the call.
        command: Command<E, F, B, R, U>,
        /// `error`: why.
        error: CallError,
    },
    /// `newConnection`: a record of `binding` is now a connection (RFC 9293
    /// 3.9.1 (a), "binding of unspecified remote socket").
    NewConnection {
        /// `binding`: the binding.
        binding: Name,
        /// `peer`: the connection's socket pair.
        peer: P,
    },
    /// `accepted`: the answer to [`Command::Accept`]: the connection's name
    /// (RFC 9293 3.9.1.1, "A local connection name will be returned to the
    /// user").
    Accepted {
        /// `binding`: the binding.
        binding: Name,
        /// `connection`: the connection's name.
        connection: Name,
        /// `peer`: the connection's socket pair.
        peer: P,
    },
    /// `opening`: the answer to [`Command::Open`]: the connection's name.
    Opening {
        /// `connection`: its name.
        connection: Name,
    },
    /// `opened`: the active open finished.
    Opened {
        /// `connection`: the connection.
        connection: Name,
        /// `peer`: its socket pair.
        peer: P,
    },
    /// `stream`: what TCP told of the connection: data, the end of the data
    /// received, a failure, the end of writing.
    Stream {
        /// `connection`: the connection.
        connection: Name,
        /// `event`: what TCP told.
        event: byte_stream::Event<B>,
    },
    /// `closed`: the connection is gone and its buffers come back. Its name
    /// names nothing from then on.
    Closed {
        /// `connection`: the connection.
        connection: Name,
        /// `receive`: the buffer it was given for octets received.
        receive: F,
        /// `send`: the buffer it was given for octets to send.
        send: F,
    },
    /// `released`: a record of an unbound binding is gone and its buffers
    /// come back.
    Released {
        /// `binding`: the binding.
        binding: Name,
        /// `receive`: the record's buffer for octets received.
        receive: F,
        /// `send`: the record's buffer for octets to send.
        send: F,
    },
    /// `udpBound`: the name of a receive port, the answer to
    /// [`Command::UdpBind`].
    UdpBound {
        /// `port`: its name.
        port: Name,
    },
    /// `udp`: what UDP gave the port, unchanged.
    Udp {
        /// `port`: the port.
        port: Name,
        /// `event`: what UDP gave.
        event: X,
    },
    /// `udpClosed`: the port is gone. Its name names nothing from then on.
    UdpClosed {
        /// `port`: the port.
        port: Name,
    },
}
