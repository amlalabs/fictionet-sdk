#![no_std]

//! Sockets: what the socket layer and the user's code give each other.
//!
//! Down: the user's binds, listens and opens ([`Opening`]), and the calls
//! made on what they made ([`Command`]). An opening carries buffers and
//! what it names; it is a type of its own, so the calls made many times on
//! each connection stay small. Up: what the socket layer tells the user
//! ([`Event`]). The Lean is `Sockets.Opening`, `Sockets.Command` and
//! `Sockets.Event` in `rfc/sockets/SocketsSpec.lean`, constructor for
//! constructor, written from
//! RFC 9293 3.9.1 and 3.10, RFC 1122 4.1.4 and 4.2.4, and RFC 768's User
//! Interface. Like it, this crate holds types and no rules.
//!
//! A binding is a passive OPEN with a backlog. Each of its connection
//! records has two buffers, the first given with [`Opening::Bind`], each
//! further one with [`Opening::Listen`], as smoltcp's `Socket::new(rx, tx)`
//! takes them. The socket layer completes connections itself and tells the
//! user with [`Event::NewConnection`]; [`Command::Accept`] gives the user
//! the connection's [`Name`]. An active [`Opening::Open`] is named at once.
//! What TCP tells of a connection comes up as the socket layer is stepped.
//! Buffers come back when a connection closes ([`Event::Closed`]), when an
//! unbound binding's record closes ([`Event::Released`]), or with the
//! opening that is refused ([`Event::RefusedOpening`]).
//!
//! The type parameters: `E` what an OPEN names (RFC 9293 3.9.1.1: local
//! port, remote socket, local IP address), `P` what an opened connection is
//! (its socket pair), `F` a buffer, `D` the owner of a UDP datagram's
//! octets, `M` the ICMP message type of an ICMP error, `I` TCP's answer to
//! STATUS, `X` SEND's other parameters, `T` a connection's settings, `R`
//! TCP's reports and `C` the errors it answers a call with.
//!
//! UDP's calls and what UDP gives are UDP's own records,
//! `fictionet-interface-datagrams-with-ports`'s `ToUdp` and `FromUdp`, and a
//! UDP port's name is UDP's handle for it.

pub use fictionet_interface_byte_stream as byte_stream;
pub use fictionet_interface_datagrams_with_ports as udp;
pub use fictionet_interface_streams as streams;

/// What a binding, connection or UDP port the user holds is called.
///
/// It is the index of its slot, with the slot's generation when the name
/// was given. A slot's generation goes up each time it is freed, so a name
/// kept after that names nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    index: usize,
    generation: u32,
}

impl Name {
    /// The name of slot `index` at `generation`.
    #[must_use]
    pub const fn new(index: usize, generation: u32) -> Self {
        Self { index, generation }
    }

    /// The index of the slot it names.
    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }
}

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

/// A bind, listen or open of the user, `Sockets.Opening`: each carries a
/// connection record's two buffers.
pub enum Opening<E, F> {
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
}

/// Which opening a refusal answers, `Sockets.Asked`: the opening without
/// its buffers, which come back beside it, and without what it names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
    /// `bind`: a bind.
    Bind,
    /// `listen`: a listen for `binding`.
    Listen {
        /// `binding`: the binding.
        binding: Name,
    },
    /// `open`: an active open.
    Open,
}

/// A call of the user on a binding, a connection or UDP,
/// `Sockets.Command`.
pub enum Command<D, X, T> {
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
    /// `stream`: SEND, RECEIVE (of octets read in place), CLOSE or ABORT on
    /// a connection (RFC 9293 3.9.1.2, 3.9.1.3, 3.9.1.4, 3.9.1.6), the
    /// many-streams interface's `Call`.
    Stream {
        /// `connection`: the connection.
        connection: Name,
        /// `call`: the call.
        call: streams::Call<X>,
    },
    /// `status`: STATUS (RFC 9293 3.9.1.5). Answered with
    /// [`Event::Status`].
    Status {
        /// `connection`: the connection.
        connection: Name,
    },
    /// `set`: the connection's settings, the many-streams interface's
    /// `Set`: for TCP, the per-connection settings RFC 9293 requires a way
    /// to set (the Nagle algorithm, MUST-17; R2, MUST-21; keep-alives,
    /// MUST-24 and MUST-27; the Differentiated Services field, MUST-48; the
    /// TTL, MUST-49; `ERROR_REPORT` calls, SHLD-20; the delayed-ACK time,
    /// 3.8.6.3).
    Set {
        /// `connection`: the connection.
        connection: Name,
        /// `settings`: the settings.
        settings: T,
    },
    /// `udp`: a call for UDP, given to UDP unchanged: create or close a
    /// receive port, send a datagram, or a call of the IP/transport interface
    /// (RFC 768 User Interface; RFC 1122 4.1.4). A port is named by UDP's
    /// handle for it.
    Udp(udp::ToUdp<Name, D>),
}

/// What the socket layer tells the user, `Sockets.Event`.
pub enum Event<P, F, D, M, I, X, T, R, C> {
    /// `bound`: the name of a binding, the answer to [`Opening::Bind`].
    Bound {
        /// `binding`: its name.
        binding: Name,
    },
    /// `refused`: the call, not serviced, and why.
    Refused {
        /// `command`: the call.
        command: Command<D, X, T>,
        /// `error`: why.
        error: CallError,
    },
    /// `refusedOpening`: a bind, listen or open, not serviced, and why,
    /// with its buffers back.
    RefusedOpening {
        /// `asked`: which it was.
        asked: Asked,
        /// `receive`: the buffer it gave for octets received.
        receive: F,
        /// `send`: the buffer it gave for octets to send.
        send: F,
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
    /// `opening`: the answer to [`Opening::Open`]: the connection's name.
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
    /// `stream`: what TCP told of the connection: how many octets are ready
    /// to read where they sit, a report, a refused call (the many-streams
    /// interface's `Notice`).
    Stream {
        /// `connection`: the connection.
        connection: Name,
        /// `notice`: what TCP told.
        notice: streams::Notice<R, C>,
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
    /// `status`: TCP's answer to STATUS (RFC 9293 3.9.1.5: "a data block").
    Status {
        /// `connection`: the connection.
        connection: Name,
        /// `info`: TCP's answer.
        info: I,
    },
    /// `writable`: the connection has room to write again (RFC 9293
    /// 3.9.1.2: "a SEND later elicits some kind of SIGNAL or
    /// pseudo-interrupt from the serving TCP endpoint").
    Writable {
        /// `connection`: the connection.
        connection: Name,
        /// `room`: how many octets it has room for.
        room: usize,
    },
    /// `udp`: what UDP gave, unchanged: the answer to a call, or what UDP
    /// gave a receive port, named by its handle (a datagram, an ICMP error,
    /// IP's result of a send).
    Udp(udp::FromUdp<Name, D, M>),
}
