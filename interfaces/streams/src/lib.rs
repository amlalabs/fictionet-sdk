#![no_std]

//! Many streams: between a provider of many connections or streams (TCP's
//! connections, QUIC's streams) and the layer above it (sockets, HTTP/3,
//! SSH's channel users).
//!
//! Down: open and listen ([`Opening`]), and each stream's calls naming its
//! slot, RFC 9293 3.9.1's SEND, RECEIVE, CLOSE, ABORT and STATUS
//! ([`Command`], [`Call`]). An open or listen carries the stream's buffers
//! and what it names; it is a type of its own, so the calls made on every
//! stream, many times each, stay small.
//! Up: the slot an open or listen made (the provider names it), opened, and
//! what the provider tells of each stream: how many octets are ready to read
//! where they sit, its reports, and refused calls ([`Event`], [`Notice`]).
//! Received octets are read in place: they stay in the stream's receive
//! buffer until the reader says with RECEIVE how many it took. Octets to
//! send are written in place: the writer puts them in the free room of the
//! stream's send buffer, after the octets it holds, and says with SEND how
//! many it wrote. Until the provider has taken that SEND, the room is the
//! writer's, and the writer gives no second SEND on the stream. The
//! byte-stream interface (`fictionet-interface-byte-stream`) is a separate
//! one; an adapter converts a stream of this one into it. There is no accept
//! and no backlog here; those are the socket layer's. The Lean is `ByteStream.Many`
//! (`core/verification/byte-stream-spec/ByteStream/Many.lean`), constructor
//! for constructor. Like it, this crate holds types and no rules.
//!
//! Two traits let the layer above reach a stream on its slot with no queue
//! between: [`InPlace`], what it shows with no call, and [`Calls`], the
//! calls of [`Command`] made at once.
//!
//! RFC 9293 3.9.1 fixes it for TCP: OPEN, active and passive, SEND, RECEIVE,
//! CLOSE and ABORT, and the TCP-to-user signals. RFC 9000 2.4 and 3 fix it
//! for QUIC. Each provider adds its own facts: TCP the socket pair, QUIC the
//! stream ID, which says who opened the stream and whether it is one-way
//! (RFC 9000 2.1).
//!
//! A stream's buffers come from whoever opens it, as smoltcp's
//! `Socket::new(rx, tx)` has them: two are handed over with the open or
//! listen, and handed back when the stream closes. The provider has no
//! buffer pool of its own.
//!
//! The type parameters are the provider's own: `S` the slot a command or
//! event names, `E` what an open or listen names (for TCP, RFC 9293
//! 3.9.1.1's local and foreign sockets), `P` what an opened stream is (for
//! TCP, its socket pair), `F` a buffer, `X` SEND's other parameters, `T` a
//! stream's settings, `I` the answer to STATUS, `R` the provider's reports
//! and `C` its errors.

pub use fictionet_interface_byte_stream as byte_stream;

pub mod over;
pub mod pipe;
pub mod tcp;

/// What an `open` or `listen` names (the provider's `E`), as the layer
/// above reads it.
///
/// It reads whether it names the remote end. For TCP, RFC 9293 3.10.1: "If
/// active and the remote socket is unspecified, return "error: remote
/// socket unspecified"".
pub trait Endpoint {
    /// Whether the endpoint names a remote socket.
    fn remote_specified(&self) -> bool;
}

/// A call on one stream, RFC 9293 3.9.1's, `ByteStream.Many.Call`.
pub enum Call<X> {
    /// `send`: SEND of the first `count` octets of the free room of the
    /// stream's send buffer, which the caller wrote there, with SEND's
    /// other parameters (for TCP: URGENT, PUSH, timeout): "SEND (local
    /// connection name, buffer address, byte count, URGENT flag [, PUSH
    /// flag] [, timeout])" (RFC 9293 3.9.1.2). The buffer address is that
    /// room, so the call carries the byte count.
    Send {
        /// `count`: how many octets the caller wrote.
        count: u64,
        /// `params`: SEND's other parameters.
        params: X,
    },
    /// `receive`: RECEIVE of the first `count` ready octets, which the
    /// caller read where they sit in the stream's receive buffer; their
    /// room is free again (RFC 9293 3.9.1.3).
    Receive {
        /// `count`: how many it took.
        count: u64,
    },
    /// `close`: CLOSE, "I have no more to send" (RFC 9293 3.9.1.4).
    Close,
    /// `abort`: ABORT (RFC 9293 3.9.1.6).
    Abort,
}

/// What the provider tells of one stream, `ByteStream.Many.Notice`.
pub enum Notice<R, C> {
    /// `readable`: `ready` octets are ready to read where they sit in the
    /// stream's receive buffer (RFC 9293 3.9.1.3, RECEIVE's byte count).
    Readable {
        /// `ready`: how many.
        ready: u64,
    },
    /// `report`: one of the provider's signals, in its own terms (for TCP,
    /// `rfc/tcp`'s `Report`: closed normally, aborted, connection closing,
    /// `ERROR_REPORT`s, urgent).
    Report(R),
    /// `refused`: a call on the stream answered with an error and not
    /// serviced (RFC 9293 3.10), in the provider's terms.
    Refused(C),
}

/// An open or a listen, `ByteStream.Many.Opening`: a new stream, with its
/// two buffers.
///
/// The provider answers with the slot it made ([`Event::Named`]) or with
/// the buffers back ([`Event::Refused`]), in the order they were given.
pub enum Opening<E, F> {
    /// `open`: open a stream to `endpoint`, with its two buffers.
    ///
    /// For TCP the active OPEN: "OPEN (local port, remote socket, active/
    /// passive [, timeout] [, Diffserv field] [, security/compartment] [, local
    /// IP address] [, options]) -> local connection name" (RFC 9293 3.9.1.1).
    Open {
        /// `endpoint`: where to open it.
        endpoint: E,
        /// `receive`: the buffer for octets received.
        receive: F,
        /// `send`: the buffer for octets to send.
        send: F,
    },
    /// `listen`: wait for a stream to `endpoint`, with its two buffers;
    /// answered as `open` is.
    ///
    /// For TCP the passive OPEN, a record in the LISTEN state: "LISTEN -
    /// represents waiting for a connection request from any remote TCP peer and
    /// port" (RFC 9293 3.3.2).
    Listen {
        /// `endpoint`: what it listens on.
        endpoint: E,
        /// `receive`: the buffer for octets received.
        receive: F,
        /// `send`: the buffer for octets to send.
        send: F,
    },
}

/// A command on a stream the provider named, `ByteStream.Many.Command`.
pub enum Command<S, X, T> {
    /// `stream`: a call on the stream on `slot`.
    Stream {
        /// `slot`: the stream's slot.
        slot: S,
        /// `call`: the call.
        call: Call<X>,
    },
    /// `status`: STATUS on `slot`: "This command returns a data block
    /// containing" the connection's information (RFC 9293 3.9.1.5).
    Status {
        /// `slot`: the stream's slot.
        slot: S,
    },
    /// `set`: the settings of the stream on `slot`, in the provider's
    /// terms. For TCP, the per-connection settings RFC 9293 requires a way
    /// to set: "there MUST be a way for an application to disable the
    /// Nagle algorithm on an individual connection (MUST-17)" (3.7.4); "An
    /// application MUST (MUST-21) be able to set the value for R2 for a
    /// particular connection" (3.8.3); keep-alives "on or off for each TCP
    /// connection (MUST-24)", their interval "MUST be configurable
    /// (MUST-27)" (3.8.4); "The application layer MUST be able to specify
    /// the Differentiated Services field for segments that are sent on a
    /// connection (MUST-48)" (3.9.1.9); "The TTL value used to send TCP
    /// segments MUST be configurable (MUST-49)" (3.9.2); disabling
    /// `ERROR_REPORT` calls (SHLD-20, 3.9.1.8).
    Set {
        /// `slot`: the stream's slot.
        slot: S,
        /// `settings`: the settings.
        settings: T,
    },
}

/// An event from the provider, `ByteStream.Many.Event`.
pub enum Event<S, P, F, I, R, C> {
    /// `named`: the answer to an `open` or `listen`: the slot the provider
    /// made for it, "-> local connection name" (RFC 9293 3.9.1.1). Opens
    /// and listens are answered in the order they were given.
    Named {
        /// `slot`: the slot.
        slot: S,
    },
    /// `refused`: the answer to an `open` or `listen` that made no slot,
    /// "error: insufficient resources" (RFC 9293 3.10.1), its two buffers
    /// handed back.
    Refused {
        /// `receive`: the buffer for octets received.
        receive: F,
        /// `send`: the buffer for octets to send.
        send: F,
    },
    /// `opened`: the stream on `slot` is open: a listening slot got its
    /// stream, or an open finished.
    Opened {
        /// `slot`: the stream's slot.
        slot: S,
        /// `peer`: what the stream is, in the provider's facts.
        peer: P,
    },
    /// `stream`: what the provider tells of the stream on `slot`.
    Stream {
        /// `slot`: the stream's slot.
        slot: S,
        /// `notice`: what it tells.
        notice: Notice<R, C>,
    },
    /// `closed`: the stream on `slot` is gone, and its two buffers are
    /// handed back.
    ///
    /// No event for the slot follows until it is opened again.
    Closed {
        /// `slot`: the stream's slot.
        slot: S,
        /// `receive`: the buffer it was given for octets received.
        receive: F,
        /// `send`: the buffer it was given for octets to send.
        send: F,
    },
    /// `status`: the answer to STATUS on `slot`, in the provider's facts.
    ///
    /// For TCP, RFC 9293 3.9.1.5: "local socket, remote socket, local
    /// connection name, receive window, send window, connection state,
    /// number of buffers awaiting acknowledgment, number of buffers pending
    /// receipt, urgent state, Diffserv field value, security/compartment,
    /// and transmission timeout".
    Status {
        /// `slot`: the stream's slot.
        slot: S,
        /// `info`: the answer.
        info: I,
    },
    /// `writable`: the stream on `slot` has room for `room` more octets in
    /// its send buffer. RFC 9293 3.9.1.2: "a SEND later elicits some kind
    /// of SIGNAL or pseudo-interrupt from the serving TCP endpoint".
    Writable {
        /// `slot`: the stream's slot.
        slot: S,
        /// `room`: the octets its send buffer has room for.
        room: usize,
    },
}

/// What the provider shows of the stream on a slot in place, with no call.
///
/// Where its received octets sit and where the next octets to send go (the
/// interface reads and writes them in place, the calls say how many), the
/// room its send buffer has, and STATUS's answer as it stands
/// (`Command::Status`, RFC 9293 3.9.1.5). A slot with no stream shows
/// nothing.
pub trait InPlace<S> {
    /// The provider's answer to STATUS (its `I`).
    type Info;

    /// The octets ready to read, in order, where they sit: the part up to
    /// the receive buffer's end, then the part from its start (RFC 9293
    /// 3.9.1.3). A RECEIVE says how many the reader took.
    fn readable(&self, slot: &S) -> (&[u8], &[u8]);

    /// The first part of the octets ready to read, to read and change in
    /// place; `None` when none are ready.
    fn readable_front_mut(&mut self, slot: &S) -> Option<&mut [u8]>;

    /// The free room of the send buffer after the octets it holds, where
    /// the writer puts the octets of its next SEND (RFC 9293 3.9.1.2); `None`
    /// when it has none.
    fn writable_front_mut(&mut self, slot: &S) -> Option<&mut [u8]>;

    /// How many more octets the send buffer has room for: the `room` of
    /// [`Event::Writable`].
    fn room(&self, slot: &S) -> usize;

    /// How many octets are ready to read: the `ready` of
    /// [`Notice::Readable`].
    fn ready(&self, slot: &S) -> u64;

    /// STATUS's answer, as it stands now.
    fn status(&self, slot: &S) -> Option<Self::Info>;
}

/// What the provider did with a call made on a slot at once ([`Calls`]).
pub enum Called<T, C> {
    /// The stream took it. What it tells of it comes up as its events, in
    /// order with the rest ([`Event::Stream`]).
    Taken,
    /// The stream cannot take it now; it is handed back, and nothing
    /// changed.
    Waits(T),
    /// The slot names no stream: the call is answered with the provider's
    /// error for that (for TCP, "error: connection does not exist", RFC 9293
    /// 3.10) and not serviced.
    Gone(C),
    /// The stream refused the call: it is answered with the provider's
    /// error (for TCP, RFC 9293 3.10's errors: "error: connection
    /// closing", "error: insufficient resources", and the others) and not
    /// serviced.
    Refused(C),
}

/// A stream's calls made on its slot at once, by the layer above, with no
/// queue between.
///
/// They are the calls [`Command`] carries, each carried out by the stream
/// on the slot when it is made, at `now`. The type parameters are the
/// provider's, as [`Command`] and [`Event`] name them.
///
/// A call one stream cannot take now ([`Called::Waits`]) holds up no other
/// stream's. What a call makes the stream tell comes up as the stream's
/// events, as a command's would.
pub trait Calls<S, X, T, I, C> {
    /// Whether the stream on `slot` takes `call` now: a slot that names no
    /// stream takes it, to answer it with [`Called::Gone`].
    fn takes(&self, slot: &S, call: &Call<X>) -> bool;

    /// SEND, RECEIVE, CLOSE or ABORT on the stream on `slot` (RFC 9293
    /// 3.9.1.2 to 3.9.1.4 and 3.9.1.6): [`Command::Stream`].
    fn call(&mut self, now: fictionet_core::Time, slot: &S, call: Call<X>) -> Called<Call<X>, C>;

    /// The settings of the stream on `slot`: [`Command::Set`].
    fn set(&mut self, now: fictionet_core::Time, slot: &S, settings: T) -> Called<T, C>;

    /// STATUS on the stream on `slot` (RFC 9293 3.9.1.5): its answer, or
    /// the provider's error when the slot names no stream
    /// ([`Command::Status`]).
    ///
    /// # Errors
    ///
    /// The provider's error for a slot that names no stream.
    fn status(&mut self, now: fictionet_core::Time, slot: &S) -> Result<I, C>;
}
