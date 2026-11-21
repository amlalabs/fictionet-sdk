#![no_std]

//! Many streams: between a provider of many connections or streams (TCP's
//! connections, QUIC's streams) and the layer above it (sockets, HTTP/3,
//! SSH's channel users).
//!
//! Down: open and listen, and each stream's byte-stream commands naming its
//! slot ([`Command`]). Up: the slot an open or listen made (the provider
//! names it), opened, and each stream's byte-stream events ([`Event`]). There is no accept and no backlog here; those are the socket
//! layer's. The Lean is `ByteStream.Many`
//! (`core/verification/byte-stream-spec/ByteStream/Many.lean`), constructor
//! for constructor. Like it, this crate holds types and no rules.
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
//! TCP, its socket pair), `F` a buffer, `B` the owner of a span of
//! octets in a byte-stream command or event, and `I` the answer to STATUS.

pub use fictionet_interface_byte_stream as byte_stream;

/// A command to the provider, `ByteStream.Many.Command`.
pub enum Command<S, E, F, B> {
    /// `open`: open a stream to `endpoint`, with its two buffers. The
    /// provider answers with the slot it made ([`Event::Named`]) or with
    /// the buffers back ([`Event::Refused`]).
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
    /// `stream`: a byte-stream command for the stream on `slot`.
    Stream {
        /// `slot`: the stream's slot.
        slot: S,
        /// `command`: the command.
        command: byte_stream::Command<B>,
    },
    /// `status`: STATUS on `slot`: "This command returns a data block
    /// containing" the connection's information (RFC 9293 3.9.1.5).
    Status {
        /// `slot`: the stream's slot.
        slot: S,
    },
}

/// An event from the provider, `ByteStream.Many.Event`.
pub enum Event<S, P, F, B, I> {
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
    /// `stream`: a byte-stream event of the stream on `slot`.
    ///
    /// Its reset is `ReadFailed` or `Failed`, its stop-sending `WriteFailed`,
    /// and its end `Ended`. Its `Closed` comes up as [`Event::Closed`], with
    /// its buffers, and never here.
    Stream {
        /// `slot`: the stream's slot.
        slot: S,
        /// `event`: the event.
        event: byte_stream::Event<B>,
    },
    /// `closed`: the stream on `slot` is disposed of after `Close` or `Abort`,
    /// and its two buffers are handed back.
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
