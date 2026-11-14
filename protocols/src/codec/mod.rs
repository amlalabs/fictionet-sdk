//! Bounded byte decoders, wire values, and the stream that drives them.
//!
//! Every protocol module in the stdlib is built from these pieces. A
//! [`Decode`] is a framer. It reads a slice of unread input and returns a
//! [`Step`]: an item and how many bytes it used, a request for more bytes,
//! or the end. A decoder may keep state, but it never keeps input.
//! [`Stream`] keeps the unread input in one [`Buffer`] and drives a
//! decoder over it. [`pump`] pushes a chunk of bytes and says how many it
//! took. [`finish`] marks the end of input and delivers the items left.
//! When a decoder ends the stream, [`Stream::swap`] hands the unread bytes
//! to the next decoder, as when a protocol switches to TLS. A stream
//! reports an error once and then keeps it in [`Stream::failed`], so its
//! decoder's error type must be `Clone`.
//!
//! A [`Wire`] value reads one complete message from a slice and writes it
//! back. [`Reader`] is the byte cursor that parsers use. A read past the end
//! fails and leaves its position where it was, except length-prefixed reads,
//! which consume a complete prefix even if the payload is short.
//! [`Frames<T>`] frames a stream of values whose length a [`Prefixed`]
//! parser can tell from their first bytes. [`Lines`] splits lines, and
//! [`Collect`] reads one value that ends at the end of input.
//! [`write_checked`] appends an encoding only if it decodes to the same value.
//! Its encode and decode functions enforce the protocol's size and field limits.
//!
//! The combinators build bigger decoders from smaller ones. [`Map`] changes
//! each item. [`Assemble`] joins fragments into one message. [`Pipe`] feeds
//! the payloads of an outer decoder into an inner one, and [`Spans`] maps
//! the inner bytes back to where they came from. [`Demux`] runs one stream
//! per key, such as one per HTTP/2 stream, under one shared budget.
//! [`reserve_bytes`] grows a byte vector under an explicit total limit and
//! returns neutral [`ReserveError`] reasons. It leaves contents unchanged.
//! [`append_bounded`] also appends bytes and clamps to [`Buffer::MAX_LIMIT`].
//! [`dot_body`] shares dot transparency and bounded assembly. Protocols keep
//! their line limits, validation, error translation, and mode changes.
//! [`ber`] reads length prefixes with explicit octet and minimality policies.
//! It also reads and writes minimal base-128 integers with a numeric limit.
//! Protocols keep their tag, indefinite-length, body-size, and OID arc rules.
//!
//! [`json_syntax`] reads string and number tokens with absolute byte offsets.
//! Callers bound input and keep value construction, limits, and error translation.
//!
//! [`crc32()`] computes IEEE CRC-32. [`crc32c`] provides CRC-32C with the
//! separate Castagnoli polynomial. Protocols choose which bytes to cover.
//!
//! The code outside tests uses only `core` and `alloc`. Nothing here does I/O,
//! reads a clock or uses global state. A [layer](super::layer) runs a
//! decoder over a live connection.
//!
//! ```
//! use fictionet_protocols::codec::{Decode, Step, Stream, pump, finish};
//! use core::convert::Infallible;
//!
//! struct Bytes;
//! impl Decode for Bytes {
//!     type Item = u8;
//!     type Error = Infallible;
//!     const NAME: &'static str = "bytes";
//!     fn capacity(&self) -> usize { 8 }
//!     fn decode(&mut self, input: &[u8], _: bool) -> Result<Step<u8>, Infallible> {
//!         Ok(match input.first() {
//!             Some(b) => Step::Item(*b, 1),
//!             None => Step::Need,
//!         })
//!     }
//! }
//! let mut stream = Stream::new(Bytes);
//! let mut items = Vec::new();
//! pump(&mut stream, b"hello", |b| items.push(b))?;
//! finish(&mut stream, |b| items.push(b))?;
//! assert_eq!(items, b"hello");
//! assert!(stream.is_done());
//! # Ok::<(), fictionet_protocols::codec::Fail<Infallible>>(())
//! ```
//!
//! A two-layer pipe can join payloads across outer item boundaries:
//!
//! ```
//! use fictionet_protocols::codec::{Carry, Collect, Ending, Layered, Lines, Pipe,
//!     Stream, Wire, finish, pump};
//! use core::convert::Infallible;
//!
//! #[derive(Debug, PartialEq)]
//! struct Body(Vec<u8>);
//! impl Wire for Body {
//!     type ParseError = Infallible;
//!     type WriteError = Infallible;
//!     fn parse(b: &[u8]) -> Result<Self, Infallible> { Ok(Self(b.to_vec())) }
//!     fn write(&self, out: &mut Vec<u8>) -> Result<(), Infallible> {
//!         out.extend_from_slice(&self.0);
//!         Ok(())
//!     }
//! }
//! let pipe = Pipe::new(Lines::new(8, Ending::LfOrCrlf), Collect::<Body>::new(16),
//!     |line| match line { Ok(b) => Carry::Bytes(b), err => Carry::Through(err) });
//! let mut stream = Stream::new(pipe);
//! let mut items = Vec::new();
//! pump(&mut stream, b"hel\nlo\n", |item| items.push(item))?;
//! finish(&mut stream, |item| items.push(item))?;
//! assert_eq!(items, vec![Layered::Inner(Body(b"hello".to_vec()))]);
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
//!
//! # Errors and names in a codec module
//!
//! Protocol modules in [`stdlib`](super) use these conventions, with the
//! deliberate exceptions below. A copy reads best if it keeps them.
//! The E rules apply to protocol modules.
//!
//! - **E1.** A module has one `pub enum Error`. It is the `ParseError` and
//!   `WriteError` of each [`Wire`] type, the [`Decode::Error`] of each
//!   decoder, and the `E` in an `Item = Result<T, E>`. Its variants name
//!   the clause of the specification. A writer that cannot fail uses
//!   [`Infallible`](core::convert::Infallible). An item fault that must
//!   carry more than the reason, such as the header a reply needs, is a
//!   struct named for the fault that holds the module's `Error`
//!   (`fix::FieldFault`, `diameter::AvpFault`). `Unwritable` is the one variant
//!   every module may have: a value the writer refuses because it would not
//!   read back the same. Prefer a variant named for the clause when there is one.
//! - **E2.** A decoder that yields `Result<Unit, Error>`, so a bad unit
//!   does not end the stream, reports the fault that does end it as
//!   `FrameError`, its `Decode::Error`. A module without that split has
//!   no `FrameError`.
//! - **E3.** An error the peer sends is a wire value and keeps the
//!   protocol's word: `modbus::Exception`, `grpc::Status`,
//!   `kerberos::KrbError`. E1 does not count it.
//! - **E4.** No `DecodeError`, `EncodeError`, `ParseError`, `WireError`,
//!   `<Unit>ParseError`, `<Unit>Error`, `<Module>Error` or `Malformed`.
//! - **E5.** The wrappers are this module's: [`Fail`], [`PumpError`],
//!   [`CollectError`], [`AssembleError`], [`PipeError`], [`LineError`],
//!   [`RewriteError`]. A protocol
//!   module adds none. An error that wraps another returns it from
//!   [`source`](core::error::Error::source), and its `Display` says only its own
//!   context, never the inner error's text, so
//!   [`ErrorChain`](crate::codec::ErrorChain) shows each message once.
//! - **N1.** A decoder that only frames a [`Wire`] value is [`Frames<T>`],
//!   with [`Prefixed`] implemented on `T`. Other [`Decode`] types are the
//!   plural of their item. A `Result<T, E>` item counts
//!   as `T`. A raw-bytes item takes the protocol's word for its unit. A
//!   decoder that yields one message head and then ends is `Head`.
//! - **N2.** A [`Wire`] type takes the specification's word for its unit,
//!   with no module prefix: `rtp::Packet`, not `rtp::RtpPacket`. Names the
//!   specification gives (`LdapResult`) stay, and so do prefixed names
//!   whose bare form clashes with the prelude (`CoapOption`).
//! - **N3.** With one decoder for each direction, the items carry the side
//!   and the decoders follow N1 (`ClientMessage`, `ClientMessages`). When
//!   both directions yield the same item, one decoder has a constructor
//!   for each side (`Frames::client_side()`).
//! - **N4.** A state machine for one side of a protocol is `Client` or
//!   `Server`, one that plays either side is `Session`, and its progress
//!   enum is `Phase`. `Connection` names only the byte-stream trait. A
//!   session fed bytes uses [`Stream`]'s verbs (`push`, `next`, `end`); one
//!   fed messages uses `receive`, `send` and `tick`.
//! - **N5.** A server [`Layer`](super::layer::Layer) is named for what it
//!   serves, with no suffix.
//! - **N6.** Capture adapters implement [`Present`](crate::dissect::Present) in the
//!   [`dissect`](crate::dissect) module or the consumer's crate.
//!   Core codecs keep no presentation code.
//!
//! ## Framing errors and deliberate exceptions
//!
//! The error's position determines whether decoding can continue. An
//! `Err` from [`Decode::decode`] ends the stream. A `Step::Item(Err(error), n)`
//! consumes one refused unit and leaves framing able to continue. The caller
//! still decides whether the protocol permits continuing the conversation.
//! [`Frames<T>`] preserves the item and terminal error types chosen by
//! [`Prefixed`]; it does not impose a new error shape.
//!
//! Some existing protocols deliberately differ from E1 and E2:
//!
//! - [`http2::Error`](super::protocols::http2::Error) is a struct carrying an
//!   RFC error code and a reason, including the code an endpoint needs for
//!   GOAWAY.
//! - `Frames<http3::Frame>`,
//!   [`http3::ControlFrames`](super::protocols::http3::ControlFrames) and
//!   [`http3::StreamItems`](super::protocols::http3::StreamItems) use
//!   `http3::Error` for both refused items and terminal failures. Complete
//!   invalid units can be error items; closing a critical stream is terminal.
//!   They do not introduce a separate `FrameError` just to give it a different
//!   name.
//! - [`fix::Messages`](super::protocols::fix::Messages) yields
//!   `fix::FieldFault` items and resynchronizes. Its terminal error type is
//!   `Infallible`, so it has no `FrameError`. By contrast, Diameter uses
//!   `diameter::AvpFault` for refused messages and `diameter::FrameError` for
//!   terminal framing faults.
//!
//! Keep these public error shapes when copying or extending the modules.
//! A naming convention does not change where a protocol can recover.
//!
//! ## Serving and capture boundaries
//!
//! A [`Wire`] parser validates a complete value. An endpoint also enforces
//! framing and conversation state. A capture may need to describe traffic
//! an endpoint would refuse, so its adapter can use an explicit observation
//! policy while sharing the wire parser's building blocks.
//!
//! [`http1`](super::protocols::http1) supplies wire values and decoders,
//! including the body framing that serving, capture and archives share.
//! `httpd::Http1` serves HTTP/1 as a layer, `httpd::Http2` serves HTTP/2 as
//! one with a child per stream, and `fictionet::run::serve_http` runs them over
//! a live connection. HTTP/1 hands the connection on after a `101` or a
//! CONNECT with an `httpd::UpgradeHandler`, or to HTTP/2 after
//! `Upgrade: h2c`; see the `httpd` module docs.
//!
//! HTTP/1 capture uses
//! [`Head::parse_lenient`](super::web::Head::parse_lenient)
//! to check syntax without endpoint framing rules, and frames bodies in the
//! observe adapter. It consumes trailers through their final empty line without
//! putting them in the body preview. The endpoint codecs refuse chunk
//! extensions and non-empty trailers.
//!
//! [`http2`](super::protocols::http2) supplies frames and directional state.
//! Its [`http2::Session`](super::protocols::http2::Session) and the observe
//! presenter are independent of hyper's live server. Adding a frame or a
//! capture feature here does not add it to hyper.
//!
//! HTTP/2 [`Capture`](super::dissect::http2::Capture) owns partial header
//! evidence and recovery. It shares the protocol frame parser and HPACK
//! representation and table operations with endpoint decoding. Unreadable
//! capture input is presented explicitly; endpoint headers remain complete.
//!
//! [`http3`](super::protocols::http3) supplies frames and caller-driven stream
//! state. Callers supply ordered QUIC stream bytes and manage QPACK tables,
//! blocked sections and acknowledgments. There is no HTTP/3 service or QUIC
//! transport that completes the protected handshake. The
//! [`quic`](super::protocols::quic) wire module alone does not make HTTP/3
//! reachable by a real client.
//!
//! The [observe extension guide](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/observe-protocols.md)
//! owns the adapter and registration details; the
//! [protocol onboarding checklist](super#adding-a-protocol) lists the source,
//! module declaration, documentation and fuzz target a new codec needs.

extern crate alloc;

use alloc::vec::Vec;

pub mod ascii;
pub mod base64;
pub mod ber;
mod bounded;
mod buffer;
mod checked;
pub mod civil;
mod combinators;
mod crc32;
pub mod crc32c;
mod declarations;
mod demux;
pub mod dot_body;
mod error_chain;
pub use crate::{codec_from, error_display, fixed_fields, heap_of, open_enum, prefixed, text_wire};
pub mod field;
mod frames;
mod generated;
pub mod head_body;
mod heap;
mod in_place;
pub mod json_syntax;
mod layout;
mod lcg;
pub mod leb128;
mod pieces;
mod pipe;
mod reader;
mod work;
pub use crate::{generated_runtime, layout};
mod stream;

pub use bounded::{ReserveError, RewriteError, append_bounded, reserve_bytes, write_bounded};
pub use buffer::{Buffer, BufferKey, Fixed, Storage};
pub use checked::write_checked;
pub use combinators::{
    Assemble, AssembleError, Assembled, Collect, CollectError, Ending, Fragment, LineError, Lines,
    Map,
};
pub use crc32::crc32;
#[cfg(feature = "explore")]
pub use demux::DemuxControl;
pub use demux::{Demux, DemuxKey, EntryKey};
pub use error_chain::ErrorChain;
pub use frames::{Frames, Prefixed, signed_frame_prefix};
#[cfg(test)]
pub(crate) use heap::assert_heap_bound;
pub use heap::{Heap, HeapBound, most_list_places, most_places};
pub use in_place::{BoundedDecode, BoundedWire, BoundedWriter, Short, write_into, write_piece};
pub use lcg::Lcg;
pub use pieces::{Assembly, Pieces};
pub use pipe::{Carry, DEFAULT_SPANS, Layered, Pipe, PipeError, Span, Spans};
pub use reader::{Reader, Trailing, Truncated, be16, be24, be32, be64, le16, le24, le32, le64};
pub use stream::{Fail, PumpError, Stream, StreamKey, finish, pump, try_pump};
pub use work::Work;

/// A refused codec operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A charge exceeds the finite work allowance.
    Work {
        /// The allowance's name.
        name: &'static str,
        /// The maximum work allowed.
        limit: usize,
        /// Work already charged.
        used: usize,
        /// The refused charge, saturated on product overflow.
        charge: usize,
    },
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Work {
                name,
                limit,
                used,
                charge,
            } => write!(
                f,
                "{name}: work charge {charge} exceeds allowance {limit} with {used} used"
            ),
        }
    }
}
impl core::error::Error for Error {}

/// The result of one call to [`Decode::decode`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step<T> {
    /// One item and the number of input bytes consumed from the start.
    /// A zero count releases an item from previously held state.
    Item(T, usize),
    /// Bytes belonging to no item. Zero counts must make finite state progress.
    Skip(usize),
    /// More input is needed. No bytes were consumed.
    Need,
    /// No more items. The unread suffix belongs to the next decoder.
    End,
}

impl<T> Step<T> {
    /// Maps an item, preserving its consumed byte count and every other step.
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Step<U> {
        match self {
            Self::Item(item, n) => Step::Item(f(item), n),
            Self::Skip(n) => Step::Skip(n),
            Self::Need => Step::Need,
            Self::End => Step::End,
        }
    }
}

/// A decoder that borrows all unread input for each call.
///
/// Counts must not exceed the input length. `Need` must not grow held
/// state or change later results. Chunk boundaries must not change items.
/// At capacity, a call must progress or fail. After a call, the capacity
/// must be at least the length of the input that call read, consumed bytes
/// included. So a decoder lowers its capacity only on a call whose input
/// fits the new value. Zero-byte steps must finish
/// work bounded by held state within each `next` call. Composite steps can
/// move or expand that state. Each step need not reduce [`held`](Self::held).
/// EOF must terminate. An error is terminal. Driving a stream requires
/// `Self::Error: Clone`. Modes change only between items.
/// [`Stream`] reports a decoder that over-consumes, grows held state across
/// `Need` or never finishes as [`Fail::Stuck`].
/// [`crate::test_support::decode_chunks`] drives a decoder over
/// chosen chunks so tests can check these rules.
pub trait Decode {
    /// An owned decoded unit. Recoverable unit errors belong here.
    type Item;
    /// A fault that ends framing of this stream. It owns its details, so
    /// a wrapper can return it from [`source`](core::error::Error::source).
    type Error: core::error::Error + 'static;
    /// A short name for logs and observation layers.
    const NAME: &'static str;
    /// The most unread bytes needed to make progress or report an error.
    /// This must fit within [`Buffer::MAX_LIMIT`]. After each call it must
    /// be at least the length of the input that call read.
    fn capacity(&self) -> usize;
    /// Reads the stable unread suffix. `eof` means no more bytes will arrive.
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error>;
    /// Bytes held outside the input buffer, under the decoder's named limit.
    fn held(&self) -> usize {
        0
    }
    /// Applies `f` to each item without changing framing.
    fn map<U, F: FnMut(Self::Item) -> U>(self, f: F) -> Map<Self, F>
    where
        Self: Sized,
    {
        Map::new(self, f)
    }
}

/// A complete wire value with an exact parser and a strict writer.
///
/// Readers check lengths because an agent can send arbitrary bytes.
/// Implementations must bound values by named limits. Successful writes
/// must parse as the same value. An unsuccessful write must leave the
/// destination unchanged. Context-dependent formats use ordinary functions.
pub trait Wire: Sized {
    /// Why a complete byte slice is not a value. Owned, like
    /// [`Decode::Error`].
    type ParseError: core::error::Error + 'static;
    /// Why a value cannot be represented on the wire. Owned, like
    /// [`Decode::Error`].
    type WriteError: core::error::Error + 'static;
    /// Reads all bytes. Trailing bytes and incomplete encodings are errors.
    /// A type with an empty encoding may accept an empty slice.
    fn parse(b: &[u8]) -> Result<Self, Self::ParseError>;
    /// Appends the value's bytes, leaving `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError>;
    /// Writes into a new vector, bounded by this type's named limits.
    fn to_bytes(&self) -> Result<Vec<u8>, Self::WriteError> {
        let mut out = Vec::new();
        self.write(&mut out)?;
        Ok(out)
    }
}

/// Rounds a byte length up to a multiple of four; `len` must be at most `usize::MAX - 3`.
#[inline]
pub fn pad_to_4(len: usize) -> usize {
    (len + 3) & !3
}

/// Reads one unit at EOF, preserving item errors before checking trailing bytes.
/// Maps framing and item errors separately. Skips advance through the input;
/// an out-of-range skip, a request for more bytes, or an end without an item
/// returns `incomplete`. A successful item with bytes left returns `trailing`.
pub fn decode_exact<D, T, E, P>(
    mut decoder: D,
    mut bytes: &[u8],
    item_error: impl Fn(E) -> P,
    framing_error: impl Fn(D::Error) -> P,
    incomplete: P,
    trailing: P,
) -> Result<T, P>
where
    D: Decode<Item = Result<T, E>>,
{
    loop {
        match decoder.decode(bytes, true).map_err(&framing_error)? {
            Step::Item(Err(e), _) => return Err(item_error(e)),
            Step::Item(Ok(item), used) if used == bytes.len() => return Ok(item),
            Step::Item(_, _) => return Err(trailing),
            Step::Skip(used) => match bytes.get(used..) {
                Some(rest) => bytes = rest,
                None => return Err(incomplete),
            },
            Step::Need | Step::End => return Err(incomplete),
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../../verification/codec/kani/mod.rs"]
mod proofs;

/// One side of a protocol connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    /// The client.
    Client,
    /// The server.
    Server,
}

impl Side {
    /// The other side of the connection.
    pub const fn peer(self) -> Self {
        match self {
            Self::Client => Self::Server,
            Self::Server => Self::Client,
        }
    }
}
