//! HTTP/1.1 messages on the wire (RFC 9112, with the parts of RFC 9110 and
//! RFC 3986 its syntax uses), written from the spec in
//! `verification/spec/Http1ProtoSpec.lean`. Each function names the spec
//! definition it decides.
//!
//! Reading has two stages. `lines` finds the lines of a head and where the
//! head ends, across segments, in blocks. `head` then reads the complete
//! head from one contiguous slice: `start` the start-line, `uri` the
//! request-target, `field` the field lines and the fields framing depends
//! on. `decoder` joins them with the body and gives an engine its events.

mod chunk_line;
mod class;
mod decoder;
mod encoder;
mod field;
mod head;
mod lines;
mod numeral;
mod send;
mod start;
mod uri;

pub use chunk_line::{ChunkLine, ChunkLineError, ChunkSize};
pub use decoder::{Decoder, Event, Field, Step};
pub use encoder::{Encoder, Refused};
pub use head::{
    After, Asked, BodyKind, Config, FramingError, Limits, RequestError, RequestHead, ResponseHead,
    asked,
};
pub use numeral::{Amount, Numeral};
pub use send::{ClientSendCtx, Knowledge, Known, SendContext, ServerSendCtx, imf_fixdate};
pub use start::{Form, Version};
