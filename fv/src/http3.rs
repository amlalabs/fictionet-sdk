//! HTTP/3 (RFC 9114) as Fictionet's server connection speaks it: the
//! production [`Http3`] layer, driven with the QUIC stream events of any
//! client.
//!
//! The layer runs in a [`Driver`] with no QUIC connection under it. The
//! harness plays the carrier: it opens the client's streams and delivers
//! the bytes, ends and resets the input chooses on each, and it opens the
//! server's own unidirectional streams when the layer asks and takes what
//! the layer writes on them. Above the layer it takes the requests the
//! layer hands up and does nothing with them.
//!
//! The specification is [`rfc`], below: a server's view of its client
//! from RFC 9114 sections 4.1, 5.2, 6.2, 7.1, 7.2 and 8, RFC 9204 section
//! 4.2 for the QPACK streams with [`crate::qpack::rfc`] for their
//! contents and for field sections, and RFC 9218 section 7.2 for
//! PRIORITY_UPDATE. For every byte the client sends it says whether the
//! server must close the connection, with which error codes, or may.
//! The limits RFC 9114 leaves to an implementation (section 10.5,
//! H3_EXCESSIVE_LOAD) are the frame payload limits the code documents
//! (`http3::MAX_FRAME_PAYLOAD`, `MAX_SECTION_BYTES`, `MAX_SETTINGS_BYTES`,
//! `MAX_PRIORITY_BYTES`), and the server's SETTINGS are those of its
//! `Standard` profile.
//!
//! The properties: the layer closes the connection exactly when the RFC
//! requires, with a code the RFC names, and otherwise only where the RFC
//! lets it; and the server's own streams follow the RFC: one control
//! stream whose first frame is SETTINGS and which carries no second one,
//! no frame a server must not send, at most one QPACK stream of each
//! kind, never a push stream, and no critical stream closed (sections
//! 6.2.1, 7.2, RFC 9204 section 4.2). These are what the deleted TLA+
//! model `Http3Critical` (`verification/quic`) stated about critical
//! streams, and the frame rules of RFC 9114.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Child, ChildId, Chunk, Driver, Layer, MuxEvent, MuxOp, ScopeSource,
    Slots, StreamCommand, StreamEvent,
};
use fictionet::stdlib::services::quic::{
    Control, ControlCommand, ControlEvent, Dir, Stream, VarInt,
};
use fictionet::stdlib::web::httpd::{ExchangeEvent, Http3, Limits};
use fictionet::time::Instant;
use fictionet::{Seed as EntropySeed, SeededEntropy};

use crate::input::Input;
use crate::qpack::rfc as qrfc;
use crate::seed::Seed;
use crate::spec::{Spec, Why};

/// RFC 9114, as a server reads its client.
pub mod rfc {
    use std::collections::BTreeSet;

    use crate::qpack::rfc as qrfc;

    /// Section 8.1 and RFC 9204 section 6: the error codes.
    pub mod code {
        pub const GENERAL_PROTOCOL_ERROR: u64 = 0x101;
        pub const STREAM_CREATION_ERROR: u64 = 0x103;
        pub const CLOSED_CRITICAL_STREAM: u64 = 0x104;
        pub const FRAME_UNEXPECTED: u64 = 0x105;
        pub const FRAME_ERROR: u64 = 0x106;
        pub const EXCESSIVE_LOAD: u64 = 0x107;
        pub const ID_ERROR: u64 = 0x108;
        pub const SETTINGS_ERROR: u64 = 0x109;
        pub const MISSING_SETTINGS: u64 = 0x10a;
        pub const QPACK_DECOMPRESSION_FAILED: u64 = 0x200;
        pub const QPACK_ENCODER_STREAM_ERROR: u64 = 0x201;
        pub const QPACK_DECODER_STREAM_ERROR: u64 = 0x202;
    }

    /// Section 7.2: frame types.
    pub mod frame {
        pub const DATA: u64 = 0x00;
        pub const HEADERS: u64 = 0x01;
        pub const CANCEL_PUSH: u64 = 0x03;
        pub const SETTINGS: u64 = 0x04;
        pub const PUSH_PROMISE: u64 = 0x05;
        pub const GOAWAY: u64 = 0x07;
        pub const MAX_PUSH_ID: u64 = 0x0d;
        /// RFC 9218 section 7.2.
        pub const PRIORITY_UPDATE_REQUEST: u64 = 0x0f0700;
        pub const PRIORITY_UPDATE_PUSH: u64 = 0x0f0701;
    }

    /// The SETTINGS a server with the `Standard` profile sends: its
    /// QPACK table capacity and blocked streams.
    pub const TABLE_CAPACITY: u64 = 4096;
    pub const BLOCKED_STREAMS: usize = 16;

    /// The frame payload limits the code documents.
    pub fn payload_limit(t: u64) -> u64 {
        use fictionet::stdlib::protocols::http3::{
            MAX_FRAME_PAYLOAD, MAX_PRIORITY_BYTES, MAX_SECTION_BYTES, MAX_SETTINGS_BYTES,
        };
        (match t {
            frame::HEADERS => MAX_SECTION_BYTES,
            frame::SETTINGS => MAX_SETTINGS_BYTES,
            frame::PUSH_PROMISE => MAX_SECTION_BYTES + 8,
            frame::PRIORITY_UPDATE_REQUEST | frame::PRIORITY_UPDATE_PUSH => MAX_PRIORITY_BYTES + 8,
            _ => MAX_FRAME_PAYLOAD,
        }) as u64
    }

    /// RFC 9000 section 16: a variable-length integer, its length in the
    /// two high bits of its first byte. `None` if the bytes end first.
    pub fn varint(bs: &[u8]) -> Option<(u64, usize)> {
        let first = *bs.first()?;
        let len = 1usize << (first >> 6);
        let bytes = bs.get(..len)?;
        let mut v = u64::from(first & 0x3f);
        for &b in &bytes[1..] {
            v = v << 8 | u64::from(b);
        }
        Some((v, len))
    }

    /// Section 7.2.8: frame types of HTTP/2 with no HTTP/3 meaning.
    pub fn http2_frame(t: u64) -> bool {
        matches!(t, 0x02 | 0x06 | 0x08 | 0x09)
    }

    /// Section 7.2.4.1: setting identifiers of HTTP/2 with no HTTP/3
    /// meaning.
    pub fn http2_setting(id: u64) -> bool {
        matches!(id, 0x02..=0x05)
    }

    /// What the RFC says of the bytes a client sent so far: nothing, a
    /// connection error the server must raise with one of these codes, or
    /// codes it may close with.
    #[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
    pub struct Verdict {
        /// The rule and the codes, if the RFC requires a connection error.
        pub must: Option<(Rule, BTreeSet<u64>)>,
        /// Codes the server may close with though nothing requires it.
        pub may: BTreeSet<u64>,
    }

    /// Which rule calls for an error, for the report and for the check
    /// that names it.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum Rule {
        /// Section 6.2, 6.2.2, RFC 9204 section 4.2: stream types.
        StreamType,
        /// Section 6.2.1, RFC 9204 section 4.2: a critical stream closed.
        Critical,
        /// Section 6.2.1, 7.2.4: SETTINGS first, and once.
        Settings,
        /// Sections 4.1, 7.2, RFC 9218 section 7.2: a frame where it may
        /// not be.
        Placement,
        /// Section 7.1: a frame's layout.
        Layout,
        /// Sections 5.2, 7.2.3, 7.2.7, RFC 9218 section 7.2: push and
        /// stream IDs.
        Ids,
        /// RFC 9204 sections 2.1.2, 2.2.3, 4.3, 4.4: QPACK.
        Qpack,
        /// Section 10.5: the documented limits.
        Limit,
    }

    /// A client stream as the server reads it.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Kind {
        /// A unidirectional stream whose type has not arrived.
        Untyped,
        Control {
            settings: bool,
            goaway: Option<u64>,
            max_push: Option<u64>,
        },
        Encoder,
        Decoder,
        /// A stream of a type the server does not know (section 6.2:
        /// "discard incoming data without further processing").
        Ignored,
        /// A request stream (section 4.1): `state` 0 before HEADERS, 1
        /// after, 2 after trailers; `blocked` holds a field section
        /// waiting for inserts; `uncertain` after a message the server may
        /// refuse as a stream error, after which it may read no further.
        Request {
            state: u8,
            blocked: Option<(u64, u64, Vec<u8>, bool)>,
            uncertain: bool,
        },
    }

    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct PeerStream {
        pub id: u64,
        pub kind: Kind,
        /// Bytes sent and not yet read.
        pub buf: Vec<u8>,
        pub ended: bool,
        pub reset: bool,
        /// Nothing more is read: a stream error, or an ignored stream.
        pub done: bool,
    }

    /// The server's view of the client's streams.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct Conn {
        pub streams: Vec<PeerStream>,
        pub control: bool,
        pub encoder: bool,
        pub decoder: bool,
        /// The server's QPACK decoder table, fed by the client's encoder
        /// stream, and the server encoder's view of the client's decoder.
        pub table: qrfc::Table,
        pub known: qrfc::Known,
        pub verdict: Verdict,
        /// The client's field sections the server decoded that need a
        /// Section Acknowledgment (RFC 9204 section 4.4.1), in order.
        pub acks: Vec<(u64, u64)>,
        /// The client's SETTINGS_QPACK_MAX_TABLE_CAPACITY, 0 until sent
        /// (section 7.2.4.1: a QPACK limit left out is zero).
        pub peer_capacity: u64,
    }

    /// The fields of requests the server takes as they are, in the order
    /// sent, for HEADERS and for trailers: any other field section may be
    /// a message error (section 4.1.2), which the server answers on the
    /// stream alone.
    pub fn known_request(fields: &[qrfc::Line], trailers: bool) -> bool {
        let f = |n: &str, v: &str| (n.as_bytes().to_vec(), v.as_bytes().to_vec(), false);
        let get = vec![
            f(":method", "GET"),
            f(":scheme", "https"),
            f(":path", "/"),
            f(":authority", "localhost"),
        ];
        let post = vec![
            f(":method", "POST"),
            f(":scheme", "https"),
            f(":path", "/echo"),
            f(":authority", "localhost"),
        ];
        if trailers {
            fields == [f("x-t", "1")]
        } else {
            fields == get || fields == post
        }
    }

    impl Conn {
        pub fn new() -> Conn {
            Conn {
                streams: Vec::new(),
                control: false,
                encoder: false,
                decoder: false,
                table: qrfc::Table::new(TABLE_CAPACITY),
                known: qrfc::Known::default(),
                verdict: Verdict::default(),
                acks: Vec::new(),
                peer_capacity: 0,
            }
        }

        fn must(&mut self, rule: Rule, codes: &[u64], optional: bool) {
            if optional {
                self.verdict.may.extend(codes);
            } else if self.verdict.must.is_none() {
                self.verdict.must = Some((rule, codes.iter().copied().collect()));
            } else if let Some((_, c)) = &mut self.verdict.must {
                // Another stream's error in the same delivery: the server
                // reads streams in its own order, so either is first.
                c.extend(codes);
            }
        }

        /// Reads every stream as far as it can go.
        pub fn read(&mut self) {
            for _ in 0..64 {
                self.release();
                let mut moved = false;
                for i in 0..self.streams.len() {
                    if self.verdict.must.is_some() {
                        return;
                    }
                    moved |= self.read_stream(i);
                }
                if !moved {
                    return;
                }
            }
        }

        /// One unit from stream `i`; whether it took one.
        fn read_stream(&mut self, i: usize) -> bool {
            let s = &self.streams[i];
            if s.done {
                return false;
            }
            let uni = s.id & 2 != 0;
            let critical = matches!(s.kind, Kind::Control { .. } | Kind::Encoder | Kind::Decoder);
            if s.reset {
                // Section 6.2.1, RFC 9204 section 4.2: closing a critical
                // stream, a reset included, is a connection error. A
                // request stream reset is the client cancelling.
                self.streams[i].done = true;
                if critical {
                    self.must(Rule::Critical, &[code::CLOSED_CRITICAL_STREAM], false);
                }
                return true;
            }
            match s.kind.clone() {
                Kind::Untyped => {
                    let Some((t, n)) = varint(&s.buf) else {
                        // Section 6.2: "A receiver MUST tolerate
                        // unidirectional streams being closed or reset
                        // prior to the reception of the unidirectional
                        // stream header."
                        if s.ended {
                            self.streams[i].done = true;
                        }
                        return false;
                    };
                    // Section 4.6: a push stream's header is its type and
                    // a push ID.
                    if t == 0x01 && varint(&s.buf[n..]).is_none() {
                        if s.ended {
                            self.streams[i].done = true;
                        }
                        return false;
                    }
                    self.streams[i].buf.drain(..n);
                    let (seen, kind) = match t {
                        0x00 => (
                            &mut self.control,
                            Kind::Control {
                                settings: false,
                                goaway: None,
                                max_push: None,
                            },
                        ),
                        0x02 => (&mut self.encoder, Kind::Encoder),
                        0x03 => (&mut self.decoder, Kind::Decoder),
                        // Section 6.2.2: "If a server receives a
                        // client-initiated push stream, this MUST be
                        // treated as a connection error of type
                        // H3_STREAM_CREATION_ERROR."
                        0x01 => {
                            self.must(Rule::StreamType, &[code::STREAM_CREATION_ERROR], false);
                            return true;
                        }
                        _ => {
                            self.streams[i].kind = Kind::Ignored;
                            return true;
                        }
                    };
                    // Section 6.2.1 and RFC 9204 section 4.2: one of each.
                    if *seen {
                        self.must(Rule::StreamType, &[code::STREAM_CREATION_ERROR], false);
                        return true;
                    }
                    *seen = true;
                    self.streams[i].kind = kind;
                    true
                }
                Kind::Ignored => {
                    let s = &mut self.streams[i];
                    let had = !s.buf.is_empty();
                    s.buf.clear();
                    if s.ended {
                        s.done = true;
                    }
                    had
                }
                Kind::Encoder => match qrfc::encoder_instruction(&s.buf) {
                    qrfc::Read::Got(ins, n) => {
                        self.streams[i].buf.drain(..n);
                        if self.table.apply(&ins).is_none() {
                            self.must(Rule::Qpack, &[code::QPACK_ENCODER_STREAM_ERROR], false);
                        }
                        true
                    }
                    qrfc::Read::Bad => {
                        self.must(Rule::Qpack, &[code::QPACK_ENCODER_STREAM_ERROR], false);
                        true
                    }
                    qrfc::Read::Need => self.end_critical(i),
                },
                Kind::Decoder => match qrfc::decoder_instruction(&s.buf) {
                    qrfc::Read::Got(ins, n) => {
                        self.streams[i].buf.drain(..n);
                        // RFC 9204 section 4.4: the server's encoder has
                        // inserted nothing and sent no section, so every
                        // acknowledgment and increment is an error.
                        if self.known.apply(ins).is_err() {
                            self.must(Rule::Qpack, &[code::QPACK_DECODER_STREAM_ERROR], false);
                        }
                        true
                    }
                    qrfc::Read::Bad => {
                        self.must(Rule::Qpack, &[code::QPACK_DECODER_STREAM_ERROR], false);
                        true
                    }
                    qrfc::Read::Need => self.end_critical(i),
                },
                Kind::Control { .. } | Kind::Request { .. } => self.frame(i, uni),
            }
        }

        /// A critical stream with nothing whole to read: if it ended, that
        /// is closing it.
        fn end_critical(&mut self, i: usize) -> bool {
            let s = &mut self.streams[i];
            if !s.ended {
                return false;
            }
            s.done = true;
            let mut codes = vec![code::CLOSED_CRITICAL_STREAM];
            // Ending inside an instruction is also a bad instruction.
            if !s.buf.is_empty() {
                codes.extend([
                    code::QPACK_ENCODER_STREAM_ERROR,
                    code::QPACK_DECODER_STREAM_ERROR,
                ]);
            }
            self.must(Rule::Critical, &codes, false);
            true
        }

        /// One frame on a control or request stream (section 7.1).
        fn frame(&mut self, i: usize, control: bool) -> bool {
            let s = &self.streams[i];
            if let Kind::Request {
                blocked: Some(_), ..
            } = s.kind
            {
                return false;
            }
            let optional = matches!(
                s.kind,
                Kind::Request {
                    uncertain: true,
                    ..
                }
            );
            let first = matches!(
                s.kind,
                Kind::Control {
                    settings: false,
                    ..
                }
            );
            // Codes that apply because this frame is the control stream's
            // first and is not SETTINGS (section 6.2.1).
            let missing: &[u64] = if first {
                &[code::MISSING_SETTINGS]
            } else {
                &[]
            };
            let Some((t, a)) = varint(&s.buf) else {
                return self.ended(i, control);
            };
            // Section 7.2.8: "Frame types that were used in HTTP/2 where
            // there is no corresponding HTTP/3 frame ... their receipt
            // MUST be treated as a connection error of type
            // H3_FRAME_UNEXPECTED."
            if http2_frame(t) {
                let mut c = vec![code::FRAME_UNEXPECTED];
                c.extend(missing);
                self.must(Rule::Placement, &c, optional);
                self.streams[i].done = true;
                return true;
            }
            let Some((len, b)) = varint(&s.buf[a..]) else {
                return self.ended(i, control);
            };
            let mut early = vec![];
            if len > payload_limit(t) {
                early.push((Rule::Limit, code::EXCESSIVE_LOAD));
            }
            // Section 7.1: CANCEL_PUSH, GOAWAY and MAX_PUSH_ID hold exactly
            // one integer, of 1 to 8 bytes.
            if matches!(t, frame::CANCEL_PUSH | frame::GOAWAY | frame::MAX_PUSH_ID)
                && !(1..=8).contains(&len)
            {
                early.push((Rule::Layout, code::FRAME_ERROR));
            }
            if let Some(&(rule, _)) = early.first() {
                let mut c: Vec<u64> = early.iter().map(|e| e.1).collect();
                c.extend(missing);
                c.extend(self.placement(i, t, control));
                self.must(rule, &c, optional);
                self.streams[i].done = true;
                return true;
            }
            let start = a + b;
            let Some(payload) = s.buf.get(start..start + len as usize) else {
                return self.ended(i, control);
            };
            let payload = payload.to_vec();
            self.streams[i].buf.drain(..start + len as usize);
            let layout = layout(t, &payload);
            let placement = self.placement(i, t, control);
            // A frame out of place whose payload is also bad breaks two
            // MUSTs at once; either error answers it.
            if !placement.is_empty() {
                let mut c = placement;
                c.extend(missing);
                c.extend(payload_codes(t, &payload));
                self.must(Rule::Placement, &c, optional);
                self.streams[i].done = true;
                return true;
            }
            if first && t != frame::SETTINGS {
                // Section 6.2.1: the first frame is SETTINGS.
                let mut c = vec![code::MISSING_SETTINGS];
                c.extend(payload_codes(t, &payload));
                self.must(Rule::Settings, &c, false);
                return true;
            }
            if let Some(&(rule, c)) = layout.first() {
                let mut codes = vec![c];
                codes.extend(layout.iter().skip(1).map(|l| l.1));
                self.must(rule, &codes, optional);
                self.streams[i].done = true;
                return true;
            }
            if control {
                self.control_frame(i, t, &payload);
            } else {
                self.request_frame(i, t, &payload);
            }
            true
        }

        /// Codes for a frame of type `t` where it may not be, or none.
        fn placement(&self, i: usize, t: u64, control: bool) -> Vec<u64> {
            let unexpected = vec![code::FRAME_UNEXPECTED];
            if control {
                match self.streams[i].kind {
                    // Sections 7.2.1, 7.2.2, 7.2.5: DATA, HEADERS and
                    // PUSH_PROMISE are not control frames. Section 7.2.4:
                    // a second SETTINGS.
                    Kind::Control { settings, .. } => match t {
                        frame::DATA | frame::HEADERS | frame::PUSH_PROMISE => unexpected,
                        frame::SETTINGS if settings => unexpected,
                        _ => vec![],
                    },
                    _ => vec![],
                }
            } else {
                match t {
                    // Sections 7.2.3, 7.2.4, 7.2.6, 7.2.7, RFC 9218
                    // section 7.2: control frames on a request stream;
                    // section 7.2.5: a client sends no PUSH_PROMISE.
                    frame::CANCEL_PUSH
                    | frame::SETTINGS
                    | frame::GOAWAY
                    | frame::MAX_PUSH_ID
                    | frame::PUSH_PROMISE
                    | frame::PRIORITY_UPDATE_REQUEST
                    | frame::PRIORITY_UPDATE_PUSH => unexpected,
                    // Section 4.1: DATA only after HEADERS, nothing after
                    // trailers.
                    frame::DATA | frame::HEADERS => match self.streams[i].kind {
                        Kind::Request { state: 0, .. } if t == frame::DATA => unexpected,
                        Kind::Request { state: 2, .. } => unexpected,
                        _ => vec![],
                    },
                    _ => vec![],
                }
            }
        }

        fn ended(&mut self, i: usize, control: bool) -> bool {
            let s = &mut self.streams[i];
            if !s.ended {
                return false;
            }
            s.done = true;
            let partial = !s.buf.is_empty();
            if control {
                // Section 6.2.1, and section 7.1 for a frame cut short.
                let mut c = vec![code::CLOSED_CRITICAL_STREAM];
                if partial {
                    c.push(code::FRAME_ERROR);
                }
                self.must(Rule::Critical, &c, false);
            } else if partial {
                // Section 7.1: "When a stream terminates cleanly, if the
                // last frame on the stream was truncated, this MUST be
                // treated as a connection error of type H3_FRAME_ERROR."
                let optional = matches!(
                    s.kind,
                    Kind::Request {
                        uncertain: true,
                        ..
                    }
                );
                self.must(Rule::Layout, &[code::FRAME_ERROR], optional);
            }
            true
        }

        fn control_frame(&mut self, i: usize, t: u64, payload: &[u8]) {
            let Kind::Control {
                settings,
                goaway,
                max_push,
            } = self.streams[i].kind.clone()
            else {
                return;
            };
            let one = || varint(payload).map(|v| v.0).unwrap_or(0);
            match t {
                frame::SETTINGS => {
                    let _ = settings;
                    self.streams[i].kind = Kind::Control {
                        settings: true,
                        goaway,
                        max_push,
                    };
                    self.settings(payload);
                }
                // Section 7.2.3: the server has promised no push.
                frame::CANCEL_PUSH => self.must(Rule::Ids, &[code::ID_ERROR], false),
                // Section 5.2: "Receiving a GOAWAY containing a larger
                // identifier than previously received MUST be treated as a
                // connection error of type H3_ID_ERROR."
                frame::GOAWAY => {
                    let id = one();
                    if goaway.is_some_and(|g| id > g) {
                        self.must(Rule::Ids, &[code::ID_ERROR], false);
                    }
                    self.streams[i].kind = Kind::Control {
                        settings: true,
                        goaway: Some(id),
                        max_push,
                    };
                }
                // Section 7.2.7: no smaller MAX_PUSH_ID.
                frame::MAX_PUSH_ID => {
                    let id = one();
                    if max_push.is_some_and(|m| id < m) {
                        self.must(Rule::Ids, &[code::ID_ERROR], false);
                    }
                    self.streams[i].kind = Kind::Control {
                        settings: true,
                        goaway,
                        max_push: Some(id),
                    };
                }
                // RFC 9218 section 7.2.
                frame::PRIORITY_UPDATE_REQUEST | frame::PRIORITY_UPDATE_PUSH => {
                    let Some((id, n)) = varint(payload) else {
                        return;
                    };
                    let value = &payload[n..];
                    // "If a server receives a PRIORITY_UPDATE (type=0xF0700)
                    // for a stream ID that is not a request stream, this
                    // MUST be treated as a connection error of type
                    // H3_ID_ERROR"; for 0xF0701, "a push ID that ... has
                    // not yet been promised" likewise, and this server
                    // promises none.
                    if t == frame::PRIORITY_UPDATE_PUSH || id % 4 != 0 {
                        self.must(Rule::Ids, &[code::ID_ERROR], false);
                    }
                    // Section 7: "Failure to parse the Priority Field Value
                    // MAY be treated as a connection error"; a value outside
                    // visible ASCII, space and tab never parses. The RFC
                    // names H3_GENERAL_PROTOCOL_ERROR for it; the error is a
                    // MAY, so H3_FRAME_ERROR for the same value breaks no
                    // MUST.
                    if !priority_value(value) {
                        self.must(
                            Rule::Layout,
                            &[code::GENERAL_PROTOCOL_ERROR, code::FRAME_ERROR],
                            true,
                        );
                    }
                }
                // Section 9: unknown and reserved frame types are ignored.
                _ => {}
            }
        }

        /// Section 7.2.4.
        fn settings(&mut self, payload: &[u8]) {
            let mut at = 0;
            let mut seen = BTreeSet::new();
            while at < payload.len() {
                let Some((id, a)) = varint(&payload[at..]) else {
                    return self.must(Rule::Layout, &[code::FRAME_ERROR], false);
                };
                let Some((value, b)) = varint(&payload[at + a..]) else {
                    return self.must(Rule::Layout, &[code::FRAME_ERROR], false);
                };
                at += a + b;
                if id == 0x01 {
                    self.peer_capacity = value;
                }
                // 7.2.4.1: "These reserved settings MUST NOT be sent, and
                // their receipt MUST be treated as a connection error of
                // type H3_SETTINGS_ERROR."
                if http2_setting(id) {
                    return self.must(Rule::Settings, &[code::SETTINGS_ERROR], false);
                }
                // "A receiver MAY treat the presence of duplicate setting
                // identifiers as a connection error of type
                // H3_SETTINGS_ERROR."
                if !seen.insert(id) {
                    self.must(Rule::Settings, &[code::SETTINGS_ERROR], true);
                }
                // RFC 9220 section 3: SETTINGS_ENABLE_CONNECT_PROTOCOL is 0
                // or 1.
                if id == 0x08 && value > 1 {
                    self.must(Rule::Settings, &[code::SETTINGS_ERROR], true);
                }
            }
        }

        fn request_frame(&mut self, i: usize, t: u64, payload: &[u8]) {
            let Kind::Request {
                state, uncertain, ..
            } = self.streams[i].kind.clone()
            else {
                return;
            };
            match t {
                frame::HEADERS => {
                    let trailers = state == 1;
                    self.section(i, payload, trailers, uncertain);
                }
                frame::DATA => {}
                _ => {}
            }
        }

        /// A field section on request stream `i` (RFC 9204 section 4.5).
        fn section(&mut self, i: usize, bytes: &[u8], trailers: bool, uncertain: bool) {
            match qrfc::section(&self.table, bytes) {
                qrfc::Section::Bad => {
                    self.must(Rule::Qpack, &[code::QPACK_DECOMPRESSION_FAILED], uncertain);
                    self.streams[i].done = true;
                }
                qrfc::Section::Blocked { ric, base, body } => {
                    let blocked = self
                        .streams
                        .iter()
                        .filter(|s| {
                            matches!(
                                s.kind,
                                Kind::Request {
                                    blocked: Some(_),
                                    ..
                                }
                            )
                        })
                        .count();
                    // RFC 9204 section 2.1.2: no more blocked streams than
                    // the server allows.
                    if blocked >= BLOCKED_STREAMS {
                        self.must(Rule::Qpack, &[code::QPACK_DECOMPRESSION_FAILED], uncertain);
                        self.streams[i].done = true;
                        return;
                    }
                    if let Kind::Request { blocked, .. } = &mut self.streams[i].kind {
                        *blocked = Some((ric, base, body, trailers));
                    }
                }
                qrfc::Section::Fields(fields, ric, _) => {
                    if ric > 0 {
                        self.acks.push((self.streams[i].id, ric));
                    }
                    self.fields(i, &fields, trailers);
                }
            }
        }

        fn fields(&mut self, i: usize, fields: &[qrfc::Line], trailers: bool) {
            let known = known_request(fields, trailers);
            if let Kind::Request {
                state, uncertain, ..
            } = &mut self.streams[i].kind
            {
                *state = if trailers { 2 } else { 1 };
                *uncertain |= !known;
            }
        }

        /// Blocked sections the table now reaches (RFC 9204 section 2.2.1).
        pub fn release(&mut self) {
            for i in 0..self.streams.len() {
                let Kind::Request {
                    blocked: Some((ric, base, body, trailers)),
                    uncertain,
                    state,
                } = self.streams[i].kind.clone()
                else {
                    continue;
                };
                if ric > self.table.inserted {
                    continue;
                }
                self.streams[i].kind = Kind::Request {
                    state,
                    blocked: None,
                    uncertain,
                };
                match qrfc::lines(&self.table, ric, base, &body) {
                    qrfc::Section::Fields(fields, ric, _) => {
                        if ric > 0 {
                            self.acks.push((self.streams[i].id, ric));
                        }
                        self.fields(i, &fields, trailers);
                    }
                    _ => {
                        self.must(Rule::Qpack, &[code::QPACK_DECOMPRESSION_FAILED], uncertain);
                        self.streams[i].done = true;
                    }
                }
            }
        }
    }

    impl Default for Conn {
        fn default() -> Conn {
            Conn::new()
        }
    }

    /// RFC 9218 section 7.2: a Priority Field Value is ASCII text; one with
    /// a byte outside visible ASCII, space and tab cannot parse.
    fn priority_value(v: &[u8]) -> bool {
        v.iter().all(|b| matches!(b, b'\t' | 0x20..=0x7e))
    }

    /// Every connection error a frame's payload alone may call for, MUST
    /// or MAY, wherever the frame is: its layout (section 7.1), its
    /// settings (section 7.2.4), and its PRIORITY_UPDATE fields (RFC 9218
    /// section 7.2).
    pub fn payload_codes(t: u64, p: &[u8]) -> Vec<u64> {
        let mut out: Vec<u64> = layout(t, p).iter().map(|l| l.1).collect();
        match t {
            frame::SETTINGS => {
                let mut at = 0;
                let mut seen = BTreeSet::new();
                while at < p.len() {
                    let Some((id, a)) = varint(&p[at..]) else {
                        out.push(code::FRAME_ERROR);
                        break;
                    };
                    let Some((value, b)) = varint(&p[at + a..]) else {
                        out.push(code::FRAME_ERROR);
                        break;
                    };
                    at += a + b;
                    if http2_setting(id) || !seen.insert(id) || (id == 0x08 && value > 1) {
                        out.push(code::SETTINGS_ERROR);
                    }
                }
            }
            frame::PRIORITY_UPDATE_REQUEST | frame::PRIORITY_UPDATE_PUSH => {
                if let Some((id, n)) = varint(p) {
                    if t == frame::PRIORITY_UPDATE_PUSH || id % 4 != 0 {
                        out.push(code::ID_ERROR);
                    }
                    if !priority_value(&p[n..]) {
                        out.extend([code::GENERAL_PROTOCOL_ERROR, code::FRAME_ERROR]);
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// Section 7.1 and each frame's definition: a payload that holds more
    /// or less than its fields is H3_FRAME_ERROR.
    pub fn layout(t: u64, p: &[u8]) -> Vec<(Rule, u64)> {
        let one_integer = |p: &[u8]| varint(p).is_some_and(|(_, n)| n == p.len());
        let bad = match t {
            frame::CANCEL_PUSH | frame::GOAWAY | frame::MAX_PUSH_ID => !one_integer(p),
            frame::PRIORITY_UPDATE_REQUEST | frame::PRIORITY_UPDATE_PUSH => varint(p).is_none(),
            _ => false,
        };
        if bad {
            vec![(Rule::Layout, code::FRAME_ERROR)]
        } else {
            vec![]
        }
    }
}

// ---------------------------------------------------------------------
// The harness: a carrier under the layer and nothing above it.

/// The receive window and credit the harness gives every stream.
const WINDOW: u64 = 1 << 16;
const MAX_STREAMS: usize = 8;
const MAX_STEPS: usize = 128;
const MAX_BYTES: usize = 64;
const ROUNDS: usize = 256;

/// One thing the client does.
#[derive(Clone, Debug)]
pub enum Choice {
    /// Opens the next client stream: unidirectional or a request.
    Open(bool),
    /// Bytes on a stream, as they are.
    Bytes(u8, Vec<u8>),
    /// A unidirectional stream's type.
    Type(u8, u64),
    /// A frame of this type with this payload.
    Frame(u8, u64, Vec<u8>),
    /// A SETTINGS frame with these entries.
    Settings(u8, Vec<(u64, u64)>),
    /// A HEADERS frame with one of [`SECTIONS`].
    Headers(u8, u8),
    /// The client ends a stream.
    End(u8),
    /// The client resets a stream.
    Reset(u8),
}

/// Field sections a client sends, written by hand from RFC 9204 and its
/// static table: a GET, a POST, trailers, a GET that refers to the first
/// dynamic entry, and one with an unknown field.
pub const SECTIONS: [&[u8]; 5] = [
    // :method GET (17), :scheme https (23), :path / (1), :authority
    // (name 0) "localhost".
    &[
        0x00, 0x00, 0xd1, 0xd7, 0xc1, 0x50, 9, b'l', b'o', b'c', b'a', b'l', b'h', b'o', b's', b't',
    ],
    // :method POST (20), :scheme https, :path (name 1) "/echo",
    // :authority "localhost".
    &[
        0x00, 0x00, 0xd4, 0xd7, 0x51, 5, b'/', b'e', b'c', b'h', b'o', 0x50, 9, b'l', b'o', b'c',
        b'a', b'l', b'h', b'o', b's', b't',
    ],
    // x-t: 1, a literal name.
    &[0x00, 0x00, 0x23, b'x', b'-', b't', 0x01, b'1'],
    // Required Insert Count 1, Base 1, then dynamic entry 0.
    &[0x02, 0x00, 0xd1, 0x80],
    // :method GET, x-y: z.
    &[0x00, 0x00, 0xd1, 0x23, b'x', b'-', b'y', 0x01, b'z'],
];

/// A stream the client opened.
struct Peer {
    id: u64,
    lower: ChildId,
    /// Bytes the layer has not yet taken, and whether the end and a reset
    /// wait behind them.
    pending: Vec<u8>,
    end: bool,
    reset: bool,
}

/// A stream the server opened, and what it wrote.
#[derive(Default)]
struct Local {
    lower: Option<ChildId>,
    bytes: Vec<u8>,
    ended: bool,
}

pub struct State {
    steps: usize,
    driver: Driver<Http3>,
    lower: Slots<()>,
    /// The exchanges the layer handed up, which the harness reads.
    exchanges: Vec<Child>,
    peers: Vec<Peer>,
    locals: Vec<Local>,
    next_uni: u64,
    next_bidi: u64,
    closed: Option<u64>,
    reference: rfc::Conn,
    broken: Option<Why>,
}

impl State {
    fn fail(&mut self, why: Why) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }
}

/// The HTTP/3 specification.
pub struct Http3Spec;

fn varint(v: u64) -> Vec<u8> {
    let v = v.min((1 << 62) - 1);
    if v < 1 << 6 {
        vec![v as u8]
    } else if v < 1 << 14 {
        (v as u16 | 0x4000).to_be_bytes().to_vec()
    } else if v < 1 << 30 {
        (v as u32 | 0x8000_0000).to_be_bytes().to_vec()
    } else {
        (v | 0xc000_0000_0000_0000).to_be_bytes().to_vec()
    }
}

fn frame(t: u64, payload: &[u8]) -> Vec<u8> {
    let mut out = varint(t);
    out.extend(varint(payload.len() as u64));
    out.extend_from_slice(payload);
    out
}

type Event = MuxEvent<ByteStream<VarInt>, Control, Stream>;

impl Http3Spec {
    fn give(&self, s: &mut State, event: Event) -> Option<Admit<Event>> {
        let Ok(admit) = s.driver.deliver(event);
        Some(admit)
    }

    /// Opens a stream for the carrier: the client's, or one the server
    /// asked for.
    fn open(&self, s: &mut State, id: u64, local: bool) -> Option<ChildId> {
        let child: Child = s.lower.insert(()).ok()?;
        let lower = child.id();
        let stream = Stream {
            id: VarInt::from_u64(id).ok()?.into(),
            local,
        };
        if !matches!(
            self.give(s, MuxEvent::Opened(child, stream, WINDOW))?,
            Admit::Taken
        ) {
            return None;
        }
        let _ = self.give(s, MuxEvent::Credit(lower, WINDOW));
        Some(lower)
    }

    /// Takes what the layer hands up and asks of its carrier, and gives it
    /// what the client sent, until nothing moves.
    fn pump(&self, s: &mut State) {
        for _ in 0..ROUNDS {
            let mut moved = s.driver.run().unwrap_or(false);
            // Above the layer, an application that reads every request
            // body as it comes: it grants each exchange a window when it
            // opens and grants again for each chunk it takes, so the layer
            // is never held back from reading a stream.
            while let Some(event) = s.driver.layer_mut().take_event() {
                moved = true;
                let grant = match event {
                    MuxEvent::Opened(child, _, _) => {
                        let command = child.grant(WINDOW);
                        s.exchanges.push(child);
                        Some(command)
                    }
                    MuxEvent::Child(id, ExchangeEvent::Data(bytes)) => s
                        .exchanges
                        .iter()
                        .find(|c| c.id() == id)
                        .map(|c| c.grant(bytes.len() as u64)),
                    _ => None,
                };
                if let Some(command) = grant {
                    let _ = s.driver.command(command);
                }
            }
            while let Some(command) = s.driver.take_command() {
                moved = true;
                self.command(s, command.into_op());
            }
            moved |= self.flush(s);
            if !moved {
                return;
            }
        }
    }

    fn command(&self, s: &mut State, op: MuxOp<ByteStream<VarInt>, Control>) {
        match op {
            MuxOp::Control(
                ControlCommand::OpenOrClose {
                    direction: Dir::Uni,
                    ..
                }
                | ControlCommand::OpenIfAllowed(Dir::Uni)
                | ControlCommand::Open(Dir::Uni),
            ) => {
                // Server-initiated unidirectional streams: 3, 7, 11, ...
                let id = 3 + 4 * s.locals.len() as u64;
                let lower = self.open(s, id, true);
                s.locals.push(Local {
                    lower,
                    ..Local::default()
                });
            }
            MuxOp::Control(ControlCommand::Close(code)) => {
                s.closed.get_or_insert(code.into_inner());
            }
            MuxOp::Child(lower, StreamCommand::Write(bytes)) => {
                let n = bytes.len() as u64;
                if let Some(l) = s.locals.iter_mut().find(|l| l.lower == Some(lower)) {
                    l.bytes.extend_from_slice(&bytes);
                }
                self.give(s, MuxEvent::Child(lower, StreamEvent::Written(n)));
            }
            MuxOp::Child(
                lower,
                StreamCommand::End | StreamCommand::Reset | StreamCommand::ResetSend(_),
            )
            | MuxOp::Close(lower, _) => {
                if let Some(l) = s.locals.iter_mut().find(|l| l.lower == Some(lower)) {
                    l.ended = true;
                }
            }
            _ => {}
        }
    }

    /// Gives the layer what the client sent and it has not taken.
    fn flush(&self, s: &mut State) -> bool {
        let mut moved = false;
        for i in 0..s.peers.len() {
            let lower = s.peers[i].lower;
            if !s.peers[i].pending.is_empty() {
                let Some(chunk) = Chunk::copy_of(s.driver.budget(), &s.peers[i].pending) else {
                    continue;
                };
                match self.give(s, MuxEvent::Child(lower, StreamEvent::Data(chunk))) {
                    Some(Admit::Taken | Admit::Closed(_)) => {
                        s.peers[i].pending.clear();
                        moved = true;
                    }
                    Some(Admit::Partial(MuxEvent::Child(_, StreamEvent::Data(rest)))) => {
                        moved |= rest.len() < s.peers[i].pending.len();
                        s.peers[i].pending = rest.to_vec();
                    }
                    _ => continue,
                }
            }
            if s.peers[i].pending.is_empty() && (s.peers[i].end || s.peers[i].reset) {
                let event = if s.peers[i].reset {
                    StreamEvent::ReceiveReset(VarInt::from_u32(0))
                } else {
                    StreamEvent::Ended
                };
                if let Some(Admit::Taken | Admit::Closed(_)) =
                    self.give(s, MuxEvent::Child(lower, event))
                {
                    s.peers[i].end = false;
                    s.peers[i].reset = false;
                    moved = true;
                }
            }
        }
        moved
    }

    fn peer(&self, s: &State, i: u8) -> Option<usize> {
        (!s.peers.is_empty()).then(|| usize::from(i) % s.peers.len())
    }

    /// The client sends `bytes` on its `i`-th stream.
    fn send(&self, s: &mut State, i: u8, bytes: Vec<u8>) {
        let Some(i) = self.peer(s, i) else {
            return;
        };
        let r = &mut s.reference.streams[i];
        if r.ended || r.reset {
            return;
        }
        r.buf.extend_from_slice(&bytes);
        s.peers[i].pending.extend_from_slice(&bytes);
    }

    /// The connection errors the layer raised, against the RFC's.
    fn compare(&self, s: &mut State) {
        let verdict = s.reference.verdict.clone();
        let closed = s.closed;
        let Some((rule, codes)) = verdict.must else {
            // RFC 9114 section 8 and the sections each rule cites: no
            // connection error where the RFC calls for none, unless it lets
            // the server raise one.
            // mutant: src/stdlib/protocols/http3.rs:accept_frame `other @ Frame::Unknown { .. } => Ok(Event::Unknown(other.clone())),` -> `Frame::Unknown { .. } => Err(Error::UnexpectedFrame(t)),`
            // input: seed-0
            if let Some(c) = closed
                && !verdict.may.contains(&c)
            {
                s.fail(why!(
                    "the server closes where RFC 9114 calls for no connection error: {c:#x}"
                ));
            }
            return;
        };
        let ok = closed.is_some_and(|c| codes.contains(&c));
        match rule {
            // Sections 6.2 and 6.2.2, RFC 9204 section 4.2: push streams
            // from a client, and second control or QPACK streams.
            rfc::Rule::StreamType => {
                // mutant: src/stdlib/web/httpd/http3.rs:accept `wire::StreamHeader::Push(_) => return Err(code::STREAM_CREATION_ERROR),` -> `wire::StreamHeader::Push(_) => return Ok(false),`
                // input: seed-2
                if !ok {
                    s.fail(why!(
                        "a client stream type calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Section 6.2.1, RFC 9204 section 4.2: a critical stream
            // closed.
            rfc::Rule::Critical => {
                // mutant: src/stdlib/web/httpd/http3.rs:admit_event `if channel.critical {` -> `if false {`
                // input: seed-25
                if !ok {
                    s.fail(why!(
                        "a closed critical stream calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Sections 6.2.1 and 7.2.4: SETTINGS first, and settings
            // HTTP/3 forbids.
            rfc::Rule::Settings => {
                // mutant: src/stdlib/protocols/http3.rs:accept `return Err(Error::MissingSettings);` -> `return Ok(());`
                // input: seed-4
                if !ok {
                    s.fail(why!(
                        "the client's SETTINGS call for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Sections 4.1 and 7.2, RFC 9218 section 7.2: frames where
            // they may not be.
            rfc::Rule::Placement => {
                // mutant: src/stdlib/protocols/http3.rs:forbidden_frame `matches!(t, 2 | 6 | 8 | 9)` -> `matches!(t, 6 | 8 | 9)`
                // input: seed-8
                if !ok {
                    s.fail(why!(
                        "a frame out of place calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Section 7.1: frames whose payload is not their fields, and
            // frames cut short.
            rfc::Rule::Layout => {
                // mutant: src/stdlib/web/httpd/http3.rs:read `if channel.request.is_some() {` -> `if false {`
                // input: seed-12
                if !ok {
                    s.fail(why!(
                        "a frame's layout calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Sections 5.2, 7.2.3 and 7.2.7, RFC 9218 section 7.2: push and
            // stream IDs.
            rfc::Rule::Ids => {
                // mutant: src/stdlib/web/httpd/http3.rs:item `} => self.fail(env, code::ID_ERROR),` -> `} => {}`
                // input: seed-16
                // mutant: src/stdlib/protocols/http3.rs:accept `if self.goaway.is_some_and(|old| *id > old) {` -> `if self.goaway.is_some_and(|old| *id > old + 100) {`
                // input: seed-13
                if !ok {
                    s.fail(why!(
                        "a push or stream ID calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // RFC 9204 sections 2.1.2, 2.2.3, 4.3 and 4.4: the QPACK
            // streams and field sections.
            rfc::Rule::Qpack => {
                // mutant: src/stdlib/web/httpd/http3.rs:item `if self.decoder.apply(instruction).is_err() {` -> `if false {`
                // input: seed-19
                if !ok {
                    s.fail(why!(
                        "QPACK input calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
            // Section 10.5: the documented limits.
            rfc::Rule::Limit => {
                // mutant: src/stdlib/protocols/http3.rs:frame_header `if len > limit {` -> `if len > limit + (1 << 40) {`
                // input: seed-26
                if !ok {
                    s.fail(why!(
                        "a documented limit calls for a connection error: codes {codes:x?}, the server closes with {closed:x?}"
                    ));
                }
            }
        }
    }
}

/// The frames on a stream the server wrote: (type, payload), and whether
/// the bytes end inside one.
fn frames(mut b: &[u8]) -> (Vec<(u64, Vec<u8>)>, bool) {
    let mut out = Vec::new();
    while !b.is_empty() {
        let Some((t, a)) = rfc::varint(b) else {
            return (out, true);
        };
        let Some((len, n)) = rfc::varint(&b[a..]) else {
            return (out, true);
        };
        let Some(p) = b.get(a + n..a + n + len as usize) else {
            return (out, true);
        };
        out.push((t, p.to_vec()));
        b = &b[a + n + len as usize..];
    }
    (out, false)
}

/// What the server wrote on its own streams, against RFC 9114 section 6.2
/// and RFC 9204 section 4.2.
fn own_streams(s: &State) -> Result<(), Why> {
    let mut kinds = BTreeMap::new();
    for l in &s.locals {
        let Some((t, n)) = rfc::varint(&l.bytes) else {
            continue;
        };
        *kinds.entry(t).or_insert(0) += 1;
        let critical = matches!(t, 0x00 | 0x02 | 0x03);
        // Section 6.2.1: "The sender MUST NOT close the control stream";
        // RFC 9204 section 4.2: "The sender MUST NOT close either of these
        // streams".
        // mutant: src/stdlib/web/httpd/http3.rs:take_command `let finish = matches!(local, Local::Reserved(_));` -> `let finish = true;`
        // input: seed-0
        if critical && l.ended && s.closed.is_none() {
            return Err(why!("the server closes its critical stream of type {t}"));
        }
        let rest = &l.bytes[n..];
        match t {
            0x00 => control(rest)?,
            0x02 => {
                // RFC 9204 section 4.3: encoder instructions, the capacity
                // within the client's maximum (3.2.3).
                let mut table = qrfc::Table::new(s.reference.peer_capacity);
                let mut b = rest;
                while !b.is_empty() {
                    let used = match qrfc::encoder_instruction(b) {
                        qrfc::Read::Got(ins, used) if table.apply(&ins).is_some() => Some(used),
                        _ => None,
                    };
                    // mutant: src/stdlib/protocols/qpack.rs:2159 `EncoderInstruction::SetCapacity(c) => put_integer(out, 5, 0x20, *c)?,` -> `EncoderInstruction::SetCapacity(c) => put_integer(out, 5, 0x00, *c)?,`
                    // input: seed-0
                    let Some(used) = used else {
                        return Err(why!(
                            "the server's encoder stream is not instructions the client takes: {b:02x?}"
                        ));
                    };
                    b = &b[used..];
                }
            }
            0x03 => {
                // RFC 9204 section 4.4: decoder instructions that the
                // client's encoder takes: an acknowledgment for each
                // section with dynamic references, increments for no more
                // inserts than the server read.
                let mut known = qrfc::Known {
                    known: 0,
                    sent: s.reference.table.inserted,
                    outstanding: s
                        .reference
                        .acks
                        .iter()
                        .map(|&(stream, ric)| (stream, ric, BTreeSet::new()))
                        .collect(),
                };
                let mut b = rest;
                while !b.is_empty() {
                    let used = match qrfc::decoder_instruction(b) {
                        qrfc::Read::Got(ins, used) if known.apply(ins).is_ok() => Some(used),
                        _ => None,
                    };
                    // mutant: src/stdlib/protocols/qpack.rs:take_increment `let increment = count.saturating_sub(self.reported.get());` -> `let increment = count.saturating_sub(self.reported.get()) + 1;`
                    // input: seed-0
                    let Some(used) = used else {
                        return Err(why!(
                            "the server's decoder stream is not instructions the client takes: {b:02x?}"
                        ));
                    };
                    b = &b[used..];
                }
            }
            _ => {}
        }
    }
    // Section 6.2.1: "Each side MUST initiate a single control stream";
    // RFC 9204 section 4.2: at most one encoder and one decoder stream;
    // section 4.6: a server pushes only what a client allowed, and this
    // client allows nothing.
    // mutant: src/stdlib/web/httpd/http3.rs:streams `&[Local::Control, Local::Encoder, Local::Decoder]` -> `&[Local::Control, Local::Control, Local::Decoder]`
    // input: seed-0
    if kinds.get(&0x00) != Some(&1) && s.closed.is_none() {
        return Err(why!(
            "the server opens {:?} control streams",
            kinds.get(&0x00)
        ));
    }
    // mutant: src/stdlib/web/httpd/http3.rs:streams `&[Local::Control, Local::Encoder, Local::Decoder]` -> `&[Local::Control, Local::Encoder, Local::Encoder]`
    // input: seed-0
    if kinds.get(&0x02).is_some_and(|n| *n > 1) || kinds.get(&0x03).is_some_and(|n| *n > 1) {
        return Err(why!("the server opens a second QPACK stream"));
    }
    // mutant: src/stdlib/web/httpd/http3.rs:take_command `Local::Encoder => Chunk::copy_of(env.budget(), &[2])?,` -> `Local::Encoder => Chunk::copy_of(env.budget(), &[1])?,`
    // input: seed-0
    if kinds.contains_key(&0x01) {
        return Err(why!("the server opens a push stream"));
    }
    Ok(())
}

/// The server's control stream (sections 6.2.1 and 7.2).
fn control(bytes: &[u8]) -> Result<(), Why> {
    let (frames, _) = frames(bytes);
    // Section 6.2.1: SETTINGS is the first frame; section 7.2.4: "it MUST
    // NOT be sent subsequently".
    // mutant: src/stdlib/web/httpd/http3.rs:take_command `frame.write(out)` -> `wire::Frame::MaxPushId(0).write(out)?; frame.write(out)`
    // input: seed-0
    if let Some((t, _)) = frames.first()
        && *t != rfc::frame::SETTINGS
    {
        return Err(why!(
            "the server's control stream starts with frame type {t:#x}"
        ));
    }
    // mutant: src/stdlib/web/httpd/http3.rs:take_command `frame.write(out)` -> `frame.write(out)?; frame.write(out)`
    // input: seed-0
    if frames
        .iter()
        .skip(1)
        .any(|(t, _)| *t == rfc::frame::SETTINGS)
    {
        return Err(why!("the server sends a second SETTINGS"));
    }
    for (t, p) in &frames {
        match *t {
            rfc::frame::SETTINGS => {
                // Section 7.2.4.1: no HTTP/2 settings; 7.2.4: no duplicates.
                let mut seen = BTreeSet::new();
                let mut b = &p[..];
                while !b.is_empty() {
                    let entry = rfc::varint(b)
                        .and_then(|(id, a)| rfc::varint(&b[a..]).map(|(_, v)| (id, a + v)))
                        .filter(|&(id, _)| !rfc::http2_setting(id) && seen.insert(id));
                    // mutant: src/stdlib/web/httpd/http3.rs:take_command `(wire::setting::MAX_FIELD_SECTION_SIZE, self.field_limit())` -> `(4, self.field_limit())`
                    // and: src/stdlib/protocols/http3.rs:1767 `check_setting(entry.id, entry.value).map_err(|_| Error::Unwritable)?;` -> `let _ = check_setting(entry.id, entry.value);`
                    // input: seed-0
                    let Some((_, used)) = entry else {
                        return Err(why!("the server sends a SETTINGS it must not: {b:02x?}"));
                    };
                    b = &b[used..];
                }
            }
            // Sections 7.2.1, 7.2.2, 7.2.5: not on a control stream;
            // 7.2.3: no push was promised to cancel; 7.2.7: "A server MUST
            // NOT send a MAX_PUSH_ID frame"; RFC 9218 section 7.2:
            // "Servers MUST NOT send PRIORITY_UPDATE frames"; 7.2.8: no
            // HTTP/2 frame types.
            rfc::frame::DATA
            | rfc::frame::HEADERS
            | rfc::frame::PUSH_PROMISE
            | rfc::frame::CANCEL_PUSH
            | rfc::frame::MAX_PUSH_ID
            | rfc::frame::PRIORITY_UPDATE_REQUEST
            | rfc::frame::PRIORITY_UPDATE_PUSH
            | 0x02
            | 0x06
            | 0x08
            // mutant: src/stdlib/web/httpd/http3.rs:take_command `frame.write(out)` -> `frame.write(out)?; wire::Frame::MaxPushId(0).write(out)`
            // input: seed-0
            | 0x09 => {
                return Err(why!(
                    "the server sends frame type {t:#x} on its control stream"
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Everything the explorer tells states apart by.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    reference: rfc::Conn,
    locals: Vec<(Vec<u8>, bool)>,
    pending: Vec<(Vec<u8>, bool, bool)>,
    closed: Option<u64>,
    broken: bool,
}

impl Spec for Http3Spec {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        let scopes = ScopeSource::default();
        let driver = Driver::new(
            Http3::new(&scopes, Limits::default()),
            Arc::new(SeededEntropy::new(EntropySeed::from_u64(9))),
            Budget::new(64 << 20),
            Instant::ZERO,
        );
        let mut s = State {
            steps: 0,
            driver,
            lower: Slots::new(&scopes, 64),
            exchanges: Vec::new(),
            peers: Vec::new(),
            locals: Vec::new(),
            next_uni: 2,
            next_bidi: 0,
            closed: None,
            reference: rfc::Conn::new(),
            broken: None,
        };
        // The handshake is done: the server opens its streams.
        self.give(&mut s, MuxEvent::Control(ControlEvent::Connected));
        self.pump(&mut s);
        s
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.broken.is_some() || s.closed.is_some() || s.reference.verdict.must.is_some() {
            return;
        }
        if s.peers.len() < 3 {
            out.push(Choice::Open(true));
            out.push(Choice::Open(false));
        }
        for i in 0..s.peers.len().min(3) as u8 {
            if s.peers[usize::from(i)].id & 2 != 0 {
                out.push(Choice::Type(i, 0));
                out.push(Choice::Type(i, 2));
                out.push(Choice::Settings(i, vec![(1, 100)]));
            } else {
                out.push(Choice::Headers(i, 0));
                out.push(Choice::Frame(i, rfc::frame::DATA, vec![1]));
            }
            out.push(Choice::Frame(i, 0x21, vec![]));
            out.push(Choice::End(i));
        }
    }

    fn decode(&self, s: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() || s.steps >= MAX_STEPS {
            return None;
        }
        const TYPES: [u64; 12] = [
            rfc::frame::DATA,
            rfc::frame::HEADERS,
            rfc::frame::CANCEL_PUSH,
            rfc::frame::SETTINGS,
            rfc::frame::PUSH_PROMISE,
            rfc::frame::GOAWAY,
            rfc::frame::MAX_PUSH_ID,
            0x02,
            0x21,
            rfc::frame::PRIORITY_UPDATE_REQUEST,
            rfc::frame::PRIORITY_UPDATE_PUSH,
            0x1234,
        ];
        const SETTINGS: [u64; 8] = [0x01, 0x06, 0x07, 0x08, 0x02, 0x21, 0x40, 0x05];
        Some(match input.u8() % 8 {
            0 => Choice::Open(input.bool()),
            1 => Choice::Bytes(input.u8(), input.bytes(MAX_BYTES).to_vec()),
            2 => Choice::Type(input.u8(), [0, 1, 2, 3, 0x21, 0x54][input.below(6)]),
            3 => {
                let i = input.u8();
                let t = TYPES[input.below(TYPES.len())];
                Choice::Frame(i, t, input.bytes(MAX_BYTES).to_vec())
            }
            4 => {
                let i = input.u8();
                let n = input.below(5);
                let entries = (0..n)
                    .map(|_| {
                        (
                            SETTINGS[input.below(SETTINGS.len())],
                            u64::from(input.u16()),
                        )
                    })
                    .collect();
                Choice::Settings(i, entries)
            }
            5 => Choice::Headers(input.u8(), input.u8()),
            6 => Choice::End(input.u8()),
            _ => Choice::Reset(input.u8()),
        })
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        if std::env::var_os("FV_TRACE").is_some() {
            eprintln!("TRACE {choice:?}");
        }
        s.steps += 1;
        // Once the connection is over, the client's further moves change
        // nothing the RFC speaks of.
        if s.broken.is_some() || s.closed.is_some() || s.reference.verdict.must.is_some() {
            return;
        }
        match choice {
            Choice::Open(uni) => {
                if s.peers.len() < MAX_STREAMS {
                    let id = if uni { s.next_uni } else { s.next_bidi };
                    if let Some(lower) = self.open(s, id, false) {
                        if uni {
                            s.next_uni += 4;
                        } else {
                            s.next_bidi += 4;
                        }
                        s.peers.push(Peer {
                            id,
                            lower,
                            pending: Vec::new(),
                            end: false,
                            reset: false,
                        });
                        s.reference.streams.push(rfc::PeerStream {
                            id,
                            kind: if uni {
                                rfc::Kind::Untyped
                            } else {
                                rfc::Kind::Request {
                                    state: 0,
                                    blocked: None,
                                    uncertain: false,
                                }
                            },
                            buf: Vec::new(),
                            ended: false,
                            reset: false,
                            done: false,
                        });
                    }
                }
            }
            Choice::Bytes(i, b) => self.send(s, i, b),
            Choice::Type(i, t) => self.send(s, i, varint(t)),
            Choice::Frame(i, t, p) => self.send(s, i, frame(t, &p)),
            Choice::Settings(i, entries) => {
                let mut p = Vec::new();
                for (id, v) in entries {
                    p.extend(varint(id));
                    p.extend(varint(v));
                }
                self.send(s, i, frame(rfc::frame::SETTINGS, &p));
            }
            Choice::Headers(i, which) => {
                let section = SECTIONS[usize::from(which) % SECTIONS.len()];
                self.send(s, i, frame(rfc::frame::HEADERS, section));
            }
            Choice::End(i) | Choice::Reset(i) => {
                let reset = matches!(choice, Choice::Reset(_));
                if let Some(i) = self.peer(s, i) {
                    let r = &mut s.reference.streams[i];
                    if !(r.ended || r.reset) {
                        if reset {
                            r.reset = true;
                            s.peers[i].reset = true;
                        } else {
                            r.ended = true;
                            s.peers[i].end = true;
                        }
                    }
                }
            }
        }
        s.reference.read();
        self.pump(s);
        if std::env::var_os("FV_TRACE").is_some() {
            eprintln!(
                "TRACE closed={:x?} must={:x?} streams={:?}",
                s.closed,
                s.reference.verdict.must,
                s.reference
                    .streams
                    .iter()
                    .map(|r| (r.id, r.buf.clone(), r.ended, r.done))
                    .collect::<Vec<_>>()
            );
        }
        self.compare(s);
    }

    fn check(&self, s: &State) -> Result<(), Why> {
        own_streams(s)?;
        // A `&'static str` in the proved build, a `String` with reasons.
        #[allow(clippy::clone_on_copy)]
        s.broken.clone().map_or(Ok(()), Err)
    }

    /// HTTP/3 here has no timers that run: the clock never moves, every
    /// step is the client acting, and a cycle of steps is the client's
    /// choice. So the clock is the number of steps, as for QPACK.
    fn clock(&self, s: &State) -> u64 {
        s.steps as u64
    }

    fn key(&self, s: &State) -> Key {
        Key {
            reference: s.reference.clone(),
            locals: s
                .locals
                .iter()
                .map(|l| (l.bytes.clone(), l.ended))
                .collect(),
            pending: s
                .peers
                .iter()
                .map(|p| (p.pending.clone(), p.end, p.reset))
                .collect(),
            closed: s.closed,
            broken: s.broken.is_some(),
        }
    }
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Http3Spec, data);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let mut s = Seed::new();
    let open = |s: &mut Seed, uni: bool| {
        s.u8(0).bool(uni);
    };
    let stype = |s: &mut Seed, i: u8, t: u16| {
        s.u8(2).u8(i).u16(t);
    };
    let frame_ = |s: &mut Seed, i: u8, t: u16, p: &[u8]| {
        s.u8(3).u8(i).u16(t).bytes(p);
    };
    let settings = |s: &mut Seed, i: u8, entries: &[(u16, u16)]| {
        s.u8(4).u8(i).u16(entries.len() as u16);
        for &(id, v) in entries {
            s.u16(id).u16(v);
        }
    };
    let headers = |s: &mut Seed, i: u8, which: u8| {
        s.u8(5).u8(i).u8(which);
    };
    let end = |s: &mut Seed, i: u8| {
        s.u8(6).u8(i);
    };
    let reset = |s: &mut Seed, i: u8| {
        s.u8(7).u8(i);
    };
    // Indexes into the decode tables above: frame types and settings.
    const DATA: u16 = 0;
    const HEADERS: u16 = 1;
    const CANCEL: u16 = 2;
    const SETTINGS_T: u16 = 3;
    const PUSH_PROMISE: u16 = 4;
    const GOAWAY: u16 = 5;
    const MAX_PUSH: u16 = 6;
    const H2: u16 = 7;
    const RESERVED: u16 = 8;
    const PRIO: u16 = 9;
    const PRIO_PUSH: u16 = 10;
    const UNKNOWN: u16 = 11;

    // 0: a good client: control stream with SETTINGS (a table), encoder
    // stream with an insert, decoder stream, unknown frames and streams, a
    // GET, a POST with DATA and trailers, a GET that uses the table.
    open(&mut s, true);
    stype(&mut s, 0, 0);
    settings(&mut s, 0, &[(0, 50), (1, 100), (5, 9)]);
    frame_(&mut s, 0, RESERVED, &[1, 2]);
    frame_(&mut s, 0, UNKNOWN, &[]);
    frame_(&mut s, 0, MAX_PUSH, &[3]);
    frame_(&mut s, 0, GOAWAY, &[8]);
    frame_(&mut s, 0, GOAWAY, &[4]);
    frame_(&mut s, 0, PRIO, &[0, b'u', b'=', b'1']);
    open(&mut s, true);
    stype(&mut s, 1, 2);
    s.u8(1)
        .u8(1)
        .bytes(&[0x3f, 0xe1, 0x1f, 0x43, b'x', b'-', b'a', 0x01, b'1']);
    open(&mut s, true);
    stype(&mut s, 2, 3);
    open(&mut s, true);
    stype(&mut s, 3, 4);
    s.u8(1).u8(3).bytes(&[1, 2, 3]);
    end(&mut s, 3);
    open(&mut s, false);
    headers(&mut s, 4, 0);
    frame_(&mut s, 4, UNKNOWN, &[9]);
    end(&mut s, 4);
    open(&mut s, false);
    headers(&mut s, 5, 1);
    frame_(&mut s, 5, DATA, &[1, 2, 3]);
    headers(&mut s, 5, 2);
    end(&mut s, 5);
    open(&mut s, false);
    headers(&mut s, 6, 3);
    reset(&mut s, 6);
    seeds.push(s.take());

    // 2..: connection errors, one per seed.
    let control = |s: &mut Seed| {
        open(s, true);
        stype(s, 0, 0);
    };
    let mut push = |f: &dyn Fn(&mut Seed)| {
        f(&mut s);
        seeds.push(s.take());
    };
    // 1: a second control stream.
    push(&|s| {
        control(s);
        open(s, true);
        stype(s, 1, 0);
    });
    // 2: a push stream from the client.
    push(&|s| {
        open(s, true);
        stype(s, 0, 1);
        s.u8(1).u8(0).bytes(&[0x00]);
    });
    // 3: the control stream ends.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        end(s, 0);
    });
    // 4: the control stream starts with another frame.
    push(&|s| {
        control(s);
        frame_(s, 0, GOAWAY, &[0]);
    });
    // 5: a second SETTINGS.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        settings(s, 0, &[]);
    });
    // 6: an HTTP/2 setting.
    push(&|s| {
        control(s);
        settings(s, 0, &[(4, 1)]);
    });
    // 7: DATA on the control stream.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, DATA, &[]);
    });
    // 8: an HTTP/2 frame type on a request stream.
    push(&|s| {
        open(s, false);
        frame_(s, 0, H2, &[]);
    });
    // 9: DATA before HEADERS.
    push(&|s| {
        open(s, false);
        frame_(s, 0, DATA, &[1]);
    });
    // 10: HEADERS after trailers.
    push(&|s| {
        open(s, false);
        headers(s, 0, 0);
        headers(s, 0, 2);
        headers(s, 0, 2);
    });
    // 11: a GOAWAY of the wrong length.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, GOAWAY, &[0x40]);
    });
    // 12: a request stream cut inside a frame.
    push(&|s| {
        open(s, false);
        s.u8(1).u8(0).bytes(&[0x01, 0x05, 0x00]);
        end(s, 0);
    });
    // 13: a larger GOAWAY, and a smaller MAX_PUSH_ID.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, GOAWAY, &[4]);
        frame_(s, 0, GOAWAY, &[8]);
    });
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, MAX_PUSH, &[8]);
        frame_(s, 0, MAX_PUSH, &[4]);
    });
    // 15: CANCEL_PUSH for a push never promised.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, CANCEL, &[0]);
    });
    // 16: PRIORITY_UPDATE for a push, and for a stream that is not a
    // request stream.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, PRIO_PUSH, &[0, b'u', b'=', b'1']);
    });
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, PRIO, &[2, b'u', b'=', b'1']);
    });
    // 18: a PRIORITY_UPDATE with a byte that cannot be part of a value.
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        frame_(s, 0, PRIO, &[0, 0x01]);
    });
    // 19: a bad encoder instruction, and a decoder instruction the
    // server's encoder must refuse.
    push(&|s| {
        open(s, true);
        stype(s, 0, 2);
        s.u8(1).u8(0).bytes(&[0x3f, 0xe2, 0x1f]);
    });
    push(&|s| {
        open(s, true);
        stype(s, 0, 3);
        s.u8(1).u8(0).bytes(&[0x01]);
    });
    // 21: a field section that does not decode, and one that blocks.
    push(&|s| {
        open(s, false);
        frame_(s, 0, HEADERS, &[0x00, 0x00, 0xff, 0x64]);
    });
    push(&|s| {
        open(s, false);
        headers(s, 0, 3);
        open(s, true);
        stype(s, 1, 2);
        s.u8(1)
            .u8(1)
            .bytes(&[0x3f, 0xe1, 0x1f, 0x43, b'x', b'-', b'a', 0x01, b'1']);
    });
    // 23: SETTINGS, PUSH_PROMISE and an unknown field on request streams;
    // a reset control stream.
    push(&|s| {
        open(s, false);
        headers(s, 0, 4);
        frame_(s, 0, SETTINGS_T, &[]);
    });
    push(&|s| {
        open(s, false);
        headers(s, 0, 0);
        frame_(s, 0, PUSH_PROMISE, &[0]);
    });
    push(&|s| {
        control(s);
        settings(s, 0, &[]);
        reset(s, 0);
    });
    // 26: a frame longer than the documented limit.
    push(&|s| {
        open(s, false);
        s.u8(1).u8(0).bytes(&[0x01, 0x80, 0x10, 0x00, 0x00]);
    });
    // 27: duplicate settings, which the server may refuse.
    push(&|s| {
        control(s);
        settings(s, 0, &[(1, 0), (1, 0)]);
    });
    // 28: SETTINGS on a request stream that carries a good request.
    push(&|s| {
        open(s, false);
        headers(s, 0, 0);
        frame_(s, 0, SETTINGS_T, &[]);
    });
    seeds
}
