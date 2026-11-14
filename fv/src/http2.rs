//! HTTP/2 (RFC 9113) as Fictionet's server speaks it: the [`Http2`] layer
//! with a `Respond` child on each stream, run by `Children`, against a
//! client that sends any bytes.
//!
//! The specification is [`Model`], written from RFC 9113 in this file:
//! a client that reads everything the server writes as section 4 to 6 and
//! 8 say, and that knows, for every byte it sends, what the RFC requires
//! the server to do about it. Nothing in it comes from the code under
//! test. Its parts:
//!
//! * The server's frames, read as the RFC reads them (4.1, 4.2, 6): every
//!   frame within the client's SETTINGS_MAX_FRAME_SIZE, on the stream its
//!   type allows, with the length its type fixes, and its field blocks
//!   in HEADERS then CONTINUATION with nothing between (6.2, 6.10).
//! * Stream states (5.1): the server sends HEADERS and DATA only on a
//!   stream the client opened and that is not closed, nothing but RST and
//!   WINDOW_UPDATE once it sent END_STREAM, and nothing but PRIORITY on a
//!   closed stream; it opens no stream.
//! * Flow control (5.2, 6.9): no DATA past either window the client gave,
//!   with SETTINGS_INITIAL_WINDOW_SIZE moving every stream's window (6.9.2);
//!   no WINDOW_UPDATE of zero or past 2^31 - 1; and, from the deleted
//!   `Flow.tla` (`ReleasedOnlyFreed`), credit back only for bytes the server
//!   took, so no receive window passes the 65,535 it began with.
//! * SETTINGS (6.5): the server's first frame is SETTINGS (3.4); each valid
//!   client SETTINGS gets one ACK, in order, and no ACK comes for one that
//!   was refused (`Settings.tla`, `AckEach`, `AckOnlyApplied`);
//!   SETTINGS_TIMEOUT only while an ACK is awaited (`NoTimeoutAfterAck`).
//! * PING (6.7): every PING gets an ACK with the same eight bytes.
//! * GOAWAY (6.8): the last stream never grows (`Lifecycle.tla`,
//!   `GoawayNeverGrows`), no response on a stream above it, and nothing at
//!   all after a connection error.
//! * HPACK (RFC 7541): every field block the server sends decodes with
//!   the client's table, and the server's decoder keeps in step with the
//!   client's encoder: each request reaches the handler with exactly the
//!   fields the client encoded, which the handler here echoes back.
//! * HTTP semantics (8.1 to 8.3): responses carry exactly one `:status`,
//!   first, lower-case names and no connection-specific fields; malformed
//!   requests are refused with PROTOCOL_ERROR.
//! * The errors the RFC requires (sections 3.4 to 6 and 8): for each
//!   client fault, the connection or stream error and its code; and no
//!   error the client did not cause: every RST_STREAM and GOAWAY with an
//!   error code answers a fault of the client's, or is one the RFC leaves
//!   to the server (REFUSED_STREAM for a stream it has not processed,
//!   CANCEL, NO_ERROR, ENHANCE_YOUR_CALM).
//! * Concurrency (5.1.2): past the server's SETTINGS_MAX_CONCURRENT_STREAMS
//!   (once the client acknowledged it), a new stream is refused; and the
//!   layer's count of streams is the RFC's count of open and half-closed
//!   streams (`Lifecycle.tla`, `SlotsMatchStreams`).
//! * At the end, with every window opened: each complete request has its
//!   whole response (`Flow.tla`, `ResponsesEnd`, `RequestsEnd`), and
//!   every receive window is open (`BodyReachesChild`).

use std::collections::{BTreeMap, VecDeque};
use std::time::Duration;

use fictionet::stdlib::layer::{Harness, ScopeSource};
use fictionet::stdlib::services::stack::Polling;
use fictionet::stdlib::web::httpd::{
    Body, Exchange, Handler, Http2Server, Limits, Reply, Responder, text,
};

use crate::hpack::rfc as hpack;
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{self, Spec, Why};

/// The connection preface (3.4).
const PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";
/// The largest window (6.9.1).
const MAX_WINDOW: i64 = (1 << 31) - 1;
/// The default window, frame size and header table (6.5.2).
const DEFAULT_WINDOW: i64 = 65_535;
const DEFAULT_FRAME: usize = 16_384;
const DEFAULT_TABLE: usize = 4_096;

/// Frame types (6) and the extension point (5.5).
mod ty {
    pub const DATA: u8 = 0;
    pub const HEADERS: u8 = 1;
    pub const PRIORITY: u8 = 2;
    pub const RST_STREAM: u8 = 3;
    pub const SETTINGS: u8 = 4;
    pub const PUSH_PROMISE: u8 = 5;
    pub const PING: u8 = 6;
    pub const GOAWAY: u8 = 7;
    pub const WINDOW_UPDATE: u8 = 8;
    pub const CONTINUATION: u8 = 9;
}

/// Flags (6).
mod flag {
    pub const END_STREAM: u8 = 0x1;
    pub const ACK: u8 = 0x1;
    pub const END_HEADERS: u8 = 0x4;
    pub const PADDED: u8 = 0x8;
    pub const PRIORITY: u8 = 0x20;
}

/// Error codes (7), as bits of a set.
mod code {
    pub const NO_ERROR: u32 = 0;
    pub const PROTOCOL: u32 = 1;
    pub const FLOW_CONTROL: u32 = 3;
    pub const SETTINGS_TIMEOUT: u32 = 4;
    pub const STREAM_CLOSED: u32 = 5;
    pub const FRAME_SIZE: u32 = 6;
    pub const REFUSED_STREAM: u32 = 7;
    pub const CANCEL: u32 = 8;
    pub const COMPRESSION: u32 = 9;
    pub const ENHANCE_YOUR_CALM: u32 = 11;
}

/// A set of error codes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Codes(u32);

impl Codes {
    fn of(codes: &[u32]) -> Codes {
        Codes(codes.iter().fold(0, |s, c| s | (1 << c)))
    }
    fn has(self, c: u32) -> bool {
        c < 32 && self.0 & (1 << c) != 0
    }
    fn with(self, other: Codes) -> Codes {
        Codes(self.0 | other.0)
    }
}

/// A frame as RFC 9113 section 4.1 lays it out.
fn frame(ty: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let len = payload.len();
    let mut out = vec![(len >> 16) as u8, (len >> 8) as u8, len as u8, ty, flags];
    out.extend_from_slice(&(stream & 0x7fff_ffff).to_be_bytes());
    out.extend_from_slice(payload);
    out
}

// ---------------------------------------------------------------------------
// The handler: echoes what reached it.

/// Answers every request 200 with what it received: the method and target,
/// each field, then the body. The client's reference writes the same text
/// from what it sent.
struct Echo;

impl Handler for Echo {
    fn call(&self, request: fictionet::stdlib::web::Request, ex: &mut Exchange<'_>) -> Reply {
        let body = match &request.body {
            Body::Full(chunk) => chunk.to_vec(),
            _ => b"<a body that is not whole>".to_vec(),
        };
        let fields: Vec<(&[u8], &[u8])> = request.head.fields().collect();
        let text_body = echo(
            request.head.method().as_bytes(),
            request.head.target().as_bytes(),
            &fields,
            &body,
        );
        let text_body = String::from_utf8_lossy(&text_body).into_owned();
        Reply::Now(text(ex.responses(), http::StatusCode::OK, &text_body))
    }
}

/// The echo of a request, as bytes: escaped so that any byte survives the
/// handler's text body.
fn echo(method: &[u8], target: &[u8], fields: &[(&[u8], &[u8])], body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let put = |bytes: &[u8], out: &mut Vec<u8>| {
        for &b in bytes {
            if b.is_ascii_graphic() || b == b' ' {
                out.push(b);
            } else {
                out.extend_from_slice(format!("\\x{b:02x}").as_bytes());
            }
        }
    };
    put(method, &mut out);
    out.push(b' ');
    put(target, &mut out);
    out.push(b'\n');
    for (n, v) in fields {
        put(n, &mut out);
        out.extend_from_slice(b": ");
        put(v, &mut out);
        out.push(b'\n');
    }
    out.push(b'\n');
    put(body, &mut out);
    out
}

/// The server's limits here: few streams at once, short deadlines, so that
/// the input reaches them.
fn limits() -> Limits {
    Limits {
        streams: 3,
        body_timeout: Duration::from_secs(2),
        header_timeout: Duration::from_secs(4),
        write_timeout: Duration::from_secs(6),
        ..Limits::default()
    }
}

// ---------------------------------------------------------------------------
// What the client sends.

/// A field representation the client's encoder writes (RFC 7541 section 6).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rep {
    /// An indexed field (6.1).
    Indexed(u64),
    /// A literal (6.2): its name by index or its own, its value, whether it
    /// is added to the table, never indexed, and Huffman coded.
    Literal {
        name: Option<u64>,
        own: Vec<u8>,
        value: Vec<u8>,
        incremental: bool,
        never: bool,
        huffman: bool,
    },
    /// A dynamic table size update (6.3).
    Update(u64),
    /// Bytes that are no representation, for a block that must not decode.
    Garbage(Vec<u8>),
}

impl Rep {
    fn lit(name: &[u8], value: &[u8]) -> Rep {
        Rep::Literal {
            name: None,
            own: name.to_vec(),
            value: value.to_vec(),
            incremental: false,
            never: false,
            huffman: false,
        }
    }
}

/// A field block written by RFC 7541's rules.
fn encode_block(reps: &[Rep]) -> Vec<u8> {
    let mut out = Vec::new();
    let string = |s: &[u8], huffman: bool, out: &mut Vec<u8>| {
        if huffman {
            let coded = hpack::huffman_encode(s);
            out.extend(hpack::encode_int(7, 0x80, coded.len() as u64));
            out.extend(coded);
        } else {
            out.extend(hpack::encode_int(7, 0, s.len() as u64));
            out.extend_from_slice(s);
        }
    };
    for rep in reps {
        match rep {
            Rep::Indexed(i) => out.extend(hpack::encode_int(7, 0x80, *i)),
            Rep::Literal {
                name,
                own,
                value,
                incremental,
                never,
                huffman,
            } => {
                let (prefix, flags) = match (incremental, never) {
                    (true, _) => (6, 0x40),
                    (false, true) => (4, 0x10),
                    (false, false) => (4, 0),
                };
                out.extend(hpack::encode_int(prefix, flags, name.unwrap_or(0)));
                if name.is_none() {
                    string(own, *huffman, &mut out);
                }
                string(value, *huffman, &mut out);
            }
            Rep::Update(n) => out.extend(hpack::encode_int(5, 0x20, *n)),
            Rep::Garbage(bytes) => out.extend_from_slice(bytes),
        }
    }
    out
}

/// One thing the client does.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// The connection preface (3.4).
    Preface,
    /// A frame: type, flags, stream, payload, written as section 4.1 lays
    /// it out, with any length the payload has.
    Frame {
        ty: u8,
        flags: u8,
        stream: u32,
        payload: Vec<u8>,
    },
    /// A field block in a HEADERS frame and the CONTINUATIONs after it:
    /// the representations, the stream, END_STREAM, and how many bytes go
    /// in each frame (the rest in the last).
    Headers {
        stream: u32,
        end_stream: bool,
        reps: Vec<Rep>,
        split: Vec<u8>,
        padding: Option<u8>,
        priority: Option<u32>,
    },
    /// Any bytes.
    Raw(Vec<u8>),
    /// The clock moves on by this many milliseconds.
    Wait(u32),
    /// The server begins its graceful shutdown.
    Shutdown,
    /// The client sends nothing more.
    End,
}

// ---------------------------------------------------------------------------
// The reference: the client's view of the connection, from RFC 9113.

/// A stream's state as the server holds it (5.1), from the frames each
/// side sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum St {
    Open,
    /// The client sent END_STREAM.
    HalfClosedRemote,
    /// The server sent END_STREAM.
    HalfClosedLocal,
    /// Closed: by the server's RST_STREAM, so that it must ignore what
    /// comes after (5.1, "closed"); or otherwise.
    Closed {
        server_reset: bool,
    },
}

/// A request as the client sent it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Request {
    /// The decoded fields of its head, if it decoded.
    head: Vec<(Vec<u8>, Vec<u8>)>,
    body: Vec<u8>,
    content_length: Option<u64>,
    /// The client ended it.
    ended: bool,
    /// It breaks a rule of section 8.
    malformed: bool,
    /// It breaks a rule the RFC says SHOULD make it malformed (8.2.1).
    doubtful: bool,
    /// When it opened, in milliseconds.
    opened: u64,
    /// The server's response: status, decoded fields, body, and whether it
    /// ended.
    status: Option<Vec<u8>>,
    response_body: Vec<u8>,
    response_ended: bool,
    /// The response block the server is in the middle of.
    reset: bool,
}

/// A stream: its state, both windows, and the exchange.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Stream {
    st: St,
    /// What the client may still send (the server's receive window).
    recv: i64,
    /// What the server may still send (the client's receive window).
    send: i64,
    request: Request,
}

/// What the RFC requires of the server after the bytes the client sent in
/// one step.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Need {
    /// A connection error with one of these codes: GOAWAY, then the end.
    Conn(Codes),
    /// A stream error with one of these codes, or a connection error.
    Stream(u32, Codes),
    /// One SETTINGS ACK.
    SettingsAck,
    /// A PING ACK with these bytes.
    PingAck([u8; 8]),
}

/// The block the client is in the middle of sending (4.3).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct OpenBlock {
    stream: u32,
    end_stream: bool,
    bytes: Vec<u8>,
    /// The HEADERS opened a new stream.
    opens: bool,
    /// The HEADERS was already a connection error with these codes: the
    /// server may find it now or once the block is whole, when a block that
    /// does not decode may be the error it reports.
    doomed: Option<Codes>,
}

/// The server's settings as it announced them (6.5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ServerSettings {
    max_concurrent: Option<u32>,
    max_frame: usize,
    initial_window: i64,
    header_table: usize,
}

/// The client's view of the connection.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Model {
    /// The preface bytes the client sent so far, until all 24.
    preface: usize,
    /// The client sent its first SETTINGS (3.4).
    first_settings: bool,
    /// Client bytes after the preface not yet a whole frame.
    pending: Vec<u8>,
    /// The connection is over: the server failed it or the client broke it.
    dead: bool,
    /// Nothing the server may do is checked from here on: the bytes broke
    /// the connection in a way that leaves the server free (a bad preface
    /// may close it with no GOAWAY).
    client_ended: bool,
    block: Option<OpenBlock>,
    streams: BTreeMap<u32, Stream>,
    /// The highest stream the client opened (5.1.1).
    last_client: u32,
    /// The server's receive window for the connection (client's view).
    recv_conn: i64,
    /// The client's receive window for the connection.
    send_conn: i64,
    /// The client's SETTINGS_INITIAL_WINDOW_SIZE, in force.
    client_initial: i64,
    /// The client's SETTINGS_MAX_FRAME_SIZE.
    client_max_frame: usize,
    /// The client's SETTINGS_ENABLE_PUSH.
    client_push: bool,
    /// Header table sizes the client announced, waiting for the server's
    /// ACK of each SETTINGS (`None` for one without it).
    table_on_ack: VecDeque<Option<usize>>,
    /// The server's settings, once it sent them.
    server: Option<ServerSettings>,
    /// SETTINGS frames the server sent, and the client's ACKs of them.
    server_settings_sent: usize,
    server_settings_acked: usize,
    /// The server's decoder, as the client's encoder keeps it in step.
    server_table: hpack::Decoder,
    /// The client's decoder for the server's blocks.
    client_table: hpack::Decoder,
    /// The server's block in progress (stream, bytes, END_STREAM).
    server_block: Option<(u32, Vec<u8>, bool)>,
    /// The server sent a frame.
    server_spoke: bool,
    /// The last stream of the server's GOAWAY, and whether it carried an
    /// error code.
    server_goaway: Option<u32>,
    server_failed: bool,
    /// The client sent GOAWAY.
    client_goaway: bool,
    /// What this step requires, and the error codes it justifies.
    needs: Vec<Need>,
    /// Codes the server may give the connection this step.
    allow_conn: Codes,
    /// Codes the server may give each stream this step.
    allow_stream: BTreeMap<u32, Codes>,
    /// The server's connection error, if it came, was one the client's
    /// bytes called for: what the server owes it ends there.
    excused: bool,
    /// How many RST_STREAMs the client sent.
    client_resets: usize,
    /// The bytes of the PINGs the server sent, oldest first.
    server_pings: Vec<[u8; 8]>,
    /// The clock moved this step.
    waited: bool,
    /// Milliseconds since the start.
    now: u64,
    /// The first property that failed.
    broken: Option<Why>,
}

impl Model {
    fn new() -> Model {
        Model {
            preface: 0,
            first_settings: false,
            pending: Vec::new(),
            dead: false,
            client_ended: false,
            block: None,
            streams: BTreeMap::new(),
            last_client: 0,
            recv_conn: DEFAULT_WINDOW,
            send_conn: DEFAULT_WINDOW,
            client_initial: DEFAULT_WINDOW,
            client_max_frame: DEFAULT_FRAME,
            client_push: true,
            table_on_ack: VecDeque::new(),
            server: None,
            server_settings_sent: 0,
            server_settings_acked: 0,
            server_table: hpack::Decoder::new(DEFAULT_TABLE),
            client_table: hpack::Decoder::new(DEFAULT_TABLE),
            server_block: None,
            server_spoke: false,
            server_goaway: None,
            server_failed: false,
            client_goaway: false,
            needs: Vec::new(),
            allow_conn: Codes::default(),
            allow_stream: BTreeMap::new(),
            excused: false,
            client_resets: 0,
            server_pings: Vec::new(),
            waited: false,
            now: 0,
            broken: None,
        }
    }

    fn fail(&mut self, why: Why) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }

    /// The server's settings in force for what the client sends: what it
    /// announced, once the client acknowledged them (6.5.3); the defaults
    /// before.
    fn server_acked(&self) -> bool {
        self.server_settings_sent > 0 && self.server_settings_acked >= self.server_settings_sent
    }

    fn server_max_frame(&self) -> usize {
        // A server can announce only more than the default (6.5.2), and a
        // larger size holds as soon as it is announced.
        self.server
            .map_or(DEFAULT_FRAME, |s| s.max_frame.max(DEFAULT_FRAME))
    }

    /// A connection error the RFC requires: the model stops reading.
    fn conn_error(&mut self, codes: &[u32]) {
        let codes = Codes::of(codes);
        self.needs.push(Need::Conn(codes));
        self.allow_conn = self.allow_conn.with(codes);
        self.dead = true;
    }

    /// A connection error the RFC allows but does not require.
    fn may_conn_error(&mut self, codes: &[u32]) {
        self.allow_conn = self.allow_conn.with(Codes::of(codes));
    }

    /// A stream error the RFC requires.
    fn stream_error(&mut self, stream: u32, codes: &[u32]) {
        let codes = Codes::of(codes);
        // A stream error is a RST_STREAM (5.4.2), which cannot go on an
        // idle stream (6.4) nor, but for PRIORITY, on a closed one (5.1):
        // there the server may end the connection or let it be.
        if self.state(stream).is_some_and(Model::active) {
            self.needs.push(Need::Stream(stream, codes));
        }
        self.may_stream_error(stream, codes);
    }

    fn may_stream_error(&mut self, stream: u32, codes: Codes) {
        let entry = self.allow_stream.entry(stream).or_default();
        *entry = entry.with(codes);
        // A stream error may become a connection error (5.4.1: an endpoint
        // can end a connection at any time) with the same code.
        self.allow_conn = self.allow_conn.with(codes);
    }

    /// The stream's state, as the server holds it; `None` for idle.
    fn state(&self, stream: u32) -> Option<St> {
        if let Some(s) = self.streams.get(&stream) {
            return Some(s.st);
        }
        // 5.1.1: a client stream below the highest it opened was skipped
        // and is closed.
        (stream % 2 == 1 && stream <= self.last_client).then_some(St::Closed {
            server_reset: false,
        })
    }

    /// Whether a stream counts toward the concurrency limit (5.1.2).
    fn active(st: St) -> bool {
        matches!(st, St::Open | St::HalfClosedRemote | St::HalfClosedLocal)
    }

    fn active_streams(&self) -> usize {
        self.streams
            .values()
            .filter(|s| Model::active(s.st))
            .count()
    }

    // -----------------------------------------------------------------
    // The client's bytes, read as the server must read them.

    /// The client sends `bytes`: what the RFC requires of the server.
    fn client_bytes(&mut self, mut bytes: &[u8]) {
        if self.dead || self.client_ended {
            return;
        }
        while self.preface < PREFACE.len() {
            let Some((&b, rest)) = bytes.split_first() else {
                return;
            };
            if b != PREFACE[self.preface] {
                // 3.4: an invalid preface is a connection error of type
                // PROTOCOL_ERROR, and its GOAWAY may be left out.
                self.conn_error(&[code::PROTOCOL]);
                return;
            }
            self.preface += 1;
            bytes = rest;
        }
        self.pending.extend_from_slice(bytes);
        while !self.dead && self.pending.len() >= 9 {
            let len = (usize::from(self.pending[0]) << 16)
                | (usize::from(self.pending[1]) << 8)
                | usize::from(self.pending[2]);
            // 4.2: a frame past SETTINGS_MAX_FRAME_SIZE is a FRAME_SIZE_ERROR;
            // the size is known from the header.
            if len > self.server_max_frame() {
                let ty = self.pending[3];
                let stream = u32::from_be_bytes([
                    self.pending[5],
                    self.pending[6],
                    self.pending[7],
                    self.pending[8],
                ]) & 0x7fff_ffff;
                let whole_connection = matches!(
                    ty,
                    ty::HEADERS | ty::PUSH_PROMISE | ty::CONTINUATION | ty::SETTINGS
                ) || stream == 0
                    || self.block.is_some();
                if !self.first_settings || self.block.is_some() {
                    self.conn_error(&[code::FRAME_SIZE, code::PROTOCOL]);
                } else if whole_connection || ty > ty::CONTINUATION {
                    self.conn_error(&[code::FRAME_SIZE]);
                } else {
                    // Any other frame may be a stream error, or a
                    // connection error.
                    self.stream_error(stream, &[code::FRAME_SIZE]);
                    self.may_conn_error(&[code::FRAME_SIZE]);
                    self.dead = true;
                    self.client_ended = true;
                }
                return;
            }
            if self.pending.len() < 9 + len {
                return;
            }
            let whole: Vec<u8> = self.pending.drain(..9 + len).collect();
            let stream = u32::from_be_bytes([whole[5], whole[6], whole[7], whole[8]]) & 0x7fff_ffff;
            self.client_frame(whole[3], whole[4], stream, &whole[9..]);
        }
    }

    /// One whole client frame (sections 5 and 6).
    fn client_frame(&mut self, t: u8, flags: u8, stream: u32, payload: &[u8]) {
        // A frame may break several rules at once; the server may report
        // any of them. The rules of its own layout first, then its place.
        let mut faults = self.layout_faults(t, flags, stream, payload);
        // 3.4: the first frame after the preface must be SETTINGS.
        let first = !self.first_settings && (t != ty::SETTINGS || flags & flag::ACK != 0);
        // 6.2, 6.10: inside a field block only its CONTINUATIONs; a
        // CONTINUATION only inside one.
        let interleaved = match &self.block {
            Some(block) => t != ty::CONTINUATION || stream != block.stream,
            None => t == ty::CONTINUATION,
        };
        if first || interleaved {
            faults = faults.with(Codes::of(&[code::PROTOCOL]));
        }
        if faults != Codes::default()
            && let Some(doomed) = self.block.as_ref().and_then(|b| b.doomed)
        {
            faults = faults.with(doomed);
        }
        if faults != Codes::default() {
            self.needs.push(Need::Conn(faults));
            self.allow_conn = self.allow_conn.with(faults);
            self.dead = true;
            return;
        }
        self.first_settings = true;
        match t {
            ty::DATA => self.client_data(flags, stream, payload),
            ty::HEADERS => self.client_headers(flags, stream, payload),
            ty::PRIORITY => {
                // 6.3: stream 0 is a PROTOCOL_ERROR; a length other than 5 a
                // stream error FRAME_SIZE_ERROR; a stream that depends on
                // itself a stream error PROTOCOL_ERROR (5.3.1).
                if stream == 0 {
                    self.conn_error(&[code::PROTOCOL]);
                } else if payload.len() != 5 {
                    self.stream_error(stream, &[code::FRAME_SIZE]);
                } else if u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]])
                    & 0x7fff_ffff
                    == stream
                {
                    self.stream_error(stream, &[code::PROTOCOL]);
                }
            }
            ty::RST_STREAM => self.client_reset(stream, payload),
            ty::SETTINGS => self.client_settings(flags, stream, payload),
            ty::PUSH_PROMISE => {
                // 8.4: a server treats a PUSH_PROMISE as a connection error
                // of type PROTOCOL_ERROR.
                self.conn_error(&[code::PROTOCOL]);
            }
            ty::PING => {
                // 6.7: stream 0, eight bytes, and an ACK for each.
                if stream != 0 {
                    self.conn_error(&[code::PROTOCOL]);
                } else if payload.len() != 8 {
                    self.conn_error(&[code::FRAME_SIZE]);
                } else if flags & flag::ACK == 0 {
                    let mut data = [0; 8];
                    data.copy_from_slice(payload);
                    self.needs.push(Need::PingAck(data));
                }
            }
            ty::GOAWAY => {
                // 6.8: stream 0 only.
                if stream != 0 {
                    self.conn_error(&[code::PROTOCOL]);
                } else if payload.len() < 8 {
                    self.conn_error(&[code::FRAME_SIZE]);
                } else {
                    self.client_goaway = true;
                }
            }
            ty::WINDOW_UPDATE => self.client_window_update(stream, payload),
            ty::CONTINUATION => self.client_continuation(flags, stream, payload),
            // 5.5: a frame of an unknown type is ignored.
            _ => {}
        }
    }

    /// The connection errors in a frame's own layout, by its type (section
    /// 6), with PROTOCOL_ERROR for a frame that also names an idle stream
    /// its type may not (5.1, idle).
    fn layout_faults(&self, t: u8, flags: u8, stream: u32, payload: &[u8]) -> Codes {
        let mut f = Vec::new();
        let padded = |payload: &[u8]| Model::unpad(flags, payload).is_none();
        // 4.2: a frame too small for its mandatory fields (a Pad Length, a
        // priority, a promised stream) is a FRAME_SIZE_ERROR.
        if matches!(t, ty::DATA | ty::HEADERS | ty::PUSH_PROMISE)
            && flags & flag::PADDED != 0
            && payload.is_empty()
        {
            f.push(code::FRAME_SIZE);
        }
        if t == ty::PUSH_PROMISE && Model::unpad(flags, payload).is_none_or(|rest| rest.len() < 4) {
            f.push(code::FRAME_SIZE);
        }
        match t {
            ty::DATA => {
                if stream == 0 || padded(payload) {
                    f.push(code::PROTOCOL);
                }
            }
            ty::HEADERS => {
                if stream == 0 || padded(payload) {
                    f.push(code::PROTOCOL);
                }
                let room = Model::unpad(flags, payload).map_or(0, <[u8]>::len);
                if flags & flag::PRIORITY != 0 && room < 5 {
                    f.extend([code::PROTOCOL, code::FRAME_SIZE]);
                }
            }
            ty::PRIORITY if stream == 0 => f.push(code::PROTOCOL),
            ty::RST_STREAM => {
                if stream == 0 {
                    f.push(code::PROTOCOL);
                }
                if payload.len() != 4 {
                    f.push(code::FRAME_SIZE);
                }
            }
            ty::SETTINGS => {
                if stream != 0 {
                    f.push(code::PROTOCOL);
                }
                if (flags & flag::ACK != 0 && !payload.is_empty())
                    || !payload.len().is_multiple_of(6)
                {
                    f.push(code::FRAME_SIZE);
                }
            }
            ty::PUSH_PROMISE => f.push(code::PROTOCOL),
            ty::PING => {
                if stream != 0 {
                    f.push(code::PROTOCOL);
                }
                if payload.len() != 8 {
                    f.push(code::FRAME_SIZE);
                }
            }
            ty::GOAWAY => {
                if stream != 0 {
                    f.push(code::PROTOCOL);
                }
                if payload.len() < 8 {
                    f.push(code::FRAME_SIZE);
                }
            }
            ty::WINDOW_UPDATE => {
                if payload.len() != 4 {
                    f.push(code::FRAME_SIZE);
                } else if stream == 0
                    && u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]])
                        & 0x7fff_ffff
                        == 0
                {
                    f.push(code::PROTOCOL);
                }
            }
            ty::CONTINUATION if stream == 0 => f.push(code::PROTOCOL),
            _ => {}
        }
        let idle = stream != 0 && self.state(stream).is_none();
        if !f.is_empty() && idle && matches!(t, ty::DATA | ty::RST_STREAM | ty::WINDOW_UPDATE) {
            f.push(code::PROTOCOL);
        }
        Codes::of(&f)
    }

    /// The payload without its padding (6.1, 6.2), or `None` for padding
    /// that is the whole payload or more: a PROTOCOL_ERROR.
    fn unpad(flags: u8, payload: &[u8]) -> Option<&[u8]> {
        if flags & flag::PADDED == 0 {
            return Some(payload);
        }
        let (&pad, rest) = payload.split_first()?;
        let pad = usize::from(pad);
        (pad < payload.len()).then(|| &rest[..rest.len() - pad])
    }

    fn client_data(&mut self, flags: u8, stream: u32, payload: &[u8]) {
        // 6.1: stream 0 and padding past the payload are connection errors.
        if stream == 0 {
            return self.conn_error(&[code::PROTOCOL]);
        }
        let Some(data) = Model::unpad(flags, payload) else {
            return self.conn_error(&[code::PROTOCOL]);
        };
        let data = data.to_vec();
        let state = self.state(stream);
        let Some(st) = state else {
            // 5.1, idle: anything but HEADERS or PRIORITY is a connection
            // error of type PROTOCOL_ERROR.
            return self.conn_error(&[code::PROTOCOL]);
        };
        // 6.9: the whole payload counts against the connection's window,
        // even in a frame in error. Past it, the server may refuse
        // (FLOW_CONTROL_ERROR); it need not.
        let n = payload.len() as i64;
        self.recv_conn -= n;
        if self.recv_conn < 0 {
            self.may_conn_error(&[code::FLOW_CONTROL]);
        }
        match st {
            St::Open | St::HalfClosedLocal => {}
            St::HalfClosedRemote => {
                // 5.1 and 6.1: a STREAM_CLOSED stream error.
                return self.stream_error(stream, &[code::STREAM_CLOSED]);
            }
            St::Closed { server_reset } => {
                // 5.1, closed: after its own RST_STREAM the server ignores
                // what comes; otherwise DATA is a stream error
                // STREAM_CLOSED (6.1), which it may make a connection
                // error (5.1).
                if server_reset {
                    self.may_stream_error(stream, Codes::of(&[code::STREAM_CLOSED]));
                    self.may_conn_error(&[code::STREAM_CLOSED, code::PROTOCOL]);
                } else {
                    self.stream_error(stream, &[code::STREAM_CLOSED]);
                    self.may_conn_error(&[code::STREAM_CLOSED, code::PROTOCOL]);
                }
                return;
            }
        }
        let s = self.streams.get_mut(&stream).expect("an open stream");
        s.recv -= n;
        if s.recv < 0 {
            let codes = Codes::of(&[code::FLOW_CONTROL]);
            self.may_stream_error(stream, codes);
            return;
        }
        let s = self.streams.get_mut(&stream).expect("an open stream");
        s.request.body.extend_from_slice(&data);
        let end = flags & flag::END_STREAM != 0;
        // 8.1.1: a body longer than its content-length, or shorter at its
        // end, is malformed.
        let over = s.request.content_length.is_some_and(|cl| {
            s.request.body.len() as u64 > cl || (end && s.request.body.len() as u64 != cl)
        });
        if end {
            self.client_end(stream);
        }
        if over && !self.streams[&stream].request.malformed {
            self.streams
                .get_mut(&stream)
                .expect("a stream")
                .request
                .malformed = true;
            self.stream_error(stream, &[code::PROTOCOL]);
        }
    }

    /// The client ended its side of `stream` (5.1).
    fn client_end(&mut self, stream: u32) {
        let s = self.streams.get_mut(&stream).expect("a stream");
        s.request.ended = true;
        s.st = match s.st {
            St::Open => St::HalfClosedRemote,
            St::HalfClosedLocal => St::Closed {
                server_reset: false,
            },
            other => other,
        };
    }

    fn client_headers(&mut self, flags: u8, stream: u32, payload: &[u8]) {
        // 6.2: stream 0, and padding past the payload, are PROTOCOL_ERROR.
        if stream == 0 {
            return self.conn_error(&[code::PROTOCOL]);
        }
        let Some(mut fragment) = Model::unpad(flags, payload) else {
            return self.conn_error(&[code::PROTOCOL]);
        };
        let mut self_dependent = false;
        if flags & flag::PRIORITY != 0 {
            if fragment.len() < 5 {
                return self.conn_error(&[code::FRAME_SIZE, code::PROTOCOL]);
            }
            self_dependent =
                u32::from_be_bytes([fragment[0], fragment[1], fragment[2], fragment[3]])
                    & 0x7fff_ffff
                    == stream;
            fragment = &fragment[5..];
        }
        let end_stream = flags & flag::END_STREAM != 0;
        let opens = match self.state(stream) {
            None => {
                // 5.1.1: a server-initiated (even) stream cannot be opened by
                // the client.
                if stream.is_multiple_of(2) {
                    self.block = Some(OpenBlock {
                        stream,
                        end_stream,
                        bytes: fragment.to_vec(),
                        opens: false,
                        doomed: Some(Codes::of(&[code::PROTOCOL])),
                    });
                    if flags & flag::END_HEADERS != 0 {
                        self.block_done();
                    }
                    return;
                }
                true
            }
            Some(_) => false,
        };
        self.block = Some(OpenBlock {
            stream,
            end_stream,
            bytes: fragment.to_vec(),
            opens,
            doomed: None,
        });
        if opens {
            self.last_client = stream;
            let initial = self.server.map_or(DEFAULT_WINDOW, |s| s.initial_window);
            self.streams.insert(
                stream,
                Stream {
                    st: St::Open,
                    recv: initial,
                    send: self.client_initial,
                    request: Request {
                        opened: self.now,
                        ..Request::default()
                    },
                },
            );
            // 6.8: past the server's GOAWAY, it may refuse or ignore the
            // stream (8.7: REFUSED_STREAM for one it did not process).
            if self.server_goaway.is_some_and(|last| stream > last) {
                self.may_stream_error(stream, Codes::of(&[code::REFUSED_STREAM]));
            }
            // 5.1.2: past the concurrency limit, once announced and
            // acknowledged, PROTOCOL_ERROR or REFUSED_STREAM is required;
            // before the client acknowledged it, either is allowed.
            let limit = self.server.and_then(|s| s.max_concurrent);
            let over = limit.is_some_and(|l| self.active_streams() > l as usize);
            if over {
                if self.server_acked() {
                    self.stream_error(stream, &[code::PROTOCOL, code::REFUSED_STREAM]);
                } else {
                    self.may_stream_error(
                        stream,
                        Codes::of(&[code::PROTOCOL, code::REFUSED_STREAM]),
                    );
                }
            }
        }
        if self_dependent {
            self.stream_error(stream, &[code::PROTOCOL]);
        }
        if flags & flag::END_HEADERS != 0 {
            self.block_done();
        }
    }

    fn client_continuation(&mut self, flags: u8, stream: u32, payload: &[u8]) {
        // 6.10: a CONTINUATION follows HEADERS or CONTINUATION without
        // END_HEADERS on the same stream; any other is a PROTOCOL_ERROR.
        if stream == 0 || self.block.is_none() {
            return self.conn_error(&[code::PROTOCOL]);
        }
        let block = self.block.as_mut().expect("an open block");
        block.bytes.extend_from_slice(payload);
        if flags & flag::END_HEADERS != 0 {
            self.block_done();
        }
    }

    /// A whole field block from the client: decoded as the server's table
    /// must decode it (RFC 7541), then the stream's rules.
    fn block_done(&mut self) {
        let block = self.block.take().expect("an open block");
        // 4.3: a field block that does not decode is a connection error of
        // type COMPRESSION_ERROR, whatever its stream.
        let decoded = self.server_table.block(&block.bytes);
        if let Some(doomed) = block.doomed {
            let mut codes = doomed;
            if decoded.is_none() {
                codes = codes.with(Codes::of(&[code::COMPRESSION]));
            }
            self.needs.push(Need::Conn(codes));
            self.allow_conn = self.allow_conn.with(codes);
            self.dead = true;
            return;
        }
        let Some(fields) = decoded else {
            return self.conn_error(&[code::COMPRESSION]);
        };
        let stream = block.stream;
        let st = self.state(stream).expect("a stream with a block");
        let fields: Vec<(Vec<u8>, Vec<u8>)> = fields.into_iter().map(|(n, v, _)| (n, v)).collect();
        match st {
            St::Open | St::HalfClosedLocal if block.opens => {
                let s = self.streams.get_mut(&stream).expect("a stream");
                s.request.head = fields;
                let form = request_form(&s.request.head);
                if form == Form::Bad {
                    s.request.malformed = true;
                    self.stream_error(stream, &[code::PROTOCOL]);
                } else {
                    if form == Form::Doubtful {
                        s.request.doubtful = true;
                        self.may_stream_error(stream, Codes::of(&[code::PROTOCOL]));
                    }
                    let s = self.streams.get_mut(&stream).expect("a stream");
                    s.request.content_length = content_length(&s.request.head);
                }
                if block.end_stream {
                    let cl = self.streams[&stream].request.content_length;
                    self.client_end(stream);
                    if cl.is_some_and(|cl| cl != 0) && !self.streams[&stream].request.malformed {
                        self.streams
                            .get_mut(&stream)
                            .expect("a stream")
                            .request
                            .malformed = true;
                        self.stream_error(stream, &[code::PROTOCOL]);
                    }
                }
            }
            St::Open | St::HalfClosedLocal => {
                // Trailers (8.1): END_STREAM and no pseudo-header fields, or
                // the request is malformed.
                let ok = block.end_stream && fields.iter().all(|(n, _)| !n.starts_with(b":"));
                let cl = self.streams[&stream].request.content_length;
                let body = self.streams[&stream].request.body.len() as u64;
                if block.end_stream {
                    self.client_end(stream);
                }
                if (!ok || cl.is_some_and(|cl| cl != body))
                    && !self.streams[&stream].request.malformed
                {
                    self.streams
                        .get_mut(&stream)
                        .expect("a stream")
                        .request
                        .malformed = true;
                    self.stream_error(stream, &[code::PROTOCOL]);
                }
            }
            St::HalfClosedRemote => self.stream_error(stream, &[code::STREAM_CLOSED]),
            St::Closed { server_reset } => {
                // 5.1, closed: a HEADERS on a closed stream may be a
                // connection error of type STREAM_CLOSED; after its own
                // RST_STREAM the server must process it minimally (its
                // HPACK, done above) and discard it.
                if !server_reset {
                    self.may_stream_error(stream, Codes::of(&[code::STREAM_CLOSED]));
                }
                self.may_conn_error(&[code::STREAM_CLOSED, code::PROTOCOL]);
            }
        }
    }

    fn client_reset(&mut self, stream: u32, payload: &[u8]) {
        self.client_resets += 1;
        // 6.4: stream 0 and an idle stream are PROTOCOL_ERROR, a length
        // other than 4 a FRAME_SIZE_ERROR.
        if stream == 0 {
            return self.conn_error(&[code::PROTOCOL]);
        }
        if payload.len() != 4 {
            return self.conn_error(&[code::FRAME_SIZE]);
        }
        if self.state(stream).is_none() {
            return self.conn_error(&[code::PROTOCOL]);
        }
        if let Some(s) = self.streams.get_mut(&stream) {
            if !matches!(s.st, St::Closed { .. }) {
                s.request.reset = true;
            }
            if !matches!(s.st, St::Closed { server_reset: true }) {
                s.st = St::Closed {
                    server_reset: false,
                };
            }
        }
    }

    fn client_settings(&mut self, flags: u8, stream: u32, payload: &[u8]) {
        // 6.5: stream 0; an ACK is empty; a length that is a multiple of 6.
        if stream != 0 {
            return self.conn_error(&[code::PROTOCOL]);
        }
        if flags & flag::ACK != 0 {
            if !payload.is_empty() {
                return self.conn_error(&[code::FRAME_SIZE]);
            }
            // `Settings.tla`, `UnexpectedAckFails`: an ACK when none is
            // awaited fails the connection. RFC 9113 names no rule; section
            // 5.1's closing rule says it SHOULD be a PROTOCOL_ERROR.
            if self.server_settings_acked >= self.server_settings_sent {
                self.may_conn_error(&[code::PROTOCOL]);
                self.dead = true;
                self.client_ended = true;
                return;
            }
            self.server_settings_acked += 1;
            return;
        }
        if !payload.len().is_multiple_of(6) {
            return self.conn_error(&[code::FRAME_SIZE]);
        }
        let mut table = None;
        let mut initial = self.client_initial;
        let mut max_frame = self.client_max_frame;
        let mut push = self.client_push;
        for entry in payload.chunks(6) {
            let id = u16::from_be_bytes([entry[0], entry[1]]);
            let value = u32::from_be_bytes([entry[2], entry[3], entry[4], entry[5]]);
            match id {
                0x1 => table = Some(value as usize),
                // 6.5.2: ENABLE_PUSH other than 0 or 1 is a PROTOCOL_ERROR.
                0x2 if value > 1 => return self.conn_error(&[code::PROTOCOL]),
                0x2 => push = value == 1,
                // INITIAL_WINDOW_SIZE above 2^31 - 1 is a FLOW_CONTROL_ERROR.
                0x4 if i64::from(value) > MAX_WINDOW => {
                    return self.conn_error(&[code::FLOW_CONTROL]);
                }
                0x4 => initial = i64::from(value),
                // MAX_FRAME_SIZE outside 2^14 to 2^24 - 1 is a PROTOCOL_ERROR.
                0x5 if !(16_384..=16_777_215).contains(&value) => {
                    return self.conn_error(&[code::PROTOCOL]);
                }
                0x5 => max_frame = value as usize,
                _ => {}
            }
        }
        // 6.9.2: a new initial window moves every stream's window by the
        // difference; one past 2^31 - 1 is a FLOW_CONTROL_ERROR.
        let delta = initial - self.client_initial;
        if self
            .streams
            .values()
            .any(|s| !matches!(s.st, St::Closed { .. }) && s.send + delta > MAX_WINDOW)
        {
            return self.conn_error(&[code::FLOW_CONTROL]);
        }
        for s in self.streams.values_mut() {
            s.send += delta;
        }
        self.client_initial = initial;
        self.client_max_frame = max_frame;
        self.client_push = push;
        self.table_on_ack.push_back(table);
        // 6.5.3: once applied, an ACK.
        self.needs.push(Need::SettingsAck);
    }

    fn client_window_update(&mut self, stream: u32, payload: &[u8]) {
        // 6.9: a length other than 4 is a FRAME_SIZE_ERROR; an increment of
        // 0 a PROTOCOL_ERROR, of the connection on stream 0.
        if payload.len() != 4 {
            return self.conn_error(&[code::FRAME_SIZE]);
        }
        let increment = i64::from(
            u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]) & 0x7fff_ffff,
        );
        if stream == 0 {
            if increment == 0 {
                return self.conn_error(&[code::PROTOCOL]);
            }
            // 6.9.1: past 2^31 - 1, a FLOW_CONTROL_ERROR of the connection.
            if self.send_conn + increment > MAX_WINDOW {
                return self.conn_error(&[code::FLOW_CONTROL]);
            }
            self.send_conn += increment;
            return;
        }
        let Some(st) = self.state(stream) else {
            // 5.1, idle.
            return self.conn_error(&[code::PROTOCOL]);
        };
        if matches!(st, St::Closed { .. }) {
            // 6.9: a WINDOW_UPDATE on a closed stream is no error.
            return;
        }
        if increment == 0 {
            return self.stream_error(stream, &[code::PROTOCOL]);
        }
        let s = self.streams.get_mut(&stream).expect("a stream");
        if s.send + increment > MAX_WINDOW {
            return self.stream_error(stream, &[code::FLOW_CONTROL]);
        }
        s.send += increment;
    }

    // -----------------------------------------------------------------
    // The server's bytes, read as the client reads them.

    /// The server wrote `bytes`: each frame held to the rules for its
    /// sender, and a broken rule reported by its kind.
    fn server_bytes(&mut self, mut bytes: &[u8], seen: &mut Seen) {
        while !bytes.is_empty() && self.broken.is_none() {
            let (len, rest) = match self.server_framing(bytes) {
                Ok(at) => at,
                Err(why) => {
                    // mutant: src/stdlib/protocols/http2.rs:FrameHeader::to_array `let [_, length @ ..] = (self.length as u32).to_be_bytes();` -> `let [_, length @ ..] = (self.length as u32 + 1).to_be_bytes();`
                    // input: seed-1
                    return self.fail(why!("4, 6: the server's frame breaks its layout: {why}"));
                }
            };
            let t = bytes[3];
            let flags = bytes[4];
            let stream = u32::from_be_bytes([bytes[5], bytes[6], bytes[7], bytes[8]]) & 0x7fff_ffff;
            let payload = bytes[9..9 + len].to_vec();
            bytes = rest;
            match self.server_frame(t, flags, stream, &payload, seen) {
                Ok(()) => {}
                Err((Rule::Layout, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_control `self.control(env, 6, 1, &ping.opaque);` -> `self.control(env, 6, 1, &ping.opaque[..4]);`
                    // input: seed-1
                    self.fail(why!(
                        "6: the server's frame breaks its type's layout: {why}"
                    ));
                }
                Err((Rule::State, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_block `if draining || full {` -> `if full {`
                    // input: seed-5
                    self.fail(why!(
                        "5.1: the server's frame is not one its stream's state allows: {why}"
                    ));
                }
                Err((Rule::Flow, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:sendable `.min(stream.max(0) as usize)` -> `.min(usize::MAX)`
                    // input: seed-3
                    // mutant: src/stdlib/web/httpd/http2.rs:credit_back `let back = room - i64::from(window);` -> `let back = room + 1 - i64::from(window);`
                    // input: seed-2
                    self.fail(why!(
                        "5.2, 6.9: the server's frame breaks flow control: {why}"
                    ));
                }
                Err((Rule::Settings, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::end `self.control(env, 4, 1, &[]);` -> `{ self.control(env, 4, 1, &[]); self.control(env, 4, 1, &[]); }`
                    // input: seed-1
                    self.fail(why!("6.5: the server's SETTINGS break RFC 9113: {why}"));
                }
                Err((Rule::Goaway, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::goaway `let last = kept;` -> `let last = kept + 2;`
                    // input: seed-5
                    self.fail(why!("6.8: the server's GOAWAY breaks RFC 9113: {why}"));
                }
                Err((Rule::Hpack, why)) => {
                    // mutant: src/stdlib/protocols/hpack.rs:Encoder::write_block `put_integer(out, 5, 0x20, min as u64)?;` -> `put_integer(out, 5, 0x20, min as u64 + 5000)?;`
                    // input: seed-1
                    self.fail(why!(
                        "RFC 7541: the server's field block does not decode: {why}"
                    ));
                }
                Err((Rule::Head, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:HeadIter::next `return Some(hpack::FieldRef::new(b":status", status.as_bytes()));` -> `return Some(hpack::FieldRef::new(b":stat", status.as_bytes()));`
                    // input: seed-1
                    self.fail(why!(
                        "8.1 to 8.3: the server's response head breaks HTTP/2's rules: {why}"
                    ));
                }
            }
        }
    }

    /// The length of the frame at the start of `bytes` and what follows it,
    /// or why the server's output is not whole frames within the client's
    /// SETTINGS_MAX_FRAME_SIZE (4.1, 4.2), or goes on after the connection
    /// error the server reported (5.4.1).
    fn server_framing<'a>(&self, bytes: &'a [u8]) -> Result<(usize, &'a [u8]), Why> {
        ensure!(
            !self.server_failed,
            "a frame after the GOAWAY that failed the connection"
        );
        ensure!(bytes.len() >= 9, "the output ends inside a frame header");
        let len =
            (usize::from(bytes[0]) << 16) | (usize::from(bytes[1]) << 8) | usize::from(bytes[2]);
        ensure!(
            len <= self.client_max_frame,
            "a frame past the client's SETTINGS_MAX_FRAME_SIZE: {len} bytes, {}",
            self.client_max_frame
        );
        ensure!(bytes.len() >= 9 + len, "the output ends inside a frame");
        Ok((len, &bytes[9 + len..]))
    }

    fn server_frame(
        &mut self,
        t: u8,
        flags: u8,
        stream: u32,
        payload: &[u8],
        seen: &mut Seen,
    ) -> Result<(), (Rule, Why)> {
        let layout = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Rule::Layout, why)) };
        // 3.4: the server's preface is a SETTINGS frame, its first.
        layout(
            self.server_spoke || (t == ty::SETTINGS && flags & flag::ACK == 0),
            why!("3.4: the server's first frame is not SETTINGS, type {t}"),
        )?;
        self.server_spoke = true;
        // 6.2, 6.10: a field block's frames come with nothing between.
        let interleaved = match &self.server_block {
            Some((open, _, _)) => t != ty::CONTINUATION || stream != *open,
            None => t == ty::CONTINUATION,
        };
        layout(
            !interleaved,
            why!("6.10: a frame out of place around a field block, type {t}"),
        )?;
        let on_connection = matches!(t, ty::SETTINGS | ty::PING | ty::GOAWAY);
        let on_stream = matches!(
            t,
            ty::DATA | ty::HEADERS | ty::PRIORITY | ty::RST_STREAM | ty::CONTINUATION
        );
        layout(
            !(on_connection && stream != 0) && !(on_stream && stream == 0),
            why!("6: a frame on a stream its type may not use, type {t} on {stream}"),
        )?;
        match t {
            ty::SETTINGS => self.server_settings(flags, payload, seen),
            ty::PING => {
                layout(payload.len() == 8, why!("6.7: a PING that is not 8 bytes"))?;
                let mut data = [0; 8];
                data.copy_from_slice(payload);
                if flags & flag::ACK != 0 {
                    seen.ping_acks.push(data);
                } else {
                    // 6.7: the client owes it an ACK with these bytes.
                    self.server_pings.push(data);
                }
                Ok(())
            }
            ty::GOAWAY => self.server_goaway_frame(payload, seen),
            ty::WINDOW_UPDATE => self.server_window_update(stream, payload),
            ty::RST_STREAM => {
                layout(
                    payload.len() == 4,
                    why!("6.4: a RST_STREAM that is not 4 bytes"),
                )?;
                let c = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
                // 6.4: no RST_STREAM on an idle stream.
                if self.state(stream).is_none() {
                    return Err((
                        Rule::State,
                        why!("6.4: RST_STREAM on an idle stream, {stream}"),
                    ));
                }
                seen.resets.push((stream, c));
                if let Some(s) = self.streams.get_mut(&stream) {
                    s.st = St::Closed { server_reset: true };
                }
                Ok(())
            }
            // 8.4: this server promises nothing, and a client may disable
            // push.
            ty::PUSH_PROMISE => Err((Rule::State, why!("8.4: the server sent a PUSH_PROMISE"))),
            ty::PRIORITY => layout(
                payload.len() == 5,
                why!("6.3: a PRIORITY that is not 5 bytes"),
            ),
            ty::DATA => self.server_data(flags, stream, payload),
            ty::HEADERS => self.server_headers(flags, stream, payload),
            ty::CONTINUATION => {
                let (_, bytes, _) = self.server_block.as_mut().expect("checked above");
                bytes.extend_from_slice(payload);
                if flags & flag::END_HEADERS != 0 {
                    self.server_block_done()?;
                }
                Ok(())
            }
            _ => Err((
                Rule::Layout,
                why!("5.5: the server sent a frame of an unknown type, {t}"),
            )),
        }
    }

    fn server_settings(
        &mut self,
        flags: u8,
        payload: &[u8],
        seen: &mut Seen,
    ) -> Result<(), (Rule, Why)> {
        let rule = |ok: bool, why: Why| {
            if ok {
                Ok(())
            } else {
                Err((Rule::Settings, why))
            }
        };
        if flags & flag::ACK != 0 {
            rule(
                payload.is_empty(),
                why!("6.5: a SETTINGS ACK with a payload"),
            )?;
            // `Settings.tla`, `AckOnlyApplied`, and 6.5.3: an ACK only for a
            // SETTINGS the client sent and the server applied.
            let Some(table) = self.table_on_ack.pop_front() else {
                return rule(false, why!("6.5.3: a SETTINGS ACK for no SETTINGS"));
            };
            seen.settings_acks += 1;
            // RFC 7541 4.2: the encoder's table follows the decoder's limit
            // once the encoder has it: from the ACK on.
            if let Some(t) = table {
                self.client_table.ack(t);
            }
            return Ok(());
        }
        rule(
            payload.len().is_multiple_of(6),
            why!("6.5: a SETTINGS whose length is not a multiple of 6"),
        )?;
        let mut s = self.server.unwrap_or(ServerSettings {
            max_concurrent: None,
            max_frame: DEFAULT_FRAME,
            initial_window: DEFAULT_WINDOW,
            header_table: DEFAULT_TABLE,
        });
        for entry in payload.chunks(6) {
            let id = u16::from_be_bytes([entry[0], entry[1]]);
            let value = u32::from_be_bytes([entry[2], entry[3], entry[4], entry[5]]);
            match id {
                0x1 => s.header_table = value as usize,
                // 6.5.2: a server sends ENABLE_PUSH 0 or not at all.
                0x2 => rule(
                    value == 0,
                    why!("6.5.2: a server's ENABLE_PUSH that is not 0"),
                )?,
                0x3 => s.max_concurrent = Some(value),
                0x4 => {
                    rule(
                        i64::from(value) <= MAX_WINDOW,
                        why!("6.5.2: an INITIAL_WINDOW_SIZE past 2^31 - 1"),
                    )?;
                    s.initial_window = i64::from(value);
                }
                0x5 => {
                    rule(
                        (16_384..=16_777_215).contains(&value),
                        why!("6.5.2: a MAX_FRAME_SIZE out of its range"),
                    )?;
                    s.max_frame = value as usize;
                }
                _ => {}
            }
        }
        // This server announces its settings once; one that changes them
        // later is not in this model.
        rule(
            self.server.is_none(),
            why!("the server sent a second SETTINGS frame"),
        )?;
        self.server = Some(s);
        self.server_table = hpack::Decoder::new(s.header_table);
        self.server_settings_sent += 1;
        Ok(())
    }

    fn server_goaway_frame(&mut self, payload: &[u8], seen: &mut Seen) -> Result<(), (Rule, Why)> {
        if payload.len() < 8 {
            return Err((Rule::Layout, why!("6.8: a GOAWAY shorter than 8 bytes")));
        }
        let last =
            u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]) & 0x7fff_ffff;
        let c = u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]]);
        // `Lifecycle.tla`, `GoawayNeverGrows`, and 6.8: the last stream of
        // each GOAWAY is at most the one before, and at most the last
        // stream the client opened, unless it is 2^31 - 1, which promises
        // nothing.
        if self.server_goaway.is_some_and(|before| last > before) {
            return Err((Rule::Goaway, why!("a GOAWAY's last stream grew, to {last}")));
        }
        if last != MAX_WINDOW as u32 && last > self.last_client {
            return Err((
                Rule::Goaway,
                why!("a GOAWAY's last stream is past the last the client opened, {last}"),
            ));
        }
        self.server_goaway = Some(last);
        seen.goaways.push(c);
        if c != code::NO_ERROR {
            self.server_failed = true;
        }
        Ok(())
    }

    fn server_window_update(&mut self, stream: u32, payload: &[u8]) -> Result<(), (Rule, Why)> {
        if payload.len() != 4 {
            return Err((
                Rule::Layout,
                why!("6.9: a WINDOW_UPDATE that is not 4 bytes"),
            ));
        }
        let increment = i64::from(
            u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]) & 0x7fff_ffff,
        );
        let flow = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Rule::Flow, why)) };
        flow(increment > 0, why!("6.9: a WINDOW_UPDATE of 0"))?;
        if stream == 0 {
            self.recv_conn += increment;
            // `Flow.tla`, `ReleasedOnlyFreed`: credit back only for bytes the
            // server no longer holds, so never past the window it began with.
            return flow(
                self.recv_conn <= DEFAULT_WINDOW,
                why!(
                    "credit back past what the connection held, to {}",
                    self.recv_conn
                ),
            );
        }
        // 5.1: WINDOW_UPDATE on a stream that is open or half-closed.
        match self.state(stream) {
            Some(St::Open | St::HalfClosedLocal | St::HalfClosedRemote) => {}
            other => {
                return Err((
                    Rule::State,
                    why!("5.1: a WINDOW_UPDATE on a stream that is idle or closed, {other:?}"),
                ));
            }
        }
        let start = self.server.map_or(DEFAULT_WINDOW, |s| s.initial_window);
        let s = self.streams.get_mut(&stream).expect("a stream");
        s.recv += increment;
        let got = s.recv;
        flow(
            got <= start,
            why!("credit back past what the stream held, to {got}"),
        )
    }

    fn server_data(&mut self, flags: u8, stream: u32, payload: &[u8]) -> Result<(), (Rule, Why)> {
        let Some(data) = Model::unpad(flags, payload) else {
            return Err((
                Rule::Layout,
                why!("6.1: the server's DATA has padding past its payload"),
            ));
        };
        let data = data.to_vec();
        // 5.1, 6.1: DATA only on an open or half-closed (remote) stream, and
        // after the response's head (8.1).
        let s = match self.state(stream) {
            Some(St::Open | St::HalfClosedRemote) => self.streams.get(&stream).expect("a stream"),
            other => {
                return Err((
                    Rule::State,
                    why!("5.1: DATA on a stream not open to it, {other:?}"),
                ));
            }
        };
        if s.request.status.is_none() {
            return Err((Rule::State, why!("8.1: DATA before the response's head")));
        }
        // 6.9.1: within both windows the client gave; an empty DATA needs
        // none.
        let n = payload.len() as i64;
        if n > 0 && (n > self.send_conn || n > s.send) {
            let (conn, own) = (self.send_conn, s.send);
            return Err((
                Rule::Flow,
                why!("6.9.1: DATA past the windows: {n} bytes, connection {conn}, stream {own}"),
            ));
        }
        self.send_conn -= n;
        let s = self.streams.get_mut(&stream).expect("a stream");
        s.send -= n;
        s.request.response_body.extend_from_slice(&data);
        if flags & flag::END_STREAM != 0 {
            self.server_end(stream);
        }
        Ok(())
    }

    /// The server ended its side of `stream` (5.1).
    fn server_end(&mut self, stream: u32) {
        let s = self.streams.get_mut(&stream).expect("a stream");
        s.request.response_ended = true;
        s.st = match s.st {
            St::Open => St::HalfClosedLocal,
            St::HalfClosedRemote => St::Closed {
                server_reset: false,
            },
            other => other,
        };
    }

    fn server_headers(
        &mut self,
        flags: u8,
        stream: u32,
        payload: &[u8],
    ) -> Result<(), (Rule, Why)> {
        let Some(mut fragment) = Model::unpad(flags, payload) else {
            return Err((
                Rule::Layout,
                why!("6.2: the server's HEADERS has padding past its payload"),
            ));
        };
        if flags & flag::PRIORITY != 0 {
            if fragment.len() < 5 {
                return Err((
                    Rule::Layout,
                    why!("6.2: a HEADERS too short for its priority"),
                ));
            }
            fragment = &fragment[5..];
        }
        // 5.1: the server opens no stream (even ones need PUSH_PROMISE), and
        // sends HEADERS only on an open or half-closed (remote) stream; 6.8:
        // none above its last GOAWAY.
        match self.state(stream) {
            Some(St::Open | St::HalfClosedRemote) => {}
            other => {
                return Err((
                    Rule::State,
                    why!("5.1: HEADERS on a stream not open to it, {other:?}"),
                ));
            }
        }
        if self.server_goaway.is_some_and(|last| stream > last) {
            return Err((
                Rule::State,
                why!("6.8: a response on a stream past the GOAWAY, {stream}"),
            ));
        }
        self.server_block = Some((stream, fragment.to_vec(), flags & flag::END_STREAM != 0));
        if flags & flag::END_HEADERS != 0 {
            self.server_block_done()?;
        }
        Ok(())
    }

    fn server_block_done(&mut self) -> Result<(), (Rule, Why)> {
        let (stream, bytes, end) = self.server_block.take().expect("a block");
        // RFC 7541: the server's block decodes with the client's table.
        let Some(fields) = self.client_table.block(&bytes) else {
            return Err((
                Rule::Hpack,
                why!("the block on stream {stream} does not decode"),
            ));
        };
        let head = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Rule::Head, why)) };
        let s = self.streams.get_mut(&stream).expect("a stream");
        if s.request.status.is_some() {
            // 8.1: trailers have no pseudo-header fields, and end the stream.
            head(
                end && fields.iter().all(|(n, _, _)| !n.starts_with(b":")),
                why!("8.1: trailers that do not end the stream or carry pseudo-header fields"),
            )?;
        } else {
            // 8.3.2: one `:status`, first; 8.2.1: names in lower case; 8.2.2:
            // no connection-specific fields.
            let pseudo = fields
                .iter()
                .filter(|(n, _, _)| n.starts_with(b":"))
                .count();
            head(
                pseudo == 1 && fields[0].0 == b":status",
                why!("8.3.2: a response head without exactly one leading :status"),
            )?;
            head(
                !fields
                    .iter()
                    .any(|(n, _, _)| bad_name(n) || connection_specific(n)),
                why!("8.2: a field name HTTP/2 forbids in a response head"),
            )?;
            s.request.status = Some(fields[0].1.clone());
        }
        if end {
            self.server_end(stream);
        }
        Ok(())
    }
}

/// The kinds of rule a server's frame may break, each checked in one place.
#[derive(Clone, Copy, Debug)]
enum Rule {
    /// Section 4 and the layout section 6 gives each type.
    Layout,
    /// Stream states (5.1) and GOAWAY's bound on responses (6.8).
    State,
    /// Flow control (5.2, 6.9).
    Flow,
    /// SETTINGS and their acknowledgment (6.5).
    Settings,
    /// GOAWAY's last stream (6.8).
    Goaway,
    /// Field block decoding (RFC 7541).
    Hpack,
    /// HTTP's rules for a response head (8.1 to 8.3).
    Head,
}

/// 8.2.1: a field name with a character the RFC forbids (upper case,
/// controls, space, DEL and above, a colon past the first byte).
fn bad_name(name: &[u8]) -> bool {
    name.is_empty()
        || name
            .iter()
            .enumerate()
            .any(|(i, &b)| b <= 0x20 || b.is_ascii_uppercase() || b >= 0x7f || (b == b':' && i > 0))
}

/// 8.2.2: fields that HTTP/2 does not carry.
fn connection_specific(name: &[u8]) -> bool {
    matches!(
        name,
        b"connection" | b"proxy-connection" | b"keep-alive" | b"transfer-encoding" | b"upgrade"
    )
}

/// The content-length a request's fields give, if any (RFC 9110 8.6).
fn content_length(fields: &[(Vec<u8>, Vec<u8>)]) -> Option<u64> {
    fields
        .iter()
        .find(|(n, _)| n == b"content-length")
        .and_then(|(_, v)| std::str::from_utf8(v).ok()?.parse().ok())
}

/// How a request head stands with sections 8.2 and 8.3.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Good,
    /// Breaks a rule whose breach "MUST be treated as malformed" (8.1.1).
    Bad,
    /// Breaks only RFC 9110's field syntax, which an implementation
    /// "SHOULD" treat as malformed (8.2.1).
    Doubtful,
}

/// How a request head stands with sections 8.2 and 8.3.1, and RFC 9110 for
/// the method and content-length.
fn request_form(fields: &[(Vec<u8>, Vec<u8>)]) -> Form {
    if !well_formed_request(fields) {
        return Form::Bad;
    }
    // RFC 9110 5.5: a value is VCHAR and obs-text, with SP and HTAB inside;
    // any other control is prohibited.
    let control = |b: u8| (b < 0x20 && b != b'\t') || b == 0x7f;
    // RFC 9110 5.1: a field name is a token.
    let token = |b: &u8| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(b);
    if fields
        .iter()
        .any(|(n, v)| v.iter().any(|&b| control(b)) || !n.starts_with(b":") && !n.iter().all(token))
    {
        return Form::Doubtful;
    }
    Form::Good
}

/// Whether a request head keeps the rules whose breach "MUST be treated as
/// malformed" (8.1.1): sections 8.2.1, 8.2.2 and 8.3.1.
fn well_formed_request(fields: &[(Vec<u8>, Vec<u8>)]) -> bool {
    let mut seen_regular = false;
    let (mut method, mut scheme, mut path, mut authority) = (None, None, None, None);
    for (n, v) in fields {
        // 8.2.1: no NUL, CR or LF in a value, and no whitespace at either
        // end of it.
        if v.iter().any(|&b| b == 0 || b == b'\r' || b == b'\n') {
            return false;
        }
        let space = |b: &u8| *b == b' ' || *b == b'\t';
        if v.first().is_some_and(space) || v.last().is_some_and(space) {
            return false;
        }
        if let Some(p) = n.strip_prefix(b":") {
            // 8.3: pseudo-header fields first, each once, only these four.
            if seen_regular {
                return false;
            }
            let slot = match p {
                b"method" => &mut method,
                b"scheme" => &mut scheme,
                b"path" => &mut path,
                b"authority" => &mut authority,
                _ => return false,
            };
            if slot.is_some() {
                return false;
            }
            *slot = Some(v.clone());
            continue;
        }
        seen_regular = true;
        if bad_name(n) || connection_specific(n) {
            return false;
        }
        // 8.2.2: TE only "trailers".
        if n == b"te" && v != b"trailers" {
            return false;
        }
        // RFC 9110 8.6: a content-length that is not digits.
        if n == b"content-length" && (v.is_empty() || !v.iter().all(u8::is_ascii_digit)) {
            return false;
        }
    }
    // 8.3.1: exactly one :method, :scheme and :path (8.5: CONNECT has
    // :authority and neither of the others); :path not empty.
    let Some(method) = method else {
        return false;
    };
    if method.is_empty()
        || !method
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
    {
        return false;
    }
    if method == b"CONNECT" {
        return authority.is_some() && scheme.is_none() && path.is_none();
    }
    scheme.is_some() && path.is_some_and(|p| !p.is_empty())
}

// ---------------------------------------------------------------------------
// The spec.

/// What the server did in one step, as the client read it.
#[derive(Default)]
struct Seen {
    settings_acks: usize,
    ping_acks: Vec<[u8; 8]>,
    resets: Vec<(u32, u32)>,
    goaways: Vec<u32>,
}

/// The server and the reference beside it.
pub struct State {
    server: Harness<Http2Server>,
    model: Model,
    /// The server began its graceful shutdown.
    shut: bool,
    ended: bool,
}

/// The HTTP/2 server against any client.
pub struct Http2;

impl Http2 {
    /// Sends `bytes` and reads what the server wrote.
    fn send(&self, state: &mut State, bytes: &[u8]) {
        state.model.client_bytes(bytes);
        if state.ended {
            return;
        }
        state
            .server
            .push(bytes)
            .expect("the server's driver never fails");
        self.read(state);
    }

    /// Reads what the server wrote and holds it to the step's needs.
    fn read(&self, state: &mut State) {
        let out = state.server.take_output();
        let mut seen = Seen::default();
        let m = &mut state.model;
        m.server_bytes(&out, &mut seen);
        if m.broken.is_some() {
            return;
        }
        let ended = state.server.ended();
        let failed = m.server_failed || ended;
        // Each GOAWAY's code is one the client's bytes call for, or one the
        // RFC leaves to the server: NO_ERROR once it shuts down or the
        // client goes away (6.8), ENHANCE_YOUR_CALM for a client that resets
        // stream after stream (10.5), SETTINGS_TIMEOUT for SETTINGS left
        // unacknowledged (6.5.3).
        for &c in &seen.goaways {
            let goodbye = c == code::NO_ERROR && (state.shut || m.client_goaway || m.client_ended);
            let calm = c == code::ENHANCE_YOUR_CALM && m.client_resets > PENDING_RESETS;
            let timeout = c == code::SETTINGS_TIMEOUT
                && m.waited
                && m.server_settings_acked < m.server_settings_sent;
            let called = c != code::NO_ERROR && m.allow_conn.has(c);
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::fail `self.finish(env, error.code);` -> `self.finish(env, ErrorCode::InternalError);`
            // input: seed-4
            if !(goodbye || calm || timeout || called) {
                return m.fail(why!(
                    "5.4.1: a GOAWAY that nothing the client did calls for, code {c}"
                ));
            }
            if called || calm || timeout {
                m.excused = true;
            }
        }
        // Each RST_STREAM's code answers a fault of the client's on that
        // stream, or is one the RFC leaves to the server: REFUSED_STREAM
        // past the concurrency limit or the GOAWAY (5.1.2, 8.7), NO_ERROR
        // once the response is whole (8.1), CANCEL for a response that waited
        // out its write timeout with no window to send in, ENHANCE_YOUR_CALM.
        for &(stream, c) in &seen.resets {
            let s = m.streams.get(&stream);
            let finished = c == code::NO_ERROR && s.is_some_and(|s| s.request.response_ended);
            let stalled = s.is_some_and(|s| s.send <= 0) || m.send_conn <= 0;
            let cancel = c == code::CANCEL && m.waited && stalled;
            let calm = c == code::ENHANCE_YOUR_CALM && m.client_resets > PENDING_RESETS;
            let allowed = m.allow_stream.get(&stream).is_some_and(|a| a.has(c));
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::written `self.write_reset(env, id, ErrorCode::NoError);` -> `self.write_reset(env, id, ErrorCode::ProtocolError);`
            // input: seed-8
            if !(finished || cancel || calm || allowed) {
                return m.fail(why!(
                    "5.4.2: a RST_STREAM that nothing the client did calls for, code {c} on stream {stream}"
                ));
            }
        }
        // Each need is met.
        let mut acks = seen.settings_acks;
        let mut pings = seen.ping_acks.clone();
        for need in std::mem::take(&mut m.needs) {
            match need {
                Need::Conn(codes) => {
                    let goaway = seen.goaways.iter().any(|&c| codes.has(c));
                    // 3.4: after a bad preface the GOAWAY may be left out.
                    let quiet = m.preface < PREFACE.len() && ended;
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::fail `self.finish(env, error.code);` -> `{}`
                    // input: seed-4
                    if !(ended && goaway || quiet) {
                        return m.fail(why!(
                            "5.4.1: the connection error the client's bytes call for did not come: {codes:?}"
                        ));
                    }
                    m.excused = true;
                }
                Need::Stream(stream, codes) => {
                    let reset = seen
                        .resets
                        .iter()
                        .any(|&(s, c)| s == stream && codes.has(c));
                    // mutant: src/stdlib/web/httpd/http2.rs:valid_value `!value.first().is_some_and(whitespace)` -> `!value.first().is_some_and(whitespace) || true`
                    // and: src/stdlib/web/httpd/http2.rs:valid_value `&& !value.last().is_some_and(whitespace)` -> `&& (true || !value.last().is_some_and(whitespace))`
                    // input: findings/http2/value-whitespace
                    if !(reset || failed) {
                        return m.fail(why!(
                            "5.4.2: the stream error the client's bytes call for did not come: {codes:?} on stream {stream}"
                        ));
                    }
                }
                Need::SettingsAck => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::end `if ack {` -> `if false {`
                    // input: seed-1
                    if acks == 0 && !failed {
                        return m.fail(why!("6.5.3: a SETTINGS frame got no ACK from the server"));
                    }
                    acks = acks.saturating_sub(1);
                }
                Need::PingAck(data) => match pings.iter().position(|p| *p == data) {
                    Some(at) => {
                        pings.remove(at);
                    }
                    None if failed => {}
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_control `self.control(env, 6, 1, &ping.opaque);` -> `();`
                    // input: seed-1
                    None => {
                        return m.fail(why!("6.7: a PING got no ACK with its eight bytes"));
                    }
                },
            }
        }
        // A PING ACK answers a PING the client sent.
        // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_control `Control::Ping(ping) if ping.flags & 1 == 0 => {` -> `Control::Ping(ping) => {`
        // input: seed-9
        if !pings.is_empty() {
            return m.fail(why!("6.7: a PING ACK for no PING the client sent"));
        }
        // The connection ends only for a fault of the client's, a shutdown,
        // or the client's own end: a server that closes connections the
        // client did nothing wrong on serves no requests.
        // mutant: src/stdlib/web/httpd/http2.rs:Http2::advance `if self.phase == Phase::Open && drained && self.peer_ended && self.input.is_none() {` -> `if self.phase == Phase::Open && drained && self.input.is_none() {`
        // input: seed-1
        if failed && !(m.excused || state.shut || m.client_ended || m.client_goaway) {
            return m.fail(why!(
                "liveness: the server closed a connection the client did nothing wrong on"
            ));
        }
        if ended && !m.dead {
            m.dead = true;
        }
        m.allow_conn = Codes::default();
        m.allow_stream.clear();
        m.waited = false;
        // Responses: each one whole is the RFC's answer to its request.
        let finished: Vec<u32> = m
            .streams
            .iter()
            .filter(|(_, s)| s.request.response_ended)
            .map(|(&id, _)| id)
            .collect();
        for id in finished {
            if let Err(why) = check_response(&m.streams[&id], limits().body_timeout, m.now) {
                return m.fail(why);
            }
        }
        // `Lifecycle.tla`, `InFlightFinish`: a connection that ends after a
        // shutdown ends with every request in flight answered.
        if ended && state.shut && !m.excused && !m.client_ended {
            let pending = m
                .streams
                .iter()
                .any(|(&id, s)| owed(m, id, s) && !s.request.response_ended);
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::advance `if self.phase == Phase::Open && self.draining && drained {` -> `if self.phase == Phase::Open && self.draining {`
            // input: seed-5
            if pending {
                return m.fail(why!(
                    "`InFlightFinish`: the connection closed after a shutdown with a request unanswered"
                ));
            }
        }
        // `Lifecycle.tla`, `SlotsMatchStreams`: the layer's streams are the
        // RFC's open and half-closed ones.
        if !m.dead {
            let layer = state.server.layer().lower().streams();
            let rfc = m.active_streams();
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::streams `self.streams.len()` -> `self.streams.len() + 1`
            // input: seed-1
            if layer != rfc {
                m.fail(why!(
                    "5.1: the layer's count of streams is not the RFC's open and half-closed ones: {layer} against {rfc}"
                ));
            }
        }
    }
}

/// How many RST_STREAMs a client sends before the server may answer with
/// ENHANCE_YOUR_CALM: the layer's documented limit of 20 resets of streams
/// it has not taken in, which no client reaches with fewer.
const PENDING_RESETS: usize = 20;

/// Whether the server owes stream `id` its response: a whole, well-formed
/// request that neither side reset, at or below the server's GOAWAY.
fn owed(m: &Model, id: u32, s: &Stream) -> bool {
    let r = &s.request;
    r.ended
        && !r.malformed
        && !r.reset
        && !matches!(s.st, St::Closed { server_reset: true })
        && m.server_goaway.is_none_or(|last| id <= last)
}

/// A finished response against its request: the echo of what the client
/// sent for a whole, well-formed request; 408 for a request that took too
/// long; a client error for a malformed one.
fn check_response(s: &Stream, body_timeout: Duration, now: u64) -> Result<(), Why> {
    let r = &s.request;
    let status = r.status.as_deref().unwrap_or_default();
    if status == b"408" {
        let late = now.saturating_sub(r.opened) >= body_timeout.as_millis() as u64;
        // mutant: src/stdlib/web/httpd/http2/respond.rs:Respond::new `let body_due = (!opening.ended).then(|| opening.at + responder.limits.body_timeout);` -> `let body_due = (!opening.ended).then(|| opening.at);`
        // input: seed-6
        ensure!(
            late && !r.ended,
            "a 408 for a request that was whole or still had time"
        );
        return Ok(());
    }
    // A malformed request may get a client error before its reset (8.1.1);
    // a well-formed one, once whole, gets the handler's 200.
    let fits = if r.malformed || r.doubtful && status != b"200" {
        status.starts_with(b"4")
    } else {
        status == b"200" && r.ended
    };
    // mutant: src/stdlib/web/httpd/handlers.rs:text `response.status = status;` -> `response.status = StatusCode::ACCEPTED;`
    // input: seed-1
    ensure!(
        fits,
        "a response whose status its request does not call for: {:?}",
        String::from_utf8_lossy(status)
    );
    let method = pseudo(&r.head, b":method");
    let path = pseudo(&r.head, b":path");
    let fields: Vec<(&[u8], &[u8])> = r
        .head
        .iter()
        .filter(|(n, _)| !n.starts_with(b":"))
        .map(|(n, v)| (n.as_slice(), v.as_slice()))
        .collect();
    let expected = echo(&method, &path, &fields, &r.body);
    // mutant: src/stdlib/protocols/hpack.rs:DynamicTable::get `.and_then(|n| STATIC_TABLE.get(n))` -> `.and_then(|n| STATIC_TABLE.get(n + 1))`
    // input: seed-1
    ensure!(
        r.response_body == expected,
        "RFC 7541 and 6.1: the request reached the handler other than as it was sent: {:?} against {:?}",
        String::from_utf8_lossy(&r.response_body),
        String::from_utf8_lossy(&expected)
    );
    Ok(())
}

/// A pseudo-header field's value, empty if the head has none.
fn pseudo(head: &[(Vec<u8>, Vec<u8>)], name: &[u8]) -> Vec<u8> {
    head.iter()
        .find(|(n, _)| n == name)
        .map(|(_, v)| v.clone())
        .unwrap_or_default()
}

impl Spec for Http2 {
    type State = State;
    type Choice = Choice;
    type Key = (Model, bool, bool);

    fn start(&self) -> State {
        let server = Harness::new(
            fictionet::Seed::from_u64(1),
            Responder::new(Echo)
                .limits(limits())
                .http2(&ScopeSource::default()),
        )
        .with_worker(Polling::new());
        State {
            server,
            model: Model::new(),
            shut: false,
            ended: false,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let m = &state.model;
        if m.preface < PREFACE.len() {
            out.push(Choice::Preface);
            out.push(Choice::Raw(b"GET / HTTP/1.1\r\n\r\n".to_vec()));
            return;
        }
        let next = if m.last_client == 0 {
            1
        } else {
            m.last_client + 2
        };
        let last = m.last_client.max(1);
        out.extend([
            settings(&[]),
            Choice::Frame {
                ty: ty::SETTINGS,
                flags: flag::ACK,
                stream: 0,
                payload: Vec::new(),
            },
            settings(&[(4, 1)]),
            Choice::Frame {
                ty: ty::PING,
                flags: 0,
                stream: 0,
                payload: vec![1; 8],
            },
            get(next, true),
            get(next, false),
            Choice::Frame {
                ty: ty::DATA,
                flags: flag::END_STREAM,
                stream: last,
                payload: b"body".to_vec(),
            },
            Choice::Frame {
                ty: ty::RST_STREAM,
                flags: 0,
                stream: last,
                payload: vec![0, 0, 0, 8],
            },
            window(0, 1 << 20),
            window(last, 1 << 20),
            Choice::Frame {
                ty: ty::DATA,
                flags: 0,
                stream: 0,
                payload: vec![0],
            },
            Choice::Wait(3_000),
            // A full frame of body, and one byte short of one: four take
            // the stream's and the connection's whole windows.
            Choice::Frame {
                ty: ty::DATA,
                flags: 0,
                stream: last,
                payload: vec![b'd'; DEFAULT_FRAME],
            },
            Choice::Frame {
                ty: ty::DATA,
                flags: 0,
                stream: last,
                payload: vec![b'd'; DEFAULT_FRAME - 1],
            },
        ]);
        // The client's ACK of the server's first PING, if it sent one.
        let ping = m.server_pings.first().copied().unwrap_or_default();
        out.push(Choice::Frame {
            ty: ty::PING,
            flags: flag::ACK,
            stream: 0,
            payload: ping.to_vec(),
        });
        if !state.shut {
            out.push(Choice::Shutdown);
        }
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() {
            return None;
        }
        let m = &state.model;
        // A byte from 0xc0 up picks from the explorer's menu, so every
        // choice the explorer makes is spelled by some input.
        let op = input.u8();
        if op >= 0xc0 {
            let mut menu = Vec::new();
            self.choices(state, &mut menu);
            let at = usize::from(op - 0xc0) % menu.len();
            return Some(menu.swap_remove(at));
        }
        // Most inputs get the connection going: a preface, then SETTINGS.
        if m.preface == 0 && op % 8 != 7 {
            return Some(Choice::Preface);
        }
        if m.preface == PREFACE.len() && !m.first_settings && !m.dead && op % 4 != 3 {
            return Some(settings(&[]));
        }
        let next = if m.last_client == 0 {
            1
        } else {
            m.last_client + 2
        };
        let stream = |input: &mut Input<'_>| -> u32 {
            match input.u8() % 8 {
                0 => 0,
                1 | 2 => next,
                3..=5 => m.last_client.max(1),
                6 => next + 1,
                _ => u32::from(input.u8()),
            }
        };
        Some(match op % 16 {
            0 if m.preface < PREFACE.len() => Choice::Preface,
            0 | 1 => {
                let n = input.below(4);
                let entries: Vec<(u16, u32)> = (0..n)
                    .map(|_| {
                        let id = [1, 2, 3, 4, 5, 6, 9][input.below(7)];
                        let v = match input.u8() % 4 {
                            0 => u32::from(input.u16()),
                            1 => input.u32(),
                            2 => 0,
                            _ => 1,
                        };
                        (id, v)
                    })
                    .collect();
                if input.u8() < 32 {
                    let mut c = settings(&entries);
                    if let Choice::Frame { payload, .. } = &mut c {
                        payload.push(0);
                    }
                    c
                } else {
                    settings(&entries)
                }
            }
            2 => Choice::Frame {
                ty: ty::SETTINGS,
                flags: flag::ACK,
                stream: 0,
                payload: Vec::new(),
            },
            3 => {
                let ack = input.u8() < 32;
                let mut data = [0; 8];
                for b in &mut data {
                    *b = input.u8();
                }
                let len = if input.u8() < 16 { input.below(10) } else { 8 };
                Choice::Frame {
                    ty: ty::PING,
                    flags: u8::from(ack),
                    stream: if input.u8() < 16 { 1 } else { 0 },
                    payload: data.iter().copied().cycle().take(len).collect(),
                }
            }
            4..=6 => {
                let s = stream(input);
                let end_stream = input.bool();
                let reps = request(input);
                let parts = input.below(3);
                let split = (0..parts).map(|_| input.u8() % 16).collect();
                let padding = (input.u8() < 32).then(|| input.u8() % 8);
                let priority = (input.u8() < 32).then(|| if input.bool() { s } else { 0 });
                Choice::Headers {
                    stream: s,
                    end_stream,
                    reps,
                    split,
                    padding,
                    priority,
                }
            }
            7 | 8 => {
                let s = stream(input);
                let len = input.below(80);
                let body: Vec<u8> = (0..len).map(|i| b'a' + (i % 26) as u8).collect();
                let mut flags = if input.bool() { flag::END_STREAM } else { 0 };
                let mut payload = body;
                if input.u8() < 32 {
                    flags |= flag::PADDED;
                    let pad = input.u8() % 8;
                    let mut p = vec![pad];
                    p.extend_from_slice(&payload);
                    p.extend(std::iter::repeat_n(0, usize::from(pad)));
                    if input.u8() < 64 {
                        p.truncate(usize::from(pad));
                    }
                    payload = p;
                }
                Choice::Frame {
                    ty: ty::DATA,
                    flags,
                    stream: s,
                    payload,
                }
            }
            9 => {
                let s = stream(input);
                let inc = match input.u8() % 4 {
                    0 => 0,
                    1 => u32::from(input.u16()),
                    2 => 0x7fff_ffff,
                    _ => input.u32(),
                };
                let mut c = window(s, inc);
                if input.u8() < 16
                    && let Choice::Frame { payload, .. } = &mut c
                {
                    payload.push(0);
                }
                c
            }
            10 => {
                let s = stream(input);
                let c = u32::from(input.u8() % 14);
                let len = if input.u8() < 16 { input.below(8) } else { 4 };
                Choice::Frame {
                    ty: ty::RST_STREAM,
                    flags: 0,
                    stream: s,
                    payload: c.to_be_bytes().iter().copied().cycle().take(len).collect(),
                }
            }
            11 => {
                // PRIORITY, PUSH_PROMISE, GOAWAY, CONTINUATION or an
                // unknown type, with any short payload.
                let t = [
                    ty::PRIORITY,
                    ty::PUSH_PROMISE,
                    ty::GOAWAY,
                    ty::CONTINUATION,
                    0xa,
                    0xfe,
                ][input.below(6)];
                let s = stream(input);
                let flags = input.u8();
                let payload = input.bytes(12).to_vec();
                Choice::Frame {
                    ty: t,
                    flags,
                    stream: s,
                    payload,
                }
            }
            12 => Choice::Raw(input.bytes(64).to_vec()),
            13 => Choice::Wait(u32::from(input.u16()) * 10),
            14 if input.u8() < 64 => Choice::Shutdown,
            14 => Choice::End,
            _ => {
                // A frame longer than the server's frame size.
                let s = stream(input);
                let t = [ty::DATA, ty::HEADERS, ty::SETTINGS, 0xfe][input.below(4)];
                Choice::Frame {
                    ty: t,
                    flags: 0,
                    stream: s,
                    payload: vec![0; DEFAULT_FRAME + 1],
                }
            }
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        if state.model.broken.is_some() {
            return;
        }
        match choice {
            Choice::Preface => self.send(state, PREFACE),
            Choice::Frame {
                ty,
                flags,
                stream,
                payload,
            } => self.send(state, &frame(ty, flags, stream, &payload)),
            Choice::Headers {
                stream,
                end_stream,
                reps,
                split,
                padding,
                priority,
            } => {
                let block = encode_block(&reps);
                let mut cuts = Vec::new();
                let mut at = 0;
                for n in split {
                    let n = usize::from(n).min(block.len() - at);
                    cuts.push(&block[at..at + n]);
                    at += n;
                }
                cuts.push(&block[at..]);
                let mut bytes = Vec::new();
                for (i, cut) in cuts.iter().enumerate() {
                    let last = i + 1 == cuts.len();
                    let mut flags = if last { flag::END_HEADERS } else { 0 };
                    if i == 0 {
                        if end_stream {
                            flags |= flag::END_STREAM;
                        }
                        let mut payload = Vec::new();
                        if let Some(pad) = padding {
                            flags |= flag::PADDED;
                            payload.push(pad);
                        }
                        if let Some(dep) = priority {
                            flags |= flag::PRIORITY;
                            payload.extend_from_slice(&dep.to_be_bytes());
                            payload.push(15);
                        }
                        payload.extend_from_slice(cut);
                        payload.extend(std::iter::repeat_n(0, usize::from(padding.unwrap_or(0))));
                        bytes.extend(frame(ty::HEADERS, flags, stream, &payload));
                    } else {
                        bytes.extend(frame(ty::CONTINUATION, flags, stream, cut));
                    }
                }
                self.send(state, &bytes);
            }
            Choice::Raw(bytes) => self.send(state, &bytes),
            Choice::Wait(ms) => {
                state.model.now += u64::from(ms);
                state.model.waited = true;
                if !state.ended {
                    state
                        .server
                        .advance(Duration::from_millis(u64::from(ms)))
                        .expect("the server's driver never fails");
                }
                self.read(state);
            }
            Choice::Shutdown => {
                if !state.ended {
                    state.shut = true;
                    state
                        .server
                        .driver()
                        .layer_mut()
                        .lower_mut()
                        .graceful_shutdown();
                    state
                        .server
                        .settle()
                        .expect("the server's driver never fails");
                }
                self.read(state);
            }
            Choice::End => {
                if !state.ended {
                    state.ended = true;
                    state.model.client_ended = true;
                    // A connection that ends inside a frame or a field block
                    // ends in a protocol error (4.1, 4.3).
                    let m = &mut state.model;
                    if m.preface > 0 && m.preface < PREFACE.len()
                        || !m.pending.is_empty()
                        || m.block.is_some()
                    {
                        m.may_conn_error(&[code::PROTOCOL]);
                    }
                    state.server.end().expect("the server's driver never fails");
                }
                self.read(state);
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        // A `&'static str` in the proved build, a `String` with reasons.
        #[allow(clippy::clone_on_copy)]
        state.model.broken.clone().map_or(Ok(()), Err)
    }

    fn finish(&self, state: &mut State) -> Result<(), Why> {
        self.check(state)?;
        let m = &state.model;
        // A connection the client broke, left, or never finished opening,
        // or a frame it left half sent, owes it nothing more.
        if m.excused
            || m.client_ended
            || m.client_goaway
            || state.ended
            || m.preface < PREFACE.len()
            || !m.first_settings
            || m.block.is_some()
            || !m.pending.is_empty()
        {
            return Ok(());
        }
        // Every window opened, every ACK sent: then each whole, well-formed
        // request gets its whole response (`Flow.tla`, `ResponsesEnd`),
        // and each receive window is open (`BodyReachesChild`,
        // `RequestsEnd`).
        let mut bytes = Vec::new();
        if m.server_settings_acked < m.server_settings_sent {
            bytes.extend(frame(ty::SETTINGS, flag::ACK, 0, &[]));
        }
        let room = |w: i64| u32::try_from((MAX_WINDOW / 2 - w).max(0)).unwrap_or(0);
        if room(m.send_conn) > 0 {
            bytes.extend(frame(
                ty::WINDOW_UPDATE,
                0,
                0,
                &room(m.send_conn).to_be_bytes(),
            ));
        }
        for (&id, s) in &m.streams {
            if matches!(s.st, St::Open | St::HalfClosedRemote) && room(s.send) > 0 {
                bytes.extend(frame(ty::WINDOW_UPDATE, 0, id, &room(s.send).to_be_bytes()));
            }
        }
        if !bytes.is_empty() {
            self.send(state, &bytes);
        }
        self.check(state)?;
        let m = &state.model;
        for (&id, s) in &m.streams {
            let open = owed(m, id, s);
            // mutant: src/stdlib/web/httpd/http2/respond.rs:Respond::dispatch `Reply::Now(response) => self.made(env, response, false),` -> `Reply::Now(_) => {}`
            // input: seed-1
            ensure!(
                !open || s.request.response_ended,
                "`ResponsesEnd`: a whole, well-formed request got no whole response, stream {id}"
            );
        }
        // Each window the client sends in is open again: on the connection,
        // and on each stream still open to it.
        let shut = m.recv_conn <= 0
            || m.streams
                .values()
                .any(|s| matches!(s.st, St::Open | St::HalfClosedLocal) && s.recv <= 0);
        // mutant: src/stdlib/web/httpd/http2.rs:credit_back `(back > 0 && back >= i64::from(window / 2)).then_some(back as u32)` -> `None`
        // input: seed-2
        ensure!(
            m.dead || !shut,
            "`RequestsEnd`: a receive window stays shut at the end"
        );
        Ok(())
    }

    fn clock(&self, state: &State) -> u64 {
        state.model.now
    }

    fn key(&self, state: &State) -> (Model, bool, bool) {
        (state.model.clone(), state.ended, state.shut)
    }
}

/// A SETTINGS frame with these entries.
fn settings(entries: &[(u16, u32)]) -> Choice {
    let mut payload = Vec::new();
    for (id, v) in entries {
        payload.extend_from_slice(&id.to_be_bytes());
        payload.extend_from_slice(&v.to_be_bytes());
    }
    Choice::Frame {
        ty: ty::SETTINGS,
        flags: 0,
        stream: 0,
        payload,
    }
}

fn window(stream: u32, increment: u32) -> Choice {
    Choice::Frame {
        ty: ty::WINDOW_UPDATE,
        flags: 0,
        stream,
        payload: increment.to_be_bytes().to_vec(),
    }
}

/// A well-formed GET on `stream`.
fn get(stream: u32, end_stream: bool) -> Choice {
    Choice::Headers {
        stream,
        end_stream,
        reps: vec![
            Rep::Indexed(2),
            Rep::Indexed(6),
            Rep::Indexed(4),
            Rep::lit(b"x-a", b"1"),
        ],
        split: Vec::new(),
        padding: None,
        priority: None,
    }
}

/// A request's field block from the input: most of them well formed, each
/// field with a chance of a fault.
fn request(input: &mut Input<'_>) -> Vec<Rep> {
    let mut reps = Vec::new();
    if input.u8() < 16 {
        reps.push(Rep::Update(u64::from(input.u16()) % 8192));
    }
    // :method, :scheme, :path, sometimes :authority.
    let method = [
        b"GET".as_slice(),
        b"POST",
        b"PUT",
        b"get",
        b"CONNECT",
        b"G T",
    ][if input.u8() < 32 {
        input.below(6)
    } else {
        input.below(3)
    }];
    let pseudo: [(&[u8], &[u8]); 3] = [
        (b":method", method),
        (b":scheme", b"https"),
        (b":path", b"/a?b"),
    ];
    let skip = if input.u8() < 16 { input.below(3) } else { 3 };
    for (i, (n, v)) in pseudo.iter().enumerate() {
        if i == skip {
            continue;
        }
        reps.push(literal(input, n, v));
    }
    if input.u8() < 64 {
        reps.push(literal(input, b":authority", b"example.test"));
    }
    let count = input.below(4);
    for _ in 0..count {
        let rep = match input.u8() % 12 {
            0 => Rep::Indexed(u64::from(input.u8() % 70) + 1),
            1 => Rep::Indexed(62),
            2 => literal(input, b"content-length", b"4"),
            3 => literal(input, b"te", b"trailers"),
            4 if input.u8() < 64 => literal(input, b"Upper", b"x"),
            5 if input.u8() < 64 => literal(input, b"connection", b"close"),
            6 if input.u8() < 64 => literal(input, b":path", b"/again"),
            7 if input.u8() < 64 => literal(input, b"x-nul", b"a\0b"),
            8 if input.u8() < 64 => Rep::Garbage(input.bytes(4).to_vec()),
            _ => {
                let name = [b"x-a".as_slice(), b"accept", b"user-agent", b"cookie"][input.below(4)];
                let value = input.bytes(16).to_vec();
                literal(input, name, &value)
            }
        };
        reps.push(rep);
    }
    reps
}

/// A literal field, its form from the input.
fn literal(input: &mut Input<'_>, name: &[u8], value: &[u8]) -> Rep {
    let form = input.u8();
    let name_index = (form & 1 == 1)
        .then(|| {
            crate::hpack::rfc::STATIC
                .iter()
                .position(|(n, _)| *n == name)
        })
        .flatten()
        .map(|i| i as u64 + 1);
    Rep::Literal {
        name: name_index,
        own: name.to_vec(),
        value: value.to_vec(),
        incremental: form & 2 == 2,
        never: form & 4 == 4,
        huffman: form & 8 == 8,
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let menu = |picks: &[u8]| picks.iter().map(|p| 0xc0 + p).collect::<Vec<u8>>();
    let mut seeds = vec![Vec::new()];
    // 1: preface, SETTINGS, ACK, a GET that ends, a PING, an open GET, its
    // body, window updates.
    seeds.push(menu(&[0, 0, 1, 4, 3, 5, 6, 8, 9]));
    // 2: an open request whose body takes both whole receive windows.
    seeds.push(menu(&[0, 0, 1, 5, 12, 12, 12, 13]));
    // 3: a client window of one byte, then a GET: the response trickles.
    seeds.push(menu(&[0, 0, 1, 2, 4]));
    // 4: DATA on stream 0, a connection error.
    seeds.push(menu(&[0, 0, 1, 10]));
    // 5: a response stalled on a one-byte window, then the server shuts
    // down, the client acknowledges its PING, and opens one more stream.
    seeds.push(menu(&[0, 0, 1, 2, 4, 15, 14, 4]));
    // 6: an open request, and a little time.
    let mut s = Seed::new();
    s.raw(&menu(&[0, 0, 1, 5])).u8(13).u16(1);
    seeds.push(s.take());
    // 7: a request with fields of its own, inner whitespace in one.
    let mut s = Seed::new();
    open(&mut s);
    request_seed(&mut s, true, &[(b"x-a", b"a b"), (b"accept", b"*/*")]);
    seeds.push(s.take());
    // 8: an open request past its body timeout.
    let mut s = Seed::new();
    s.raw(&menu(&[0, 0, 1, 5])).u8(13).u16(250);
    seeds.push(s.take());
    // 9: the client acknowledges a PING the server never sent.
    let mut s = Seed::new();
    s.raw(&menu(&[0, 0, 1]))
        .u8(3)
        .u8(0)
        .raw(&[7; 8])
        .u8(255)
        .u8(255);
    seeds.push(s.take());
    seeds
}

/// The input bytes for a preface and an empty SETTINGS.
fn open(s: &mut Seed) {
    s.u8(0).u8(1);
}

/// The input bytes for a request on the next stream, as `decode` reads
/// them: GET https /a?b, each extra field a literal (its name one of those
/// `request` picks from), END_STREAM as given, in one frame.
fn request_seed(s: &mut Seed, end_stream: bool, extras: &[(&[u8], &[u8])]) {
    s.u8(4).u8(1).bool(end_stream);
    // No size update; GET; no pseudo-header left out; three plain literals;
    // no :authority.
    s.u8(255).u8(255).u16(0).u8(255).u8(0).u8(0).u8(0).u8(255);
    s.u16(u16::try_from(extras.len()).expect("a few fields"));
    for (name, value) in extras {
        let at = [b"x-a".as_slice(), b"accept", b"user-agent", b"cookie"]
            .iter()
            .position(|n| n == name)
            .expect("a name `request` picks");
        s.u8(11).u16(at as u16).bytes(value).u8(0);
    }
    // One frame, no padding, no priority.
    s.u16(0).u8(255).u8(255);
}

pub fn run(data: &[u8]) {
    spec::run(&Http2, data);
}
