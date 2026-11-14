//! HTTP/2 (RFC 9113) as Fictionet's server speaks it: the [`Http2`] layer
//! with a `Respond` child on each stream, run by `Children`, against a
//! client that sends any bytes.
//!
//! The server is judged by RFC 9113 as `fictionet-http2-rules` writes it
//! (`rfc/http2`), the same rules the explorer judges the production code
//! by, from the bytes the server writes. Each client frame goes to the
//! server alone, and what the server writes after it is its reaction:
//!
//! * [`streams`](rules::streams): the frame's effect on its stream and the
//!   reactions the RFC allows (sections 5.1, 5.1.1, 5.1.2, 5.4, 6, 8.4),
//!   with the server's own steps (a response's end, a reset, a GOAWAY, the
//!   end) between frames. The reaction is read from the wire: a GOAWAY for
//!   an error, a RST_STREAM on the frame's stream, a 431, a stream the
//!   server took (its response, or the layer's count of streams), a block
//!   left waiting for CONTINUATION, or nothing. `Rule::BlocksDecoded` is
//!   not judged here: it asks whether the server decoded a block it then
//!   discarded, which only its HPACK table shows, and fv reads no more of
//!   the server than its bytes. The HPACK check below stands in for it:
//!   every request reaches the handler exactly as the client encoded it,
//!   which fails as soon as one block was left undecoded and a later one
//!   names its entries.
//! * [`flow`](rules::flow), in both directions: the client's DATA and the
//!   server's WINDOW_UPDATEs, and the server's DATA and the client's
//!   WINDOW_UPDATEs and SETTINGS (sections 3.4, 5.4.1, 6.5, 6.9). Those
//!   rules compare the windows an implementation holds with the ones they
//!   compute; here the windows given to them are the client's reading of
//!   the wire, not the server's memory, so the rules that say what a value
//!   becomes are about what the wire shows. The rules that judge a frame
//!   (DATA within both windows, each SETTINGS acknowledged once applied,
//!   the errors and their codes, credit within 2^31 - 1) judge the
//!   server's own bytes.
//! * [`goaway`](rules::goaway): everything the server writes, read as
//!   frames, and what may follow a GOAWAY (sections 4.1, 5.4.1, 6.8).
//!
//! What those rules do not cover, checked here as additions:
//!
//! * The frame layouts the rule files take as given: a client frame too
//!   large for SETTINGS_MAX_FRAME_SIZE or too small for its own fields,
//!   one of a fixed length that has another, padding past its payload,
//!   one on a stream its type may not use (4.2, 6), the connection preface
//!   (3.4), a frame other than CONTINUATION inside a block when it is no
//!   stream frame (6.10), and a PING, which gets an ACK with its bytes
//!   (6.7). The server's own frames keep the same layouts, its first is
//!   SETTINGS, it sends no PUSH_PROMISE, and HEADERS and WINDOW_UPDATE
//!   only on a stream that is open to them (5.1).
//! * HPACK (RFC 7541): every block the server writes decodes with the
//!   client's table, and each request reaches the handler with exactly the
//!   fields and body the client sent, which the handler here echoes back.
//! * HTTP (8.1 to 8.3): a malformed request is reset with PROTOCOL_ERROR,
//!   a response head carries one leading `:status`, lower-case names and
//!   no connection-specific fields, and a response's status is the one its
//!   request calls for.
//! * No error the client did not cause: every RST_STREAM and GOAWAY with
//!   an error code answers a fault of the client's, or is one the RFC
//!   leaves to the server.
//! * From the deleted TLA+ models: credit back only for bytes the server
//!   took, so no receive window passes the 65,535 it began with
//!   (`Flow.tla`, `ReleasedOnlyFreed`); the layer's count of streams is the
//!   RFC's count of open and half-closed ones (`Lifecycle.tla`,
//!   `SlotsMatchStreams`); after a shutdown the connection closes only
//!   once every request in flight is answered (`InFlightFinish`).
//! * Liveness: the connection ends only for a fault of the client's, a
//!   shutdown or the client's own end, and at the end, with every window
//!   opened, each whole, well-formed request has its whole response
//!   (`ResponsesEnd`) and every receive window is open (`RequestsEnd`).
//!
//! Not generated: header lists over the server's limit, so the 431 rules
//! are not reached, and the h2c switch, whose entry point is HTTP/1. The
//! client names streams up to 256, the ones the stream rules keep: a frame
//! on a higher one goes on that stream modulo 257.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::Duration;

use fictionet::stdlib::layer::{Harness, ScopeSource};
use fictionet::stdlib::services::stack::Polling;
use fictionet::stdlib::web::httpd::{
    Body, Exchange, Handler, Http2Server, Limits, Reply, Responder, text,
};
use fictionet_http2_rules as rules;
use rules::flow;
use rules::goaway;
use rules::streams::{self as rfc, Flaw, Kind, Reaction};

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
    pub const CANCEL: u32 = 8;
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
// The client's view of the connection.

/// The stream identifiers the input can name: the rules keep each one.
const MAX_ID: u32 = 256;

/// A request as the client sent it, and its response as the server wrote
/// it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Request {
    /// The decoded fields of its head.
    head: Vec<(Vec<u8>, Vec<u8>)>,
    body: Vec<u8>,
    content_length: Option<u64>,
    /// The client ended it.
    ended: bool,
    /// It breaks a rule of section 8 that makes it malformed.
    malformed: bool,
    /// It breaks a rule the RFC says SHOULD make it malformed (8.2.1).
    doubtful: bool,
    /// When it opened, in milliseconds.
    opened: u64,
    /// What the client may still send (the server's receive window).
    recv: i64,
    /// What the server may still send (the client's receive window).
    send: i64,
    /// The response's status, body, and whether it ended.
    status: Option<Vec<u8>>,
    response_body: Vec<u8>,
    response_ended: bool,
    /// The server reset the stream, or the client did.
    server_reset: bool,
    client_reset: bool,
}

/// An error the additions require of the server after one client frame.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Need {
    /// A connection error with one of these codes: GOAWAY, then the end.
    Conn(Codes),
    /// A stream error with one of these codes, or a connection error.
    Stream(u32, Codes),
    /// A PING ACK with these bytes.
    PingAck([u8; 8]),
}

/// The block the client is in the middle of sending (4.3).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct OpenBlock {
    stream: u32,
    end_stream: bool,
    bytes: Vec<u8>,
}

/// The server's settings as it announced them (6.5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ServerSettings {
    max_concurrent: Option<u32>,
    max_frame: usize,
    initial_window: i64,
    header_table: usize,
}

/// What one client frame is to the judges.
#[derive(Clone, Debug, Default)]
struct Judged {
    /// The frame as the stream rules see it, if it is one of theirs.
    stream_frame: Option<rfc::Frame>,
    /// The frame's steps for each flow-control direction: the client's
    /// DATA (`recv`), the server's DATA (`send`).
    recv: Vec<flow::Frame>,
    send: Vec<flow::Frame>,
    /// A stream whose request the frame showed malformed: the server's
    /// reset of it is its own step after it took the stream.
    malformed: Option<u32>,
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
    /// The connection is over.
    dead: bool,
    /// The client sent its end.
    client_ended: bool,
    /// The client sent GOAWAY.
    client_goaway: bool,
    /// The server's connection error was one the client's bytes called
    /// for: what it owes the client ends there.
    excused: bool,
    block: Option<OpenBlock>,
    requests: BTreeMap<u32, Request>,
    /// The highest stream the client opened (5.1.1).
    last_client: u32,
    /// The server's receive window for the connection, and the client's.
    recv_conn: i64,
    send_conn: i64,
    /// The client's SETTINGS_INITIAL_WINDOW_SIZE and SETTINGS_MAX_FRAME_SIZE
    /// in force.
    client_initial: i64,
    client_max_frame: usize,
    /// Header table sizes the client announced, waiting for the server's
    /// ACK of each SETTINGS.
    table_on_ack: VecDeque<Option<usize>>,
    server: Option<ServerSettings>,
    server_settings_sent: usize,
    server_settings_acked: usize,
    /// The server's decoder, as the client's encoder keeps it in step, and
    /// the client's decoder for the server's blocks.
    server_table: hpack::Decoder,
    client_table: hpack::Decoder,
    /// The server's block in progress: stream, bytes, END_STREAM.
    server_block: Option<(u32, Vec<u8>, bool)>,
    server_spoke: bool,
    server_failed: bool,
    /// The bytes of the PINGs the server sent, oldest first.
    server_pings: Vec<[u8; 8]>,
    /// How many RST_STREAMs the client sent.
    client_resets: usize,
    /// What the additions require after this frame, and the error codes
    /// they allow.
    needs: Vec<Need>,
    allow_conn: Codes,
    allow_stream: BTreeMap<u32, Codes>,
    /// The clock moved this step; milliseconds since the start.
    waited: bool,
    now: u64,
    /// The rules, once the server's SETTINGS told them its limits.
    rules: Option<rfc::Streams>,
    recv_flow: Option<flow::Flow>,
    send_flow: Option<flow::Flow>,
    ending: goaway::Ending,
    ending_before: Option<goaway::Ending>,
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
            client_goaway: false,
            excused: false,
            block: None,
            requests: BTreeMap::new(),
            last_client: 0,
            recv_conn: DEFAULT_WINDOW,
            send_conn: DEFAULT_WINDOW,
            client_initial: DEFAULT_WINDOW,
            client_max_frame: DEFAULT_FRAME,
            table_on_ack: VecDeque::new(),
            server: None,
            server_settings_sent: 0,
            server_settings_acked: 0,
            server_table: hpack::Decoder::new(DEFAULT_TABLE),
            client_table: hpack::Decoder::new(DEFAULT_TABLE),
            server_block: None,
            server_spoke: false,
            server_failed: false,
            server_pings: Vec::new(),
            client_resets: 0,
            needs: Vec::new(),
            allow_conn: Codes::default(),
            allow_stream: BTreeMap::new(),
            waited: false,
            now: 0,
            rules: None,
            recv_flow: None,
            send_flow: None,
            ending: goaway::Ending {
                out: goaway::Emitted::default(),
                cause: goaway::Cause::None,
                acted: BTreeSet::new(),
                unread: None,
                live: BTreeSet::new(),
            },
            ending_before: None,
            broken: None,
        }
    }

    fn fail(&mut self, why: Why) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }

    fn server_max_frame(&self) -> usize {
        // A server can announce only more than the default (6.5.2), and a
        // larger size holds as soon as it is announced.
        self.server
            .map_or(DEFAULT_FRAME, |s| s.max_frame.max(DEFAULT_FRAME))
    }

    /// A connection error the additions require: the model reads no more.
    fn conn_error(&mut self, codes: Codes) {
        self.needs.push(Need::Conn(codes));
        self.allow_conn = self.allow_conn.with(codes);
        self.dead = true;
    }

    /// A stream error the additions require.
    fn stream_error(&mut self, stream: u32, codes: Codes) {
        self.needs.push(Need::Stream(stream, codes));
        let entry = self.allow_stream.entry(stream).or_default();
        *entry = entry.with(codes);
        self.allow_conn = self.allow_conn.with(codes);
    }

    /// Stream `id`'s state as the rules hold it.
    fn state(&self, id: u32) -> rfc::State {
        self.rules
            .as_ref()
            .map_or(rfc::State::Idle, |r| r.state(id))
    }

    /// The streams the rules hold open or half closed.
    fn active(&self) -> Vec<u32> {
        match &self.rules {
            Some(r) => (1..=MAX_ID).filter(|&id| r.active(id)).collect(),
            None => Vec::new(),
        }
    }

    // -----------------------------------------------------------------
    // The client's frames.

    /// The preface bytes at the start of `bytes`: how many are taken, or
    /// `None` once they break it (3.4).
    fn preface_bytes(&mut self, bytes: &[u8]) -> Option<usize> {
        let mut n = 0;
        while self.preface < PREFACE.len() && n < bytes.len() {
            if bytes[n] != PREFACE[self.preface] {
                // 3.4: an invalid preface is a connection error of type
                // PROTOCOL_ERROR, and its GOAWAY may be left out.
                self.conn_error(Codes::of(&[code::PROTOCOL]));
                return None;
            }
            self.preface += 1;
            n += 1;
        }
        Some(n)
    }

    /// The length of the next client frame in `pending`, once its header is
    /// there, and whether it is past the server's frame size (4.2).
    fn next_frame(&self) -> Option<usize> {
        let p = &self.pending;
        (p.len() >= 9)
            .then(|| (usize::from(p[0]) << 16) | (usize::from(p[1]) << 8) | usize::from(p[2]))
    }

    /// A frame past the server's SETTINGS_MAX_FRAME_SIZE (4.2): a
    /// FRAME_SIZE_ERROR, of the connection for a frame that could change
    /// its state.
    fn oversize(&mut self) {
        let p = &self.pending;
        let t = p[3];
        let stream = u32::from_be_bytes([p[5], p[6], p[7], p[8]]) & 0x7fff_ffff;
        let mut codes = vec![code::FRAME_SIZE];
        if !self.first_settings || self.block.is_some() {
            codes.push(code::PROTOCOL);
        }
        let whole = matches!(
            t,
            ty::HEADERS | ty::PUSH_PROMISE | ty::CONTINUATION | ty::SETTINGS
        ) || stream == 0
            || t > ty::CONTINUATION
            || self.block.is_some()
            || !self.first_settings;
        if whole {
            self.conn_error(Codes::of(&codes));
        } else {
            // Any other frame may be a stream error, or a connection error;
            // the server reads no more of it.
            self.stream_error(stream, Codes::of(&codes));
            self.needs.retain(|n| !matches!(n, Need::Stream(..)));
            self.dead = true;
            self.client_ended = true;
        }
    }

    /// One whole client frame: the model moves on, and what it is to the
    /// judges comes back.
    fn client_frame(&mut self, t: u8, flags: u8, stream: u32, payload: &[u8]) -> Judged {
        let mut j = Judged::default();
        if self.dead {
            return j;
        }
        let faults = layout_faults(t, flags, stream, payload, self);
        let first = !self.first_settings && (t != ty::SETTINGS || flags & flag::ACK != 0);
        // The frames the flow rules read before the first SETTINGS are
        // theirs to judge (3.4); the others are additions.
        let flow_kind = matches!(t, ty::DATA | ty::WINDOW_UPDATE | ty::HEADERS | ty::PING)
            || (t == ty::SETTINGS && flags & flag::ACK != 0);
        if t == ty::SETTINGS {
            return self.client_settings(flags, stream, payload);
        }
        // 6.10: inside a block, a frame the stream rules do not read is a
        // connection error.
        let foreign_in_block = self.block.is_some() && !stream_kind(t);
        let mut codes = faults;
        if foreign_in_block || first && !flow_kind {
            codes = codes.with(Codes::of(&[code::PROTOCOL]));
        }
        if codes != Codes::default() {
            self.conn_error(codes);
            return j;
        }
        if first {
            // The flow rules require the connection error (3.4).
            let step = match t {
                ty::DATA => flow::Frame::Data {
                    stream,
                    length: payload.len() as i64,
                },
                ty::WINDOW_UPDATE => flow::Frame::WindowUpdate {
                    stream,
                    increment: increment(payload),
                },
                ty::HEADERS => flow::Frame::Headers { stream },
                ty::SETTINGS => flow::Frame::Ack,
                _ => flow::Frame::Ping,
            };
            if matches!(step, flow::Frame::WindowUpdate { .. }) {
                j.send.push(step);
            } else {
                j.recv.push(step);
            }
            self.dead = true;
            return j;
        }
        match t {
            ty::DATA => self.client_data(flags, stream, payload, &mut j),
            ty::HEADERS => self.client_headers(flags, stream, payload, &mut j),
            ty::CONTINUATION => {
                let block = self.block.as_mut();
                let end = flags & flag::END_HEADERS != 0;
                let mut flaw = Flaw::None;
                if let Some(block) = block
                    && block.stream == stream
                {
                    block.bytes.extend_from_slice(payload);
                    if end {
                        flaw = self.block_done(&mut j);
                    }
                }
                j.stream_frame = Some(rfc::Frame {
                    kind: Kind::Continuation,
                    stream,
                    end_stream: false,
                    end_headers: end,
                    flaw,
                });
            }
            ty::PRIORITY => {
                let dep = (payload.len() == 5)
                    .then(|| u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]));
                let flaw = match dep {
                    None => Flaw::Length,
                    Some(d) if d & 0x7fff_ffff == stream => Flaw::SelfDependent,
                    Some(_) => Flaw::None,
                };
                j.stream_frame = Some(simple(Kind::Priority, stream, flaw));
            }
            ty::RST_STREAM => {
                self.client_resets += 1;
                if let Some(r) = self.requests.get_mut(&stream)
                    && !matches!(
                        self.rules.as_ref().map(|r| r.state(stream)),
                        Some(rfc::State::Closed)
                    )
                {
                    r.client_reset = true;
                }
                j.stream_frame = Some(simple(Kind::Reset, stream, Flaw::None));
            }
            ty::PUSH_PROMISE => {
                j.stream_frame = Some(simple(Kind::PushPromise, stream, Flaw::None))
            }
            ty::PING if flags & flag::ACK == 0 => {
                // 6.7: an ACK with the same bytes.
                let mut data = [0; 8];
                data.copy_from_slice(payload);
                self.needs.push(Need::PingAck(data));
                j.recv.push(flow::Frame::Ping);
            }
            ty::PING => {
                j.recv.push(flow::Frame::Ping);
                j.stream_frame = Some(simple(Kind::PingAck, 0, Flaw::None));
            }
            ty::GOAWAY => {
                self.client_goaway = true;
                j.stream_frame = Some(simple(Kind::Goaway, 0, Flaw::None));
            }
            ty::WINDOW_UPDATE => self.client_window_update(stream, payload, &mut j),
            // 5.5: a frame of an unknown type.
            _ => j.stream_frame = Some(simple(Kind::Unknown, stream, Flaw::None)),
        }
        j
    }

    fn client_settings(&mut self, flags: u8, stream: u32, payload: &[u8]) -> Judged {
        let mut j = Judged::default();
        // 6.5: the flow rules judge a malformed SETTINGS, and the values.
        let malformed = if stream != 0 {
            Some(flow::Malformed::Stream)
        } else if flags & flag::ACK != 0 && !payload.is_empty() {
            Some(flow::Malformed::AckPayload)
        } else if !payload.len().is_multiple_of(6) {
            Some(flow::Malformed::Length)
        } else {
            None
        };
        if let Some(bad) = malformed {
            j.send.push(flow::Frame::Malformed(bad));
            self.dead = true;
            return j;
        }
        if flags & flag::ACK != 0 {
            j.recv.push(flow::Frame::Ack);
            if self.server_settings_acked < self.server_settings_sent {
                self.server_settings_acked += 1;
            }
            return j;
        }
        self.first_settings = true;
        let values: Vec<(u16, u32)> = payload
            .chunks(6)
            .map(|e| {
                (
                    u16::from_be_bytes([e[0], e[1]]),
                    u32::from_be_bytes([e[2], e[3], e[4], e[5]]),
                )
            })
            .collect();
        j.send.push(flow::Frame::Settings(values.clone()));
        // The values, as the client knows them; an invalid one ends the
        // connection, as the flow rules judge.
        let mut table = None;
        let mut initial = self.client_initial;
        let mut max_frame = self.client_max_frame;
        for &(id, value) in &values {
            match id {
                0x1 => table = Some(value as usize),
                0x2 if value > 1 => self.dead = true,
                0x4 if i64::from(value) > MAX_WINDOW => self.dead = true,
                0x4 => initial = i64::from(value),
                0x5 if !(16_384..=16_777_215).contains(&value) => self.dead = true,
                0x5 => max_frame = value as usize,
                _ => {}
            }
        }
        let delta = initial - self.client_initial;
        let sending = |m: &Model, id: u32| {
            matches!(m.state(id), rfc::State::Open | rfc::State::HalfClosedRemote)
        };
        let ids: Vec<u32> = self.requests.keys().copied().collect();
        if ids
            .iter()
            .any(|&id| sending(self, id) && self.requests[&id].send + delta > MAX_WINDOW)
        {
            self.dead = true;
        }
        if self.dead {
            return j;
        }
        for id in ids {
            if sending(self, id) {
                self.requests.get_mut(&id).expect("a request").send += delta;
            }
        }
        self.client_initial = initial;
        self.client_max_frame = max_frame;
        self.table_on_ack.push_back(table);
        j
    }

    fn client_window_update(&mut self, stream: u32, payload: &[u8], j: &mut Judged) {
        let inc = increment(payload);
        j.send.push(flow::Frame::WindowUpdate {
            stream,
            increment: inc,
        });
        if stream == 0 {
            if inc == 0 || self.send_conn + inc > MAX_WINDOW {
                self.dead = true;
            } else {
                self.send_conn += inc;
            }
            return;
        }
        let sending = matches!(
            self.state(stream),
            rfc::State::Open | rfc::State::HalfClosedRemote
        );
        let send = self.requests.get(&stream).map_or(0, |r| r.send);
        // The stream rules read a WINDOW_UPDATE the flow rules take; one of
        // 0 or past 2^31 - 1 on a stream that sends is the flow rules'
        // alone.
        if inc > 0 && !(sending && send + inc > MAX_WINDOW) {
            j.stream_frame = Some(simple(Kind::WindowUpdate, stream, Flaw::None));
        }
        if sending && inc > 0 && send + inc <= MAX_WINDOW {
            self.requests.get_mut(&stream).expect("a request").send += inc;
        }
    }

    fn client_data(&mut self, flags: u8, stream: u32, payload: &[u8], j: &mut Judged) {
        let data = unpad(flags, payload)
            .expect("checked by the layout")
            .to_vec();
        let n = payload.len() as i64;
        j.recv.push(flow::Frame::Data { stream, length: n });
        let end = flags & flag::END_STREAM != 0;
        let taking = matches!(
            self.state(stream),
            rfc::State::Open | rfc::State::HalfClosedLocal
        );
        let within = n <= self.recv_conn && self.requests.get(&stream).is_none_or(|r| n <= r.recv);
        // The stream rules read DATA the flow rules let through.
        if within {
            j.stream_frame = Some(rfc::Frame {
                kind: Kind::Data,
                stream,
                end_stream: end,
                end_headers: false,
                flaw: Flaw::None,
            });
        }
        if n > self.recv_conn {
            // Past the connection's window: the flow rules call for the
            // connection error.
            self.dead = true;
            return;
        }
        self.recv_conn -= n;
        if !taking || !within {
            return;
        }
        let r = self.requests.get_mut(&stream).expect("an open request");
        r.recv -= n;
        r.body.extend_from_slice(&data);
        // 8.1.1: a body longer than its content-length, or shorter at its
        // end, is malformed.
        let over = r
            .content_length
            .is_some_and(|cl| r.body.len() as u64 > cl || end && r.body.len() as u64 != cl);
        if end {
            r.ended = true;
        }
        if over && !r.malformed {
            r.malformed = true;
            j.malformed = Some(stream);
            self.stream_error(stream, Codes::of(&[code::PROTOCOL]));
        }
    }

    fn client_headers(&mut self, flags: u8, stream: u32, payload: &[u8], j: &mut Judged) {
        let mut fragment = unpad(flags, payload).expect("checked by the layout");
        let mut flaw = Flaw::None;
        if flags & flag::PRIORITY != 0 {
            let dep = u32::from_be_bytes([fragment[0], fragment[1], fragment[2], fragment[3]]);
            if dep & 0x7fff_ffff == stream {
                flaw = Flaw::SelfDependent;
            }
            fragment = &fragment[5..];
        }
        let end_stream = flags & flag::END_STREAM != 0;
        let end_headers = flags & flag::END_HEADERS != 0;
        if self.block.is_none() {
            self.block = Some(OpenBlock {
                stream,
                end_stream,
                bytes: fragment.to_vec(),
            });
            j.recv.push(flow::Frame::Headers { stream });
            j.send.push(flow::Frame::Headers { stream });
        }
        if end_headers {
            let decoded = self.block_done(j);
            if decoded == Flaw::Undecodable {
                flaw = Flaw::Undecodable;
            }
        }
        j.stream_frame = Some(rfc::Frame {
            kind: Kind::Headers,
            stream,
            end_stream,
            end_headers,
            flaw,
        });
    }

    /// The client's block ends: decoded as the server's table must decode it
    /// (RFC 7541). A new request opens, or trailers end one, by the rules'
    /// judgment; the request's own HTTP rules are additions.
    fn block_done(&mut self, j: &mut Judged) -> Flaw {
        let block = self.block.take().expect("an open block");
        let Some(fields) = self.server_table.block(&block.bytes) else {
            return Flaw::Undecodable;
        };
        let fields: Vec<(Vec<u8>, Vec<u8>)> = fields.into_iter().map(|(n, v, _)| (n, v)).collect();
        let id = block.stream;
        if id == 0 || id.is_multiple_of(2) || id > MAX_ID {
            return Flaw::None;
        }
        match self.state(id) {
            rfc::State::Idle => {
                if id > self.last_client {
                    self.last_client = id;
                }
                let mut r = Request {
                    opened: self.now,
                    recv: self.server.map_or(DEFAULT_WINDOW, |s| s.initial_window),
                    send: self.client_initial,
                    ended: block.end_stream,
                    ..Request::default()
                };
                let form = request_form(&fields);
                r.content_length = content_length(&fields);
                r.head = fields;
                r.malformed = form == Form::Bad
                    || block.end_stream && r.content_length.is_some_and(|cl| cl != 0);
                r.doubtful = form == Form::Doubtful;
                if r.malformed {
                    j.malformed = Some(id);
                    self.stream_error(id, Codes::of(&[code::PROTOCOL]));
                } else if r.doubtful {
                    j.malformed = Some(id);
                    let entry = self.allow_stream.entry(id).or_default();
                    *entry = entry.with(Codes::of(&[code::PROTOCOL]));
                }
                self.requests.insert(id, r);
            }
            rfc::State::Open | rfc::State::HalfClosedLocal if block.end_stream => {
                // Trailers (8.1): no pseudo-header fields, and the body as
                // long as its content-length says.
                let r = self.requests.get_mut(&id).expect("an open request");
                r.ended = true;
                let bad = fields.iter().any(|(n, _)| n.starts_with(b":"))
                    || r.content_length.is_some_and(|cl| cl != r.body.len() as u64);
                if bad && !r.malformed {
                    r.malformed = true;
                    j.malformed = Some(id);
                    self.stream_error(id, Codes::of(&[code::PROTOCOL]));
                }
            }
            _ => {}
        }
        Flaw::None
    }

    // -----------------------------------------------------------------
    // The server's bytes, read as the client reads them.

    /// The server wrote `bytes`: its frames read, the additions' rules for
    /// its sender checked, and what it did gathered in `seen`.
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
                Err((Part::Layout, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_control `self.control(env, 6, 1, &ping.opaque);` -> `self.control(env, 6, 1, &ping.opaque[..4]);`
                    // input: seed-1
                    self.fail(why!(
                        "6: the server's frame breaks its type's layout: {why}"
                    ));
                }
                Err((Part::Sender, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::window_update `self.stream_control(env, 8, 0, stream, &increment.to_be_bytes())` -> `self.stream_control(env, 8, 0, if stream == 0 { 0 } else { stream + 2 }, &increment.to_be_bytes())`
                    // input: seed-2
                    self.fail(why!(
                        "5.1: the server sends what its stream's state does not allow: {why}"
                    ));
                }
                Err((Part::Flow, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:credit_back `let back = room - i64::from(window);` -> `let back = room + 1 - i64::from(window);`
                    // input: seed-2
                    self.fail(why!(
                        "`ReleasedOnlyFreed`: credit back for bytes the server did not take: {why}"
                    ));
                }
                Err((Part::Settings, why)) => {
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::end `self.control(env, 4, 1, &[]);` -> `{ self.control(env, 4, 1, &[]); self.control(env, 4, 1, &[]); }`
                    // input: seed-1
                    self.fail(why!("6.5: the server's SETTINGS break RFC 9113: {why}"));
                }
                Err((Part::Hpack, why)) => {
                    // mutant: src/stdlib/protocols/hpack.rs:Encoder::write_block `put_integer(out, 5, 0x20, min as u64)?;` -> `put_integer(out, 5, 0x20, min as u64 + 5000)?;`
                    // input: seed-1
                    self.fail(why!(
                        "RFC 7541: the server's field block does not decode: {why}"
                    ));
                }
                Err((Part::Head, why)) => {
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
    /// SETTINGS_MAX_FRAME_SIZE (4.1, 4.2).
    fn server_framing<'a>(&self, bytes: &'a [u8]) -> Result<(usize, &'a [u8]), Why> {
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
    ) -> Result<(), (Part, Why)> {
        let layout = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Part::Layout, why)) };
        let sender = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Part::Sender, why)) };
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
        seen.frames.push((t, flags, stream));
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
            ty::GOAWAY => {
                layout(
                    payload.len() >= 8,
                    why!("6.8: a GOAWAY shorter than 8 bytes"),
                )?;
                let last = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]])
                    & 0x7fff_ffff;
                let c = u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]]);
                seen.goaways.push((last, c));
                if c != code::NO_ERROR {
                    self.server_failed = true;
                }
                Ok(())
            }
            ty::WINDOW_UPDATE => {
                layout(
                    payload.len() == 4,
                    why!("6.9: a WINDOW_UPDATE that is not 4 bytes"),
                )?;
                let inc = increment(payload);
                seen.grants.push((stream, inc));
                if stream == 0 {
                    self.recv_conn += inc;
                    // `Flow.tla`, `ReleasedOnlyFreed`: never past the window
                    // the connection began with.
                    return if self.recv_conn <= DEFAULT_WINDOW {
                        Ok(())
                    } else {
                        Err((
                            Part::Flow,
                            why!("the connection's window went to {}", self.recv_conn),
                        ))
                    };
                }
                // 5.1: a WINDOW_UPDATE only on a stream that is open or
                // half closed, judged once the rules have read the client's
                // frame.
                seen.updates_on.push(stream);
                let start = self.server.map_or(DEFAULT_WINDOW, |s| s.initial_window);
                let state = self.state(stream);
                let Some(r) = self.requests.get_mut(&stream) else {
                    return Err((
                        Part::Sender,
                        why!("a WINDOW_UPDATE on a stream with no request, {stream}"),
                    ));
                };
                // Credit on a stream that takes no more is the 5.1 check's.
                if matches!(state, rfc::State::Idle | rfc::State::Closed) {
                    return Ok(());
                }
                r.recv += inc;
                let got = r.recv;
                if got <= start {
                    Ok(())
                } else {
                    Err((Part::Flow, why!("stream {stream}'s window went to {got}")))
                }
            }
            ty::RST_STREAM => {
                layout(
                    payload.len() == 4,
                    why!("6.4: a RST_STREAM that is not 4 bytes"),
                )?;
                let c = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
                seen.resets.push((stream, c));
                if let Some(r) = self.requests.get_mut(&stream) {
                    r.server_reset = true;
                }
                Ok(())
            }
            // 8.4: this server promises nothing.
            ty::PUSH_PROMISE => Err((Part::Sender, why!("8.4: the server sent a PUSH_PROMISE"))),
            ty::PRIORITY => layout(
                payload.len() == 5,
                why!("6.3: a PRIORITY that is not 5 bytes"),
            ),
            ty::DATA => {
                let Some(data) = unpad(flags, payload) else {
                    return Err((
                        Part::Layout,
                        why!("6.1: the server's DATA has padding past its payload"),
                    ));
                };
                let data = data.to_vec();
                seen.sent.push((stream, payload.len() as i64));
                self.send_conn -= payload.len() as i64;
                let r = self.requests.get_mut(&stream).ok_or((
                    Part::Sender,
                    why!("DATA on a stream with no request, {stream}"),
                ))?;
                r.send -= payload.len() as i64;
                // 8.1: DATA comes after the response's head.
                sender(
                    r.status.is_some(),
                    why!("8.1: DATA before the response's head"),
                )?;
                r.response_body.extend_from_slice(&data);
                if flags & flag::END_STREAM != 0 {
                    r.response_ended = true;
                    seen.ended_streams.push(stream);
                }
                Ok(())
            }
            ty::HEADERS => {
                let Some(mut fragment) = unpad(flags, payload) else {
                    return Err((
                        Part::Layout,
                        why!("6.2: the server's HEADERS has padding past its payload"),
                    ));
                };
                if flags & flag::PRIORITY != 0 {
                    layout(
                        fragment.len() >= 5,
                        why!("6.2: a HEADERS too short for its priority"),
                    )?;
                    fragment = &fragment[5..];
                }
                // 5.1: the server opens no stream, and sends HEADERS only on
                // a stream open to it, judged once the rules have read the
                // client's frame.
                sender(
                    self.requests.contains_key(&stream),
                    why!("HEADERS on a stream the client never opened, {stream}"),
                )?;
                seen.answered.push(stream);
                self.server_block =
                    Some((stream, fragment.to_vec(), flags & flag::END_STREAM != 0));
                if flags & flag::END_HEADERS != 0 {
                    self.server_block_done(seen)?;
                }
                Ok(())
            }
            ty::CONTINUATION => {
                let (_, bytes, _) = self.server_block.as_mut().expect("checked above");
                bytes.extend_from_slice(payload);
                if flags & flag::END_HEADERS != 0 {
                    self.server_block_done(seen)?;
                }
                Ok(())
            }
            _ => Err((
                Part::Layout,
                why!("5.5: the server sent a frame of an unknown type, {t}"),
            )),
        }
    }

    fn server_settings(
        &mut self,
        flags: u8,
        payload: &[u8],
        seen: &mut Seen,
    ) -> Result<(), (Part, Why)> {
        let rule = |ok: bool, why: Why| {
            if ok {
                Ok(())
            } else {
                Err((Part::Settings, why))
            }
        };
        if flags & flag::ACK != 0 {
            rule(
                payload.is_empty(),
                why!("6.5: a SETTINGS ACK with a payload"),
            )?;
            // 6.5.3: an ACK only for a SETTINGS the client sent.
            let Some(table) = self.table_on_ack.pop_front() else {
                return rule(false, why!("6.5.3: a SETTINGS ACK for no SETTINGS"));
            };
            seen.settings_acks += 1;
            // RFC 7541 4.2: the encoder follows the decoder's limit from the
            // ACK on.
            if let Some(t) = table {
                self.client_table.ack(t);
            }
            return Ok(());
        }
        rule(
            payload.len().is_multiple_of(6),
            why!("6.5: a SETTINGS whose length is not a multiple of 6"),
        )?;
        let mut s = ServerSettings {
            max_concurrent: None,
            max_frame: DEFAULT_FRAME,
            initial_window: DEFAULT_WINDOW,
            header_table: DEFAULT_TABLE,
        };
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
        let ids: Vec<u32> = (1..=MAX_ID).collect();
        let max_open = s.max_concurrent.map_or(usize::MAX, |n| n as usize);
        self.rules = Some(rfc::Streams::new(&ids, max_open, false));
        self.recv_flow = Some(flow::Flow::new(&self.recv_view()));
        self.send_flow = Some(flow::Flow::new(&self.send_view()));
        Ok(())
    }

    fn server_block_done(&mut self, seen: &mut Seen) -> Result<(), (Part, Why)> {
        let (stream, bytes, end) = self.server_block.take().expect("a block");
        // RFC 7541: the server's block decodes with the client's table.
        let Some(fields) = self.client_table.block(&bytes) else {
            return Err((
                Part::Hpack,
                why!("the block on stream {stream} does not decode"),
            ));
        };
        let head = |ok: bool, why: Why| if ok { Ok(()) } else { Err((Part::Head, why)) };
        let r = self.requests.get_mut(&stream).expect("checked above");
        if r.status.is_some() {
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
            r.status = Some(fields[0].1.clone());
        }
        if end {
            r.response_ended = true;
            seen.ended_streams.push(stream);
        }
        Ok(())
    }

    // -----------------------------------------------------------------
    // The windows, as the flow rules read them.

    /// The client's DATA: the server's receive windows, as the client
    /// reads them off the wire.
    fn recv_view(&self) -> flow::View {
        let s = self.server.unwrap_or(ServerSettings {
            max_concurrent: None,
            max_frame: DEFAULT_FRAME,
            initial_window: DEFAULT_WINDOW,
            header_table: DEFAULT_TABLE,
        });
        flow::View {
            conn: self.recv_conn,
            streams: self
                .requests
                .iter()
                .map(|(&id, r)| {
                    let state = self.state(id);
                    let active = matches!(state, rfc::State::Open | rfc::State::HalfClosedLocal);
                    let win = active.then_some(r.recv);
                    (
                        id,
                        flow::StreamView {
                            win,
                            bound: win,
                            active,
                            known: state != rfc::State::Idle,
                        },
                    )
                })
                .collect(),
            init: s.initial_window,
            pending: Vec::new(),
            acked: None,
            frame_max: self.server_max_frame() as i64,
            settled: self.first_settings,
        }
    }

    /// The server's DATA: the client's receive windows, as the client reads
    /// them off the wire.
    fn send_view(&self) -> flow::View {
        flow::View {
            conn: self.send_conn,
            streams: self
                .requests
                .iter()
                .map(|(&id, r)| {
                    let state = self.state(id);
                    let active = matches!(state, rfc::State::Open | rfc::State::HalfClosedRemote);
                    (
                        id,
                        flow::StreamView {
                            win: active.then_some(r.send),
                            bound: None,
                            active,
                            known: state != rfc::State::Idle,
                        },
                    )
                })
                .collect(),
            init: self.client_initial,
            pending: Vec::new(),
            acked: None,
            frame_max: self.client_max_frame as i64,
            settled: self.first_settings,
        }
    }
}

/// The parts of the server's output the additions check, each in one
/// place.
#[derive(Clone, Copy, Debug)]
enum Part {
    /// Section 4 and the layout section 6 gives each type.
    Layout,
    /// What a sender may send on a stream in its state (5.1, 8.1, 8.4).
    Sender,
    /// `ReleasedOnlyFreed`.
    Flow,
    /// The server's SETTINGS and ACKs (6.5).
    Settings,
    /// Field block decoding (RFC 7541).
    Hpack,
    /// HTTP's rules for a response head (8.1 to 8.3).
    Head,
}

/// A stream frame of the rules' alphabet, with no END flags.
fn simple(kind: Kind, stream: u32, flaw: Flaw) -> rfc::Frame {
    rfc::Frame {
        kind,
        stream,
        end_stream: false,
        end_headers: false,
        flaw,
    }
}

/// The frame types the stream rules read.
fn stream_kind(t: u8) -> bool {
    !matches!(t, ty::SETTINGS) && !(t == ty::PING)
}

/// A WINDOW_UPDATE's increment (6.9).
fn increment(payload: &[u8]) -> i64 {
    match payload {
        [a, b, c, d] => i64::from(u32::from_be_bytes([*a, *b, *c, *d]) & 0x7fff_ffff),
        _ => 0,
    }
}

/// The payload without its padding (6.1, 6.2), or `None` for padding that
/// is the whole payload or more.
fn unpad(flags: u8, payload: &[u8]) -> Option<&[u8]> {
    if flags & flag::PADDED == 0 {
        return Some(payload);
    }
    let (&pad, rest) = payload.split_first()?;
    let pad = usize::from(pad);
    (pad < payload.len()).then(|| &rest[..rest.len() - pad])
}

/// The connection errors in a client frame's own layout, by its type
/// (sections 4.2 and 6): what the rule files take as given.
fn layout_faults(t: u8, flags: u8, stream: u32, payload: &[u8], m: &Model) -> Codes {
    let mut f = Vec::new();
    let padded = unpad(flags, payload).is_none();
    // 4.2: a frame too small for its mandatory fields (a Pad Length, a
    // priority, a promised stream) is a FRAME_SIZE_ERROR.
    if matches!(t, ty::DATA | ty::HEADERS | ty::PUSH_PROMISE)
        && flags & flag::PADDED != 0
        && payload.is_empty()
    {
        f.push(code::FRAME_SIZE);
    }
    match t {
        ty::DATA => {
            if stream == 0 || padded {
                f.push(code::PROTOCOL);
            }
        }
        ty::HEADERS => {
            if stream == 0 || padded {
                f.push(code::PROTOCOL);
            }
            let room = unpad(flags, payload).map_or(0, <[u8]>::len);
            if flags & flag::PRIORITY != 0 && room < 5 {
                f.extend([code::PROTOCOL, code::FRAME_SIZE]);
            }
        }
        ty::PRIORITY | ty::CONTINUATION if stream == 0 => f.push(code::PROTOCOL),
        ty::RST_STREAM => {
            if stream == 0 {
                f.push(code::PROTOCOL);
            }
            if payload.len() != 4 {
                f.push(code::FRAME_SIZE);
            }
        }
        ty::PUSH_PROMISE if unpad(flags, payload).is_none_or(|rest| rest.len() < 4) => {
            f.extend([code::PROTOCOL, code::FRAME_SIZE]);
        }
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
        ty::WINDOW_UPDATE if payload.len() != 4 => f.push(code::FRAME_SIZE),
        _ => {}
    }
    // A frame broken in its layout that also names an idle stream its type
    // may not may be reported for that (5.1).
    let idle = stream != 0 && m.state(stream) == rfc::State::Idle;
    if !f.is_empty() && idle && matches!(t, ty::DATA | ty::RST_STREAM | ty::WINDOW_UPDATE) {
        f.push(code::PROTOCOL);
    }
    if !f.is_empty() && m.block.is_some() {
        f.push(code::PROTOCOL);
    }
    Codes::of(&f)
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

/// What the server wrote in one step, as the client read it.
#[derive(Default)]
struct Seen {
    /// Every frame: type, flags, stream.
    frames: Vec<(u8, u8, u32)>,
    settings_acks: usize,
    ping_acks: Vec<[u8; 8]>,
    resets: Vec<(u32, u32)>,
    goaways: Vec<(u32, u32)>,
    /// WINDOW_UPDATEs the server wrote, and its DATA.
    grants: Vec<(u32, i64)>,
    sent: Vec<(u32, i64)>,
    /// Streams whose response's head came, and whose response ended.
    answered: Vec<u32>,
    /// Streams the server sent WINDOW_UPDATE on.
    updates_on: Vec<u32>,
    ended_streams: Vec<u32>,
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

/// The stream rules the server is judged by: all of them but the one fv
/// cannot see (the module's doc says why).
const STREAM_RULES: [rfc::Rule; 22] = [
    rfc::Rule::IdleFrames,
    rfc::Rule::EvenHeaders,
    rfc::Rule::LowerIdHeaders,
    rfc::Rule::HalfClosedRemote,
    rfc::Rule::ServerResetDiscarded,
    rfc::Rule::ClosedAfterEnd,
    rfc::Rule::ClosedData,
    rfc::Rule::Concurrency,
    rfc::Rule::NoRstForRst,
    rfc::Rule::GoawayRefuses,
    rfc::Rule::GoawayNeverGrows,
    rfc::Rule::GoawayCovers,
    rfc::Rule::Interleave,
    rfc::Rule::ContWithoutBlock,
    rfc::Rule::Compression,
    rfc::Rule::HeaderListSize,
    rfc::Rule::PriorityAnyState,
    rfc::Rule::PriorityMalformed,
    rfc::Rule::SelfDependentHeaders,
    rfc::Rule::PushRefused,
    rfc::Rule::TrailersEnd,
    rfc::Rule::Refines,
];

/// The flow rules for the client's DATA, where the server receives.
const RECV_RULES: [flow::Rule; 9] = [
    flow::Rule::DataDebits,
    flow::Rule::ConnExcess,
    flow::Rule::NoFalseFlowError,
    flow::Rule::StreamExcessRefused,
    flow::Rule::GrantWithinMax,
    flow::Rule::AckHandling,
    flow::Rule::FirstFrameSettings,
    flow::Rule::BoundCovers,
    flow::Rule::ConnErrorGoaway,
];

/// The flow rules for the server's DATA, where the server sends.
const SEND_RULES: [flow::Rule; 10] = [
    flow::Rule::SendWithinWindows,
    flow::Rule::WindowUpdateZero,
    flow::Rule::WindowUpdateIdle,
    flow::Rule::ConnWindowUpdate,
    flow::Rule::StreamWindowUpdate,
    flow::Rule::SettingsApplied,
    flow::Rule::SettingsAcked,
    flow::Rule::SettingsFrame,
    flow::Rule::FirstFrameSettings,
    flow::Rule::ConnErrorGoaway,
];

/// A flow rule's code for an error code on the wire.
fn flow_code(c: u32) -> flow::Code {
    match c {
        code::PROTOCOL => flow::Code::Protocol,
        code::FLOW_CONTROL => flow::Code::Flow,
        code::FRAME_SIZE => flow::Code::FrameSize,
        code::STREAM_CLOSED => flow::Code::Closed,
        _ => flow::Code::Other,
    }
}

impl Http2 {
    /// Sends `bytes`, a frame at a time, each judged by what the server
    /// writes after it.
    fn send(&self, state: &mut State, bytes: &[u8]) {
        let mut rest = bytes;
        while !rest.is_empty() && state.model.broken.is_none() {
            let m = &mut state.model;
            if m.dead || m.client_ended || state.ended {
                // Nothing more is read of the client; what is sent goes to
                // the server as it is.
                self.push(state, rest, Judged::default());
                return;
            }
            if m.preface < PREFACE.len() {
                match m.preface_bytes(rest) {
                    Some(n) => {
                        let (now, later) = rest.split_at(n);
                        rest = later;
                        self.push(state, now, Judged::default());
                    }
                    None => {
                        self.push(state, rest, Judged::default());
                        return;
                    }
                }
                continue;
            }
            // The bytes up to the end of the next frame, or all of them. The
            // server gets each frame whole, as a frame that crossed the
            // network: the reaction it writes is to that frame alone. Bytes
            // that are not yet a whole frame wait for the rest.
            let have = m.pending.len();
            let need = if have >= 9 {
                9 + m.next_frame().expect("a header") - have
            } else {
                (9 - have).min(rest.len())
            };
            let take = need.min(rest.len());
            let (now, later) = rest.split_at(take);
            rest = later;
            m.pending.extend_from_slice(now);
            if let Some(len) = m.next_frame() {
                if len > m.server_max_frame() {
                    // Past the frame size: the header alone is the frame's
                    // fault (4.2), and the server reads no more of it.
                    m.oversize();
                    let header = std::mem::take(&mut m.pending);
                    self.push(state, &header, Judged::default());
                    let m = &mut state.model;
                    if !m.dead {
                        // A stream error: the rest of the frame is skipped.
                        let skip = len.min(rest.len());
                        rest = &rest[skip..];
                    }
                } else if m.pending.len() == 9 + len {
                    let mut whole = std::mem::take(&mut m.pending);
                    // The rules keep streams up to MAX_ID: a frame on a
                    // higher one goes on the stream it names modulo that.
                    let named = u32::from_be_bytes([whole[5], whole[6], whole[7], whole[8]]);
                    let kept = (named & 0x8000_0000) | ((named & 0x7fff_ffff) % (MAX_ID + 1));
                    whole[5..9].copy_from_slice(&kept.to_be_bytes());
                    let stream =
                        u32::from_be_bytes([whole[5], whole[6], whole[7], whole[8]]) & 0x7fff_ffff;
                    let judged = m.client_frame(whole[3], whole[4], stream, &whole[9..]);
                    self.push(state, &whole, judged);
                }
            }
        }
    }

    /// Gives `bytes` to the server and judges what it writes.
    fn push(&self, state: &mut State, bytes: &[u8], judged: Judged) {
        if !state.ended && !bytes.is_empty() {
            state
                .server
                .push(bytes)
                .expect("the server's driver never fails");
        }
        self.read(state, judged);
    }

    /// Reads what the server wrote after the client's last step, and judges
    /// it: by the rule files, and by the additions.
    fn read(&self, state: &mut State, judged: Judged) {
        let out = state.server.take_output();
        let mut seen = Seen::default();
        // The client's frame is judged against the windows before the
        // server wrote anything, with the streams as the rules leave them.
        let mut before = state.model.clone();
        let m = &mut state.model;
        m.server_bytes(&out, &mut seen);
        m.ending.out.push(&out);
        if m.broken.is_some() {
            return;
        }
        let ended = state.server.ended();
        let failed = m.server_failed || ended;
        let error = seen
            .goaways
            .iter()
            .find(|&&(_, c)| c != code::NO_ERROR)
            .copied();

        // The stream rules: the frame's reaction, then the server's own
        // steps.
        let mut own = seen.resets.clone();
        let mut ends = seen.ended_streams.clone();
        let mut goaways = seen.goaways.clone();
        let mut gone = ended;
        if let (Some(f), Some(_)) = (judged.stream_frame, m.rules.as_ref()) {
            let stream = m.rules.as_ref().and_then(|r| r.block()).unwrap_or(f.stream);
            let took = seen.answered.contains(&stream)
                || state.server.layer().lower().streams() > m.active().len();
            let (reaction, last) = reaction(m, &f, stream, &seen, &judged, error, ended, took);
            match reaction {
                Reaction::Connection(_) => {
                    goaways.clear();
                    gone = false;
                }
                Reaction::Drain => goaways.clear(),
                Reaction::Reset(_) => own.retain(|&(s, _)| s != stream),
                _ => {}
            }
            let rules = m.rules.as_mut().expect("checked above");
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::on_block `if draining || full {` -> `if full {`
            // input: seed-5
            if let Err(broken) = rules.receive(&f, reaction, true, last, &STREAM_RULES) {
                return m.fail(why!(
                    "RFC 9113's stream rules: the server's answer to a client frame breaks {:?}: {f:?} answered {reaction:?}",
                    broken.rules
                ));
            }
        }
        before.rules.clone_from(&m.rules);
        let (mid_recv, mid_send) = (before.recv_view(), before.send_view());
        // 5.1: the server sends HEADERS only on a stream open to it, and
        // WINDOW_UPDATE only on one open or half closed.
        let open_to =
            |id: u32| matches!(m.state(id), rfc::State::Open | rfc::State::HalfClosedRemote);
        let receiving = |id: u32| open_to(id) || m.state(id) == rfc::State::HalfClosedLocal;
        let headers_ok = seen.answered.iter().all(|&id| open_to(id));
        let updates_ok = seen.updates_on.iter().all(|&id| id == 0 || receiving(id));
        // mutant: src/stdlib/web/httpd/http2.rs:Http2::window_update `self.stream_control(env, 8, 0, stream, &increment.to_be_bytes())` -> `self.stream_control(env, 8, 0, if stream < 3 { stream } else { stream - 2 }, &increment.to_be_bytes())`
        // input: seed-10
        if m.rules.is_some() && !(headers_ok && updates_ok) {
            return m.fail(why!(
                "5.1: the server sends on a stream its state does not let it send on"
            ));
        }
        if let Some(rules) = m.rules.as_mut() {
            let mut steps = Vec::new();
            for &id in &ends {
                let reset = own.iter().any(|&(s, _)| s == id);
                steps.push(rules.finish(id, reset));
            }
            ends.clear();
            for &(id, _) in &own {
                if !seen.ended_streams.contains(&id) {
                    steps.push(rules.reset(id));
                }
            }
            for &(last, _) in &goaways {
                steps.push(rules.goaway(last));
            }
            if gone && rules.up() {
                steps.push(rules.end());
            }
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::written `self.write_reset(env, id, ErrorCode::NoError);` -> `self.write_reset(env, id + 2, ErrorCode::NoError);`
            // input: seed-8
            if let Some(Err(broken)) = steps.into_iter().find(Result::is_err) {
                return m.fail(why!(
                    "RFC 9113's stream rules: a step of the server's own breaks {:?}",
                    broken.rules
                ));
            }
        }

        // The flow rules, both directions: the client's frame, then the
        // server's.
        let verdict = |stream: u32| -> flow::Verdict {
            if let Some((_, c)) = error {
                flow::Verdict::Connection(flow_code(c))
            } else if let Some(&(_, c)) = seen.resets.iter().find(|&&(s, _)| s == stream) {
                flow::Verdict::Stream(flow_code(c))
            } else {
                flow::Verdict::Taken
            }
        };
        let goaway_code = error.map(|(_, c)| flow_code(c));
        let ack = seen.settings_acks > 0;
        let step = |frame: flow::Frame| {
            let stream = match &frame {
                flow::Frame::Data { stream, .. }
                | flow::Frame::WindowUpdate { stream, .. }
                | flow::Frame::Headers { stream } => *stream,
                _ => 0,
            };
            flow::Step {
                verdict: if stream == 0 && !matches!(frame, flow::Frame::Data { .. }) {
                    error.map_or(flow::Verdict::Taken, |(_, c)| {
                        flow::Verdict::Connection(flow_code(c))
                    })
                } else {
                    verdict(stream)
                },
                ack: matches!(frame, flow::Frame::Settings(_) | flow::Frame::Malformed(_)) && ack,
                goaway: goaway_code,
                frame,
            }
        };
        let client_recv: Vec<flow::Step> = judged.recv.iter().cloned().map(step).collect();
        let client_send: Vec<flow::Step> = judged.send.iter().cloned().map(step).collect();
        let server_recv: Vec<flow::Step> = seen
            .grants
            .iter()
            .map(|&(stream, increment)| flow::Step {
                frame: flow::Frame::Grant { stream, increment },
                verdict: flow::Verdict::Taken,
                ack: false,
                goaway: None,
            })
            .collect();
        let server_send: Vec<flow::Step> = seen
            .sent
            .iter()
            .map(|&(stream, length)| flow::Step {
                frame: flow::Frame::Sent { stream, length },
                verdict: flow::Verdict::Taken,
                ack: false,
                goaway: None,
            })
            .collect();
        let (after_recv, after_send) = (m.recv_view(), m.send_view());
        if let Some(flow) = m.recv_flow.as_mut() {
            let judged = flow
                .check(&client_recv, &mid_recv, &RECV_RULES)
                .and_then(|()| flow.check(&server_recv, &after_recv, &RECV_RULES));
            // mutant: src/stdlib/web/httpd/http2.rs:credit_back `(back > 0 && back >= i64::from(window / 2)).then_some(back as u32)` -> `Some(0)`
            // input: seed-2
            if let Err(rule) = judged {
                return m.fail(why!(
                    "RFC 9113's flow rules, the client's DATA: the server breaks {rule:?}"
                ));
            }
        }
        if let Some(flow) = m.send_flow.as_mut() {
            let judged = flow
                .check(&client_send, &mid_send, &SEND_RULES)
                .and_then(|()| flow.check(&server_send, &after_send, &SEND_RULES));
            // mutant: src/stdlib/web/httpd/http2.rs:sendable `.min(stream.max(0) as usize)` -> `.min(usize::MAX)`
            // input: seed-3
            if let Err(rule) = judged {
                return m.fail(why!(
                    "RFC 9113's flow rules, the server's DATA: the server breaks {rule:?}"
                ));
            }
        }

        // The GOAWAY rules on everything written so far.
        m.ending.cause = if m.server_failed || error.is_some() {
            goaway::Cause::Error
        } else {
            goaway::Cause::None
        };
        m.ending.acted.extend(
            seen.answered.iter().copied().chain(
                m.requests
                    .keys()
                    .copied()
                    .filter(|&id| m.requests[&id].status.is_some()),
            ),
        );
        m.ending.unread = m.block.as_ref().map(|b| b.stream);
        m.ending.live = if state.server.layer().lower().streams() == 0 {
            BTreeSet::new()
        } else {
            m.active().into_iter().collect()
        };
        // mutant: src/stdlib/web/httpd/http2.rs:Http2::close `let end_all = true;` -> `let end_all = false;`
        // input: seed-11
        if let Err(rule) = goaway::check(m.ending_before.as_ref(), &m.ending) {
            return m.fail(why!("RFC 9113's GOAWAY rules: the server breaks {rule:?}"));
        }
        m.ending_before = Some(m.ending.clone());

        // The additions: each error the server gave is one the client's
        // bytes justify, or one the RFC leaves to the server.
        for &(_, c) in &seen.goaways {
            // NO_ERROR: the server shuts down, or the client goes away (6.8).
            let goodbye = c == code::NO_ERROR && (state.shut || m.client_goaway || m.client_ended);
            let calm = c == code::ENHANCE_YOUR_CALM && m.client_resets > PENDING_RESETS;
            let timeout = c == code::SETTINGS_TIMEOUT
                && m.waited
                && m.server_settings_acked < m.server_settings_sent;
            let called = m.allow_conn.has(c)
                || judged.stream_frame.is_some()
                || !judged.recv.is_empty()
                || !judged.send.is_empty();
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::fail `self.finish(env, error.code);` -> `self.finish(env, ErrorCode::InternalError);`
            // input: seed-4
            if !(goodbye || calm || timeout || called) {
                return m.fail(why!(
                    "5.4.1: a GOAWAY that nothing the client did calls for, code {c}"
                ));
            }
            if !goodbye {
                m.excused |= called || timeout || calm;
            }
        }
        for &(stream, c) in &seen.resets {
            let s = m.requests.get(&stream);
            let finished = c == code::NO_ERROR && s.is_some_and(|s| s.response_ended);
            let stalled = s.is_some_and(|s| s.send <= 0) || m.send_conn <= 0;
            let cancel = c == code::CANCEL && m.waited && stalled;
            let calm = c == code::ENHANCE_YOUR_CALM && m.client_resets > PENDING_RESETS;
            let allowed = m.allow_stream.get(&stream).is_some_and(|a| a.has(c));
            let reaction = judged.stream_frame.is_some_and(|f| f.stream == stream)
                || judged.recv.iter().chain(&judged.send).any(|f| {
                    matches!(f, flow::Frame::Data { stream: s, .. } | flow::Frame::WindowUpdate { stream: s, .. } if *s == stream)
                });
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::written `self.write_reset(env, id, ErrorCode::NoError);` -> `self.write_reset(env, id, ErrorCode::ProtocolError);`
            // input: seed-8
            if !(finished || cancel || calm || allowed || reaction) {
                return m.fail(why!(
                    "5.4.2: a RST_STREAM that nothing the client did calls for, code {c} on stream {stream}"
                ));
            }
        }
        // Each need of the additions is met.
        let mut pings = seen.ping_acks.clone();
        for need in std::mem::take(&mut m.needs) {
            match need {
                Need::Conn(codes) => {
                    let goaway = seen.goaways.iter().any(|&(_, c)| codes.has(c));
                    // 3.4: after a bad preface the GOAWAY may be left out.
                    let quiet = m.preface < PREFACE.len() && ended;
                    // mutant: src/stdlib/web/httpd/http2.rs:Http2::fail `self.finish(env, error.code);` -> `{}`
                    // input: seed-4
                    if !(ended && goaway || quiet) {
                        return m.fail(why!(
                            "4.2, 6: the connection error a frame's layout calls for did not come: {codes:?}"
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
                            "8.1.1: the stream error a malformed request calls for did not come: {codes:?} on stream {stream}"
                        ));
                    }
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
        // or the client's own end.
        // mutant: src/stdlib/web/httpd/http2.rs:Http2::advance `if self.phase == Phase::Open && drained && self.peer_ended && self.input.is_none() {` -> `if self.phase == Phase::Open && drained && self.input.is_none() {`
        // input: seed-1
        if failed && !(m.excused || state.shut || m.client_ended || m.client_goaway) {
            return m.fail(why!(
                "liveness: the server closed a connection the client did nothing wrong on"
            ));
        }
        if failed {
            m.dead = true;
        }
        m.allow_conn = Codes::default();
        m.allow_stream.clear();
        m.waited = false;
        // Responses: each one whole is the RFC's answer to its request.
        for id in seen.ended_streams.clone() {
            if let Err(why) = check_response(&m.requests[&id], limits().body_timeout, m.now) {
                return m.fail(why);
            }
        }
        // `Lifecycle.tla`, `InFlightFinish`.
        if ended && state.shut && !m.excused && !m.client_ended {
            let pending = m
                .requests
                .iter()
                .any(|(&id, r)| owed(m, id, r) && !r.response_ended);
            // mutant: src/stdlib/web/httpd/http2.rs:Http2::advance `if self.phase == Phase::Open && self.draining && drained {` -> `if self.phase == Phase::Open && self.draining {`
            // input: seed-5
            if pending {
                return m.fail(why!(
                    "`InFlightFinish`: the connection closed after a shutdown with a request unanswered"
                ));
            }
        }
        // `Lifecycle.tla`, `SlotsMatchStreams`.
        if !m.dead {
            let layer = state.server.layer().lower().streams();
            let rfc = m.active().len();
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

/// The reaction the server's output shows to client frame `f` on `stream`,
/// read as the explorer's `http2_layer_streams` reads it, and the last
/// stream of a GOAWAY that went with it.
#[allow(clippy::too_many_arguments)]
fn reaction(
    m: &Model,
    f: &rfc::Frame,
    stream: u32,
    seen: &Seen,
    judged: &Judged,
    error: Option<(u32, u32)>,
    ended: bool,
    took: bool,
) -> (Reaction, Option<u32>) {
    if let Some((last, c)) = error {
        let _ = ended;
        return (Reaction::Connection(rfc::Code::of(c)), Some(last));
    }
    if let [(last, _)] = seen.goaways[..]
        && seen.resets.is_empty()
        && seen.answered.is_empty()
        && !took
    {
        return (Reaction::Drain, Some(last));
    }
    let reset = seen
        .resets
        .iter()
        .find(|&&(s, _)| s == stream)
        .map(|&(_, c)| c);
    // The reset of a malformed request is the server's own step after it
    // took the stream (8.1.1).
    // Unless the rules call for that reset themselves.
    let theirs = m.rules.as_ref().is_some_and(|r| {
        r.allowed(f)
            .contains(&Reaction::Reset(rfc::Code::ProtocolError))
    });
    let malformed = judged.malformed == Some(stream) && reset == Some(code::PROTOCOL) && !theirs;
    if let Some(c) = reset
        && !malformed
        && !seen.ended_streams.contains(&stream)
    {
        return (Reaction::Reset(rfc::Code::of(c)), None);
    }
    let active = m.rules.as_ref().is_some_and(|r| r.active(f.stream));
    let block = matches!(f.kind, Kind::Headers | Kind::Continuation);
    if block && !f.end_headers {
        return (Reaction::Wait, None);
    }
    let taken = took
        || malformed
        || seen.answered.contains(&stream)
        || matches!(f.kind, Kind::Data | Kind::Reset | Kind::WindowUpdate) && active
        || block && active;
    if taken {
        return (Reaction::Take, None);
    }
    (Reaction::Drop, None)
}

/// How many RST_STREAMs a client sends before the server may answer with
/// ENHANCE_YOUR_CALM: the layer's documented limit of 20 resets of streams
/// it has not taken in, which no client reaches with fewer.
const PENDING_RESETS: usize = 20;

/// Whether the server owes stream `id` its response: a whole, well-formed
/// request that neither side reset, at or below the server's GOAWAY.
fn owed(m: &Model, id: u32, r: &Request) -> bool {
    let below = m.ending.out.goaway_last().is_none_or(|last| id <= last);
    r.ended && !r.malformed && !r.client_reset && !r.server_reset && below
}

/// A finished response against its request: the echo of what the client
/// sent for a whole, well-formed request; 408 for a request that took too
/// long; a client error for a malformed one.
fn check_response(r: &Request, body_timeout: Duration, now: u64) -> Result<(), Why> {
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
                self.read(state, Judged::default());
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
                self.read(state, Judged::default());
            }
            Choice::End => {
                if !state.ended {
                    state.ended = true;
                    let m = &mut state.model;
                    m.client_ended = true;
                    // A connection that ends inside a frame or a field block
                    // ends in a protocol error (4.1, 4.3).
                    if m.preface > 0 && m.preface < PREFACE.len()
                        || !m.pending.is_empty()
                        || m.block.is_some()
                    {
                        m.allow_conn = m.allow_conn.with(Codes::of(&[code::PROTOCOL]));
                    }
                    // The part of a frame the client sent goes before its end.
                    let part = std::mem::take(&mut m.pending);
                    if !part.is_empty() {
                        state
                            .server
                            .push(&part)
                            .expect("the server's driver never fails");
                    }
                    state.server.end().expect("the server's driver never fails");
                }
                self.read(state, Judged::default());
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
            || m.dead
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
        for (&id, r) in &m.requests {
            let sending = matches!(m.state(id), rfc::State::Open | rfc::State::HalfClosedRemote);
            if sending && room(r.send) > 0 {
                bytes.extend(frame(ty::WINDOW_UPDATE, 0, id, &room(r.send).to_be_bytes()));
            }
        }
        if !bytes.is_empty() {
            self.send(state, &bytes);
        }
        self.check(state)?;
        let m = &state.model;
        for (&id, r) in &m.requests {
            let open = owed(m, id, r);
            // mutant: src/stdlib/web/httpd/http2/respond.rs:Respond::dispatch `Reply::Now(response) => self.made(env, response, false),` -> `Reply::Now(_) => {}`
            // input: seed-1
            ensure!(
                !open || r.response_ended,
                "`ResponsesEnd`: a whole, well-formed request got no whole response, stream {id}"
            );
        }
        // Each window the client sends in is open again: on the connection,
        // and on each stream still open to it.
        let shut = m.recv_conn <= 0
            || m.requests.iter().any(|(&id, r)| {
                matches!(m.state(id), rfc::State::Open | rfc::State::HalfClosedLocal) && r.recv <= 0
            });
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
            (m.last_client + 2).min(MAX_ID - 1)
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
            (m.last_client + 2).min(MAX_ID - 1)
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
    // 10: a request answered, then another whose body takes most of the
    // connection's window: credit back for the second.
    seeds.push(menu(&[0, 0, 1, 4, 5, 12, 12, 12]));
    // 11: an open request, then DATA on stream 0, a connection error.
    seeds.push(menu(&[0, 0, 1, 5, 10]));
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
