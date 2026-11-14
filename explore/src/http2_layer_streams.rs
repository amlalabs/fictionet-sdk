//! RFC 9113's stream rules on the production server connection, `Http2`.
//!
//! The client sends any frame of an alphabet: DATA, HEADERS, CONTINUATION,
//! PRIORITY, RST_STREAM, WINDOW_UPDATE, PUSH_PROMISE, an unknown type, the
//! acknowledgment of the server's PING and GOAWAY, on client streams, an
//! even stream and the connection, with END_STREAM and END_HEADERS on or
//! off, and with what may be wrong with each: a priority on its own
//! stream, a PRIORITY of the wrong length, a header list over the server's
//! limit, a block HPACK cannot decode. Each frame is encoded on the wire
//! and delivered through [`Layer::on_event`]. The harness reads what the
//! connection writes (frames, resets, GOAWAY, a 431) and what it hands its
//! children (streams opened, bodies, ends, closes), names the reaction,
//! and calls the one judge, [`Streams::receive`], written from the RFC.
//!
//! The environment's other moves are choices too: a stream's child answers
//! (its response's END_STREAM), a child resets its stream, the children
//! refuse a new stream on a stream that may be refused, graceful shutdown
//! begins, and time moves to the connection's next deadline when it has
//! one. Each is judged as the RFC's server step it is, and after every
//! step the streams the connection has open, and whether each one's
//! request ended, must be the ones the RFC's state has open and half
//! closed ([`Streams::maps`]).
//!
//! The key is the connection's whole state ([`Http2Key`], with the storage
//! graph it shares), the RFC's state, the children's handles, what the
//! client still holds of a header block, both HPACK tables the harness
//! decodes with, the frames left to send, and what broke, if anything.

use crate::http2_stream_rules::{
    Broken, Code, Flaw, Frame, Kind, Reaction, Rule, State as Rfc, Streams,
};
use crate::{Bounds, Ceiling, Model, Report, StateKey, Verdict, explore};
use fictionet::stdlib::layer::{
    Admit, Budget, Child, ChildId, Chunk, Closing, Discard, Env, Layer, MuxEvent, ScopeSource,
    StreamCommand, StreamEvent, Timetable,
};
use fictionet::stdlib::protocols::fields::Fields;
use fictionet::stdlib::protocols::{hpack, http1, http2 as wire};
use fictionet::stdlib::web::httpd::{
    ExchangeCommand, ExchangeEvent, Http2, Http2Control, Http2Key, Http2Timer, Limits, ResponseHead,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};
use fictionet_buf::{BudgetKey, Exploration, StorageKey};

/// The header list limit the server announces: the most decoded bytes a
/// request's or trailers' fields may come to (RFC 9113 section 6.5.2).
pub const LIST_LIMIT: usize = 400;

/// One of the base configurations of the stream rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Setup {
    /// Client streams 1 and 3 and the even stream 2, one stream at a time,
    /// four frames of every kind, graceful shutdown.
    Base,
    /// As `Base`, after an HTTP/1 `Upgrade: h2c`: stream 1 begins half
    /// closed (remote).
    H2c,
    /// Streams 1, 3 and 5, two at once; no even stream, push, unknown
    /// frame or undecodable block.
    Two,
    /// Header blocks: five frames of the kinds a block can meet, no
    /// graceful shutdown.
    Cont,
    /// A run of CONTINUATION: seven frames of HEADERS and CONTINUATION on
    /// stream 1, long enough to pass [`CONTINUATION_RUN`].
    Run,
}

/// What a setup lets the client and the environment do.
struct Shape {
    odd: &'static [u32],
    even: &'static [u32],
    max_open: u32,
    frames: u8,
    kinds: &'static [Kind],
    headers: &'static [Flaw],
    continuations: &'static [Flaw],
    priorities: &'static [Flaw],
    /// Streams whose new stream the children may refuse.
    refusable: &'static [u32],
    /// Streams whose child may reset them for a cause of its own.
    reset_by_child: &'static [u32],
    shutdown: bool,
    h2c: bool,
}

const ALL_KINDS: [Kind; 10] = [
    Kind::Data,
    Kind::Headers,
    Kind::Continuation,
    Kind::Priority,
    Kind::Reset,
    Kind::WindowUpdate,
    Kind::PushPromise,
    Kind::Unknown,
    Kind::PingAck,
    Kind::Goaway,
];
const ALL_HEADERS: [Flaw; 4] = [
    Flaw::None,
    Flaw::SelfDependent,
    Flaw::OverList,
    Flaw::Undecodable,
];
const ALL_PRIORITIES: [Flaw; 3] = [Flaw::None, Flaw::Length, Flaw::SelfDependent];

impl Setup {
    fn shape(self) -> Shape {
        let base = Shape {
            odd: &[1, 3],
            even: &[2],
            max_open: 1,
            frames: 4,
            kinds: &ALL_KINDS,
            headers: &ALL_HEADERS,
            continuations: &[Flaw::None, Flaw::Undecodable],
            priorities: &ALL_PRIORITIES,
            refusable: &[1],
            reset_by_child: &[3],
            shutdown: true,
            h2c: false,
        };
        match self {
            Setup::Base => base,
            Setup::H2c => Shape { h2c: true, ..base },
            Setup::Two => Shape {
                odd: &[1, 3, 5],
                even: &[],
                max_open: 2,
                kinds: &[
                    Kind::Data,
                    Kind::Headers,
                    Kind::Continuation,
                    Kind::Priority,
                    Kind::Reset,
                    Kind::WindowUpdate,
                    Kind::PingAck,
                    Kind::Goaway,
                ],
                headers: &[Flaw::None, Flaw::SelfDependent, Flaw::OverList],
                continuations: &[Flaw::None],
                priorities: &[Flaw::None, Flaw::Length],
                reset_by_child: &[3, 5],
                ..base
            },
            Setup::Cont => Shape {
                frames: 5,
                kinds: &[
                    Kind::Data,
                    Kind::Headers,
                    Kind::Continuation,
                    Kind::Priority,
                    Kind::Reset,
                ],
                priorities: &[Flaw::None, Flaw::Length],
                shutdown: false,
                ..base
            },
            Setup::Run => Shape {
                odd: &[1],
                even: &[],
                frames: CONTINUATION_RUN + 2,
                kinds: &[Kind::Headers, Kind::Continuation],
                headers: &[Flaw::None],
                continuations: &[Flaw::None],
                priorities: &[],
                refusable: &[],
                reset_by_child: &[],
                shutdown: false,
                ..base
            },
        }
    }
}

/// The frames of `shape`'s alphabet, as the client may send them.
fn alphabet(shape: &Shape, decodable_only: bool, out: &mut Vec<Frame>) {
    let ids: Vec<u32> = shape.odd.iter().chain(shape.even).copied().collect();
    let first = shape.odd[0];
    let keep = |flaw: &&Flaw| !(decodable_only && **flaw == Flaw::Undecodable);
    for &kind in shape.kinds {
        let frame = |stream, end_stream, end_headers, flaw| Frame {
            kind,
            stream,
            end_stream,
            end_headers,
            flaw,
        };
        match kind {
            Kind::Data => {
                for &id in &ids {
                    for end in [false, true] {
                        out.push(frame(id, end, false, Flaw::None));
                    }
                }
            }
            Kind::Headers => {
                for &id in &ids {
                    for end in [false, true] {
                        for done in [false, true] {
                            for &flaw in shape.headers.iter().filter(keep) {
                                out.push(frame(id, end, done, flaw));
                            }
                        }
                    }
                }
            }
            Kind::Continuation => {
                for &id in &ids {
                    for done in [false, true] {
                        for &flaw in shape.continuations.iter().filter(keep) {
                            out.push(frame(id, false, done, flaw));
                        }
                    }
                }
            }
            Kind::Priority => {
                for &id in &ids {
                    for &flaw in shape.priorities {
                        out.push(frame(id, false, false, flaw));
                    }
                }
            }
            Kind::Reset | Kind::WindowUpdate => {
                for &id in &ids {
                    out.push(frame(id, false, false, Flaw::None));
                }
            }
            Kind::PushPromise | Kind::Unknown => out.push(frame(first, false, true, Flaw::None)),
            Kind::PingAck | Kind::Goaway => out.push(frame(0, false, false, Flaw::None)),
        }
    }
}

// ---------------------------------------------------------------------------
// The client's frames on the wire

/// A field the client adds to the dynamic table: a literal with
/// incremental indexing and a new name, `x: y`. Every block that is decoded
/// adds one, so a decoder that skips a block falls out of step.
const INSERT: [u8; 5] = [0x40, 1, b'x', 1, b'y'];
/// `:method GET`, `:scheme http`, `:path /`, from the static table.
const REQUEST: [u8; 3] = [0x82, 0x86, 0x84];
/// `accept-encoding: gzip, deflate` from the static table: 60 bytes of the
/// header list for one byte of the block.
const LONG: u8 = 0x90;
/// Fields past [`LIST_LIMIT`] on top of any request or trailers.
const OVER: usize = 8;
/// Indexed field 0, which HPACK refuses.
const UNDECODABLE: [u8; 1] = [0x80];

/// The header block fragment a frame with `flaw` carries: a request's
/// fields when it opens a stream (`request`), trailers otherwise.
fn fragment(kind: Kind, flaw: Flaw, request: bool) -> Vec<u8> {
    if flaw == Flaw::Undecodable {
        return UNDECODABLE.to_vec();
    }
    let mut out = Vec::new();
    if kind == Kind::Headers && request {
        out.extend(REQUEST);
    }
    out.extend(INSERT);
    if flaw == Flaw::OverList {
        out.extend([LONG; OVER]);
    }
    out
}

/// A frame: its header and payload.
pub fn framed(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend(stream.to_be_bytes());
    bytes.extend(payload);
    bytes
}

/// Frame `f` on the wire, with the header block fragment it carries, if
/// any. A HEADERS that opens a stream (`request`) carries a request; one
/// on a stream already used, trailers. A PING acknowledgment echoes
/// `opaque`.
pub fn encode(f: &Frame, request: bool, opaque: [u8; 8]) -> (Vec<u8>, Option<Vec<u8>>) {
    let s = f.stream;
    let es = u8::from(f.end_stream);
    let eh = u8::from(f.end_headers) << 2;
    match f.kind {
        Kind::Data => (framed(0, es, s, b"x"), None),
        Kind::Headers => {
            let fragment = fragment(Kind::Headers, f.flaw, request);
            let mut payload = Vec::new();
            let mut flags = es | eh;
            if f.flaw == Flaw::SelfDependent {
                flags |= 0x20;
                payload.extend(s.to_be_bytes());
                payload.push(15);
            }
            payload.extend(&fragment);
            (framed(1, flags, s, &payload), Some(fragment))
        }
        Kind::Continuation => {
            let fragment = fragment(Kind::Continuation, f.flaw, false);
            (framed(9, eh, s, &fragment), Some(fragment))
        }
        Kind::Priority => {
            let payload: Vec<u8> = match f.flaw {
                Flaw::Length => vec![0; 4],
                Flaw::SelfDependent => s.to_be_bytes().into_iter().chain([15]).collect(),
                _ => vec![0, 0, 0, 0, 15],
            };
            (framed(2, 0, s, &payload), None)
        }
        // CANCEL.
        Kind::Reset => (framed(3, 0, s, &[0, 0, 0, 8]), None),
        Kind::WindowUpdate => (framed(8, 0, s, &[0, 0, 0, 1]), None),
        Kind::PushPromise => {
            let fragment = INSERT.to_vec();
            let mut payload = vec![0, 0, 0, 2];
            payload.extend(&fragment);
            (framed(5, eh, s, &payload), Some(fragment))
        }
        Kind::Unknown => (framed(0x20, 0, s, &[]), None),
        Kind::PingAck => (framed(6, 1, 0, &opaque), None),
        Kind::Goaway => (framed(7, 0, 0, &[0; 8]), None),
    }
}

/// What the client holds of the header block in progress, as the RFC
/// reads its frames, and the table of a decoder that decodes every block
/// the RFC says is complete.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Reference {
    block: Vec<u8>,
    table: hpack::Table,
}

impl Reference {
    /// Frame `f`, with `fragment`, goes out while `rules` is as it was
    /// before the frame. Returns whether the frame completed a block.
    pub fn send(&mut self, rules: &Streams, f: &Frame, fragment: Option<&[u8]>) -> bool {
        let continues = match rules.block() {
            Some(stream) => f.kind == Kind::Continuation && f.stream == stream,
            None => f.kind == Kind::Headers,
        };
        if !continues {
            return false;
        }
        if rules.block().is_none() {
            self.block.clear();
        }
        self.block.extend(fragment.unwrap_or_default());
        if !rules.completes(f) {
            return false;
        }
        let mut fields = Fields::new();
        // A block HPACK cannot decode clears the table; an endpoint must
        // end the connection after one, so nothing compares it after.
        let _ = self.table.decode_block(
            self.block.as_slice(),
            &mut fields,
            &Budget::unlimited(),
            usize::MAX,
        );
        self.block.clear();
        true
    }

    /// Whether `table` holds what decoding every complete block gives.
    pub fn decoded(&self, table: &hpack::Table) -> bool {
        &self.table == table
    }
}

// ---------------------------------------------------------------------------
// The exploration

/// RFC 9113's stream rules on the production `Http2`, in one setup, with
/// one of its rules broken or none.
pub struct H2Streams {
    /// The configuration.
    pub setup: Setup,
    /// The rule of the connection broken, if any.
    pub control: Http2Control,
    /// The client sends no block HPACK cannot decode.
    pub decodable_only: bool,
    /// Moves made before the exploration starts, to split it by its first
    /// moves ([`H2Streams::explore_in_pieces`]). Empty explores from the
    /// connection's start.
    pub prefix: Vec<Choice>,
    /// How many frames the client sends, if not as many as the setup has:
    /// a control finds its broken rule within fewer, in a smaller space.
    pub frames: Option<u8>,
    /// Whether [`Rule::Refines`] is checked. A control leaves it out, as
    /// any rule it breaks breaks that one too, so its rule is the one found.
    pub refines: bool,
}

/// One thing the client or the environment does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// The client sends a frame; with `refuse`, the children refuse the
    /// stream it opens.
    Send {
        /// The frame.
        frame: Frame,
        /// The children refuse a stream it opens.
        refuse: bool,
    },
    /// Stream `id`'s child answers with a response that ends at once.
    Answer(u32),
    /// Stream `id`'s child resets it for a cause of its own.
    ChildReset(u32),
    /// Graceful shutdown begins.
    Shutdown,
    /// Time moves to the connection's next deadline.
    Tick,
}

/// A stream the connection opened for a child, as the children see it.
struct Open {
    stream: u32,
    child: Child,
    /// The request ended: its head ended it, or its end came up.
    ended: bool,
}

/// The production connection with its children and client.
pub struct State {
    connection: Http2,
    budget: Budget,
    now: Instant,
    /// The connection's armed timers.
    timers: Timetable<Http2Timer>,
    rules: Streams,
    children: Vec<Open>,
    /// What the server wrote that is not a whole frame yet.
    output: Vec<u8>,
    /// The client's decoder of the server's header blocks.
    responses: hpack::Table,
    reference: Reference,
    remaining: u8,
    /// CONTINUATION frames the client sent in a row, last.
    run: u8,
    /// The opaque of the server's last PING.
    ping: [u8; 8],
    shutdown: bool,
    broken: Option<Found>,
}

/// The armed timers, each relative to now, and a refusal not yet taken.
type Armed = (Vec<(i128, Http2Timer)>, Option<(&'static str, i128, i128)>);

/// Everything in [`State`] that changes what may come next.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    connection: Http2Key,
    budget: BudgetKey,
    storage: StorageKey,
    rules: Streams,
    children: Vec<(u32, ChildId, bool)>,
    output: Vec<u8>,
    responses: hpack::Table,
    reference: Reference,
    remaining: u8,
    run: u8,
    ping: [u8; 8],
    timers: Armed,
    shutdown: bool,
    broken: Option<Found>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let mut storage = Exploration::default();
        Key {
            connection: self.connection.exploration_key(&mut storage, self.now),
            budget: storage.budget(&self.budget),
            storage: storage.finish(),
            rules: self.rules.clone(),
            children: self
                .children
                .iter()
                .map(|open| (open.stream, open.child.id(), open.ended))
                .collect(),
            output: self.output.clone(),
            responses: self.responses.clone(),
            reference: self.reference.clone(),
            remaining: self.remaining,
            run: self.run,
            ping: self.ping,
            timers: self.timers.exploration_key(self.now),
            shutdown: self.shutdown,
            broken: self.broken.clone(),
        }
    }

    fn clock(&self) -> Instant {
        self.now
    }
}

/// A frame the server wrote.
struct Written {
    kind: u8,
    flags: u8,
    stream: u32,
    payload: Vec<u8>,
}

/// What a child heard.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Heard {
    Data,
    End,
    Closed,
}

/// What the connection did in one step.
#[derive(Default)]
struct Seen {
    frames: Vec<Written>,
    /// Streams opened for a child, whether or not the children took them.
    opened: Vec<u32>,
    /// What each stream's child heard.
    heard: Vec<(u32, Heard)>,
    /// The connection ended.
    ended: bool,
}

impl Seen {
    fn goaways(&self) -> Vec<(u32, u32)> {
        self.frames
            .iter()
            .filter(|f| f.kind == 7 && f.payload.len() >= 8)
            .map(|f| {
                let word =
                    |at: usize| u32::from_be_bytes(f.payload[at..at + 4].try_into().unwrap());
                (word(0) & wire::MAX_WINDOW, word(4))
            })
            .collect()
    }

    fn resets(&self) -> Vec<(u32, Code)> {
        self.frames
            .iter()
            .filter(|f| f.kind == 3 && f.payload.len() == 4)
            .map(|f| {
                let code = u32::from_be_bytes(f.payload[..4].try_into().unwrap());
                (f.stream, Code::of(code))
            })
            .collect()
    }
}

/// The child credit each child grants, as an exchange that reads does.
const CREDIT: u64 = Http2::WINDOW;

impl H2Streams {
    fn limits(&self) -> Limits {
        let shape = self.setup.shape();
        Limits {
            head: http1::Limits {
                head: LIST_LIMIT,
                ..http1::Limits::default()
            },
            streams: shape.max_open,
            ..Limits::default()
        }
    }

    /// Runs the connection until it does nothing more: what it writes is
    /// taken and written at once, and what it hands up is taken by the
    /// children. A stream opened in this step is `opens`; with `refuse`,
    /// the children refuse it.
    fn pump(&self, s: &mut State, seen: &mut Seen, opens: u32, refuse: bool) {
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut discard = Discard;
        loop {
            let mut moved = false;
            let mut env = Env::new(s.now, &entropy, &s.budget, &mut discard, &mut s.timers);
            while s.connection.advance(&mut env).unwrap() {
                moved = true;
            }
            while let Some(command) = s.connection.take_command(&mut env) {
                moved = true;
                match command {
                    StreamCommand::Write(chunk) => {
                        s.output.extend_from_slice(&chunk);
                        let n = chunk.len() as u64;
                        drop(chunk);
                        let taken = s
                            .connection
                            .on_event(&mut env, StreamEvent::Written(n))
                            .unwrap();
                        assert!(matches!(taken, Admit::Taken));
                    }
                    StreamCommand::End => seen.ended = true,
                    other => panic!("the connection asked its transport for {other:?}"),
                }
            }
            while let Some(event) = s.connection.take_event() {
                moved = true;
                match event {
                    MuxEvent::Opened(child, opening, _) => {
                        seen.opened.push(opens);
                        let grant = s.connection.on_command(&mut env, child.grant(CREDIT));
                        assert!(matches!(grant.unwrap(), Admit::Taken));
                        if refuse && self.setup.shape().refusable.contains(&opens) {
                            let close = child.close(Closing::Prohibited);
                            assert!(matches!(
                                s.connection.on_command(&mut env, close).unwrap(),
                                Admit::Taken
                            ));
                        } else {
                            s.children.push(Open {
                                stream: opens,
                                child,
                                ended: opening.ended,
                            });
                        }
                    }
                    MuxEvent::Child(id, event) => {
                        let Some(at) = s.children.iter().position(|o| o.child.id() == id) else {
                            continue;
                        };
                        let stream = s.children[at].stream;
                        match event {
                            ExchangeEvent::Data(_) => seen.heard.push((stream, Heard::Data)),
                            ExchangeEvent::Trailers(_) | ExchangeEvent::End => {
                                s.children[at].ended = true;
                                seen.heard.push((stream, Heard::End));
                            }
                            ExchangeEvent::Closed { .. } => {
                                s.children.remove(at);
                                seen.heard.push((stream, Heard::Closed));
                            }
                            ExchangeEvent::Overflow(_) | ExchangeEvent::Written(_) => {}
                        }
                    }
                    MuxEvent::Closed(id) => {
                        if let Some(at) = s.children.iter().position(|o| o.child.id() == id) {
                            let stream = s.children.remove(at).stream;
                            seen.heard.push((stream, Heard::Closed));
                        }
                    }
                    MuxEvent::Credit(..) => {}
                    MuxEvent::Control(never) => match never {},
                }
            }
            if !moved {
                break;
            }
        }
        while s.output.len() >= wire::HEADER_LEN {
            let n = (usize::from(s.output[0]) << 16)
                | (usize::from(s.output[1]) << 8)
                | usize::from(s.output[2]);
            if s.output.len() < wire::HEADER_LEN + n {
                break;
            }
            let frame: Vec<u8> = s.output.drain(..wire::HEADER_LEN + n).collect();
            seen.frames.push(Written {
                kind: frame[3],
                flags: frame[4],
                stream: u32::from_be_bytes(frame[5..9].try_into().unwrap()) & wire::MAX_WINDOW,
                payload: frame[wire::HEADER_LEN..].to_vec(),
            });
        }
    }

    /// The `:status` of each response the server began in `seen`, with its
    /// stream and END_STREAM, read with the client's decoder.
    fn responses(s: &mut State, seen: &Seen) -> Vec<(u32, Vec<u8>, bool)> {
        let mut out = Vec::new();
        let mut block: Option<(u32, bool, Vec<u8>)> = None;
        for f in &seen.frames {
            match f.kind {
                1 => {
                    let padded = f.flags & 8 != 0;
                    let pad = if padded { usize::from(f.payload[0]) } else { 0 };
                    let mut start = usize::from(padded);
                    if f.flags & 0x20 != 0 {
                        start += 5;
                    }
                    let fragment = f.payload[start..f.payload.len() - pad].to_vec();
                    block = Some((f.stream, f.flags & 1 != 0, fragment));
                }
                9 => {
                    if let Some((_, _, bytes)) = &mut block {
                        bytes.extend(&f.payload);
                    }
                }
                _ => continue,
            }
            if f.flags & 4 != 0
                && let Some((stream, end, bytes)) = block.take()
            {
                let mut fields = Fields::new();
                s.responses
                    .decode_block(
                        bytes.as_slice(),
                        &mut fields,
                        &Budget::unlimited(),
                        usize::MAX,
                    )
                    .expect("the server's header block decodes");
                let status = fields
                    .iter()
                    .find(|(name, _)| name == b":status")
                    .map(|(_, value)| value.to_vec())
                    .unwrap_or_default();
                out.push((stream, status, end));
            }
        }
        out
    }

    /// The reaction `seen` shows to frame `f`, the last stream of a GOAWAY
    /// sent with it, and whether the connection ended after. `None` if what
    /// the server did is no one reaction.
    fn reaction(
        s: &mut State,
        f: &Frame,
        stream: u32,
        seen: &Seen,
    ) -> Option<(Reaction, Option<u32>)> {
        let goaways = seen.goaways();
        let resets = seen.resets();
        let responses = Self::responses(s, seen);
        if let Some(&(last, code)) = goaways.iter().find(|&&(_, code)| code != 0) {
            // A connection error: GOAWAY, then the end.
            return (goaways.len() == 1 && seen.ended)
                .then_some((Reaction::Connection(Code::of(code)), Some(last)));
        }
        if let [(last, _)] = goaways[..] {
            let quiet = resets.is_empty() && responses.is_empty() && seen.opened.is_empty();
            return quiet.then_some((Reaction::Drain, Some(last)));
        }
        if !goaways.is_empty() {
            return None;
        }
        // Everything else concerns the frame's stream alone.
        let elsewhere = resets.iter().any(|&(id, _)| id != stream)
            || responses.iter().any(|(id, ..)| *id != stream)
            || seen.heard.iter().any(|&(id, _)| id != stream);
        if elsewhere || resets.len() > 1 || responses.len() > 1 {
            return None;
        }
        let reset = resets.first().map(|&(_, code)| code);
        if let Some((_, status, end)) = responses.first() {
            return (status.as_slice() == b"431" && *end)
                .then_some((Reaction::Refused431(reset), None));
        }
        if let Some(code) = reset {
            return Some((Reaction::Reset(code), None));
        }
        let taken = !seen.opened.is_empty()
            || seen
                .heard
                .iter()
                .any(|&(_, heard)| heard != Heard::Closed || f.kind == Kind::Reset);
        if taken {
            return Some((Reaction::Take, None));
        }
        if matches!(f.kind, Kind::Headers | Kind::Continuation) && !f.end_headers {
            return Some((Reaction::Wait, None));
        }
        // WINDOW_UPDATE on a stream the server sends on changes nothing it
        // writes: taken; on any other, discarded.
        if f.kind == Kind::WindowUpdate && s.rules.active(f.stream) {
            return Some((Reaction::Take, None));
        }
        Some((Reaction::Drop, None))
    }

    /// The server's own steps in `seen`, after a step of the environment:
    /// each RST_STREAM a reset of the server's, each GOAWAY a GOAWAY,
    /// END_STREAM on a response the end of the server's half, and the end
    /// of the connection.
    fn server_steps(
        s: &mut State,
        seen: &Seen,
        responses: &[(u32, Vec<u8>, bool)],
    ) -> Result<(), Failure> {
        let resets = seen.resets();
        for (stream, status, end) in responses {
            if !end || status.as_slice() != b"200" {
                return Err(Failure::Unnamed);
            }
            let reset = resets.iter().any(|(id, _)| id == stream);
            s.rules.finish(*stream, reset)?;
        }
        for &(stream, _) in &resets {
            if !responses.iter().any(|(id, ..)| *id == stream) {
                s.rules.reset(stream)?;
            }
        }
        for (last, code) in seen.goaways() {
            if code != 0 {
                return Err(Failure::Unnamed);
            }
            s.rules.goaway(last)?;
        }
        if let Some(ping) = seen.frames.iter().find(|f| f.kind == 6 && f.flags & 1 == 0) {
            s.ping.copy_from_slice(&ping.payload[..8]);
        }
        if seen.ended {
            s.rules.end()?;
        }
        Ok(())
    }

    fn step(&self, s: &mut State, choice: Choice) -> Result<(), Failure> {
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut discard = Discard;
        let mut seen = Seen::default();
        match choice {
            Choice::Send { frame, refuse } => {
                s.remaining -= 1;
                let request = s.rules.state(frame.stream) == Rfc::Idle;
                let (bytes, fragment) = encode(&frame, request, s.ping);
                let stream = s.rules.block().unwrap_or(frame.stream);
                let completes = s.reference.send(&s.rules, &frame, fragment.as_deref());
                {
                    let mut env = Env::new(s.now, &entropy, &s.budget, &mut discard, &mut s.timers);
                    let taken = s
                        .connection
                        .on_event(&mut env, StreamEvent::Data(Chunk::unpaid(bytes)))
                        .unwrap();
                    assert!(
                        matches!(taken, Admit::Taken),
                        "an open connection takes the client's frame"
                    );
                }
                self.pump(s, &mut seen, stream, refuse);
                let decoded = completes && s.reference.decoded(s.connection.exploration_table());
                let Some((reaction, goaway)) = Self::reaction(s, &frame, stream, &seen) else {
                    return Err(Failure::Unnamed);
                };
                s.rules
                    .receive(&frame, reaction, decoded, goaway, &Rule::ALL)?;
                s.run = if frame.kind == Kind::Continuation {
                    s.run + 1
                } else {
                    0
                };
                if s.run > CONTINUATION_RUN
                    && reaction != Reaction::Connection(Code::EnhanceYourCalm)
                {
                    return Err(Failure::ContinuationRun);
                }
                if seen.ended && !matches!(reaction, Reaction::Connection(_)) {
                    s.rules.end()?;
                }
                if let Some(ping) = seen.frames.iter().find(|f| f.kind == 6 && f.flags & 1 == 0) {
                    s.ping.copy_from_slice(&ping.payload[..8]);
                }
            }
            Choice::Answer(id) | Choice::ChildReset(id) => {
                let at = s
                    .children
                    .iter()
                    .position(|o| o.stream == id)
                    .expect("a child to act");
                let command = if let Choice::Answer(_) = choice {
                    ExchangeCommand::Head(Box::new(ResponseHead {
                        status: http::StatusCode::OK,
                        headers: http::HeaderMap::new(),
                        end: true,
                    }))
                } else {
                    ExchangeCommand::Reset(wire::ErrorCode::Cancel)
                };
                {
                    let mut env = Env::new(s.now, &entropy, &s.budget, &mut discard, &mut s.timers);
                    let command = s.children[at].child.send(command);
                    let taken = s.connection.on_command(&mut env, command).unwrap();
                    assert!(matches!(taken, Admit::Taken));
                }
                self.pump(s, &mut seen, 0, false);
                let responses = Self::responses(s, &seen);
                let reset = seen.resets().iter().any(|&(stream, _)| stream == id);
                let answered = responses.iter().any(|(stream, ..)| *stream == id);
                let acted = match choice {
                    Choice::Answer(_) => answered,
                    _ => reset,
                };
                let closed = seen
                    .heard
                    .iter()
                    .any(|&(stream, heard)| stream == id && heard == Heard::Closed);
                if !acted || !closed {
                    return Err(Failure::Unnamed);
                }
                Self::server_steps(s, &seen, &responses)?;
            }
            Choice::Shutdown => {
                s.shutdown = true;
                s.connection.graceful_shutdown();
                self.pump(s, &mut seen, 0, false);
                let responses = Self::responses(s, &seen);
                Self::server_steps(s, &seen, &responses)?;
            }
            Choice::Tick => {
                s.now = s.timers.next().expect("a timer to reach");
                while let Some(timer) = s.timers.take_due(s.now) {
                    let mut env = Env::new(s.now, &entropy, &s.budget, &mut discard, &mut s.timers);
                    s.connection.on_timer(&mut env, timer).unwrap();
                }
                self.pump(s, &mut seen, 0, false);
                let responses = Self::responses(s, &seen);
                Self::server_steps(s, &seen, &responses)?;
            }
        }
        if s.timers.take_refused().is_some() {
            return Err(Failure::Unnamed);
        }
        if seen.opened.len() > 1 {
            return Err(Failure::Unnamed);
        }
        let children = &s.children;
        s.rules.maps(|id| {
            children
                .iter()
                .find(|open| open.stream == id)
                .map(|open| open.ended)
        })?;
        Ok(())
    }
}

/// Why a step failed.
enum Failure {
    /// It broke these rules.
    Rules(Broken),
    /// What the server did is no step the RFC names: no one reaction, or
    /// no step of a server. It breaks [`Rule::Refines`], and nothing after
    /// it can be judged.
    Unnamed,
    /// The server took a CONTINUATION past its promised run.
    ContinuationRun,
}

/// What a state found wrong.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Found {
    /// A step broke these rules of RFC 9113.
    Rules(Broken),
    /// The server took one more CONTINUATION in a row than
    /// [`CONTINUATION_RUN`] without ending the connection with
    /// ENHANCE_YOUR_CALM: its own promise, which RFC 9113 section 10.5
    /// allows and which bounds the work a block of tiny frames costs.
    ContinuationRun,
}

impl Found {
    /// Whether `rule` of RFC 9113 is among the rules broken.
    pub fn breaks(&self, rule: Rule) -> bool {
        matches!(self, Found::Rules(broken) if broken.breaks(rule))
    }
}

/// The CONTINUATION frames in a row the server promises to take before it
/// ends the connection with ENHANCE_YOUR_CALM, the count `Http2::begin` keeps:
/// the header limit in whole frames of 16,384 bytes plus a quarter, and at
/// least five. With the header limit of [`LIST_LIMIT`], five.
pub const CONTINUATION_RUN: u8 = 5;

impl From<Broken> for Failure {
    fn from(broken: Broken) -> Failure {
        Failure::Rules(broken)
    }
}

impl Model for H2Streams {
    type State = State;
    type Choice = Choice;
    type Violation = Found;

    fn start(&self) -> State {
        let shape = self.setup.shape();
        let scopes = ScopeSource::default();
        let mut connection = if shape.h2c {
            Http2::upgraded(&scopes, self.limits(), &[], http::Request::new(()), None)
                .expect("no settings to refuse")
        } else {
            Http2::new(&scopes, self.limits())
        };
        connection.exploration_control(self.control);
        let ids: Vec<u32> = shape.odd.iter().chain(shape.even).copied().collect();
        let mut s = State {
            connection,
            budget: Budget::unlimited(),
            now: Instant::ZERO,
            timers: Timetable::new(),
            rules: Streams::new(&ids, shape.max_open as usize, shape.h2c),
            children: Vec::new(),
            output: Vec::new(),
            responses: hpack::Table::default(),
            reference: Reference::default(),
            remaining: self.frames.unwrap_or(shape.frames),
            run: 0,
            ping: [0; 8],
            shutdown: false,
            broken: None,
        };
        // The preface, SETTINGS, and the acknowledgment of the server's.
        let mut opening = wire::PREFACE.to_vec();
        opening.extend(framed(4, 0, 0, &[]));
        opening.extend(framed(4, 1, 0, &[]));
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut discard = Discard;
        {
            let mut env = Env::new(s.now, &entropy, &s.budget, &mut discard, &mut s.timers);
            let taken = s
                .connection
                .on_event(&mut env, StreamEvent::Data(Chunk::unpaid(opening)))
                .unwrap();
            assert!(matches!(taken, Admit::Taken));
        }
        let mut seen = Seen::default();
        self.pump(&mut s, &mut seen, 1, false);
        assert!(
            seen.goaways().is_empty() && !seen.ended,
            "the connection opens"
        );
        if let Err(broken) = s.rules.maps(|id| {
            s.children
                .iter()
                .find(|open| open.stream == id)
                .map(|open| open.ended)
        }) {
            s.broken = Some(Found::Rules(broken));
        }
        for &choice in &self.prefix {
            if s.broken.is_none() {
                self.apply(&mut s, choice);
            }
        }
        s
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        if s.broken.is_some() || !s.rules.up() || s.connection.exploration_closing() {
            return;
        }
        let shape = self.setup.shape();
        if s.remaining > 0 {
            let mut frames = Vec::new();
            alphabet(&shape, self.decodable_only, &mut frames);
            for frame in frames {
                out.push(Choice::Send {
                    frame,
                    refuse: false,
                });
                let opens = matches!(frame.kind, Kind::Headers | Kind::Continuation)
                    && frame.end_headers
                    && shape.refusable.contains(&frame.stream);
                if opens {
                    out.push(Choice::Send {
                        frame,
                        refuse: true,
                    });
                }
            }
        }
        for open in &s.children {
            out.push(Choice::Answer(open.stream));
            if shape.reset_by_child.contains(&open.stream) {
                out.push(Choice::ChildReset(open.stream));
            }
        }
        if shape.shutdown && !s.shutdown {
            out.push(Choice::Shutdown);
        }
        if s.timers.next().is_some() {
            out.push(Choice::Tick);
        }
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        match self.step(s, choice) {
            Ok(()) => {}
            Err(Failure::Unnamed) => {
                s.broken = Some(Found::Rules(Broken {
                    rules: vec![Rule::Refines],
                }));
            }
            Err(Failure::Rules(mut broken)) => {
                if !self.refines {
                    broken.rules.retain(|&rule| rule != Rule::Refines);
                }
                s.broken = (!broken.rules.is_empty()).then_some(Found::Rules(broken));
            }
            Err(Failure::ContinuationRun) => s.broken = Some(Found::ContinuationRun),
        }
    }

    fn check(&self, s: &State) -> Result<(), Found> {
        match &s.broken {
            Some(broken) => Err(broken.clone()),
            None => Ok(()),
        }
    }

    fn settled(&self, _: &State) -> bool {
        // The stream rules state no liveness: any state may be the last.
        true
    }
}

/// What exploring a configuration in pieces found.
pub struct Pieces {
    /// How many explorations ran.
    pub runs: usize,
    /// Their distinct states, added up.
    pub states: usize,
    /// Their transitions, added up.
    pub transitions: usize,
    /// The longest prefix explored from.
    pub deepest: usize,
    /// The first exploration whose verdict was not that every rule holds,
    /// with the prefix it started after.
    pub found: Option<(Vec<Choice>, Report<Choice, Found>)>,
}

impl H2Streams {
    /// Explores this configuration in pieces that each fit in `ceiling`
    /// states, and together cover it: from its start, and, for any piece
    /// that reaches the ceiling, once from after each of the moves its
    /// prefix allows next, one move longer. A piece is explored from the
    /// state after its prefix, which is checked like any other. Stops at
    /// the first piece with another verdict: a broken rule, or a ceiling
    /// reached by a piece that cannot be split.
    pub fn explore_in_pieces(&self, ceiling: usize) -> Pieces {
        let mut pieces = Pieces {
            runs: 0,
            states: 0,
            transitions: 0,
            deepest: 0,
            found: None,
        };
        let mut todo = vec![self.prefix.clone()];
        while let Some(prefix) = todo.pop() {
            let piece = H2Streams {
                setup: self.setup,
                control: self.control,
                decodable_only: self.decodable_only,
                prefix: prefix.clone(),
                frames: self.frames,
                refines: self.refines,
            };
            let report = explore(
                &piece,
                Bounds {
                    states: ceiling,
                    depth: usize::MAX,
                },
            );
            pieces.runs += 1;
            pieces.states += report.states;
            pieces.transitions += report.transitions;
            pieces.deepest = pieces.deepest.max(prefix.len());
            match report.verdict {
                Verdict::Holds => {}
                Verdict::Unfinished {
                    ceiling: Ceiling::States,
                } => {
                    let mut next = Vec::new();
                    piece.choices(&piece.start(), &mut next);
                    if next.is_empty() {
                        pieces.found = Some((prefix, report));
                        return pieces;
                    }
                    // In reverse, so the first move is explored first.
                    for choice in next.into_iter().rev() {
                        let mut longer = prefix.clone();
                        longer.push(choice);
                        todo.push(longer);
                    }
                }
                _ => {
                    pieces.found = Some((prefix, report));
                    return pieces;
                }
            }
        }
        pieces
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::http2_flow_rules::Rule as FlowRule;
    use crate::http2_layer_flow::{self as flow, Direction, Violation};

    fn run(control: Http2Control) -> H2Streams {
        H2Streams {
            setup: Setup::Run,
            control,
            decodable_only: false,
            prefix: Vec::new(),
            frames: None,
            refines: true,
        }
    }

    /// Seven frames of HEADERS and CONTINUATION on stream 1 reach the
    /// count past which the server ends the connection, and every rule
    /// and the promise hold.
    #[test]
    fn a_run_of_continuation_ends_the_connection_past_the_count() {
        let report = explore(
            &run(Http2Control::Correct),
            Bounds {
                states: 300_000,
                depth: usize::MAX,
            },
        );
        eprintln!("{report}");
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    /// With the count never firing, a seventh frame of the block is taken,
    /// and the promise breaks.
    #[test]
    fn a_count_that_never_fires_breaks_the_promise() {
        let report = explore(
            &run(Http2Control::TakesEveryContinuation),
            Bounds {
                states: 300_000,
                depth: usize::MAX,
            },
        );
        eprintln!("{report}");
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: Found::ContinuationRun,
                    ..
                }
            ),
            "{report}"
        );
    }

    /// DATA refused on a closed stream that gives its bytes back to the
    /// connection window breaks the debit RFC 9113 section 6.9 asks of it.
    #[test]
    fn closed_data_given_back_breaks_the_connection_debit() {
        let model = flow::Connection {
            only: Some(Direction::ClientToServer),
            ..flow::rfc::base(
                3,
                Http2Control::UncountsDataOnClosedStreams,
                &[FlowRule::DataDebits],
            )
        };
        let report = explore(
            &model,
            Bounds {
                states: 300_000,
                depth: usize::MAX,
            },
        );
        eprintln!("{report}");
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: Violation::Rfc(Direction::ClientToServer, FlowRule::DataDebits),
                    ..
                }
            ),
            "{report}"
        );
    }
}
