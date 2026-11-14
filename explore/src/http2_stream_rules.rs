//! RFC 9113's rules for the streams of one connection, as the server sees
//! them: what each frame the client sends does to a stream, and what the
//! server may answer. Written from the RFC text, apart from the code: it
//! never asks an implementation what is allowed. [`http2_layer_streams`]
//! judges the server's connection `Http2` with it, and
//! [`http2_session_streams`] the sans-I/O `Session`, through the one entry
//! point [`Streams::receive`] and the server's own steps beside it.
//!
//! Stream states (section 5.1): idle, open, half closed (local), half
//! closed (remote), closed. A closed stream remembers how it closed: the
//! server reset it, the client reset it, both sides ended it, or the
//! client skipped its identifier when it opened a higher one (section
//! 5.1.1). The reserved states are not here: a client cannot push (section
//! 8.4), so a server reaches neither, and a PUSH_PROMISE from the client is
//! a connection error, which [`Rule::PushRefused`] checks.
//!
//! A [`Frame`] is its type, stream, END_STREAM, END_HEADERS and what is
//! wrong with it, if anything ([`Flaw`]). The server's [`Reaction`] to it
//! is one of: processed, waiting for CONTINUATION, discarded, a stream
//! error with its code, a connection error with its code, a 431 with or
//! without a reset after it, or a drain (GOAWAY with NO_ERROR).
//!
//! Codes follow section 5.4: PROTOCOL_ERROR may stand for any more
//! specific code, and section 5.4.1 lets an endpoint treat a stream error
//! as a connection error. On an idle stream a stream error can only be a
//! connection error: RST_STREAM must not name an idle stream (section 6.4).
//!
//! Two choices the RFC leaves open are fixed here, both stricter than it:
//! a server may refuse any new stream with REFUSED_STREAM (section 8.7), so
//! taking a new stream is never required; and section 5.1 lets an endpoint
//! stop ignoring frames on a stream it reset once "other signals" show the
//! client saw the reset, which here never happens, so a stream the server
//! reset ignores its frames for good. ENHANCE_YOUR_CALM (section 10.5) is
//! allowed only on CONTINUATION and on a header list over the limit.
//!
//! Each rule is its own [`Rule`], so a control names the one rule it
//! breaks. [`Rule::Refines`] is all of them at once with the state
//! transitions: the reaction is one [`Streams::allowed`] gives, and the
//! server's own steps are steps the RFC lets a server take.
//!
//! [`http2_layer_streams`]: crate::http2_layer_streams
//! [`http2_session_streams`]: crate::http2_session_streams

/// No GOAWAY sent yet: above every stream identifier.
pub const NO_GOAWAY: u32 = u32::MAX;

/// A stream's state (section 5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum State {
    /// Not used yet.
    Idle,
    /// Both sides may send.
    Open,
    /// The server sent END_STREAM; the client may still send.
    HalfClosedLocal,
    /// The client sent END_STREAM; the server may still send.
    HalfClosedRemote,
    /// Over.
    Closed,
}

/// How a closed stream closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum How {
    /// It has not closed.
    Open,
    /// The server sent RST_STREAM.
    ServerReset,
    /// The client sent RST_STREAM.
    ClientReset,
    /// Both sides sent END_STREAM.
    Ended,
    /// The client opened a higher stream while this one was idle (5.1.1).
    Skipped,
}

/// The type of a frame the client sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// DATA.
    Data,
    /// HEADERS.
    Headers,
    /// CONTINUATION.
    Continuation,
    /// PRIORITY.
    Priority,
    /// RST_STREAM.
    Reset,
    /// WINDOW_UPDATE.
    WindowUpdate,
    /// PUSH_PROMISE.
    PushPromise,
    /// A type the RFC does not define (section 5.5).
    Unknown,
    /// PING with ACK, answering the server's PING.
    PingAck,
    /// GOAWAY.
    Goaway,
}

/// What is wrong with a frame, if anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Flaw {
    /// Nothing.
    None,
    /// Its priority names its own stream.
    SelfDependent,
    /// A PRIORITY whose length is not 5.
    Length,
    /// A header list over the server's SETTINGS_MAX_HEADER_LIST_SIZE.
    OverList,
    /// A header block fragment HPACK cannot decode.
    Undecodable,
}

/// A frame the client sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Frame {
    /// Its type.
    pub kind: Kind,
    /// Its stream; 0 for PING and GOAWAY.
    pub stream: u32,
    /// END_STREAM.
    pub end_stream: bool,
    /// END_HEADERS.
    pub end_headers: bool,
    /// What is wrong with it.
    pub flaw: Flaw,
}

/// An error code (section 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Code {
    /// NO_ERROR.
    NoError,
    /// PROTOCOL_ERROR.
    ProtocolError,
    /// STREAM_CLOSED.
    StreamClosed,
    /// REFUSED_STREAM.
    RefusedStream,
    /// FRAME_SIZE_ERROR.
    FrameSizeError,
    /// COMPRESSION_ERROR.
    CompressionError,
    /// ENHANCE_YOUR_CALM.
    EnhanceYourCalm,
    /// Any other code, with its value on the wire.
    Other(u32),
}

impl Code {
    /// The code a wire value names (section 7).
    pub fn of(wire: u32) -> Code {
        match wire {
            0x0 => Code::NoError,
            0x1 => Code::ProtocolError,
            0x5 => Code::StreamClosed,
            0x6 => Code::FrameSizeError,
            0x7 => Code::RefusedStream,
            0x9 => Code::CompressionError,
            0xb => Code::EnhanceYourCalm,
            other => Code::Other(other),
        }
    }
}

/// The codes the rules name.
const CODES: [Code; 7] = [
    Code::NoError,
    Code::ProtocolError,
    Code::StreamClosed,
    Code::RefusedStream,
    Code::FrameSizeError,
    Code::CompressionError,
    Code::EnhanceYourCalm,
];

/// What the server did with a frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reaction {
    /// Processed: a stream opens, a body or trailers go up.
    Take,
    /// A header block goes on in CONTINUATION; nothing yet.
    Wait,
    /// Processed as far as connection state needs, then discarded.
    Drop,
    /// A stream error: RST_STREAM with the code.
    Reset(Code),
    /// A connection error: GOAWAY with the code, then the end.
    Connection(Code),
    /// A 431 response, then RST_STREAM with the code, or none.
    Refused431(Option<Code>),
    /// GOAWAY with NO_ERROR: no new streams.
    Drain,
}

impl Reaction {
    fn is_error(self) -> bool {
        matches!(self, Reaction::Reset(_) | Reaction::Connection(_))
    }
}

/// One of the RFC's rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// 5.1 idle, 6.4: DATA, RST_STREAM or WINDOW_UPDATE on an idle stream
    /// is a connection error PROTOCOL_ERROR.
    IdleFrames,
    /// 5.1, 5.1.1: a client HEADERS on an even stream is a connection error.
    EvenHeaders,
    /// 5.1.1: HEADERS on a stream the client skipped is a connection error.
    LowerIdHeaders,
    /// 5.1 half closed (remote): DATA or HEADERS after the client's
    /// END_STREAM is a stream error STREAM_CLOSED.
    HalfClosedRemote,
    /// 5.1 closed, 6.4: a frame on a stream the server reset is discarded;
    /// only a frame that is an error of its own may end the connection.
    ServerResetDiscarded,
    /// 5.1 closed: WINDOW_UPDATE and RST_STREAM after the server's
    /// END_STREAM or reset are no error.
    ClosedAfterEnd,
    /// 6.1: DATA on a closed stream is a stream error STREAM_CLOSED, a
    /// connection error, or discarded.
    ClosedData,
    /// 5.1.2: a stream past SETTINGS_MAX_CONCURRENT_STREAMS is refused.
    Concurrency,
    /// 5.4.2: RST_STREAM is never answered with RST_STREAM.
    NoRstForRst,
    /// 6.8: a stream above the last stream of a GOAWAY sent is not
    /// processed.
    GoawayRefuses,
    /// 6.8: the last stream of a GOAWAY never grows.
    GoawayNeverGrows,
    /// 6.8: each GOAWAY's last stream covers every stream processed.
    GoawayCovers,
    /// 4.3, 6.10: inside a header block, any frame but CONTINUATION on the
    /// same stream is a connection error PROTOCOL_ERROR.
    Interleave,
    /// 6.10: CONTINUATION without a block waiting is a connection error
    /// PROTOCOL_ERROR.
    ContWithoutBlock,
    /// 4.3: a block HPACK cannot decode is a connection error
    /// COMPRESSION_ERROR.
    Compression,
    /// 4.3, 10.5.1: every block is decoded, discarded ones included, unless
    /// the connection ends.
    BlocksDecoded,
    /// 10.5.1, 5.1: a header list over the limit is refused; after a 431
    /// that ends a request that ended, nothing more goes on the stream.
    HeaderListSize,
    /// 5.3.2, 6.3: a well-formed PRIORITY is allowed in every state and
    /// changes nothing.
    PriorityAnyState,
    /// 6.3: PRIORITY of the wrong length is a stream error
    /// FRAME_SIZE_ERROR; one that depends on its own stream,
    /// PROTOCOL_ERROR.
    PriorityMalformed,
    /// 5.3.1 of RFC 7540: HEADERS whose priority names its own stream is a
    /// stream error PROTOCOL_ERROR.
    SelfDependentHeaders,
    /// 8.4: a PUSH_PROMISE from the client is a connection error
    /// PROTOCOL_ERROR.
    PushRefused,
    /// 8.1: trailers without END_STREAM are a stream error.
    TrailersEnd,
    /// Every rule at once, with the state transitions: each step is a step
    /// of the RFC's state machine.
    Refines,
}

impl Rule {
    /// Every rule, [`Rule::Refines`] last.
    pub const ALL: [Rule; 23] = [
        Rule::IdleFrames,
        Rule::EvenHeaders,
        Rule::LowerIdHeaders,
        Rule::HalfClosedRemote,
        Rule::ServerResetDiscarded,
        Rule::ClosedAfterEnd,
        Rule::ClosedData,
        Rule::Concurrency,
        Rule::NoRstForRst,
        Rule::GoawayRefuses,
        Rule::GoawayNeverGrows,
        Rule::GoawayCovers,
        Rule::Interleave,
        Rule::ContWithoutBlock,
        Rule::Compression,
        Rule::BlocksDecoded,
        Rule::HeaderListSize,
        Rule::PriorityAnyState,
        Rule::PriorityMalformed,
        Rule::SelfDependentHeaders,
        Rule::PushRefused,
        Rule::TrailersEnd,
        Rule::Refines,
    ];

    /// The rules a reader of one direction owns, which leaves stream
    /// ownership, idle streams, the stream limit and GOAWAY to its caller.
    pub const DIRECTION: [Rule; 11] = [
        Rule::HalfClosedRemote,
        Rule::ServerResetDiscarded,
        Rule::Interleave,
        Rule::ContWithoutBlock,
        Rule::Compression,
        Rule::BlocksDecoded,
        Rule::PriorityAnyState,
        Rule::PriorityMalformed,
        Rule::SelfDependentHeaders,
        Rule::PushRefused,
        Rule::TrailersEnd,
    ];
}

/// The rules one step broke, in the order of [`Rule::ALL`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Broken {
    /// Each rule broken.
    pub rules: Vec<Rule>,
}

impl Broken {
    /// Whether `rule` is among those broken.
    pub fn breaks(&self, rule: Rule) -> bool {
        self.rules.contains(&rule)
    }
}

/// The header block in progress.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Block {
    stream: u32,
    end_stream: bool,
    undecodable: bool,
    over_list: bool,
    self_dependent: bool,
}

/// The streams of one connection, as RFC 9113 has them, and the rules a
/// server's reactions are judged by.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Streams {
    /// SETTINGS_MAX_CONCURRENT_STREAMS the server sent.
    max_open: usize,
    /// Each stream in the model: its identifier, state and how it closed.
    streams: Vec<(u32, State, How)>,
    /// The highest stream the client opened, 0 for none.
    highest: u32,
    block: Option<Block>,
    /// The last stream of the last GOAWAY the server sent.
    goaway: u32,
    /// The streams the server processed (section 6.8's sense).
    taken: Vec<u32>,
    /// The connection is open.
    up: bool,
}

impl Streams {
    /// A connection with `ids` the streams in the model, that announced
    /// `max_open` streams at once. After an HTTP/1 `Upgrade: h2c`
    /// (`h2c`), stream 1 is the upgrade's request, half closed (remote)
    /// (RFC 7540 section 3.2).
    pub fn new(ids: &[u32], max_open: usize, h2c: bool) -> Streams {
        let mut ids = ids.to_vec();
        ids.sort_unstable();
        Streams {
            max_open,
            streams: ids
                .into_iter()
                .map(|id| {
                    let state = if h2c && id == 1 {
                        State::HalfClosedRemote
                    } else {
                        State::Idle
                    };
                    (id, state, How::Open)
                })
                .collect(),
            highest: u32::from(h2c),
            block: None,
            goaway: NO_GOAWAY,
            taken: if h2c { vec![1] } else { Vec::new() },
            up: true,
        }
    }

    /// Stream `id`'s state.
    pub fn state(&self, id: u32) -> State {
        self.streams
            .iter()
            .find(|(i, ..)| *i == id)
            .map_or(State::Idle, |&(_, state, _)| state)
    }

    /// How stream `id` closed.
    pub fn how(&self, id: u32) -> How {
        self.streams
            .iter()
            .find(|(i, ..)| *i == id)
            .map_or(How::Open, |&(.., how)| how)
    }

    /// Whether the connection is open.
    pub fn up(&self) -> bool {
        self.up
    }

    /// The stream of the header block in progress, if one is.
    pub fn block(&self) -> Option<u32> {
        self.block.map(|block| block.stream)
    }

    /// Whether stream `id` is open or half closed.
    pub fn active(&self, id: u32) -> bool {
        matches!(
            self.state(id),
            State::Open | State::HalfClosedLocal | State::HalfClosedRemote
        )
    }

    fn active_count(&self) -> usize {
        self.streams
            .iter()
            .filter(|&&(id, ..)| self.active(id))
            .count()
    }

    /// Section 5.1, closed: frames on a stream the server reset must be
    /// processed as connection state needs, then discarded.
    pub fn must_discard(&self, id: u32) -> bool {
        self.state(id) == State::Closed && self.how(id) == How::ServerReset
    }

    /// Whether frame `f` ends a header block.
    pub fn completes(&self, f: &Frame) -> bool {
        match self.block {
            Some(block) => {
                f.kind == Kind::Continuation && f.stream == block.stream && f.end_headers
            }
            None => f.kind == Kind::Headers && f.end_headers,
        }
    }

    // -----------------------------------------------------------------------
    // The reactions the RFC allows

    /// The reactions the RFC allows to frame `f` now.
    pub fn allowed(&self, f: &Frame) -> Vec<Reaction> {
        use Reaction::*;
        if let Some(block) = self.block {
            if f.kind == Kind::Continuation && f.stream == block.stream {
                if f.end_headers {
                    let mut out = self.block_done(
                        block.stream,
                        block.end_stream,
                        block.undecodable || f.flaw == Flaw::Undecodable,
                        block.over_list,
                        block.self_dependent,
                    );
                    out.push(Connection(Code::EnhanceYourCalm));
                    return out;
                }
                return vec![Wait, Connection(Code::EnhanceYourCalm)];
            }
            // 4.3, 6.10.
            let mut out = vec![Connection(Code::ProtocolError)];
            out.extend(calm(f));
            out.extend(also(f));
            return out;
        }
        match f.kind {
            // 6.10.
            Kind::Continuation => {
                let mut out = vec![Connection(Code::ProtocolError)];
                out.extend(calm(f));
                out
            }
            // 8.4.
            Kind::PushPromise => vec![Connection(Code::ProtocolError)],
            Kind::Headers => {
                let undecodable = f.flaw == Flaw::Undecodable;
                let over = f.flaw == Flaw::OverList;
                let own = f.flaw == Flaw::SelfDependent;
                if f.end_headers {
                    self.block_done(f.stream, f.end_stream, undecodable, over, own)
                } else {
                    self.opening(f.stream, f.end_stream, over, own)
                }
            }
            Kind::Priority => match f.flaw {
                // 6.3.
                Flaw::Length => self.priority_bad(f.stream, Code::FrameSizeError),
                // 5.3.1 of RFC 7540.
                Flaw::SelfDependent => self.priority_bad(f.stream, Code::ProtocolError),
                // 5.3.2, 6.3.
                _ => vec![Drop],
            },
            // 5.1 idle, 6.4.
            Kind::Data | Kind::Reset | Kind::WindowUpdate
                if even(f.stream) || self.state(f.stream) == State::Idle =>
            {
                vec![Connection(Code::ProtocolError)]
            }
            Kind::Data => match self.state(f.stream) {
                State::Open | State::HalfClosedLocal => vec![Take],
                State::HalfClosedRemote => open_error(&[Code::StreamClosed, Code::ProtocolError]),
                _ if self.must_discard(f.stream) => vec![Drop],
                // 6.1.
                _ => {
                    let mut out = closed_lax();
                    out.push(Reset(Code::StreamClosed));
                    out
                }
            },
            Kind::Reset | Kind::WindowUpdate => {
                if self.state(f.stream) == State::Closed {
                    if matches!(self.how(f.stream), How::ServerReset | How::Ended) {
                        vec![Drop]
                    } else {
                        closed_lax()
                    }
                } else {
                    vec![Take]
                }
            }
            Kind::PingAck | Kind::Goaway => vec![Drop, Drain],
            // 5.5.
            Kind::Unknown => vec![Drop],
        }
    }

    /// A stream error with one of `codes` on stream `id`: only a connection
    /// error on an idle stream (6.4).
    fn stream_error(&self, id: u32, codes: &[Code]) -> Vec<Reaction> {
        if self.state(id) == State::Idle {
            codes.iter().map(|&c| Reaction::Connection(c)).collect()
        } else {
            open_error(codes)
        }
    }

    /// A header block on stream `id`, judged by the stream's state.
    fn headers_allowed(&self, id: u32, end: bool, over: bool, own: bool) -> Vec<Reaction> {
        use Reaction::*;
        if even(id) {
            // 5.1 idle, 5.1.1.
            return vec![Connection(Code::ProtocolError)];
        }
        match self.state(id) {
            State::Idle => {
                if id > self.goaway {
                    // 6.8.
                    let mut out = vec![Reset(Code::RefusedStream)];
                    out.extend(open_error(&[Code::ProtocolError]));
                    out
                } else if own {
                    // 5.3.1 of RFC 7540.
                    open_error(&[Code::ProtocolError])
                } else if self.active_count() >= self.max_open {
                    // 5.1.2.
                    open_error(&[Code::RefusedStream, Code::ProtocolError])
                } else if over {
                    // 10.5.1; 5.1: no frame on a closed stream.
                    let mut out = if end {
                        vec![Refused431(None)]
                    } else {
                        vec![
                            Refused431(None),
                            Refused431(Some(Code::NoError)),
                            Refused431(Some(Code::RefusedStream)),
                        ]
                    };
                    // 10.5.
                    out.extend([
                        Reset(Code::RefusedStream),
                        Connection(Code::EnhanceYourCalm),
                    ]);
                    out.extend(open_error(&[Code::ProtocolError]));
                    out
                } else {
                    // 8.7.
                    vec![Take, Reset(Code::RefusedStream)]
                }
            }
            // Trailers.
            State::Open | State::HalfClosedLocal => {
                if own || !end {
                    // 8.1: trailers end the stream.
                    open_error(&[Code::ProtocolError])
                } else if over {
                    let mut out = vec![Take, Connection(Code::EnhanceYourCalm)];
                    out.extend(open_error(&[Code::ProtocolError, Code::RefusedStream]));
                    out
                } else {
                    vec![Take]
                }
            }
            // 5.1 half closed (remote).
            State::HalfClosedRemote => open_error(&[Code::StreamClosed, Code::ProtocolError]),
            State::Closed if self.must_discard(id) => vec![Drop],
            // 5.1.1.
            State::Closed if self.how(id) == How::Skipped => {
                vec![Connection(Code::ProtocolError)]
            }
            State::Closed => {
                let mut out = closed_lax();
                out.push(Reset(Code::StreamClosed));
                out
            }
        }
    }

    /// A block that ends: one HPACK cannot decode is a connection error.
    fn block_done(
        &self,
        id: u32,
        end: bool,
        undecodable: bool,
        over: bool,
        own: bool,
    ) -> Vec<Reaction> {
        if undecodable {
            return vec![Reaction::Connection(Code::CompressionError)];
        }
        let mut out = self.headers_allowed(id, end, over, own);
        if over {
            out.push(Reaction::Connection(Code::EnhanceYourCalm));
        }
        out
    }

    /// The first frame of a block that CONTINUATION frames finish: the
    /// server may wait for the end, or give an error the frame shows.
    fn opening(&self, id: u32, end: bool, over: bool, own: bool) -> Vec<Reaction> {
        let mut out = vec![Reaction::Wait];
        out.extend(
            self.headers_allowed(id, end, over, own)
                .into_iter()
                .filter(|r| r.is_error()),
        );
        out
    }

    fn priority_bad(&self, id: u32, code: Code) -> Vec<Reaction> {
        let codes = generic(code);
        if self.must_discard(id) {
            // 5.4.1: the frame is malformed wherever it is.
            let mut out = vec![Reaction::Drop];
            out.extend(codes.iter().map(|&c| Reaction::Connection(c)));
            out
        } else if self.state(id) == State::Closed {
            let mut out = self.stream_error(id, &codes);
            out.push(Reaction::Drop);
            out
        } else {
            self.stream_error(id, &codes)
        }
    }

    // -----------------------------------------------------------------------
    // What a received frame does to the streams

    fn set(&mut self, id: u32, state: State, how: How) {
        if let Some(entry) = self.streams.iter_mut().find(|(i, ..)| *i == id) {
            entry.1 = state;
            entry.2 = how;
        }
    }

    /// Stream `id` closes, unless it is closed already.
    fn close(&mut self, id: u32, why: How) {
        let how = if self.state(id) == State::Closed {
            self.how(id)
        } else {
            why
        };
        self.set(id, State::Closed, how);
    }

    /// The END_STREAM flag a frame carries arrives on stream `id`.
    fn ending(&mut self, id: u32, end: bool) {
        if !end {
            return;
        }
        match self.state(id) {
            State::Open => self.set(id, State::HalfClosedRemote, How::Open),
            State::HalfClosedLocal => self.close(id, How::Ended),
            _ => {}
        }
    }

    /// A header block on stream `id` ends with reaction `r`.
    fn headed(&mut self, id: u32, end: bool, r: Reaction) {
        if self.state(id) == State::Idle && !even(id) {
            self.highest = id;
            // Stream `id` opens: every idle client stream below it closes
            // (5.1.1).
            for entry in &mut self.streams {
                if !even(entry.0) && entry.0 < id && entry.1 == State::Idle {
                    entry.1 = State::Closed;
                    entry.2 = How::Skipped;
                }
            }
            match r {
                Reaction::Take => {
                    let state = if end {
                        State::HalfClosedRemote
                    } else {
                        State::Open
                    };
                    self.set(id, state, How::Open);
                    if !self.taken.contains(&id) {
                        self.taken.push(id);
                        self.taken.sort_unstable();
                    }
                }
                Reaction::Reset(_) | Reaction::Refused431(Some(_)) => {
                    self.set(id, State::Closed, How::ServerReset);
                }
                Reaction::Refused431(None) => {
                    if end {
                        self.set(id, State::Closed, How::Ended);
                    } else {
                        self.set(id, State::HalfClosedLocal, How::Open);
                    }
                }
                _ => {}
            }
        } else {
            match r {
                Reaction::Take => self.ending(id, end),
                Reaction::Reset(_) => self.close(id, How::ServerReset),
                _ => {}
            }
        }
    }

    /// The state frame `f` with reaction `r` leaves, with `goaway` the last
    /// stream of a GOAWAY a connection error or drain sent.
    fn effect(&mut self, f: &Frame, r: Reaction, goaway: Option<u32>) {
        if matches!(r, Reaction::Connection(_) | Reaction::Drain) {
            if let Some(last) = goaway {
                self.goaway = last;
            }
            if matches!(r, Reaction::Connection(_)) {
                self.up = false;
                self.block = None;
            }
            return;
        }
        if let Some(mut block) = self.block {
            if f.end_headers {
                self.block = None;
                self.headed(block.stream, block.end_stream, r);
            } else {
                block.undecodable |= f.flaw == Flaw::Undecodable;
                self.block = Some(block);
            }
            return;
        }
        match f.kind {
            Kind::Headers => {
                self.block = (!f.end_headers).then_some(Block {
                    stream: f.stream,
                    end_stream: f.end_stream,
                    undecodable: f.flaw == Flaw::Undecodable,
                    over_list: f.flaw == Flaw::OverList,
                    self_dependent: f.flaw == Flaw::SelfDependent,
                });
                if f.end_headers || matches!(r, Reaction::Reset(_)) {
                    self.headed(f.stream, f.end_stream, r);
                }
            }
            Kind::Data => match r {
                Reaction::Take => self.ending(f.stream, f.end_stream),
                Reaction::Reset(_) => self.close(f.stream, How::ServerReset),
                _ => {}
            },
            Kind::Reset => {
                if r == Reaction::Take {
                    self.close(f.stream, How::ClientReset);
                }
            }
            _ => {
                if matches!(r, Reaction::Reset(_)) {
                    self.close(f.stream, How::ServerReset);
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Judging a step

    /// Judges the server's reaction `r` to frame `f`, with `decoded`
    /// whether a header block the frame completed was decoded, and
    /// `goaway` the last stream of a GOAWAY the server sent with it. Moves
    /// the streams on, and returns the rules of `owned` that broke.
    pub fn receive(
        &mut self,
        f: &Frame,
        r: Reaction,
        decoded: bool,
        goaway: Option<u32>,
        owned: &[Rule],
    ) -> Result<(), Broken> {
        let before = self.clone();
        self.effect(f, r, goaway);
        let broken: Vec<Rule> = owned
            .iter()
            .copied()
            .filter(|&rule| !before.holds(rule, f, r, decoded, goaway, self))
            .collect();
        if broken.is_empty() {
            Ok(())
        } else {
            Err(Broken { rules: broken })
        }
    }

    /// Whether `rule` holds for the step from `self` that receives `f` with
    /// reaction `r` and reaches `after`.
    fn holds(
        &self,
        rule: Rule,
        f: &Frame,
        r: Reaction,
        decoded: bool,
        goaway: Option<u32>,
        after: &Streams,
    ) -> bool {
        use Reaction::*;
        let no_block = self.block.is_none();
        let done = self.completes(f);
        // The block the frame ends, when it ends one.
        let (bs, bend, bover, bown, bbad) = match self.block {
            None => (
                f.stream,
                f.end_stream,
                f.flaw == Flaw::OverList,
                f.flaw == Flaw::SelfDependent,
                f.flaw == Flaw::Undecodable,
            ),
            Some(b) => (
                b.stream,
                b.end_stream,
                b.over_list,
                b.self_dependent,
                b.undecodable || f.flaw == Flaw::Undecodable,
            ),
        };
        let odd = |id: u32| id != 0 && !even(id);
        let conn = matches!(r, Connection(_));
        let rst_or_conn = matches!(r, Reset(_) | Connection(_));
        match rule {
            Rule::IdleFrames => {
                !(no_block
                    && matches!(f.kind, Kind::Data | Kind::Reset | Kind::WindowUpdate)
                    && (even(f.stream) || self.state(f.stream) == State::Idle))
                    || r == Connection(Code::ProtocolError)
            }
            Rule::EvenHeaders => {
                !(done && even(bs))
                    || matches!(
                        r,
                        Connection(
                            Code::ProtocolError | Code::CompressionError | Code::EnhanceYourCalm
                        )
                    )
            }
            Rule::LowerIdHeaders => {
                !(done && self.state(bs) == State::Closed && self.how(bs) == How::Skipped) || conn
            }
            Rule::HalfClosedRemote => {
                let data = no_block
                    && f.kind == Kind::Data
                    && odd(f.stream)
                    && self.state(f.stream) == State::HalfClosedRemote;
                let headers = done && odd(bs) && self.state(bs) == State::HalfClosedRemote;
                !(data || headers)
                    || open_error(&[Code::StreamClosed, Code::ProtocolError]).contains(&r)
                    || matches!(
                        r,
                        Connection(Code::CompressionError | Code::EnhanceYourCalm)
                    )
            }
            Rule::ServerResetDiscarded => {
                // Only a frame that is an error of its own may end the
                // connection: one inside another stream's block, a
                // CONTINUATION with no block, a malformed one, a push, a
                // block HPACK cannot decode or one over the header list
                // limit, or a CONTINUATION run judged suspicious.
                let clean = f.flaw == Flaw::None
                    && f.kind != Kind::PushPromise
                    && match self.block {
                        None => f.kind != Kind::Continuation,
                        Some(b) => {
                            f.kind == Kind::Continuation
                                && f.stream == b.stream
                                && !b.undecodable
                                && !b.over_list
                        }
                    };
                !(odd(f.stream)
                    && self.must_discard(f.stream)
                    && clean
                    && !(f.kind == Kind::Continuation && r == Connection(Code::EnhanceYourCalm)))
                    || matches!(r, Drop | Wait)
            }
            Rule::ClosedAfterEnd => {
                !(no_block
                    && matches!(f.kind, Kind::WindowUpdate | Kind::Reset)
                    && odd(f.stream)
                    && self.state(f.stream) == State::Closed
                    && matches!(self.how(f.stream), How::ServerReset | How::Ended))
                    || r == Drop
            }
            Rule::ClosedData => {
                !(no_block
                    && f.kind == Kind::Data
                    && odd(f.stream)
                    && self.state(f.stream) == State::Closed)
                    || closed_lax().contains(&r)
                    || r == Reset(Code::StreamClosed)
            }
            Rule::Concurrency => {
                !(done
                    && odd(bs)
                    && self.state(bs) == State::Idle
                    && self.active_count() >= self.max_open)
                    || rst_or_conn
            }
            Rule::NoRstForRst => f.kind != Kind::Reset || !matches!(r, Reset(_)),
            Rule::GoawayRefuses => {
                !(done && odd(bs) && self.state(bs) == State::Idle && bs > self.goaway) || r != Take
            }
            Rule::GoawayNeverGrows => after.goaway <= self.goaway,
            Rule::GoawayCovers => {
                !(matches!(r, Connection(_) | Drain) || after.goaway != self.goaway)
                    || after.taken.iter().all(|&id| id <= after.goaway)
            }
            Rule::Interleave => {
                let inside = matches!(self.block, Some(b)
                    if !(f.kind == Kind::Continuation && f.stream == b.stream));
                !inside
                    || r == Connection(Code::ProtocolError)
                    || calm(f).contains(&r)
                    || also(f).contains(&r)
            }
            Rule::ContWithoutBlock => {
                !(no_block && f.kind == Kind::Continuation)
                    || r == Connection(Code::ProtocolError)
                    || calm(f).contains(&r)
            }
            Rule::Compression => {
                !(done && bbad)
                    || matches!(
                        r,
                        Connection(Code::CompressionError | Code::EnhanceYourCalm)
                    )
            }
            Rule::BlocksDecoded => !(done && !conn) || decoded,
            Rule::HeaderListSize => {
                !(done
                    && odd(bs)
                    && self.state(bs) == State::Idle
                    && bover
                    && !bown
                    && !bbad
                    && bs <= self.goaway
                    && self.active_count() < self.max_open)
                    || (r != Take && !(matches!(r, Refused431(Some(_))) && bend))
            }
            Rule::PriorityAnyState => {
                !(no_block && f.kind == Kind::Priority && f.flaw == Flaw::None) || r == Drop
            }
            Rule::PriorityMalformed => {
                let code = match f.flaw {
                    Flaw::Length => Code::FrameSizeError,
                    _ => Code::ProtocolError,
                };
                !(no_block
                    && f.kind == Kind::Priority
                    && matches!(f.flaw, Flaw::Length | Flaw::SelfDependent))
                    || self.priority_bad(f.stream, code).contains(&r)
            }
            Rule::SelfDependentHeaders => {
                !(no_block
                    && f.kind == Kind::Headers
                    && f.flaw == Flaw::SelfDependent
                    && f.end_headers
                    && odd(f.stream)
                    && matches!(
                        self.state(f.stream),
                        State::Idle | State::Open | State::HalfClosedLocal
                    ))
                    || rst_or_conn
            }
            Rule::PushRefused => {
                f.kind != Kind::PushPromise || r == Connection(Code::ProtocolError)
            }
            Rule::TrailersEnd => {
                !(done
                    && odd(bs)
                    && matches!(self.state(bs), State::Open | State::HalfClosedLocal)
                    && !bend)
                    || rst_or_conn
            }
            Rule::Refines => {
                // StreamRules' `Receive`: the connection is open, the
                // reaction is allowed, a block the frame completes is
                // decoded unless the connection ends, and only a
                // connection error or a drain sends a GOAWAY, whose last
                // stream does not grow.
                let goaway_fits = match (r, goaway) {
                    (Connection(_) | Drain, Some(last)) => last <= self.goaway,
                    (Connection(_) | Drain, None) => true,
                    (_, Some(_)) => false,
                    (_, None) => true,
                };
                self.up && self.allowed(f).contains(&r) && (!done || conn || decoded) && goaway_fits
            }
        }
    }

    // -----------------------------------------------------------------------
    // What the server does on its own

    /// The server's response on stream `id` ended with END_STREAM, then,
    /// with `reset`, a reset because the request was still open (section
    /// 8.1 suggests NO_ERROR).
    pub fn finish(&mut self, id: u32, reset: bool) -> Result<(), Broken> {
        let allowed = self.up && matches!(self.state(id), State::Open | State::HalfClosedRemote);
        match self.state(id) {
            State::HalfClosedRemote => self.close(id, How::Ended),
            _ if reset => self.close(id, How::ServerReset),
            _ => self.set(id, State::HalfClosedLocal, How::Open),
        }
        refines(allowed)
    }

    /// The server reset stream `id` for a cause of its own.
    pub fn reset(&mut self, id: u32) -> Result<(), Broken> {
        let allowed = self.up && self.active(id);
        self.close(id, How::ServerReset);
        refines(allowed)
    }

    /// The server sent GOAWAY with `last`, on its own: its last stream
    /// never grows and covers every stream processed (6.8).
    pub fn goaway(&mut self, last: u32) -> Result<(), Broken> {
        let mut rules = Vec::new();
        if last > self.goaway {
            rules.push(Rule::GoawayNeverGrows);
        }
        if self.taken.iter().any(|&id| id > last) {
            rules.push(Rule::GoawayCovers);
        }
        if !self.up || last > self.goaway {
            rules.push(Rule::Refines);
        }
        self.goaway = last;
        if rules.is_empty() {
            Ok(())
        } else {
            Err(Broken { rules })
        }
    }

    /// The connection ended: an endpoint can end a connection at any time.
    pub fn end(&mut self) -> Result<(), Broken> {
        let allowed = self.up;
        self.up = false;
        self.block = None;
        refines(allowed)
    }

    /// Whether the server's own view of its streams maps to the RFC's:
    /// `open(id)` is `None` for a stream the server does not have open,
    /// and for one it has, whether the client ended its half. Open and
    /// half closed streams are the ones it has; half closed (remote) the
    /// ones whose client half ended.
    pub fn maps(&self, open: impl Fn(u32) -> Option<bool>) -> Result<(), Broken> {
        if !self.up {
            return Ok(());
        }
        let agrees = self
            .streams
            .iter()
            .all(|&(id, state, _)| match (state, open(id)) {
                (State::Idle | State::Closed, None) => true,
                (State::Open | State::HalfClosedLocal, Some(ended)) => !ended,
                (State::HalfClosedRemote, Some(ended)) => ended,
                _ => false,
            });
        refines(agrees)
    }
}

fn refines(allowed: bool) -> Result<(), Broken> {
    if allowed {
        Ok(())
    } else {
        Err(Broken {
            rules: vec![Rule::Refines],
        })
    }
}

/// Whether `id` is an even stream, which a client never opens. Stream 0 is
/// the connection's.
fn even(id: u32) -> bool {
    id != 0 && id.is_multiple_of(2)
}

/// Section 5.4: PROTOCOL_ERROR may stand for any more specific code.
fn generic(code: Code) -> Vec<Code> {
    if code == Code::ProtocolError {
        vec![code]
    } else {
        vec![code, Code::ProtocolError]
    }
}

/// A stream error with one of `codes`, or a connection error with one.
fn open_error(codes: &[Code]) -> Vec<Reaction> {
    codes
        .iter()
        .map(|&c| Reaction::Reset(c))
        .chain(codes.iter().map(|&c| Reaction::Connection(c)))
        .collect()
}

/// Closed: a connection error STREAM_CLOSED is allowed, and so is the
/// minimal processing section 5.1 allows for all closed streams.
fn closed_lax() -> Vec<Reaction> {
    vec![
        Reaction::Drop,
        Reaction::Connection(Code::StreamClosed),
        Reaction::Connection(Code::ProtocolError),
    ]
}

/// Section 10.5: a run of CONTINUATION may be judged suspicious.
fn calm(f: &Frame) -> Vec<Reaction> {
    if f.kind == Kind::Continuation {
        vec![Reaction::Connection(Code::EnhanceYourCalm)]
    } else {
        Vec::new()
    }
}

/// A frame that is malformed as well as out of place may be reported for
/// either error (section 5.4).
fn also(f: &Frame) -> Vec<Reaction> {
    if matches!(f.flaw, Flaw::Length | Flaw::SelfDependent) {
        CODES.iter().map(|&c| Reaction::Connection(c)).collect()
    } else {
        Vec::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(kind: Kind, stream: u32, end_stream: bool, end_headers: bool, flaw: Flaw) -> Frame {
        Frame {
            kind,
            stream,
            end_stream,
            end_headers,
            flaw,
        }
    }

    /// The rules read the RFC, not a copy of one implementation: a server
    /// that takes DATA after the client ended its stream breaks section
    /// 5.1's half-closed rule, and one that resets it does not.
    #[test]
    fn data_after_the_clients_end_is_a_stream_error() {
        let mut streams = Streams::new(&[1, 3], 1, false);
        let request = frame(Kind::Headers, 1, true, true, Flaw::None);
        streams
            .receive(&request, Reaction::Take, true, None, &Rule::ALL)
            .unwrap();
        assert_eq!(streams.state(1), State::HalfClosedRemote);
        let data = frame(Kind::Data, 1, false, false, Flaw::None);
        let mut taken = streams.clone();
        let broken = taken
            .receive(&data, Reaction::Take, false, None, &Rule::ALL)
            .unwrap_err();
        assert!(broken.breaks(Rule::HalfClosedRemote));
        assert!(broken.breaks(Rule::Refines));
        streams
            .receive(
                &data,
                Reaction::Reset(Code::StreamClosed),
                false,
                None,
                &Rule::ALL,
            )
            .unwrap();
        assert!(streams.must_discard(1));
    }

    /// Opening stream 3 skips stream 1, and HEADERS on it then is a
    /// connection error (section 5.1.1).
    #[test]
    fn a_skipped_stream_cannot_be_opened() {
        let mut streams = Streams::new(&[1, 3], 1, false);
        let three = frame(Kind::Headers, 3, true, true, Flaw::None);
        streams
            .receive(&three, Reaction::Take, true, None, &Rule::ALL)
            .unwrap();
        assert_eq!(streams.how(1), How::Skipped);
        let one = frame(Kind::Headers, 1, true, true, Flaw::None);
        let broken = streams
            .clone()
            .receive(
                &one,
                Reaction::Reset(Code::RefusedStream),
                true,
                None,
                &Rule::ALL,
            )
            .unwrap_err();
        assert!(broken.breaks(Rule::LowerIdHeaders));
    }

    /// A GOAWAY that names a stream below one already processed breaks
    /// section 6.8, and so does one that grows.
    #[test]
    fn goaway_covers_what_was_processed_and_never_grows() {
        let mut streams = Streams::new(&[1, 3], 2, false);
        let one = frame(Kind::Headers, 1, true, true, Flaw::None);
        streams
            .receive(&one, Reaction::Take, true, None, &Rule::ALL)
            .unwrap();
        let broken = streams.clone().goaway(0).unwrap_err();
        assert!(broken.breaks(Rule::GoawayCovers));
        streams.goaway(1).unwrap();
        let broken = streams.clone().goaway(3).unwrap_err();
        assert!(broken.breaks(Rule::GoawayNeverGrows));
    }
}
