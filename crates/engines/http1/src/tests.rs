//! A client engine and a server engine joined by the memory pipe, and a
//! server engine fed raw octets. The tests check what crosses, never the
//! octets an encoder happens to choose.

use crate::{NoClock, RequestContext, ResponseContext};
use std::boxed::Box;
use std::cell::Cell;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use fictionet_codec::parse::Span;
use fictionet_core::Time;
use fictionet_proto_http1::{http1 as proto, http1::Limits};

use fictionet_interface_byte_stream::Failure;
use fictionet_interface_byte_stream::pipe::Pipe;

use crate::{
    Admission, BodyKind, Command, Config, Error, Event, Field, Head, Http1, Octets, ReceiveEnd,
    Refusal, StreamCommand, StreamEvent, Version,
};

/// A buffer the world made: written while it has one owner, shared after.
#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl Buf {
    fn of(bytes: &[u8]) -> Self {
        Self(Rc::from(bytes))
    }

    fn room(length: usize) -> Self {
        Self(Rc::from(vec![0u8; length]))
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

/// The parts of a head an application sends.
#[derive(Clone)]
struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

type Pairs = Vec<(Vec<u8>, Vec<u8>)>;

fn pairs(fields: &[(&str, &str)]) -> Pairs {
    fields
        .iter()
        .map(|(name, value)| (name.as_bytes().to_vec(), value.as_bytes().to_vec()))
        .collect()
}

impl Parts {
    /// `words` first, each with its span, then the field lines.
    fn new(words: &[&[u8]], fields: &Pairs) -> (Self, Vec<Span>) {
        let mut octets = Vec::new();
        let mut spans = Vec::new();
        for word in words {
            let start = octets.len();
            octets.extend_from_slice(word);
            spans.push(Span {
                start,
                end: octets.len(),
            });
        }
        let mut lines = Vec::new();
        for (name, value) in fields {
            let start = octets.len();
            octets.extend_from_slice(name);
            let middle = octets.len();
            octets.extend_from_slice(value);
            lines.push(Field {
                name: Span { start, end: middle },
                value: Span {
                    start: middle,
                    end: octets.len(),
                },
            });
        }
        (
            Self {
                octets,
                fields: lines,
            },
            spans,
        )
    }
}

impl Head for Parts {
    fn octets(&self) -> &[u8] {
        &self.octets
    }

    fn fields(&self) -> usize {
        self.fields.len()
    }

    fn field(&self, index: usize) -> Option<Field> {
        self.fields.get(index).copied()
    }
}

const HEAD: usize = 1024;
const LINES: usize = 270;
const PENDING: usize = 4;
const USER: usize = 12;
const WIRE: usize = 6;

#[derive(Clone)]
struct AppKnowledge;
impl proto::Knowledge for AppKnowledge {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, name: &[u8]) -> bool {
        name.eq_ignore_ascii_case(b"X-Sum")
    }
    fn sensitive_field(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn other_default_port(&self, _: &[u8]) -> Option<&[u8]> {
        None
    }
    fn layer_below(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn prefers(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn honors_request(&self, protocols: &[u8]) -> bool {
        protocols.eq_ignore_ascii_case(b"websocket") || protocols.eq_ignore_ascii_case(b"irc/6.9")
    }
}

type Engine = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, NoClock>;
type Cmd = Command<Buf, Parts>;

fn config() -> Config {
    Config {
        decoder: proto::Config {
            limits: Limits {
                max_target: 256,
                max_header: 512,
                max_method: 16,
                max_trailer: 256,
                max_field_line: 256,
                max_status_line: 282,
            },
            max_content: 1 << 20,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: 48,
        transport_octets: 128,
        piece: 64,
        stream_segment: CAPACITY,
        stream_backing: 4096,
        failed_pipeline: false,
    }
}

fn engine(config: Config, server: bool) -> Box<Engine> {
    Box::new(
        Engine::new(Time::ZERO, config, server, AppKnowledge, NoClock)
            .expect("the configuration fits"),
    )
}

/// What an application saw, with every span resolved and adjacent content
/// joined: where content is cut carries no meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Seen {
    Request {
        number: u64,
        method: Vec<u8>,
        target: Vec<u8>,
        fields: Pairs,
    },
    Response {
        number: u64,
        status: u16,
        fields: Pairs,
    },
    Interim {
        number: u64,
        status: u16,
    },
    Content {
        number: u64,
        bytes: Vec<u8>,
    },
    End {
        number: u64,
        trailers: Pairs,
    },
    Error {
        number: u64,
        reason: &'static str,
    },
    RequestRejected {
        number: u64,
        status: u16,
        reason: &'static str,
    },
    MayProceed(u64),
    Stopped(u64),
    HandedOff {
        number: u64,
        tunnel: bool,
    },
    Recovery {
        from: u64,
        until: u64,
    },
    RepeatWithoutExpect(u64),
    Closed,
    Refused(&'static str),
}

fn reason(error: Error) -> &'static str {
    match error {
        Error::Malformed => "malformed",
        Error::BadHost => "bad host",
        Error::BadTargetPort => "bad target port",
        Error::InvalidLength => "invalid length",
        Error::NonfinalChunked => "nonfinal chunked",
        Error::BothFraming => "both framing",
        Error::RepeatedLength => "repeated length",
        Error::CodingParameters => "coding parameters",
        Error::UnknownCoding => "unknown coding",
        Error::MethodTooLong => "method too long",
        Error::TargetTooLong => "target too long",
        Error::FieldsTooLarge => "fields too large",
        Error::ContentTooLarge => "content too large",
        Error::BrokenChunked => "broken chunked",
        Error::UnsupportedVersion => "unsupported version",
        Error::Incomplete => "incomplete",
        Error::InvalidSwitch => "invalid switch",
    }
}

fn span(octets: &[u8], span: Span) -> Vec<u8> {
    octets[span.start..span.end].to_vec()
}

fn fields_of(engine: &Engine) -> Pairs {
    let octets = engine.octets();
    (0..engine.fields())
        .map(|index| {
            let field = engine.field(index).expect("a field below the count");
            (span(octets, field.name), span(octets, field.value))
        })
        .collect()
}

/// Reads an event as the application would, right after pulling it.
fn see(engine: &Engine, event: Event<Buf>, seen: &mut Vec<Seen>) {
    let next = match event {
        Event::RequestHead { number } => {
            let head = *engine.request();
            Seen::Request {
                number,
                method: span(engine.octets(), head.method),
                target: span(engine.octets(), head.target),
                fields: fields_of(engine),
            }
        }
        Event::ResponseHead { number, status, .. } => Seen::Response {
            number,
            status,
            fields: fields_of(engine),
        },
        Event::Interim { number, status, .. } => Seen::Interim { number, status },
        Event::Content { number, bytes } => {
            assert!(!bytes.is_empty(), "content is never empty");
            if let Some(Seen::Content {
                number: last,
                bytes: joined,
            }) = seen.last_mut()
                && *last == number
            {
                joined.extend_from_slice(bytes.bytes());
                return;
            }
            Seen::Content {
                number,
                bytes: bytes.bytes().to_vec(),
            }
        }
        Event::EndMessage { number, trailers } => Seen::End {
            number,
            trailers: if trailers == 0 {
                Vec::new()
            } else {
                fields_of(engine)
            },
        },
        Event::Error {
            number,
            reason: why,
        } => Seen::Error {
            number,
            reason: reason(why),
        },
        Event::RequestRejected {
            number,
            status,
            reason: why,
        } => Seen::RequestRejected {
            number,
            status,
            reason: reason(why),
        },
        Event::BodyMayProceed { number } => Seen::MayProceed(number),
        Event::StoppedBody { number } => Seen::Stopped(number),
        Event::HandedOff { number, tunnel } => Seen::HandedOff { number, tunnel },
        Event::Recovery { from, until, .. } => Seen::Recovery { from, until },
        Event::RepeatWithoutExpect { number } => Seen::RepeatWithoutExpect(number),
        Event::Closed => Seen::Closed,
        Event::Refused { reason } => Seen::Refused(match reason {
            Refusal::Invalid => "invalid",
            Refusal::Closed => "closed",
        }),
    };
    seen.push(next);
}

/// Commands waiting for an engine to take them.
struct Commands(VecDeque<Cmd>);

/// The application's commands into `engine` while it has room for them,
/// then everything they enable. When nothing was taken or done, when the
/// engine next has work.
fn step_commands<C: crate::Clock>(
    engine: &mut Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, C>,
    now: Time,
    commands: &mut VecDeque<Cmd>,
) -> Option<Time> {
    let mut did = false;
    while engine.room_above() {
        let Some(command) = commands.pop_front() else {
            break;
        };
        assert!(engine.take_above(now, command).is_ok());
        did = true;
    }
    did |= engine.step(now);
    if did { Some(now) } else { engine.wake() }
}

/// The stream's events into `engine` while it has room for them, each with
/// everything it enables. When nothing was taken or done, when the engine
/// next has work.
fn step_events<C: crate::Clock>(
    engine: &mut Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, C>,
    now: Time,
    events: &mut VecDeque<StreamEvent<Buf>>,
) -> Option<Time> {
    let mut did = false;
    while engine.room_below() {
        let Some(event) = events.pop_front() else {
            break;
        };
        assert!(engine.take_below(now, event).is_ok());
        did = true;
    }
    did |= engine.step(now);
    if did { Some(now) } else { engine.wake() }
}

/// How a message's content is sent.
#[derive(Clone)]
enum Body {
    None,
    Fixed(Vec<Vec<u8>>),
    Chunked(Vec<Vec<u8>>, Pairs),
    ToClose(Vec<Vec<u8>>),
}

impl Body {
    fn content(&self) -> Vec<u8> {
        match self {
            Self::None => Vec::new(),
            Self::Fixed(pieces) | Self::Chunked(pieces, _) | Self::ToClose(pieces) => {
                pieces.concat()
            }
        }
    }

    fn kind(&self) -> BodyKind {
        match self {
            Self::None => BodyKind::None,
            Self::Fixed(pieces) => BodyKind::Length(pieces.concat().len() as u64),
            Self::Chunked(..) => BodyKind::Chunked,
            Self::ToClose(_) => BodyKind::UntilClose,
        }
    }

    /// The fields with the framing field this body needs.
    fn framed(&self, fields: &Pairs) -> Pairs {
        let mut all = fields.clone();
        match self {
            Self::Fixed(pieces) => all.push((
                b"Content-Length".to_vec(),
                std::format!("{}", pieces.concat().len()).into_bytes(),
            )),
            Self::Chunked(..) => all.push((b"Transfer-Encoding".to_vec(), b"chunked".to_vec())),
            Self::None | Self::ToClose(_) => {}
        }
        all
    }

    /// The commands that send the content and end the body.
    fn commands(&self, queue: &mut VecDeque<Cmd>) {
        match self {
            Self::None => {}
            Self::Fixed(pieces) => {
                for piece in pieces {
                    queue.push_back(Command::Content(Octets::new(Buf::of(piece))));
                }
            }
            Self::Chunked(pieces, trailers) => {
                for piece in pieces {
                    queue.push_back(Command::Content(Octets::new(Buf::of(piece))));
                }
                if trailers.is_empty() {
                    queue.push_back(Command::Finish);
                } else {
                    let (parts, _) = Parts::new(&[], trailers);
                    queue.push_back(Command::FinishWith {
                        trailers: parts,
                        room: Buf::room(512),
                    });
                }
            }
            Self::ToClose(pieces) => {
                for piece in pieces {
                    queue.push_back(Command::Content(Octets::new(Buf::of(piece))));
                }
                queue.push_back(Command::Finish);
            }
        }
    }
}

fn request(method: &str, target: &str, fields: &Pairs, body: &Body, wait: bool) -> Cmd {
    let authority = fields
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case(b"host"))
        .map_or(b"".as_slice(), |(_, value)| value.as_slice());
    let uri = if target.contains("://") {
        target.as_bytes().to_vec()
    } else if method == "CONNECT" {
        [b"https://".as_slice(), target.as_bytes()].concat()
    } else {
        [
            b"http://".as_slice(),
            authority,
            if target == "*" {
                b"/"
            } else {
                target.as_bytes()
            },
        ]
        .concat()
    };
    let (head, spans) = Parts::new(
        &[method.as_bytes(), target.as_bytes(), &uri],
        &body.framed(fields),
    );
    Command::Request {
        head,
        context: RequestContext {
            target_uri: spans[2],
            to_proxy: target.contains("://"),
            server_wide: target == "*",
            server_rejected_higher_version: false,
        },
        method: spans[0],
        target: spans[1],
        version: Version::HTTP_11,
        room: Buf::room(1024),
        kind: body.kind(),
        wait,
    }
}

fn response(status: u16, fields: &Pairs, body: &Body, kind: BodyKind) -> Cmd {
    let (head, spans) = Parts::new(&[b"OK"], &body.framed(fields));
    Command::Response {
        head,
        context: ResponseContext {
            get_length: fields
                .iter()
                .find(|(name, _)| name.eq_ignore_ascii_case(b"content-length"))
                .and_then(|(_, value)| core::str::from_utf8(value).ok()?.parse().ok()),
            upgrade_acceptable: Span { start: 0, end: 0 },
            client_needs_downgrade: false,
        },
        version: Version::HTTP_11,
        status,
        reason: spans[0],
        room: Buf::room(1024),
        kind,
        drain: true,
    }
}

/// A response the server application gives to the next complete request.
#[derive(Clone)]
struct Answer {
    status: u16,
    fields: Pairs,
    body: Body,
}

/// One end: an engine, the commands its application has for it and what
/// its application saw.
struct End {
    engine: Box<Engine>,
    commands: Commands,
    seen: Vec<Seen>,
    /// The application pulls events.
    pulls: bool,
    /// The engine and the pipe exchange items.
    wired: bool,
}

impl End {
    fn new(config: Config, server: bool) -> Self {
        Self {
            engine: engine(config, server),
            commands: Commands(VecDeque::new()),
            seen: Vec::new(),
            pulls: true,
            wired: true,
        }
    }

    /// One round at this end; whether anything moved. Every bound the
    /// engine keeps is checked after each call.
    fn round(&mut self, pipe: &mut Pipe<Buf, 8>, end: bool, now: Time) -> bool {
        // A step with no input does something exactly when the engine says
        // it has work waiting.
        let due = self.engine.wake().is_some_and(|at| at <= now);
        let wake = step_commands(&mut self.engine, now, &mut VecDeque::new());
        assert_eq!(due, wake == Some(now), "wake and step disagree");
        let mut moved = due;
        let before = self.commands.0.len();
        let _ = step_commands(&mut self.engine, now, &mut self.commands.0);
        moved |= self.commands.0.len() != before;
        self.check();
        if self.wired {
            // The engine's commands to its end of the pipe, at most a
            // batch of the pipe's eight while it has room, each checked against what the engine says it holds.
            let mut remaining = 8;
            while remaining > 0 && pipe.command_room(end) {
                let holds = self.engine.holds_down();
                let next = self.engine.give_below();
                assert_eq!(
                    holds,
                    next.is_some(),
                    "holds_down and stream_command disagree"
                );
                let Some(command) = next else { break };
                pipe.command(end, command);
                moved = true;
                remaining -= 1;
            }
            // The pipe's events for this end, while the engine has room.
            let mut did = false;
            while self.engine.room_below() {
                let Some(event) = pipe.give(end) else { break };
                assert!(self.engine.take_below(now, event).is_ok());
                did = true;
            }
            did |= self.engine.step(now);
            let wake = if did { Some(now) } else { self.engine.wake() };
            moved |= wake == Some(now);
            self.check();
        }
        if self.pulls {
            loop {
                let holds = self.engine.holds_up();
                let next = self.engine.give_above();
                assert_eq!(holds, next.is_some(), "holds_up and event disagree");
                let Some(event) = next else { break };
                see(&self.engine, event, &mut self.seen);
                moved = true;
            }
        }
        moved
    }

    fn check(&self) {
        let engine = &self.engine;
        assert!(!engine.overrun(), "an effect found no room");
        assert!(engine.user.len() <= USER);
        assert!(engine.wire.len() <= WIRE);
        assert!(engine.user_octets <= engine.config.user_octets);
        assert!(engine.wire_octets <= engine.config.transport_octets);
        assert!(engine.rules.pending() <= PENDING);
        for row in 0..PENDING {
            if let Some(exchange) = engine.exchanges.get(row) {
                let request = &exchange.request;
                let kept = request.method.len()
                    + request.te.as_ref().map_or(0, Vec::len)
                    + request.upgrade.as_ref().map_or(0, Vec::len);
                assert!(kept <= HEAD);
            }
        }
    }
}

/// A client and a server joined by a pipe, with a server application that
/// answers each complete request with the next scripted answer.
struct Pair {
    client: End,
    server: End,
    pipe: Pipe<Buf, 8>,
    now: u64,
    answers: VecDeque<Answer>,
    answered: usize,
}

const CAPACITY: usize = 256;

impl Pair {
    fn new(limit: usize) -> Self {
        let mut config = config();
        config.stream_segment = limit.min(CAPACITY);
        Self {
            client: End::new(config, false),
            server: End::new(config, true),
            pipe: Pipe::new(CAPACITY, config.stream_segment, 4096).expect("a pipe"),
            now: 0,
            answers: VecDeque::new(),
            answered: 0,
        }
    }

    /// Queues the scripted answer for each request that completed.
    fn serve(&mut self) {
        let complete = self
            .server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::End { .. }))
            .count();
        while self.answered < complete {
            self.answered += 1;
            let Some(answer) = self.answers.pop_front() else {
                continue;
            };
            let kind = answer.body.kind();
            self.server.commands.0.push_back(response(
                answer.status,
                &answer.fields,
                &answer.body,
                kind,
            ));
            answer.body.commands(&mut self.server.commands.0);
        }
    }

    /// Runs until nothing moves.
    fn settle(&mut self) {
        let mut rounds = 0;
        loop {
            let now = Time::from_micros(self.now);
            let mut moved = self.client.round(&mut self.pipe, false, now);
            moved |= self.server.round(&mut self.pipe, true, now);
            assert!(self.pipe.charged(false) <= CAPACITY);
            assert!(self.pipe.charged(true) <= CAPACITY);
            self.serve();
            if !moved {
                break;
            }
            rounds += 1;
            assert!(rounds < 100_000, "the pair never comes to rest");
        }
        assert!(
            !self.pipe.invalid_input(),
            "an engine broke the stream's rules"
        );
    }

    fn ask(&mut self, method: &str, target: &str, fields: &Pairs, body: &Body) {
        self.client
            .commands
            .0
            .push_back(request(method, target, fields, body, false));
        body.commands(&mut self.client.commands.0);
    }
}

fn pieces(bytes: &[u8], size: usize) -> Vec<Vec<u8>> {
    bytes.chunks(size).map(<[u8]>::to_vec).collect()
}

#[test]
fn connection_options_skip_quoted_commas_and_escaped_quotes() {
    use crate::fields::has_member;

    let options = br#"keep-alive, "opaque\", close, upgrade", Upgrade"#;
    assert!(has_member(options, b"keep-alive"));
    assert!(!has_member(options, b"close"));
    assert!(has_member(options, b"upgrade"));
}

fn text(length: usize, salt: u8) -> Vec<u8> {
    (0..length)
        .map(|index| b'a' + (index.to_le_bytes()[0].wrapping_mul(7).wrapping_add(salt) % 26))
        .collect()
}

/// The content events of message `number`, joined.
fn content_of(seen: &[Seen], number: u64) -> Vec<u8> {
    let mut all = Vec::new();
    for event in seen {
        if let Seen::Content { number: n, bytes } = event
            && *n == number
        {
            all.extend_from_slice(bytes);
        }
    }
    all
}

/// What the client's application sends is what the server's application
/// receives, and back, however the pipe cuts the octets.
#[test]
fn what_is_sent_is_what_arrives_for_every_segment_size() {
    let host = pairs(&[("Host", "example.test"), ("X-Note", "a b,c")]);
    let trailers = pairs(&[("X-Sum", "17")]);
    let bodies = [
        Body::None,
        Body::Fixed(pieces(&text(150, 1), 40)),
        Body::Chunked(pieces(&text(201, 2), 64), trailers.clone()),
        Body::Chunked(pieces(&text(64, 3), 7), Vec::new()),
    ];
    let targets = ["/", "/upload?x=1", "/chunks", "/small"];
    let methods = ["GET", "PUT", "PUT", "PUT"];
    let reply_fields = pairs(&[("Server", "fictionet")]);
    for limit in [1, 2, 3, 5, 17, 64, 4096] {
        let mut pair = Pair::new(limit);
        for (index, body) in bodies.iter().enumerate() {
            // The answer to each request echoes its content, framed the
            // other way.
            let content = body.content();
            let reply = match body {
                Body::None => Body::Fixed(Vec::new()),
                Body::Fixed(_) => Body::Chunked(pieces(&content, 33), trailers.clone()),
                _ => Body::Fixed(pieces(&content, 50)),
            };
            pair.answers.push_back(Answer {
                status: 200,
                fields: reply_fields.clone(),
                body: reply,
            });
            // PUT is idempotent, so the requests may be pipelined.
            pair.ask(methods[index], targets[index], &host, body);
        }
        pair.settle();
        for (index, body) in bodies.iter().enumerate() {
            let number = index as u64;
            let sent = body.framed(&host);
            assert!(
                pair.server.seen.contains(&Seen::Request {
                    number,
                    method: methods[index].as_bytes().to_vec(),
                    target: targets[index].as_bytes().to_vec(),
                    fields: sent,
                }),
                "request {number} at limit {limit}: {:?}",
                pair.server.seen
            );
            assert_eq!(content_of(&pair.server.seen, number), body.content());
            assert_eq!(
                content_of(&pair.client.seen, number),
                body.content(),
                "response {number} limit {limit}: {:?}",
                pair.client.seen
            );
            let trailer = match body {
                Body::Chunked(_, fields) => fields.clone(),
                _ => Vec::new(),
            };
            assert!(pair.server.seen.contains(&Seen::End {
                number,
                trailers: trailer
            }));
            assert_response_echo(&pair.client.seen, number, &reply_fields, limit);
        }
        // Responses come in the order of the requests (RFC 9112 9.3.2).
        let order: Vec<u64> = pair
            .client
            .seen
            .iter()
            .filter_map(|seen| match seen {
                Seen::Response { number, .. } => Some(*number),
                _ => None,
            })
            .collect();
        assert_eq!(order, [0, 1, 2, 3]);
        assert!(pair.client.engine.live() & pair.server.engine.live());
    }
}

fn assert_response_echo(seen: &[Seen], number: u64, reply_fields: &Pairs, limit: usize) {
    assert!(
        seen.iter().any(
            |seen| matches!(seen, Seen::Response { number: n, status: 200, fields }
            if *n == number && fields.starts_with(reply_fields))
        ),
        "response {number} at limit {limit}: {seen:?}"
    );
    assert!(
        seen.iter()
            .any(|seen| matches!(seen, Seen::End { number: n, .. } if *n == number))
    );
}

/// Writes raw octets into end `false` of a pipe, as far as it has room.
struct Raw {
    left: VecDeque<Vec<u8>>,
    finish: bool,
    got: Vec<u8>,
    ended: bool,
}

impl Raw {
    fn new(writes: Vec<Vec<u8>>, finish: bool) -> Self {
        Self {
            left: writes.into(),
            finish,
            got: Vec::new(),
            ended: false,
        }
    }

    fn round(&mut self, pipe: &mut Pipe<Buf, 8>) -> bool {
        self.round_for(pipe, false)
    }

    fn round_for(&mut self, pipe: &mut Pipe<Buf, 8>, end: bool) -> bool {
        let mut moved = false;
        if !self.left.is_empty() && pipe.room(end) {
            let next = self.left.pop_front().unwrap();
            let count = pipe.segment_limit().min(next.len());
            if count < next.len() {
                self.left.push_front(next[count..].to_vec());
            }
            assert!(
                pipe.take(
                    end,
                    StreamCommand::Write {
                        span: Octets::new(Buf::of(&next[..count])),
                    }
                )
                .is_ok()
            );
            moved = true;
        } else if self.left.is_empty() && self.finish {
            self.finish = false;
            assert!(pipe.take(end, StreamCommand::FinishWrite).is_ok());
            moved = true;
        }
        while let Some(event) = pipe.give(end) {
            moved = true;
            match event {
                StreamEvent::Data { span } => {
                    self.got.extend_from_slice(span.bytes());
                }
                StreamEvent::Ended(_) | StreamEvent::Failed(_) => self.ended = true,
                _ => {}
            }
        }
        moved
    }
}

/// A server fed raw octets; its application answers nothing unless told.
fn serve_raw(writes: Vec<Vec<u8>>, finish: bool) -> (End, Raw) {
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(writes, finish);
    let mut rounds = 0;
    loop {
        let mut moved = raw.round(&mut pipe);
        moved |= server.round(&mut pipe, true, Time::ZERO);
        if !moved {
            break;
        }
        rounds += 1;
        assert!(rounds < 100_000);
    }
    assert!(!pipe.invalid_input());
    (server, raw)
}

#[test]
fn a_rejected_head_reports_its_status_and_reason() {
    for (request, status, why, status_line) in [
        (
            &b"POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 1048577\r\n\r\n"[..],
            413,
            "content too large",
            &b"HTTP/1.1 413 "[..],
        ),
        (
            &b"GET / HTTP/1.1\r\n\r\n"[..],
            400,
            "bad host",
            &b"HTTP/1.1 400 "[..],
        ),
        (
            &b"GET / HTTP/1.1 extra\r\nHost: h\r\n\r\n"[..],
            400,
            "malformed",
            &b"HTTP/1.1 400 "[..],
        ),
    ] {
        let (server, peer) = serve_raw(vec![request.to_vec()], true);
        assert!(peer.got.starts_with(status_line));
        assert_eq!(
            server.seen,
            [
                Seen::RequestRejected {
                    number: 0,
                    status,
                    reason: why
                },
                Seen::Closed
            ]
        );
    }
}

const STREAM: &[u8] = b"POST /a HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhello\
GET /b?q HTTP/1.1\r\nHost: h\r\nAccept: */*\r\n\r\n\
PUT /c HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n\
3\r\nabc\r\n10\r\n0123456789abcdef\r\n0\r\nX-T: 1\r\n\r\n";

/// The server's application sees the same thing for every cut of the
/// stream into two segments, and for one octet per segment.
#[test]
fn every_cut_of_the_octets_gives_the_same_events() {
    let (whole, _) = serve_raw(vec![STREAM.to_vec()], false);
    assert_eq!(
        whole
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::Request { .. }))
            .count(),
        3
    );
    assert_eq!(content_of(&whole.seen, 0), b"hello");
    assert_eq!(content_of(&whole.seen, 2), b"abc0123456789abcdef");
    for cut in 1..STREAM.len() {
        let (server, _) = serve_raw(vec![STREAM[..cut].to_vec(), STREAM[cut..].to_vec()], false);
        assert_eq!(server.seen, whole.seen, "cut at {cut}");
    }
    let single = STREAM.iter().map(|byte| vec![*byte]).collect();
    let (server, _) = serve_raw(single, false);
    assert_eq!(server.seen, whole.seen);
}

/// An application that does not pull stops the reader. The queues stay
/// within their limits (checked every round), the peer's octets stay in
/// the pipe, and nothing is lost once the application pulls again.
#[test]
fn a_full_application_queue_stops_reading_and_loses_nothing() {
    let mut pair = Pair::new(4096);
    let host = pairs(&[("Host", "h")]);
    let body = Body::Chunked(pieces(&text(2000, 5), 64), Vec::new());
    pair.answers.push_back(Answer {
        status: 200,
        fields: Vec::new(),
        body: Body::Fixed(Vec::new()),
    });
    pair.ask("PUT", "/big", &host, &body);
    pair.server.pulls = false;
    pair.settle();
    // The server holds the head and is at rest; the client still has
    // commands it could not hand over, and the pipe is not empty.
    assert!(!pair.client.commands.0.is_empty());
    assert!(matches!(pair.client.engine.admits(), Admission::Busy));
    assert!(!pair.server.engine.room_below());
    let refused = StreamEvent::Data {
        span: Octets::new(Buf::of(b"later")),
    };
    assert!(matches!(pair.server.engine.take_below(Time::ZERO, refused),
        Err(StreamEvent::Data { span }) if span.bytes() == b"later"));
    let refused = Command::Content(Octets::new(Buf::of(b"later")));
    assert!(matches!(pair.client.engine.take_above(Time::ZERO, refused),
        Err(crate::CommandRefused::Busy(Command::Content(span))) if span.bytes() == b"later"));
    assert!(pair.pipe.charged(false) > 0);
    assert_eq!(content_of(&pair.server.seen, 0), [] as [u8; 0]);
    pair.server.pulls = true;
    pair.settle();
    assert_eq!(content_of(&pair.server.seen, 0), body.content());
    assert!(pair.client.commands.0.is_empty());
    assert!(
        pair.client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Response { status: 200, .. }))
    );
}

/// A stream that takes nothing stops the engine pulling commands: they
/// stay with the application, and all go out once the stream takes again.
#[test]
fn a_blocked_stream_leaves_commands_with_the_application() {
    let mut pair = Pair::new(4096);
    let host = pairs(&[("Host", "h")]);
    let body = Body::Fixed(pieces(&text(640, 9), 64));
    pair.answers.push_back(Answer {
        status: 204,
        fields: Vec::new(),
        body: Body::None,
    });
    pair.ask("PUT", "/x", &host, &body);
    pair.client.wired = false;
    pair.settle();
    assert!(matches!(pair.client.engine.admits(), Admission::Busy));
    assert!(pair.client.commands.0.len() >= 2);
    assert_eq!(pair.server.seen, [] as [Seen; 0]);
    pair.client.wired = true;
    pair.settle();
    assert_eq!(content_of(&pair.server.seen, 0), body.content());
    assert!(matches!(pair.client.engine.admits(), Admission::Ready));
}

/// RFC 9112 9.6: a response with "close" ends the connection after it, on
/// both sides, and the client is told nothing was left unanswered.
#[test]
fn a_closing_response_closes_both_ends() {
    let mut pair = Pair::new(7);
    let host = pairs(&[("Host", "h")]);
    let content = text(90, 4);
    pair.answers.push_back(Answer {
        status: 200,
        fields: pairs(&[("Connection", "close")]),
        body: Body::Fixed(pieces(&content, 30)),
    });
    pair.ask("GET", "/", &host, &Body::None);
    pair.settle();
    assert_eq!(content_of(&pair.client.seen, 0), content);
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
    assert_eq!(pair.client.seen.last(), Some(&Seen::Closed));
    assert_eq!(pair.server.seen.last(), Some(&Seen::Closed));
    assert!(
        pair.client
            .seen
            .contains(&Seen::Recovery { from: 1, until: 1 })
    );
    // A command after the close is refused, with no effect.
    pair.ask("GET", "/again", &host, &Body::None);
    pair.settle();
    assert_eq!(pair.client.seen.last(), Some(&Seen::Refused("closed")));
}

/// RFC 9112 6.3 item 8: a response body that runs to the close is complete
/// at a clean end of the stream.
#[test]
fn a_body_that_runs_to_the_close_ends_with_the_stream() {
    let mut pair = Pair::new(11);
    let content = text(130, 8);
    pair.answers.push_back(Answer {
        status: 200,
        fields: Vec::new(),
        body: Body::ToClose(pieces(&content, 64)),
    });
    pair.ask("GET", "/", &pairs(&[("Host", "h")]), &Body::None);
    pair.settle();
    assert_eq!(content_of(&pair.client.seen, 0), content);
    assert!(pair.client.seen.contains(&Seen::End {
        number: 0,
        trailers: Vec::new()
    }));
    assert!(
        !pair
            .client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Error { .. }))
    );
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
}

#[test]
fn a_list_cursor_at_the_largest_offset_stays_at_the_end() {
    let last = crate::fields::member(b"", usize::MAX);
    assert_eq!(
        (last.start, last.end, last.next),
        (usize::MAX, usize::MAX, usize::MAX)
    );
}

/// RFC 9110 5.6.1.2: a recipient accepts and ignores empty list members,
/// the first included. An empty member at the very start of a value is
/// trimmed to nothing, and the member after it is still found.
#[test]
fn an_empty_first_list_member_is_skipped() {
    use crate::fields::{has_member, member};
    for value in [&b""[..], b",", b",close", b", close"] {
        let first = member(value, 0);
        assert_eq!((first.start, first.end), (0, 0), "{value:?}");
    }
    let first = member(b",close", 0);
    assert_eq!(first.next, 1);
    let second = member(b",close", first.next);
    assert_eq!((second.start, second.end, second.next), (1, 6, 7));
    assert!(has_member(b",close", b"close"));
    assert!(has_member(b", ,close ,", b"close"));
    assert!(!has_member(b",", b"close"));
}

/// A server fed `octets` that answers each complete request 200 with an
/// empty body, until nothing moves: what it saw and what it sent.
fn answer_each_raw(octets: &[u8]) -> (End, Raw) {
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![octets.to_vec()], false);
    let mut answered = 0;
    let mut rounds = 0;
    loop {
        let mut moved = raw.round(&mut pipe);
        moved |= server.round(&mut pipe, true, Time::ZERO);
        let complete = server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::End { .. }))
            .count();
        while answered < complete {
            answered += 1;
            let body = Body::Fixed(Vec::new());
            let kind = body.kind();
            server
                .commands
                .0
                .push_back(response(200, &Vec::new(), &body, kind));
            body.commands(&mut server.commands.0);
            moved = true;
        }
        if !moved {
            break;
        }
        rounds += 1;
        assert!(rounds < 100_000);
    }
    assert!(!pipe.invalid_input());
    (server, raw)
}

/// RFC 9112 9.6 through RFC 9110 5.6.1.2: a request whose Connection field
/// starts with an empty member still asks to close. A sender may not write
/// one, so the requests come as raw octets: the server answers the first,
/// says close, ends its side, and does not answer the request pipelined
/// after it. With no close member both are answered.
#[test]
fn a_close_after_an_empty_member_closes_the_connection() {
    let answers = |got: &[u8]| got.windows(15).filter(|w| *w == b"HTTP/1.1 200 OK").count();
    let next = "GET /b HTTP/1.1\r\nHost: h\r\n\r\n";
    for value in ["close", ",close", ", close", ",,close", ", ,close"] {
        let requests =
            std::format!("GET /a HTTP/1.1\r\nHost: h\r\nConnection: {value}\r\n\r\n{next}");
        let (_, raw) = answer_each_raw(requests.as_bytes());
        assert_eq!(status_of(&raw.got), b"200", "{value}");
        assert!(has_close(&raw.got), "{value}");
        assert!(raw.ended, "{value}");
        assert_eq!(answers(&raw.got), 1, "{value}");
    }
    for value in [",", ", keep-alive", ",,"] {
        let requests =
            std::format!("GET /a HTTP/1.1\r\nHost: h\r\nConnection: {value}\r\n\r\n{next}");
        let (server, raw) = answer_each_raw(requests.as_bytes());
        assert!(!has_close(&raw.got), "{value}");
        assert!(!raw.ended, "{value}");
        assert!(server.engine.live(), "{value}");
        assert_eq!(answers(&raw.got), 2, "{value}");
    }
}

/// RFC 9112 9.6: a client that closes between requests ends the
/// connection on both sides once the server has nothing left to answer.
#[test]
fn an_application_close_ends_an_idle_connection() {
    let mut pair = Pair::new(4096);
    pair.answers.push_back(Answer {
        status: 200,
        fields: Vec::new(),
        body: Body::Fixed(Vec::new()),
    });
    pair.ask("GET", "/", &pairs(&[("Host", "h")]), &Body::None);
    pair.settle();
    pair.client.commands.0.push_back(Command::Close);
    pair.settle();
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
    assert_eq!(pair.server.seen.last(), Some(&Seen::Closed));
    assert_eq!(pair.client.seen.last(), Some(&Seen::Closed));
}

fn status_of(octets: &[u8]) -> &[u8] {
    assert!(octets.starts_with(b"HTTP/1.1 "), "{octets:?}");
    &octets[9..12]
}

fn has_close(octets: &[u8]) -> bool {
    let lower = octets.to_ascii_lowercase();
    lower
        .windows(19)
        .any(|window| window == b"\r\nconnection: close")
}

/// RFC 9112 3.2: a request with no Host is answered 400 without the
/// application, and the server closes (RFC 9112 9.6).
#[test]
fn a_rejected_request_is_answered_and_the_connection_closes() {
    let (server, raw) = serve_raw(vec![b"GET / HTTP/1.1\r\n\r\n".to_vec()], true);
    assert_eq!(status_of(&raw.got), b"400");
    assert!(has_close(&raw.got));
    assert!(raw.ended);
    assert!(!server.engine.live());
    assert_eq!(
        server.seen,
        [
            Seen::RequestRejected {
                number: 0,
                status: 400,
                reason: "bad host",
            },
            Seen::Closed,
        ]
    );
}

/// RFC 9112 3: an overlong request-target is answered 414.
#[test]
fn an_overlong_target_is_answered_414() {
    let mut request = b"GET /".to_vec();
    request.extend(std::iter::repeat_n(b'a', 400));
    request.extend_from_slice(b" HTTP/1.1\r\nHost: h\r\n\r\n");
    let (_, raw) = serve_raw(pieces(&request, 100), true);
    assert_eq!(status_of(&raw.got), b"414");
    assert!(has_close(&raw.got));
}

/// RFC 9112 8: a request cut short by the end of the stream is reported
/// incomplete, and answered 400.
#[test]
fn a_request_cut_short_is_incomplete() {
    let octets = b"POST /a HTTP/1.1\r\nHost: h\r\nContent-Length: 50\r\n\r\nonly this".to_vec();
    let (server, raw) = serve_raw(vec![octets], true);
    assert!(server.seen.contains(&Seen::Error {
        number: 0,
        reason: "incomplete"
    }));
    assert_eq!(content_of(&server.seen, 0), b"only this");
    assert_eq!(status_of(&raw.got), b"400");
    assert!(!server.engine.live());
}

/// RFC 9112 9.6: requests complete before the client finished sending are
/// still answered, in order, before the server closes.
#[test]
fn requests_before_a_half_close_are_still_answered() {
    let octets = b"GET /1 HTTP/1.1\r\nHost: h\r\n\r\nGET /2 HTTP/1.1\r\nHost: h\r\n\r\n".to_vec();
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![octets], true);
    let mut answered = 0;
    for _ in 0..200 {
        let mut moved = raw.round(&mut pipe);
        moved |= server.round(&mut pipe, true, Time::ZERO);
        let complete = server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::End { .. }))
            .count();
        while answered < complete {
            answered += 1;
            let body = Body::Fixed(vec![std::format!("answer {answered}").into_bytes()]);
            let kind = body.kind();
            server
                .commands
                .0
                .push_back(response(200, &Vec::new(), &body, kind));
            body.commands(&mut server.commands.0);
            moved = true;
        }
        if !moved {
            break;
        }
    }
    let got = raw.got.clone();
    let first = got
        .windows(8)
        .position(|window| window == b"answer 1")
        .expect("the first answer");
    let second = got
        .windows(8)
        .position(|window| window == b"answer 2")
        .expect("the second answer");
    assert!(first < second);
    assert!(raw.ended);
    assert!(!server.engine.live());
}

/// A lost connection ends both engines, and the client learns which
/// requests got no final response (RFC 9112 9.3.1).
#[test]
fn a_lost_connection_reports_the_unanswered_requests() {
    let mut pair = Pair::new(4096);
    let host = pairs(&[("Host", "h")]);
    pair.ask("GET", "/1", &host, &Body::None);
    pair.ask("GET", "/2", &host, &Body::None);
    pair.settle();
    pair.pipe.fail(Failure { code: 7 });
    pair.settle();
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
    assert!(
        pair.client
            .seen
            .contains(&Seen::Recovery { from: 0, until: 2 })
    );
    assert_eq!(pair.client.seen.last(), Some(&Seen::Closed));
    assert_eq!(pair.server.seen.last(), Some(&Seen::Closed));
}

/// RFC 9110 10.1.1: a server sends 100 for a request that waits for it,
/// without its application, and the client's body then proceeds.
#[test]
fn a_waiting_request_gets_100_and_proceeds() {
    let mut pair = Pair::new(9);
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(pieces(&text(100, 2), 50));
    pair.answers.push_back(Answer {
        status: 201,
        fields: Vec::new(),
        body: Body::Fixed(Vec::new()),
    });
    pair.client
        .commands
        .0
        .push_back(request("PUT", "/doc", &fields, &body, true));
    pair.settle();
    let seen = &pair.client.seen;
    let interim = seen
        .iter()
        .position(|seen| matches!(seen, Seen::Interim { status: 100, .. }));
    let proceed = seen.iter().position(|seen| *seen == Seen::MayProceed(0));
    assert!(interim.is_some() & proceed.is_some(), "{seen:?}");
    body.commands(&mut pair.client.commands.0);
    pair.settle();
    assert_eq!(content_of(&pair.server.seen, 0), body.content());
    assert!(
        pair.client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Response { status: 201, .. }))
    );
}

/// RFC 9110 10.1.1: the wait for 100 ends at its deadline, and the step
/// before says when that is.
#[test]
fn the_wait_for_100_ends_at_its_deadline() {
    let mut client = End::new(config(), false);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(vec![b"data".to_vec()]);
    client
        .commands
        .0
        .push_back(request("PUT", "/doc", &fields, &body, true));
    while client.round(&mut pipe, false, Time::from_micros(5)) {}
    let wake = step_commands(
        &mut client.engine,
        Time::from_micros(5),
        &mut client.commands.0,
    );
    assert_eq!(wake, Some(Time::from_micros(1005)));
    assert!(!client.seen.contains(&Seen::MayProceed(0)));
    while client.round(&mut pipe, false, Time::from_micros(1004)) {}
    assert!(!client.seen.contains(&Seen::MayProceed(0)));
    while client.round(&mut pipe, false, Time::from_micros(1005)) {}
    assert!(client.seen.contains(&Seen::MayProceed(0)));
}

#[test]
fn stepping_only_at_wake_sees_continue_then_idle() {
    let mut settings = config();
    settings.idle_timeout = Some(2000);
    let opened = Time::from_micros(10_000);
    let mut client = Engine::new(opened, settings, false, AppKnowledge, NoClock).unwrap();
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(vec![b"data".to_vec()]);
    let put = request("PUT", "/doc", &fields, &body, true);
    assert!(client.take_above(opened, put).is_ok());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::Write { .. })
    ));

    let proceed = client.wake().expect("waiting for Continue");
    assert_eq!(proceed, Time::from_micros(11_000));
    assert!(client.step(proceed));
    assert!(matches!(
        client.give_above(),
        Some(Event::BodyMayProceed { number: 0 })
    ));

    let idle = client.wake().expect("waiting for activity");
    assert_eq!(idle, Time::from_micros(12_000));
    assert!(client.step(idle));
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
}

#[test]
fn a_reply_beats_the_idle_timeout_only_before_the_deadline() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let opened = Time::from_micros(10_000);
    for at in [Time::from_micros(10_029), Time::from_micros(10_030)] {
        let mut client = Engine::new(opened, settings, false, AppKnowledge, NoClock).unwrap();
        let get = request("GET", "/", &pairs(&[("Host", "h")]), &Body::None, false);
        assert!(client.take_above(opened, get).is_ok());
        assert!(matches!(
            client.give_below(),
            Some(StreamCommand::Write { .. })
        ));
        let due = client.wake().expect("waiting for a reply");
        assert_eq!(due, Time::from_micros(10_030));
        let reply = StreamEvent::Data {
            span: Octets::new(Buf::of(b"HTTP/1.1 204 No Content\r\n\r\n")),
        };
        assert!(client.take_below(at, reply).is_ok());
        if at < due {
            assert!(matches!(
                client.give_above(),
                Some(Event::ResponseHead {
                    number: 0,
                    status: 204,
                    ..
                })
            ));
            assert!(client.give_below().is_none());
            assert_eq!(client.wake(), Some(Time::ZERO));
            assert!(client.step(at));
            assert_eq!(client.wake(), Some(Time::from_micros(10_059)));
        } else {
            // Intake runs the timeout first. The half-closed client drains the reply.
            assert!(matches!(
                client.give_below(),
                Some(StreamCommand::FinishWrite)
            ));
            assert!(client.give_above().is_none());
            assert!(!client.step(due));
            let close = client.wake().expect("waiting for the peer to close");
            assert_eq!(close, Time::from_micros(10_060));
            assert!(client.step(close));
            assert!(matches!(
                client.give_above(),
                Some(Event::Recovery {
                    from: 0,
                    until: 1,
                    ..
                })
            ));
        }
    }
}

/// RFC 9112 9.5: an idle connection closes at the configured time.
#[test]
fn an_idle_connection_times_out() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut server = End::new(settings, true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(Vec::new(), false);
    let wake = step_commands(&mut server.engine, Time::ZERO, &mut server.commands.0);
    assert_eq!(wake, Some(Time::from_micros(30)));
    for now in [10, 29, 30] {
        loop {
            let mut moved = raw.round(&mut pipe);
            moved |= server.round(&mut pipe, true, Time::from_micros(now));
            if !moved {
                break;
            }
        }
        assert_eq!(raw.ended, now == 30, "at {now}");
    }
}

#[test]
fn idle_timeout_restarts_after_the_last_response_is_written() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut server = engine(settings, true);
    for (number, request) in [
        &b"GET /one HTTP/1.1\r\nHost: h\r\n\r\n"[..],
        &b"GET /two HTTP/1.1\r\nHost: h\r\n\r\n"[..],
    ]
    .into_iter()
    .enumerate()
    {
        assert!(server.room_below());
        assert!(
            server
                .take_below(
                    Time::ZERO,
                    StreamEvent::Data {
                        span: Octets::new(Buf::of(request)),
                    },
                )
                .is_ok()
        );
        assert!(matches!(
            server.give_above(),
            Some(Event::RequestHead { number: n }) if n == number as u64
        ));
        assert!(matches!(
            server.give_above(),
            Some(Event::EndMessage { number: n, .. }) if n == number as u64
        ));
        server.step(Time::ZERO);
    }
    assert_eq!(server.wake(), None);
    assert!(!server.step(Time::from_micros(80)));

    let no_content = || response(204, &Vec::new(), &Body::None, BodyKind::None);
    assert!(
        server
            .take_above(Time::from_micros(80), no_content())
            .is_ok()
    );
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert_eq!(server.wake(), None);
    assert!(!server.step(Time::from_micros(120)));

    assert!(
        server
            .take_above(Time::from_micros(120), no_content())
            .is_ok()
    );
    assert!(server.holds_down());
    assert_eq!(server.wake(), Some(Time::from_micros(150)));
    assert!(!server.step(Time::from_micros(149)));
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert!(!server.holds_down());

    assert_eq!(server.wake(), Some(Time::from_micros(179)));
    assert!(!server.step(Time::from_micros(178)));
    assert!(server.step(Time::from_micros(179)));
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
}

fn server_with_a_delivered_request_and_idle_timeout() -> Box<Engine> {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut server = engine(settings, true);
    assert!(
        server
            .take_below(
                Time::ZERO,
                StreamEvent::Data {
                    span: Octets::new(Buf::of(b"GET / HTTP/1.1\r\nHost: h\r\n\r\n")),
                },
            )
            .is_ok()
    );
    assert!(matches!(
        server.give_above(),
        Some(Event::RequestHead { number: 0 })
    ));
    assert!(matches!(
        server.give_above(),
        Some(Event::EndMessage { number: 0, .. })
    ));
    server.step(Time::ZERO);
    server
}

#[test]
fn an_unread_response_times_out_after_it_is_queued() {
    let mut server = server_with_a_delivered_request_and_idle_timeout();
    assert!(!server.step(Time::from_micros(550)));
    assert!(
        server
            .take_above(
                Time::from_micros(550),
                response(204, &Vec::new(), &Body::None, BodyKind::None),
            )
            .is_ok()
    );
    assert!(server.holds_down());
    assert_eq!(server.wake(), Some(Time::from_micros(580)));
    assert!(!server.step(Time::from_micros(579)));
    assert!(server.step(Time::from_micros(580)));
    assert!(server.step(Time::from_micros(610)));
    assert!(matches!(server.give_above(), Some(Event::Closed)));
}

#[test]
fn an_unread_chunk_times_out_while_it_is_queued_behind_the_head() {
    let mut server = server_with_a_delivered_request_and_idle_timeout();
    let body = Body::Chunked(vec![b"abc".to_vec()], Vec::new());
    assert!(
        server
            .take_above(
                Time::from_micros(550),
                response(200, &Vec::new(), &body, body.kind())
            )
            .is_ok()
    );
    assert!(server.room_above());
    assert!(
        server
            .take_above(
                Time::from_micros(550),
                Command::Content(Octets::new(Buf::of(b"abc")))
            )
            .is_ok()
    );
    assert!(server.holds_down());
    assert_eq!(server.wake(), Some(Time::from_micros(580)));
    assert!(!server.step(Time::from_micros(579)));
    assert!(server.step(Time::from_micros(580)));
    assert!(server.step(Time::from_micros(610)));
    assert!(matches!(server.give_above(), Some(Event::Closed)));
}

#[test]
fn idle_timeout_pauses_between_response_body_writes() {
    let mut server = server_with_a_delivered_request_and_idle_timeout();
    let body = Body::Fixed(vec![b"a".to_vec(), b"b".to_vec()]);
    assert!(
        server
            .take_above(
                Time::from_micros(550),
                response(200, &Vec::new(), &body, body.kind())
            )
            .is_ok()
    );
    assert_eq!(server.wake(), Some(Time::from_micros(580)));
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert_eq!(server.wake(), None);
    assert!(!server.step(Time::from_micros(1100)));

    assert!(
        server
            .take_above(
                Time::from_micros(1100),
                Command::Content(Octets::new(Buf::of(b"a")))
            )
            .is_ok()
    );
    assert_eq!(server.wake(), Some(Time::from_micros(1130)));
    assert!(!server.step(Time::from_micros(1129)));
    assert!(
        matches!(server.give_below(), Some(StreamCommand::Write { span }) if span.bytes() == b"a")
    );
    assert_eq!(server.wake(), None);
    assert!(!server.step(Time::from_micros(1650)));

    assert!(
        server
            .take_above(
                Time::from_micros(1650),
                Command::Content(Octets::new(Buf::of(b"b")))
            )
            .is_ok()
    );
    assert_eq!(server.wake(), Some(Time::from_micros(1680)));
    assert!(!server.step(Time::from_micros(1660)));
    assert!(
        matches!(server.give_below(), Some(StreamCommand::Write { span }) if span.bytes() == b"b")
    );
    assert_eq!(server.wake(), Some(Time::from_micros(1690)));
    assert!(server.step(Time::from_micros(1690)));
}

#[test]
fn an_incomplete_request_still_times_out() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    for (request, has_head) in [
        (&b"GET / HTTP/1.1\r\nHost: h"[..], false),
        (
            &b"POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\nx"[..],
            true,
        ),
    ] {
        let mut server = engine(settings, true);
        assert!(
            server
                .take_below(
                    Time::ZERO,
                    StreamEvent::Data {
                        span: Octets::new(Buf::of(request)),
                    },
                )
                .is_ok()
        );
        assert_eq!(
            matches!(server.give_above(), Some(Event::RequestHead { number: 0 })),
            has_head
        );
        while server.give_above().is_some() {}
        server.step(Time::ZERO);
        assert_eq!(server.wake(), Some(Time::from_micros(30)));
        assert!(!server.step(Time::from_micros(29)));
        assert!(server.step(Time::from_micros(30)));
        assert!(matches!(
            server.give_below(),
            Some(StreamCommand::FinishWrite)
        ));
    }
}

#[test]
fn an_incomplete_request_times_out_with_continue_queued() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut server = engine(settings, true);
    assert!(server.take_below(
        Time::ZERO,
        StreamEvent::Data {
            span: Octets::new(Buf::of(
                b"POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\nExpect: 100-continue\r\n\r\n",
            )),
        },
    ).is_ok());
    assert!(matches!(
        server.give_above(),
        Some(Event::RequestHead { number: 0 })
    ));
    server.step(Time::ZERO);
    assert!(server.holds_down());
    assert_eq!(server.wake(), Some(Time::from_micros(30)));
    assert!(!server.step(Time::from_micros(29)));
    assert!(server.step(Time::from_micros(30)));
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert!(matches!(
        server.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
}

/// RFC 9110 7.8: a 101 that selects an offered protocol hands the
/// connection over on both sides, with the octets that follow it.
#[test]
fn an_upgrade_hands_the_connection_over() {
    let mut pair = Pair::new(4096);
    let fields = pairs(&[
        ("Host", "h"),
        ("Connection", "upgrade"),
        ("Upgrade", "websocket, IRC/6.9"),
    ]);
    pair.ask("GET", "/chat", &fields, &Body::None);
    pair.settle();
    let reply = pairs(&[("Connection", "upgrade"), ("Upgrade", "irc/6.9")]);
    pair.server
        .commands
        .0
        .push_back(response(101, &reply, &Body::None, BodyKind::Switched));
    pair.settle();
    let handed = Seen::HandedOff {
        number: 0,
        tunnel: false,
    };
    assert_eq!(pair.server.seen.last(), Some(&handed));
    assert_eq!(pair.client.seen.last(), Some(&handed));
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
}

/// RFC 9110 7.8: a 101 that selects a protocol the request did not offer
/// is an error, and the client closes.
#[test]
fn an_upgrade_to_an_unoffered_protocol_is_refused() {
    let mut client = End::new(config(), false);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let fields = pairs(&[
        ("Host", "h"),
        ("Connection", "upgrade"),
        ("Upgrade", "websocket"),
    ]);
    client
        .commands
        .0
        .push_back(request("GET", "/chat", &fields, &Body::None, false));
    let mut raw = Raw::new(
        vec![
            b"HTTP/1.1 101 Switching Protocols\r\nConnection: upgrade\r\nUpgrade: h2c\r\n\r\n"
                .to_vec(),
        ],
        false,
    );
    loop {
        let mut moved = client.round(&mut pipe, false, Time::ZERO);
        moved |= raw.round_for(&mut pipe, true);
        if !moved {
            break;
        }
    }
    assert!(client.seen.contains(&Seen::Error {
        number: 0,
        reason: "invalid switch"
    }));
    assert_eq!(client.seen.last(), Some(&Seen::Closed));
    assert!(!pipe.invalid_input());
}

/// RFC 9110 7.8: a refused server selection leaves the request available
/// for a valid response, even after another request reused the head buffer.
#[test]
fn a_server_checks_the_retained_upgrade_offer() {
    for limit in [1, 17, 4096] {
        let mut pair = Pair::new(limit);
        let fields = pairs(&[
            ("Host", "h"),
            ("Connection", "upgrade"),
            ("Upgrade", "websocket"),
            ("Upgrade", "IRC/6.9"),
        ]);
        pair.ask("GET", "/chat", &fields, &Body::None);
        pair.ask("GET", "/later", &pairs(&[("Host", "h")]), &Body::None);
        pair.settle();
        for selected in ["h2c", "irc/6.8"] {
            let reply = pairs(&[("Connection", "upgrade"), ("Upgrade", selected)]);
            pair.server.commands.0.push_back(response(
                101,
                &reply,
                &Body::None,
                BodyKind::Switched,
            ));
            pair.settle();
            assert_eq!(pair.server.seen.last(), Some(&Seen::Refused("invalid")));
            assert!(pair.server.engine.live() & pair.client.engine.live());
        }
        let reply = pairs(&[("Connection", "upgrade"), ("Upgrade", "irc/6.9")]);
        pair.server
            .commands
            .0
            .push_back(response(101, &reply, &Body::None, BodyKind::Switched));
        pair.settle();
        assert_eq!(
            pair.server.seen.last(),
            Some(&Seen::HandedOff {
                number: 0,
                tunnel: false
            })
        );
        assert_eq!(
            pair.client.seen.last(),
            Some(&Seen::HandedOff {
                number: 0,
                tunnel: false
            })
        );
    }
}

/// A 205 cannot promise nonempty fixed-length content (RFC 9110 15.3.6).
/// Refusal leaves the pending exchange available for a valid empty 205.
#[test]
fn a_205_refuses_nonzero_fixed_length_before_starting_the_response() {
    let mut pair = Pair::new(1);
    pair.ask("GET", "/reset", &pairs(&[("Host", "h")]), &Body::None);
    pair.settle();
    pair.server.commands.0.push_back(response(
        205,
        &Vec::new(),
        &Body::Fixed(vec![b"x".to_vec()]),
        BodyKind::Length(1),
    ));
    pair.settle();
    assert_eq!(pair.server.seen.last(), Some(&Seen::Refused("invalid")));
    assert!(
        !pair
            .client
            .seen
            .iter()
            .any(|event| matches!(event, Seen::Response { .. }))
    );
    pair.server.commands.0.push_back(response(
        205,
        &Vec::new(),
        &Body::Fixed(Vec::new()),
        BodyKind::Length(0),
    ));
    pair.settle();
    assert!(
        pair.client
            .seen
            .iter()
            .any(|event| matches!(event, Seen::Response { status: 205, .. }))
    );
    assert!(pair.client.seen.contains(&Seen::End {
        number: 0,
        trailers: Vec::new()
    }));
    assert_eq!(content_of(&pair.client.seen, 0), [] as [u8; 0]);
}

/// Absolute-form authority replaces Host at delivery (RFC 9112 3.2.2).
#[test]
fn absolute_form_delivery_omits_host_without_hiding_other_fields() {
    let bytes = b"GET http://origin.test/a HTTP/1.1\r\nHost: ignored.test\r\nX-Note: kept\r\n\r\n";
    for size in [1, 7, bytes.len()] {
        let (server, _) = serve_raw(pieces(bytes, size), false);
        let fields = server
            .seen
            .iter()
            .find_map(|event| match event {
                Seen::Request { fields, .. } => Some(fields),
                _ => None,
            })
            .expect("an accepted absolute-form request");
        assert!(
            !fields
                .iter()
                .any(|(name, _)| name.eq_ignore_ascii_case(b"host"))
        );
        assert!(
            fields
                .iter()
                .any(|(name, value)| name == b"X-Note" && value == b"kept")
        );
    }
}

#[test]
fn a_connection_takes_no_memory_for_lines_no_head_had() {
    /// A server for heads of 4,096 octets, which can have 1,365 lines.
    type Large<const LINES: usize> =
        Http1<Buf, Parts, 8227, LINES, PENDING, USER, WIRE, AppKnowledge, NoClock>;
    assert_eq!(size_of::<Large<1366>>(), size_of::<Large<3>>());
}

#[test]
fn a_head_with_the_most_lines_its_limit_allows_is_taken_whole() {
    // The shortest line of a valid head is four octets, "a:" and its CRLF.
    // The limit counts Host and the empty line at the end too.
    let host = "Host: x\r\n";
    let lines = (config().decoder.limits.max_header - host.len() - 2) / 4;
    let few = "GET /few HTTP/1.1\r\nHost: x\r\nb: 1\r\n\r\n";
    let many = std::format!("GET /many HTTP/1.1\r\n{host}{}\r\n", "a:\r\n".repeat(lines));
    // Few lines before and after, so that the rows of one head are never
    // taken for those of another.
    let octets = std::format!("{few}{many}{few}");
    for size in [1, 7, 64, CAPACITY] {
        let counts: Vec<usize> = serve_raw(pieces(octets.as_bytes(), size), false)
            .0
            .seen
            .iter()
            .filter_map(|seen| match seen {
                Seen::Request { fields, .. } => Some(fields.len()),
                _ => None,
            })
            .collect();
        assert_eq!(counts, [2, lines + 1, 2], "in segments of {size}");
    }
}

#[test]
fn absolute_form_field_view_ends_before_trailers_and_the_next_head() {
    let bytes = b"POST http://origin.test/a HTTP/1.1\r\nHost: ignored.test\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\nX-End: kept\r\n\r\nGET /next HTTP/1.1\r\nHost: next.test\r\n\r\n";
    for size in [1, 13, bytes.len()] {
        let (server, _) = serve_raw(pieces(bytes, size), false);
        assert_eq!(content_of(&server.seen, 0), b"x");
        assert!(server.seen.contains(&Seen::End {
            number: 0,
            trailers: pairs(&[("X-End", "kept")]),
        }));
        assert!(server.seen.iter().any(|event| {
            match event {
                Seen::Request {
                    number: 1, fields, ..
                } => fields.iter().any(|(name, value)| {
                    name.eq_ignore_ascii_case(b"host") && value == b"next.test"
                }),
                _ => false,
            }
        }));
    }
}

/// RFC 9110 9.3.6: a 2xx to CONNECT makes the connection a tunnel, and
/// the octets after the head go to its next owner unread.
#[test]
fn a_successful_connect_becomes_a_tunnel() {
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let octets = b"CONNECT h.test:443 HTTP/1.1\r\nHost: h.test:443\r\n\r\ntunnel octets".to_vec();
    let mut raw = Raw::new(vec![octets], false);
    for _ in 0..50 {
        raw.round(&mut pipe);
        server.round(&mut pipe, true, Time::ZERO);
    }
    assert!(server.seen.iter().any(
        |seen| matches!(seen, Seen::Request { method, .. } if method.as_slice() == b"CONNECT")
    ));
    server
        .commands
        .0
        .push_back(response(200, &Vec::new(), &Body::None, BodyKind::Tunnel));
    for _ in 0..50 {
        raw.round(&mut pipe);
        server.round(&mut pipe, true, Time::ZERO);
    }
    assert_eq!(status_of(&raw.got), b"200");
    assert_eq!(
        server.seen.last(),
        Some(&Seen::HandedOff {
            number: 0,
            tunnel: true
        })
    );
    let rest = server.engine.rest().expect("the octets after the head");
    assert_eq!(rest.bytes(), b"tunnel octets");
}

/// RFC 9110 9.3.2: a response to HEAD has no content, whatever its
/// Content-Length says, and the next response follows it.
#[test]
fn a_response_to_head_has_no_content() {
    let mut pair = Pair::new(3);
    let host = pairs(&[("Host", "h")]);
    pair.ask("HEAD", "/", &host, &Body::None);
    pair.ask("GET", "/", &host, &Body::None);
    pair.settle();
    let length = pairs(&[("Content-Length", "500")]);
    pair.server
        .commands
        .0
        .push_back(response(200, &length, &Body::None, BodyKind::None));
    let body = Body::Fixed(vec![b"second".to_vec()]);
    let kind = body.kind();
    pair.server
        .commands
        .0
        .push_back(response(200, &Vec::new(), &body, kind));
    body.commands(&mut pair.server.commands.0);
    pair.settle();
    assert_eq!(content_of(&pair.client.seen, 0), [] as [u8; 0]);
    assert_eq!(content_of(&pair.client.seen, 1), b"second");
    assert!(pair.client.engine.live());
}

#[test]
fn target_context_must_agree_with_the_wire_target() {
    let mut pair = Pair::new(3);
    let host = pairs(&[("Host", "h")]);
    let mut wrong = request("GET", "/", &host, &Body::None, false);
    if let Command::Request {
        context, method, ..
    } = &mut wrong
    {
        context.target_uri = *method;
    }
    pair.client.commands.0.push_back(wrong);
    pair.settle();
    assert_eq!(pair.client.seen, [Seen::Refused("invalid")]);
    assert_eq!(pair.server.seen, [] as [Seen; 0]);
    pair.ask("GET", "/", &host, &Body::None);
    pair.settle();
    assert!(
        pair.server
            .seen
            .iter()
            .any(|e| matches!(e, Seen::Request { number: 0, .. }))
    );
}

fn response_date_commands(date: &[u8; 29]) -> Commands {
    let body = Body::Fixed(Vec::new());
    Commands(VecDeque::from([
        response(
            200,
            &pairs(&[("Date", "Mon, 27 Jul 2009 12:28:52 GMT")]),
            &body,
            body.kind(),
        ),
        response(
            200,
            &pairs(&[("Date", core::str::from_utf8(date).unwrap())]),
            &body,
            body.kind(),
        ),
    ]))
}

#[test]
fn utc_clock_controls_application_and_generated_response_dates() {
    const DATE: [u8; 29] = *b"Mon, 27 Jul 2009 12:28:53 GMT";
    struct Utc;
    impl crate::Clock for Utc {
        fn date(&self, now: Time) -> Option<[u8; 29]> {
            assert_eq!(now.as_micros(), 7);
            Some(DATE)
        }
    }
    type Server = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, Utc>;
    for malformed in [false, true] {
        let mut server = Server::new(Time::ZERO, config(), true, AppKnowledge, Utc).unwrap();
        let request = if malformed {
            b"GET / HTTP/1.1\r\n\r\n".as_slice()
        } else {
            b"GET / HTTP/1.1\r\nHost: h\r\n\r\n".as_slice()
        };
        let mut source = VecDeque::from([(StreamEvent::Data {
            span: Octets::new(Buf::of(request)),
        })]);
        for _ in 0..8 {
            step_events(&mut server, Time::from_micros(7), &mut source);
            while server.give_above().is_some() {}
        }
        if !malformed {
            let mut commands = response_date_commands(&DATE);
            for _ in 0..8 {
                step_commands(&mut server, Time::from_micros(7), &mut commands.0);
                while let Some(event) = server.give_above() {
                    assert!(matches!(
                        event,
                        Event::Refused {
                            reason: Refusal::Invalid
                        }
                    ));
                }
            }
            assert!(commands.0.is_empty());
        }
        let mut wire = Vec::new();
        while let Some(command) = server.give_below() {
            if let StreamCommand::Write { span } = command {
                wire.extend_from_slice(span.bytes());
            }
        }
        assert!(!server.overrun());
        assert!(wire.starts_with(if malformed {
            b"HTTP/1.1 400"
        } else {
            b"HTTP/1.1 200"
        }));
        assert!(wire.windows(DATE.len()).any(|bytes| bytes == DATE));
        assert!(
            !wire
                .windows(29)
                .any(|bytes| bytes == b"Mon, 27 Jul 2009 12:28:52 GMT")
        );
    }
}

#[test]
fn a_refused_head_response_keeps_the_original_request_context() {
    let mut pair = Pair::new(3);
    let host = pairs(&[("Host", "h")]);
    pair.ask("HEAD", "/", &host, &Body::None);
    pair.ask("GET", "/later", &host, &Body::None);
    pair.settle();
    let fields = pairs(&[("Content-Length", "500")]);
    let mut wrong = response(200, &fields, &Body::None, BodyKind::None);
    if let Command::Response { context, .. } = &mut wrong {
        context.get_length = Some(499);
    }
    pair.server.commands.0.push_back(wrong);
    pair.settle();
    assert!(pair.server.seen.contains(&Seen::Refused("invalid")));
    assert_eq!(pair.client.seen, [] as [Seen; 0]);
    pair.server
        .commands
        .0
        .push_back(response(200, &fields, &Body::None, BodyKind::None));
    pair.settle();
    assert!(
        pair.client
            .seen
            .iter()
            .any(|e| matches!(e, Seen::End { number: 0, .. }))
    );
    assert_eq!(content_of(&pair.client.seen, 0), [] as [u8; 0]);
}

/// Commands no rule allows are refused with no effect: the next valid
/// command still works.
#[test]
fn commands_no_rule_allows_are_refused() {
    let mut pair = Pair::new(4096);
    let host = pairs(&[("Host", "h")]);
    // Content with no message being sent, and a request with no Host.
    pair.client
        .commands
        .0
        .push_back(Command::Content(Octets::new(Buf::of(b"stray"))));
    pair.ask("GET", "/", &Vec::new(), &Body::None);
    pair.settle();
    assert_eq!(
        pair.client.seen,
        [Seen::Refused("invalid"), Seen::Refused("invalid")]
    );
    assert_eq!(pair.server.seen, [] as [Seen; 0]);
    // A response with no request to answer.
    pair.server
        .commands
        .0
        .push_back(response(200, &Vec::new(), &Body::None, BodyKind::None));
    pair.settle();
    assert_eq!(pair.server.seen, [Seen::Refused("invalid")]);
    pair.answers.push_back(Answer {
        status: 200,
        fields: Vec::new(),
        body: Body::Fixed(Vec::new()),
    });
    pair.ask("GET", "/", &host, &Body::None);
    pair.settle();
    assert!(
        pair.client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Response { status: 200, .. }))
    );
}

/// RFC 9112 9.3.2: a request that is not idempotent is not followed by
/// another until it is answered.
#[test]
fn nothing_is_pipelined_behind_a_request_that_cannot_be_repeated() {
    let mut pair = Pair::new(4096);
    let host = pairs(&[("Host", "h")]);
    pair.server.pulls = false;
    pair.ask("POST", "/order", &host, &Body::Fixed(vec![b"one".to_vec()]));
    pair.ask("GET", "/", &host, &Body::None);
    pair.settle();
    assert_eq!(pair.client.seen, [Seen::Refused("invalid")]);
}

/// RFC 9112 8: a response cut short by an end that is not clean is
/// incomplete.
#[test]
fn a_truncated_response_is_incomplete() {
    for terminal in [
        StreamEvent::Ended(ReceiveEnd::Truncated),
        StreamEvent::ReadFailed(Failure { code: 11 }),
        StreamEvent::WriteFailed(Failure { code: 12 }),
    ] {
        let mut client = End::new(config(), false);
        let mut pipe: Pipe<Buf, 8> = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
        client.commands.0.push_back(request(
            "GET",
            "/",
            &pairs(&[("Host", "h")]),
            &Body::None,
            false,
        ));
        while client.round(&mut pipe, false, Time::ZERO) {}
        let octets = b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nshort";
        let mut events = VecDeque::from([
            (StreamEvent::Data {
                span: Octets::new(Buf::of(octets)),
            }),
            terminal,
        ]);
        let mut source = std::mem::take(&mut events);
        for _ in 0..10 {
            let _ = step_events(&mut client.engine, Time::ZERO, &mut source);
            while let Some(event) = client.engine.give_above() {
                see(&client.engine, event, &mut client.seen);
            }
            while client.engine.give_below().is_some() {}
        }
        assert_eq!(content_of(&client.seen, 0), b"short");
        assert!(client.seen.contains(&Seen::Error {
            number: 0,
            reason: "incomplete"
        }));
        assert!(
            !client
                .seen
                .iter()
                .any(|seen| matches!(seen, Seen::End { .. }))
        );
        assert_eq!(client.seen.last(), Some(&Seen::Closed));
    }
}

/// RFC 9112 9.3.2: a server processes a later request beside an earlier
/// one only when both are safe; otherwise the earlier one finishes first.
#[test]
fn processing_overlaps_only_for_safe_requests() {
    let octets = b"POST /a HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\n\r\n\
GET /b HTTP/1.1\r\nHost: h\r\n\r\nGET /c HTTP/1.1\r\nHost: h\r\n\r\n"
        .to_vec();
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![octets], false);
    let mut run = |server: &mut End, commands: Vec<Cmd>| {
        server.commands.0.extend(commands);
        for _ in 0..50 {
            raw.round(&mut pipe);
            server.round(&mut pipe, true, Time::ZERO);
        }
        server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::Refused(_)))
            .count()
    };
    assert_eq!(run(&mut server, Vec::new()), 0);
    // The GET cannot start before the POST is finished, running or not.
    assert_eq!(run(&mut server, vec![Command::Process(1)]), 1);
    assert_eq!(
        run(&mut server, vec![Command::Process(0), Command::Process(1)]),
        2
    );
    assert_eq!(run(&mut server, vec![Command::Processed(0)]), 2);
    // The two GETs are safe and overlap.
    assert_eq!(
        run(&mut server, vec![Command::Process(1), Command::Process(2)]),
        2
    );
    // A request is processed once.
    assert_eq!(run(&mut server, vec![Command::Process(2)]), 3);
}

/// RFC 9112 9.5, 9.6: a final response that closes, sent before the
/// request's content is read, stops the client's body and ends the
/// connection on both sides.
#[test]
fn an_early_closing_response_stops_the_request_body() {
    let mut pair = Pair::new(4096);
    let body = Body::Fixed(pieces(&text(300, 6), 60));
    pair.client.commands.0.push_back(request(
        "PUT",
        "/big",
        &pairs(&[("Host", "h")]),
        &body,
        false,
    ));
    pair.client
        .commands
        .0
        .push_back(Command::Content(Octets::new(Buf::of(&text(60, 6)))));
    pair.settle();
    let empty = Body::Fixed(Vec::new());
    let mut refusal = response(413, &Vec::new(), &empty, empty.kind());
    if let Command::Response { drain, .. } = &mut refusal {
        *drain = false;
    }
    pair.server.commands.0.push_back(refusal);
    pair.settle();
    let seen = &pair.client.seen;
    assert!(seen.contains(&Seen::Stopped(0)), "{seen:?}");
    assert!(
        seen.iter().any(
            |seen| matches!(seen, Seen::Response { status: 413, fields, .. }
            if fields.iter().any(|(name, value)| name.eq_ignore_ascii_case(b"connection")
                && value.as_slice() == b"close"))
        ),
        "{seen:?}"
    );
    assert_eq!(seen.last(), Some(&Seen::Closed));
    assert!(!pair.client.engine.live() & !pair.server.engine.live());
    // More content after the stop is refused, with no effect.
    pair.client
        .commands
        .0
        .push_back(Command::Content(Octets::new(Buf::of(b"more"))));
    pair.settle();
    assert_eq!(pair.client.seen.last(), Some(&Seen::Refused("closed")));
}

/// RFC 9110 10.1.1: a 417 to a request with Expect: 100-continue tells
/// the client's application to repeat the request without it.
#[test]
fn a_417_asks_for_the_request_without_expect() {
    let mut pair = Pair::new(4096);
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(vec![b"data".to_vec()]);
    pair.client
        .commands
        .0
        .push_back(request("PUT", "/doc", &fields, &body, true));
    pair.settle();
    let empty = Body::Fixed(Vec::new());
    let mut refusal = response(417, &Vec::new(), &empty, empty.kind());
    if let Command::Response { drain, .. } = &mut refusal {
        *drain = false;
    }
    pair.server.commands.0.push_back(refusal);
    pair.settle();
    assert!(pair.client.seen.contains(&Seen::RepeatWithoutExpect(0)));
    assert!(
        pair.client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Response { status: 417, .. }))
    );
}

/// Feeds a client that has one GET outstanding these response octets, in
/// segments of `size`, and gives what its application saw.
fn answer_raw(octets: &[u8], size: usize) -> Vec<Seen> {
    let mut config = config();
    config.stream_segment = size;
    let mut client = End::new(config, false);
    let mut pipe: Pipe<Buf, 8> = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    client.commands.0.push_back(request(
        "GET",
        "/",
        &pairs(&[("Host", "h")]),
        &Body::None,
        false,
    ));
    while client.round(&mut pipe, false, Time::ZERO) {}
    let mut segments: VecDeque<&[u8]> = octets.chunks(size).collect();
    let mut source = VecDeque::new();
    for _ in 0..(4 * octets.len() + 20) {
        if source.is_empty()
            && let Some(segment) = segments.pop_front()
        {
            source.push_back(StreamEvent::Data {
                span: Octets::new(Buf::of(segment)),
            });
        }
        let _ = step_events(&mut client.engine, Time::ZERO, &mut source);
        while let Some(event) = client.engine.give_above() {
            see(&client.engine, event, &mut client.seen);
        }
        while client.engine.give_below().is_some() {}
        client.check();
    }
    client.seen
}

/// RFC 9112 9.5, RFC 9110 5.4: a response head larger than the client
/// holds is not delivered; the client reports the error and closes, for
/// every size of segment.
#[test]
fn a_response_head_over_the_limit_closes_the_connection() {
    let mut octets = b"HTTP/1.1 200 OK\r\nX-Long: ".to_vec();
    octets.extend(std::iter::repeat_n(b'a', 200));
    for _ in 0..4 {
        octets.extend_from_slice(b"\r\nX-More: ");
        octets.extend(std::iter::repeat_n(b'b', 200));
    }
    octets.extend_from_slice(b"\r\nContent-Length: 0\r\n\r\n");
    for size in [1, 7, 100, 4096] {
        let seen = answer_raw(&octets, size);
        assert!(
            !seen
                .iter()
                .any(|seen| matches!(seen, Seen::Response { .. } | Seen::End { .. })),
            "segments of {size}: {seen:?}"
        );
        assert!(
            seen.iter()
                .any(|seen| matches!(seen, Seen::Error { number: 0, .. }))
        );
        assert_eq!(seen.last(), Some(&Seen::Closed));
    }
}

/// RFC 9112 8, 9.5: a trailer section larger than the client holds leaves
/// the response incomplete, after the content that came before it.
#[test]
fn a_trailer_section_over_the_limit_leaves_the_response_incomplete() {
    let mut octets =
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n".to_vec();
    for _ in 0..3 {
        octets.extend_from_slice(b"X-T: ");
        octets.extend(std::iter::repeat_n(b't', 120));
        octets.extend_from_slice(b"\r\n");
    }
    octets.extend_from_slice(b"\r\n");
    for size in [1, 9, 4096] {
        let seen = answer_raw(&octets, size);
        assert_eq!(content_of(&seen, 0), b"hello");
        assert!(seen.contains(&Seen::Error {
            number: 0,
            reason: "incomplete"
        }));
        assert!(!seen.iter().any(|seen| matches!(seen, Seen::End { .. })));
        assert_eq!(seen.last(), Some(&Seen::Closed));
    }
}

/// RFC 9110 2.3: the engine generates a trailer section only within the
/// limits its own decoder reads. A section past `max_trailer` is refused,
/// so no end of the body goes out; one within it goes through.
#[test]
fn a_trailer_section_past_the_own_limit_is_not_sent() {
    let host = pairs(&[("Host", "h")]);
    // Three lines of 127 octets and their CRLFs: 387 octets, over 256.
    let value = vec![b't'; 120];
    let long: Pairs = vec![
        (b"X-Sum".to_vec(), value.clone()),
        (b"X-Sum".to_vec(), value.clone()),
        (b"X-Sum".to_vec(), value),
    ];
    let mut pair = Pair::new(4096);
    pair.ask("PUT", "/", &host, &Body::Chunked(pieces(b"hello", 5), long));
    pair.settle();
    assert!(pair.client.seen.contains(&Seen::Refused("invalid")));
    assert!(
        !pair
            .server
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::End { .. }))
    );
    let short = pairs(&[("X-Sum", "17")]);
    let mut pair = Pair::new(4096);
    pair.answers.push_back(Answer {
        status: 200,
        fields: Vec::new(),
        body: Body::Fixed(Vec::new()),
    });
    pair.ask(
        "PUT",
        "/",
        &host,
        &Body::Chunked(pieces(b"hello", 5), short.clone()),
    );
    pair.settle();
    assert!(pair.server.seen.contains(&Seen::End {
        number: 0,
        trailers: short
    }));
}

/// Items stay small enough to move cheaply.
#[test]
fn items_are_under_128_bytes() {
    assert!(size_of::<Event<Buf>>() < 128);
    assert!(size_of::<StreamEvent<Buf>>() < 128);
    assert!(size_of::<StreamCommand<Buf>>() < 128);
    assert!(size_of::<crate::Wire<Buf>>() < 128);
}

/// Content the decoder reports while no body is being read is not carried:
/// it cannot reach the application as part of a later message (RFC 9112 6.3
/// item 6 counts each body's own octets).
#[test]
fn content_outside_a_body_is_not_carried() {
    let mut server = engine(config(), true);
    assert!(matches!(server.read, crate::Read::Head));
    server.decoded(proto::Event::Content(Span { start: 0, end: 3 }), 0);
    assert!(server.carry.is_none());
    assert!(server.user.is_empty());
}

/// What a client's application saw and what the client gave the stream
/// after these response octets arrive for one outstanding GET, and then
/// after the application asks for a second GET.
fn client_after(octets: &[u8]) -> (Vec<Seen>, Vec<&'static str>, Vec<Seen>, Vec<&'static str>) {
    fn drain(client: &mut End, downs: &mut Vec<&'static str>) {
        while let Some(event) = client.engine.give_above() {
            see(&client.engine, event, &mut client.seen);
        }
        while let Some(command) = client.engine.give_below() {
            downs.push(match command {
                StreamCommand::Write { .. } => "write",
                StreamCommand::FinishWrite => "finish",
                StreamCommand::Close => "close",
                StreamCommand::Abort => "abort",
            });
        }
    }
    let mut client = End::new(config(), false);
    let mut pipe: Pipe<Buf, 8> = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let host = pairs(&[("Host", "h")]);
    client
        .commands
        .0
        .push_back(request("GET", "/", &host, &Body::None, false));
    while client.round(&mut pipe, false, Time::ZERO) {}
    client.seen.clear();
    let mut source = VecDeque::from([(StreamEvent::Data {
        span: Octets::new(Buf::of(octets)),
    })]);
    let mut downs = Vec::new();
    for _ in 0..10 {
        let _ = step_events(&mut client.engine, Time::ZERO, &mut source);
        drain(&mut client, &mut downs);
    }
    let first = std::mem::take(&mut client.seen);
    client
        .commands
        .0
        .push_back(request("GET", "/2", &host, &Body::None, false));
    let mut later = Vec::new();
    for _ in 0..10 {
        let _ = step_commands(&mut client.engine, Time::ZERO, &mut client.commands.0);
        drain(&mut client, &mut later);
    }
    (first, downs, client.seen, later)
}

/// RFC 9112 9.3, 9.6; RFC 9110 15.2: what the client does at an interim
/// response, by its version and connection options.
#[test]
fn a_client_at_an_interim_response() {
    let plain10 = client_after(b"HTTP/1.0 100 Continue\r\n\r\n");
    let close11 = client_after(b"HTTP/1.1 100 Continue\r\nConnection: close\r\n\r\n");
    let plain11 = client_after(b"HTTP/1.1 100 Continue\r\n\r\n");
    let final10 = client_after(b"HTTP/1.0 200 OK\r\nContent-Length: 0\r\n\r\n");
    // The corrected rule: no close after an HTTP/1.0 interim response
    // without keep-alive.
    assert!(plain10.0.contains(&Seen::Interim {
        number: 0,
        status: 100
    }));
    assert!(!plain10.0.contains(&Seen::Closed));
    assert_eq!(plain10.1, Vec::<&str>::new());
    // An HTTP/1.1 interim response changes nothing about persistence.
    assert!(!plain11.0.contains(&Seen::Closed));
    assert!(plain11.3.contains(&"write"));
    // RFC 9112 9.6: close after an interim response that carries "close".
    assert!(close11.1.contains(&"close") || close11.1.contains(&"finish"));
    // RFC 9112 9.3: close after a final HTTP/1.0 response without keep-alive.
    assert!(final10.1.contains(&"close") || final10.1.contains(&"finish"));
    assert!(!final10.3.contains(&"write"));
    // RFC 9112 9.3: "A client MAY send additional requests on a persistent
    // connection until it ... receives an HTTP/1.0 response without a
    // "keep-alive" connection option."
    assert!(
        !plain10.3.contains(&"write"),
        "a second request went out after an HTTP/1.0 response without keep-alive"
    );
}

/// RFC 9112 9.6: after a response that closes, the server works on no
/// further request. Request 1 was running when the closing response to
/// request 0 went out; once the server has half-closed, the engine takes
/// no further processing step for it, as it takes no `Process`.
#[test]
fn nothing_is_processed_after_a_closing_response() {
    let octets = b"GET /a HTTP/1.1\r\nHost: h\r\n\r\nGET /b HTTP/1.1\r\nHost: h\r\n\r\n".to_vec();
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![octets], false);
    let mut run = |server: &mut End, raw: &mut Raw, commands: Vec<Cmd>| {
        server.commands.0.extend(commands);
        for _ in 0..50 {
            raw.round(&mut pipe);
            server.round(&mut pipe, true, Time::ZERO);
        }
        server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::Refused(_)))
            .count()
    };
    assert_eq!(run(&mut server, &mut raw, Vec::new()), 0);
    // Both GETs are safe and run together.
    assert_eq!(
        run(
            &mut server,
            &mut raw,
            vec![Command::Process(0), Command::Process(1)]
        ),
        0
    );
    let closing = response(
        200,
        &pairs(&[("Connection", "close")]),
        &Body::Fixed(Vec::new()),
        BodyKind::Length(0),
    );
    assert_eq!(run(&mut server, &mut raw, vec![closing]), 0);
    // The server's half-close reached the stream; the connection is
    // still HTTP because the client has not ended its side.
    assert!(raw.ended, "the closing response half-closes");
    assert!(server.engine.live());
    assert!(!server.seen.contains(&Seen::Closed));
    // After the close no event of request 1's processing is accepted.
    assert_eq!(
        run(&mut server, &mut raw, vec![Command::Processed(1)]),
        1,
        "Processed(1) was carried out after the close: {:?}",
        server.seen
    );
}

/// RFC 9110 10.1.1: a request that waits for 100 (Continue) gets it, or a
/// final response, immediately: no other interim response goes first. The
/// 100 becomes possible when the earlier response's body ends; a 103 the
/// application gives in the same step must not go out before it.
#[test]
fn an_owed_100_goes_before_an_application_103() {
    let octets = b"GET /a HTTP/1.1\r\nHost: h\r\n\r\n\
PUT /b HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n"
        .to_vec();
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![octets], false);
    let mut run = |server: &mut End, raw: &mut Raw, commands: Vec<Cmd>| {
        server.commands.0.extend(commands);
        for _ in 0..50 {
            raw.round(&mut pipe);
            server.round(&mut pipe, true, Time::ZERO);
        }
    };
    // The response to the GET starts; its 3 octets of content are still
    // to come, so nothing for the PUT can be written yet.
    run(&mut server, &mut raw, Vec::new());
    let body = Body::Fixed(vec![b"abc".to_vec()]);
    run(
        &mut server,
        &mut raw,
        vec![response(200, &Vec::new(), &body, body.kind())],
    );
    assert!(
        server
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Request { number: 1, .. })),
        "{:?}",
        server.seen
    );
    assert!(!raw.got.windows(12).any(|w| w == b"HTTP/1.1 100"));
    // In one step: the content that ends the first response, then a 103
    // for the PUT.
    run(
        &mut server,
        &mut raw,
        vec![
            Command::Content(Octets::new(Buf::of(b"abc"))),
            response(103, &Vec::new(), &Body::None, BodyKind::None),
        ],
    );
    let at = |status: &[u8]| {
        let line = [b"HTTP/1.1 ".as_slice(), status].concat();
        raw.got.windows(line.len()).position(|w| w == line)
    };
    let (continued, hints) = (at(b"100"), at(b"103"));
    assert!(
        continued.is_some(),
        "no 100 was sent: {:?}",
        std::string::String::from_utf8_lossy(&raw.got)
    );
    assert!(
        hints.is_none_or(|hints| continued.unwrap() < hints),
        "103 went out before the owed 100: {:?} (refusals: {:?})",
        std::string::String::from_utf8_lossy(&raw.got),
        server
            .seen
            .iter()
            .filter(|seen| matches!(seen, Seen::Refused(_)))
            .collect::<Vec<_>>()
    );
}

/// What a server whose clock gives `date` answers to a request without a
/// Host, if there is such a server.
fn refuses_with(config: Config, date: [u8; 29]) -> Option<Vec<u8>> {
    struct Gives([u8; 29]);
    impl crate::Clock for Gives {
        fn date(&self, _: Time) -> Option<[u8; 29]> {
            Some(self.0)
        }
    }
    type Server = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, Gives>;
    let mut server = Server::new(Time::ZERO, config, true, AppKnowledge, Gives(date))?;
    let request = Octets::new(Buf::of(b"GET / HTTP/1.1\r\n\r\n"));
    assert!(
        server
            .take_below(Time::ZERO, StreamEvent::Data { span: request })
            .is_ok()
    );
    let mut answer = Vec::new();
    while let Some(StreamCommand::Write { span }) = server.give_below() {
        answer.extend_from_slice(span.bytes());
    }
    Some(answer)
}

/// The limits hold for what the engine writes too, so a server has none
/// that its own error response does not fit in.
#[test]
fn a_server_takes_no_limits_its_error_response_is_over() {
    let limits: [fn(&mut Limits) -> &mut usize; 2] =
        [|l| &mut l.max_header, |l| &mut l.max_field_line];
    for (limit, least) in limits.into_iter().zip([77, 35]) {
        let mut config = config();
        *limit(&mut config.decoder.limits) = least;
        let answer = refuses_with(config, *b"Mon, 27 Jul 2009 12:28:53 GMT").unwrap();
        assert_eq!(status_of(&answer), b"400");
        *limit(&mut config.decoder.limits) = least - 1;
        assert!(Engine::new(Time::ZERO, config, true, AppKnowledge, NoClock).is_none());
        assert!(Engine::new(Time::ZERO, config, false, AppKnowledge, NoClock).is_some());
    }
}

/// RFC 9110 6.6.1: what is no date goes in no Date field.
#[test]
fn a_clock_without_a_date_does_not_stop_an_error_response() {
    let answer = refuses_with(config(), [b'x'; 29]).unwrap();
    assert_eq!(status_of(&answer), b"400");
    assert!(!answer.windows(5).any(|name| name == b"Date:"));
}

/// A server that has answered a bad request, whose client keeps its side
/// open.
fn half_closed(idle_timeout: Option<u64>) -> (End, Raw, Pipe<Buf, 8>) {
    let mut settings = config();
    settings.idle_timeout = idle_timeout;
    let mut server = End::new(settings, true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let mut raw = Raw::new(vec![b"GET / HTTP/1.1\r\n\r\n".to_vec()], false);
    for _ in 0..50 {
        raw.round(&mut pipe);
        server.round(&mut pipe, true, Time::from_micros(5));
    }
    assert_eq!(status_of(&raw.got), b"400");
    assert!(raw.ended & server.engine.live());
    (server, raw, pipe)
}

#[test]
fn a_half_closed_connection_times_out() {
    let (mut server, _, mut pipe) = half_closed(Some(30));
    assert_eq!(server.engine.wake(), Some(Time::from_micros(35)));
    server.round(&mut pipe, true, Time::from_micros(34));
    assert!(server.engine.live());
    server.round(&mut pipe, true, Time::from_micros(35));
    assert_eq!(server.seen.last(), Some(&Seen::Closed));
}

#[test]
fn an_application_close_ends_a_half_closed_connection() {
    let (mut server, _, mut pipe) = half_closed(None);
    server.commands.0.push_back(Command::Close);
    server.round(&mut pipe, true, Time::from_micros(5));
    assert_eq!(server.seen.last(), Some(&Seen::Closed));
}

/// RFC 9110 7.8: a client sends its whole request before it uses the new
/// protocol, so a server hands nothing over while content is to come.
#[test]
fn no_connection_is_handed_over_inside_a_request() {
    let switch = pairs(&[("Connection", "upgrade"), ("Upgrade", "websocket")]);
    let mut server = End::new(config(), true);
    let mut pipe = Pipe::new(CAPACITY, CAPACITY, 4096).expect("a pipe");
    let head = b"POST / HTTP/1.1\r\nHost: h\r\nConnection: upgrade\r\n\
        Upgrade: websocket\r\nContent-Length: 5\r\n\r\nhe";
    let mut raw = Raw::new(vec![head.to_vec()], false);
    for left in [b"llo".to_vec(), Vec::new()] {
        for _ in 0..50 {
            raw.round(&mut pipe);
            server.round(&mut pipe, true, Time::ZERO);
        }
        let answer = response(101, &switch, &Body::None, BodyKind::Switched);
        server.commands.0.push_back(answer);
        server.round(&mut pipe, true, Time::ZERO);
        assert_eq!(server.engine.live(), !left.is_empty());
        raw.left.push_back(left);
    }
    assert_eq!(content_of(&server.seen, 0), b"hello");
    assert!(server.engine.rest().is_none());
}

/// RFC 9110 7.8: what follows an accepted offer to upgrade is the new
/// protocol's, so no request is sent behind one.
#[test]
fn nothing_is_pipelined_behind_an_offer_to_upgrade() {
    let mut pair = Pair::new(4096);
    let offer = pairs(&[
        ("Host", "h"),
        ("Connection", "upgrade"),
        ("Upgrade", "websocket"),
    ]);
    pair.ask("GET", "/chat", &offer, &Body::None);
    pair.ask("GET", "/next", &pairs(&[("Host", "h")]), &Body::None);
    pair.settle();
    assert!(
        pair.client
            .seen
            .iter()
            .any(|seen| matches!(seen, Seen::Refused(_)))
    );
    let requests = |seen: &[Seen]| {
        seen.iter()
            .filter(|seen| matches!(seen, Seen::Request { .. }))
            .count()
    };
    assert_eq!(requests(&pair.server.seen), 1);
    let sized = pairs(&[("Content-Length", "0")]);
    pair.server
        .commands
        .0
        .push_back(response(200, &sized, &Body::None, BodyKind::Length(0)));
    pair.settle();
    pair.ask("GET", "/next", &pairs(&[("Host", "h")]), &Body::None);
    pair.settle();
    assert_eq!(requests(&pair.server.seen), 2);
}

#[test]
fn a_fork_finishes_a_request_head_split_across_segments() {
    let now = Time::ZERO;
    let mut original = engine(config(), true);
    assert!(
        original
            .take_below(
                now,
                StreamEvent::Data {
                    span: Octets::new(Buf::of(b"GET /fork HTTP/1.1\r\nHo")),
                },
            )
            .is_ok()
    );
    assert!(original.give_above().is_none());
    let mut fork = original.clone();

    let finish = |engine: &mut Engine| {
        assert!(engine.room_below());
        assert!(
            engine
                .take_below(
                    now,
                    StreamEvent::Data {
                        span: Octets::new(Buf::of(b"st: example.test\r\n\r\n")),
                    },
                )
                .is_ok()
        );
        let mut seen = Vec::new();
        while let Some(event) = engine.give_above() {
            see(engine, event, &mut seen);
        }
        seen
    };
    let seen = finish(&mut original);
    assert!(
        matches!(seen.as_slice(), [Seen::Request { target, .. }, Seen::End { .. }] if target == b"/fork")
    );
    assert_eq!(seen, finish(&mut fork));
}

fn send_bad_request(server: &mut Engine, number: u64) {
    assert!(
        server
            .take_below(
                Time::from_micros(1),
                StreamEvent::Data {
                    span: Octets::new(Buf::of(b"GET / HTTP/1.1\r\n\r\n")),
                },
            )
            .is_ok()
    );
    assert!(matches!(
        server.give_above(),
        Some(Event::RequestRejected { status: 400, number: n, .. }) if n == number
    ));
}

#[test]
fn an_unread_error_response_times_out() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut server = engine(settings, true);
    send_bad_request(&mut server, 0);
    assert!(server.holds_down());
    assert_eq!(server.wake(), Some(Time::from_micros(31)));
    assert!(!server.step(Time::from_micros(30)));
    assert!(server.step(Time::from_micros(31)));
    assert!(matches!(server.give_above(), Some(Event::Closed)));
    assert!(!server.live());
}

#[test]
fn an_error_behind_an_unread_chunk_cannot_hold_the_connection_open() {
    let mut server = server_with_a_delivered_request_and_idle_timeout();
    let body = Body::Chunked(vec![b"abc".to_vec()], Vec::new());
    assert!(
        server
            .take_above(Time::ZERO, response(200, &Vec::new(), &body, body.kind()))
            .is_ok()
    );
    assert!(
        server
            .take_above(Time::ZERO, Command::Content(Octets::new(Buf::of(b"abc"))))
            .is_ok()
    );
    assert!(server.holds_down());
    assert!(!server.room_above());
    send_bad_request(&mut server, 1);
    assert!(matches!(
        server.take_above(Time::from_micros(1), Command::Finish),
        Err(crate::CommandRefused::Busy(Command::Finish))
    ));
    let wake = server.wake();
    let first = server.step(Time::from_micros(31));
    let second = server.step(Time::from_micros(61));
    let still_live = server.live();
    let last = server.step(Time::LAST);
    assert!(
        !still_live,
        "wake {wake:?}, steps {first}, {second}, {last}, live at the last instant {}",
        server.live()
    );
    assert!(wake.is_some_and(|due| due <= Time::from_micros(31)));
    assert!(matches!(server.give_above(), Some(Event::Closed)));
}

#[test]
fn the_first_octets_of_a_response_restart_the_idle_clock() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let opened = Time::from_micros(10_000);
    let mut client = Engine::new(opened, settings, false, AppKnowledge, NoClock).unwrap();
    let get = request("GET", "/", &pairs(&[("Host", "h")]), &Body::None, false);
    assert!(client.take_above(opened, get).is_ok());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert_eq!(client.wake(), Some(Time::from_micros(10_030)));
    let part = StreamEvent::Data {
        span: Octets::new(Buf::of(b"HTTP/1.1 204 No")),
    };
    assert!(client.take_below(Time::from_micros(10_029), part).is_ok());
    assert!(!client.holds_up());
    assert_eq!(client.wake(), Some(Time::from_micros(10_059)));
    assert!(!client.step(Time::from_micros(10_058)));
    assert!(client.step(Time::from_micros(10_059)));
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
}

#[test]
fn an_unreadable_range_does_not_keep_the_server_reading() {
    use std::cell::Cell;

    #[derive(Clone)]
    struct View(Rc<Cell<bool>>);

    impl AsRef<[u8]> for View {
        fn as_ref(&self) -> &[u8] {
            if self.0.get() { b"G" } else { b"" }
        }
    }

    impl AsMut<[u8]> for View {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut []
        }
    }

    type Server = Http1<View, Parts, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, NoClock>;
    let mut server = Server::new(Time::ZERO, config(), true, AppKnowledge, NoClock).unwrap();
    let visible = Rc::new(Cell::new(true));
    let span = Octets::new(View(visible.clone()));
    visible.set(false);
    assert_eq!(span.len(), 1);
    assert_eq!(span.bytes(), []);
    assert!(
        server
            .take_below(Time::from_micros(1), StreamEvent::Data { span })
            .is_ok()
    );
    assert!(server.overrun());
    assert!(!server.live());
}

/// An application that calls one name both connection-specific and
/// end-to-end.
#[derive(Clone)]
struct Contradicts(&'static [u8]);

impl proto::Knowledge for Contradicts {
    fn connection_specific(&self, name: &[u8]) -> bool {
        name.eq_ignore_ascii_case(self.0)
    }
    fn end_to_end(&self, name: &[u8]) -> bool {
        name.eq_ignore_ascii_case(self.0)
    }
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn trailer_allowed(&self, _: &[u8]) -> bool {
        false
    }
    fn sensitive_field(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn other_default_port(&self, _: &[u8]) -> Option<&[u8]> {
        None
    }
    fn layer_below(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn prefers(&self, _: &[u8], _: &[u8]) -> bool {
        false
    }
    fn honors_request(&self, _: &[u8]) -> bool {
        false
    }
}

/// HTTP defines the fields of an automatic response, so what the
/// application says of them cannot keep it from the client.
fn sends_400_whatever_the_application_says_of(name: &'static [u8]) {
    struct Noon;
    impl crate::Clock for Noon {
        fn date(&self, _: Time) -> Option<[u8; 29]> {
            Some(*b"Sun, 06 Nov 1994 12:00:00 GMT")
        }
    }
    type Server = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, Contradicts, Noon>;
    let mut server = Server::new(Time::ZERO, config(), true, Contradicts(name), Noon).unwrap();
    let span = Octets::new(Buf::of(b"GET / HTTP/1.1\r\n\r\n"));
    assert!(
        server
            .take_below(Time::from_micros(1), StreamEvent::Data { span })
            .is_ok()
    );
    let mut sent = Vec::new();
    while let Some(command) = server.give_below() {
        if let StreamCommand::Write { span, .. } = command {
            sent.extend_from_slice(span.bytes());
        }
    }
    assert!(!server.overrun());
    assert_eq!(
        sent,
        b"HTTP/1.1 400 \r\nContent-Length: 0\r\nDate: Sun, 06 Nov 1994 12:00:00 GMT\r\n\
          Connection: close\r\n\r\n"
    );
}

#[test]
fn content_length_is_not_for_the_application_to_define() {
    sends_400_whatever_the_application_says_of(b"Content-Length");
}

#[test]
fn date_is_not_for_the_application_to_define() {
    sends_400_whatever_the_application_says_of(b"Date");
}

#[test]
fn close_is_not_for_the_application_to_define() {
    sends_400_whatever_the_application_says_of(b"close");
}

#[test]
fn http_defines_its_own_fields_whatever_the_application_says_of_them() {
    type Client = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, Contradicts, NoClock>;
    let sends = |name: &'static str, fields: &[(&str, &str)], body: &Body| {
        let knowledge = Contradicts(name.as_bytes());
        let mut client = Client::new(Time::ZERO, config(), false, knowledge, NoClock).unwrap();
        let mut all = vec![("Host", "h")];
        all.extend_from_slice(fields);
        let command = request("POST", "/", &pairs(&all), body, false);
        assert!(client.take_above(Time::ZERO, command).is_ok());
        assert!(
            matches!(client.give_below(), Some(StreamCommand::Write { .. })),
            "{name}"
        );
    };
    // Fields for every recipient need no connection option.
    let five = Body::Fixed(vec![b"hello".to_vec()]);
    for name in ["Host", "Content-Length"] {
        sends(name, &[], &five);
    }
    for (name, value) in [
        ("Cache-Control", "no-cache"),
        ("Content-Type", "text/plain"),
        ("Content-Encoding", "gzip"),
        ("Content-Language", "en"),
        ("Content-Location", "/a"),
        ("Date", "Sun, 06 Nov 1994 08:49:37 GMT"),
        ("Expect", "100-continue"),
    ] {
        sends(name, &[(name, value)], &five);
    }
    // Neither does the coding of the message, nor its Trailer field.
    let chunked = Body::Chunked(vec![b"hello".to_vec()], Vec::new());
    sends("Transfer-Encoding", &[], &chunked);
    sends("Trailer", &[("Trailer", "A")], &chunked);
    // Fields for the next recipient may be named as options.
    for (name, value) in [
        ("TE", "trailers"),
        ("Upgrade", "irc/6.9"),
        ("Keep-Alive", "timeout=5"),
        ("Proxy-Connection", "keep-alive"),
    ] {
        sends(name, &[(name, value), ("Connection", name)], &five);
    }
    sends(
        "Transfer-Encoding",
        &[("Connection", "Transfer-Encoding")],
        &chunked,
    );
}

#[test]
fn a_field_the_application_contradicts_itself_on_is_refused() {
    type Client = Http1<Buf, Parts, HEAD, LINES, PENDING, USER, WIRE, Contradicts, NoClock>;
    let knowledge = Contradicts(b"X-Both");
    let mut client = Client::new(Time::ZERO, config(), false, knowledge, NoClock).unwrap();
    // The first answer asks for the option that the second one forbids.
    let field = ("X-Both", "a");
    for fields in [
        &[("Host", "h"), field][..],
        &[("Host", "h"), field, ("Connection", "X-Both")],
    ] {
        let command = request("GET", "/", &pairs(fields), &Body::None, false);
        assert!(client.take_above(Time::ZERO, command).is_ok());
        assert!(matches!(
            client.give_above(),
            Some(Event::Refused {
                reason: Refusal::Invalid
            })
        ));
        assert!(client.give_below().is_none());
    }
    let command = request("GET", "/", &pairs(&[("Host", "h")]), &Body::None, false);
    assert!(client.take_above(Time::ZERO, command).is_ok());
    assert!(client.give_above().is_none());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    assert!(client.live() && !client.overrun());
}

/// A head that says it has `count` fields, whatever it can hand out.
struct Overstated {
    parts: Parts,
    count: Rc<Cell<usize>>,
}

impl Head for Overstated {
    fn octets(&self) -> &[u8] {
        self.parts.octets()
    }

    fn fields(&self) -> usize {
        self.count.get()
    }

    fn field(&self, index: usize) -> Option<Field> {
        assert!(
            index <= self.parts.fields(),
            "asked past a field it could not read"
        );
        self.parts.field(index)
    }
}

type Trusting = Http1<Buf, Overstated, HEAD, LINES, PENDING, USER, WIRE, AppKnowledge, NoClock>;

/// `command` with a head that says it has `count` fields.
fn overstated(command: Cmd, count: &Rc<Cell<usize>>) -> Command<Buf, Overstated> {
    let says = |parts| Overstated {
        parts,
        count: Rc::clone(count),
    };
    match command {
        Command::Request {
            head,
            context,
            method,
            target,
            version,
            room,
            kind,
            wait,
        } => Command::Request {
            head: says(head),
            context,
            method,
            target,
            version,
            room,
            kind,
            wait,
        },
        Command::Response {
            head,
            context,
            version,
            status,
            reason,
            room,
            kind,
            drain,
        } => Command::Response {
            head: says(head),
            context,
            version,
            status,
            reason,
            room,
            kind,
            drain,
        },
        _ => panic!("the command has no head"),
    }
}

/// `engine` refuses `command` when its head says it has more fields than it
/// can hand out, and sends it when the head says what it has.
fn refuses_an_overstated_head(engine: &mut Trusting, command: impl Fn() -> Cmd, fields: usize) {
    let count = Rc::new(Cell::new(usize::MAX));
    let taken = engine.take_above(Time::from_micros(1), overstated(command(), &count));
    assert!(taken.is_ok());
    assert!(matches!(
        engine.give_above(),
        Some(Event::Refused {
            reason: Refusal::Invalid
        })
    ));
    assert!(engine.give_below().is_none());
    count.set(fields);
    let taken = engine.take_above(Time::from_micros(1), overstated(command(), &count));
    assert!(taken.is_ok());
    assert!(matches!(
        engine.give_below(),
        Some(StreamCommand::Write { .. })
    ));
}

#[test]
fn a_request_head_that_overstates_its_fields_is_refused() {
    let mut client = Trusting::new(Time::ZERO, config(), false, AppKnowledge, NoClock).unwrap();
    let get = || request("GET", "/", &pairs(&[("Host", "h")]), &Body::None, false);
    refuses_an_overstated_head(&mut client, get, 1);
}

#[test]
fn a_response_head_that_overstates_its_fields_is_refused() {
    let mut server = Trusting::new(Time::ZERO, config(), true, AppKnowledge, NoClock).unwrap();
    let span = Octets::new(Buf::of(b"GET / HTTP/1.1\r\nHost: h\r\n\r\n"));
    let taken = server.take_below(Time::ZERO, StreamEvent::Data { span });
    assert!(taken.is_ok());
    while server.give_above().is_some() {}
    let fields = pairs(&[("Content-Length", "0")]);
    let answer = || response(200, &fields, &Body::None, BodyKind::Length(0));
    refuses_an_overstated_head(&mut server, answer, 1);
}

/// The client keeps the head of a request that offers a protocol, to compare
/// it with the answer.
#[test]
fn a_kept_head_that_overstates_its_fields_offers_what_it_can_hand_out() {
    let mut client = Trusting::new(Time::ZERO, config(), false, AppKnowledge, NoClock).unwrap();
    let fields = pairs(&[("Host", "h"), ("Connection", "upgrade"), ("Upgrade", "a")]);
    let count = Rc::new(Cell::new(fields.len()));
    let get = request("GET", "/", &fields, &Body::None, false);
    assert!(
        client
            .take_above(Time::ZERO, overstated(get, &count))
            .is_ok()
    );
    assert!(client.give_above().is_none());
    count.set(usize::MAX);
    let span = Octets::new(Buf::of(
        b"HTTP/1.1 101 Switching Protocols\r\nConnection: upgrade\r\nUpgrade: b\r\n\r\n",
    ));
    let taken = client.take_below(Time::ZERO, StreamEvent::Data { span });
    assert!(taken.is_ok());
    assert!(matches!(client.give_above(), Some(Event::Error { .. })));
}

/// Unread refusals cannot take the places needed to time out and close.
#[test]
fn unread_refusals_do_not_hide_the_idle_timeout() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let mut client = Engine::new(Time::ZERO, settings, false, AppKnowledge, NoClock).unwrap();
    for _ in 0..USER {
        if !client.room_above() {
            break;
        }
        assert!(client.take_above(Time::ZERO, Command::Finish).is_ok());
    }
    assert!(!client.room_above());
    assert_eq!(client.wake(), Some(Time::from_micros(30)));
    assert!(client.step(Time::from_micros(30)));
    assert_eq!(client.wake(), Some(Time::from_micros(60)));
    assert!(client.step(Time::from_micros(60)));
    assert!(!client.live());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
    assert!(matches!(client.give_below(), Some(StreamCommand::Close)));
}

/// An unread final response, retry advice and message end leave exactly
/// three event places. The Continue notice takes one of them.
#[test]
fn unread_peer_events_leave_room_to_stop_after_a_continue_notice() {
    type Small = Http1<Buf, Parts, HEAD, LINES, 1, 6, 6, AppKnowledge, NoClock>;
    let mut settings = config();
    settings.idle_timeout = Some(1000);
    let mut client = Small::new(Time::ZERO, settings, false, AppKnowledge, NoClock).unwrap();
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(vec![b"data".to_vec()]);
    let put = request("PUT", "/doc", &fields, &body, true);
    assert!(client.take_above(Time::ZERO, put).is_ok());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::Write { .. })
    ));
    let reply = StreamEvent::Data {
        span: Octets::new(Buf::of(
            b"HTTP/1.1 417 Expectation Failed\r\nContent-Length: 0\r\n\r\n",
        )),
    };
    assert!(client.take_below(Time::ZERO, reply).is_ok());
    assert_eq!(client.wake(), Some(Time::from_micros(1000)));
    assert!(client.step(Time::from_micros(1000)));
    assert_eq!(client.wake(), Some(Time::from_micros(2000)));
    assert!(client.step(Time::from_micros(2000)));
    assert!(!client.live());
    assert!(matches!(
        client.give_below(),
        Some(StreamCommand::FinishWrite)
    ));
    assert!(matches!(client.give_below(), Some(StreamCommand::Close)));
    assert!(matches!(
        client.give_above(),
        Some(Event::ResponseHead { status: 417, .. })
    ));
    assert!(matches!(
        client.give_above(),
        Some(Event::RepeatWithoutExpect { .. })
    ));
    assert!(matches!(
        client.give_above(),
        Some(Event::EndMessage { .. })
    ));
    assert!(matches!(
        client.give_above(),
        Some(Event::BodyMayProceed { .. })
    ));
    assert!(matches!(client.give_above(), Some(Event::Recovery { .. })));
    assert!(matches!(client.give_above(), Some(Event::Closed)));
}

#[test]
fn only_representable_waits_wake_at_the_last_tick() {
    let mut settings = config();
    settings.idle_timeout = Some(1001);
    let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
    let body = Body::Fixed(vec![b"data".to_vec()]);
    let waiting = |now| {
        let mut client = Engine::new(now, settings, false, AppKnowledge, NoClock).unwrap();
        let put = request("PUT", "/doc", &fields, &body, true);
        assert!(client.take_above(now, put).is_ok());
        assert!(matches!(
            client.give_below(),
            Some(StreamCommand::Write { .. })
        ));
        client
    };
    let last = Time::LAST;
    let mut exact = waiting(Time::from_micros(u64::MAX - 1000));
    assert_eq!(exact.wake(), Some(last));
    assert!(!exact.step(Time::from_micros(u64::MAX - 1)));
    assert!(exact.step(last));
    assert!(matches!(
        exact.give_above(),
        Some(Event::BodyMayProceed { number: 0 })
    ));
    assert_eq!(exact.wake(), None);

    let mut past = waiting(Time::from_micros(u64::MAX - 999));
    assert_eq!(past.wake(), None);
    assert!(!past.step(last));
    assert!(past.give_above().is_none());
    assert!(past.give_below().is_none());
    assert!(past.live());
}

/// Replay each prefix. A timeout must work even when a parked head has
/// closed the input port and neither output queue is being drained.
fn idle_without_pulls<const P: usize, const U: usize, const W: usize>(
    server: bool,
    wait: bool,
    message: &[u8],
    expects_answer: bool,
) {
    let mut settings = config();
    settings.idle_timeout = Some(settings.continue_wait);
    for width in [1, message.len()] {
        for end in (0..message.len()).step_by(width).chain([message.len()]) {
            let mut http = Box::new(
                Http1::<Buf, Parts, HEAD, LINES, P, U, W, AppKnowledge, NoClock>::new(
                    Time::ZERO,
                    settings,
                    server,
                    AppKnowledge,
                    NoClock,
                )
                .unwrap(),
            );
            if !server {
                let fields = pairs(&[("Host", "h"), ("Expect", "100-continue")]);
                let body = Body::Fixed(vec![b"data".to_vec()]);
                let cmd = if wait {
                    request("PUT", "/doc", &fields, &body, true)
                } else {
                    request("GET", "/", &pairs(&[("Host", "h")]), &Body::None, false)
                };
                assert!(http.take_above(Time::ZERO, cmd).is_ok());
                assert!(http.holds_down());
            }
            for bytes in message[..end].chunks(width) {
                let data = StreamEvent::Data {
                    span: Octets::new(Buf::of(bytes)),
                };
                if http.take_below(Time::ZERO, data).is_err() {
                    assert!(!http.room_below());
                    break;
                }
            }
            if !http.room_below() {
                assert!(
                    http.take_below(Time::ZERO, StreamEvent::Ended(ReceiveEnd::Truncated))
                        .is_err()
                );
            }
            assert!(!http.overrun());
            if !http.live() {
                continue;
            }
            if expects_answer && end == message.len() {
                assert_eq!(http.wake(), None);
                assert!(!http.step(Time::LAST));
                assert!(http.live());
                continue;
            }
            assert_eq!(
                http.wake(),
                Some(Time::from_micros(1000)),
                "prefix {end} of {message:?}"
            );
            assert!(!http.step(Time::from_micros(999)));
            assert!(http.step(Time::from_micros(1000)));
            if http.live() {
                assert_eq!(http.wake(), Some(Time::from_micros(2000)));
                assert!(http.step(Time::from_micros(2000)));
            }
            assert!(!http.live());
            assert!(!http.overrun());
        }
    }
}

#[test]
fn both_sides_keep_idle_room_at_every_input_prefix() {
    let requests: &[(&[u8], bool)] = &[
        (b"GET / HTTP/1.1\r\nHost: h\r\n\r\n", true),
        (b"CONNECT h:80 HTTP/1.1\r\nHost: h:80\r\n\r\n", true),
        (
            b"PUT / HTTP/1.1\r\nHost: h\r\nContent-Length: 4\r\n\r\ndata",
            false,
        ),
        (
            b"PUT / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\ndata",
            false,
        ),
        (b"GET / HTTP/1.1\r\n\r\n", false),
    ];
    for &(msg, pause) in requests {
        idle_without_pulls::<1, 6, 6>(true, false, msg, pause);
        idle_without_pulls::<PENDING, USER, WIRE>(true, false, msg, pause);
    }
    let replies: &[&[u8]] = &[
        b"HTTP/1.1 100 Continue\r\n\r\n",
        b"HTTP/1.1 103 Early Hints\r\n\r\n",
        b"HTTP/1.1 417 Expectation Failed\r\nContent-Length: 0\r\n\r\n",
        b"HTTP/1.1 417 Expectation Failed\r\nContent-Length: 4\r\n\r\ndata",
        b"HTTP/1.1 417 Expectation Failed\r\nConnection: close\r\n\r\ndata",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n0\r\n\r\n",
        b"HTTP/1.1 204 No Content\r\n\r\n",
        b"HTTP/1.1 invalid\r\n\r\n",
    ];
    for &msg in replies {
        for wait in [false, true] {
            idle_without_pulls::<1, 6, 6>(false, wait, msg, false);
            idle_without_pulls::<PENDING, USER, WIRE>(false, wait, msg, false);
        }
    }
}

fn error_without_pulls<const P: usize, const U: usize, const W: usize>() {
    let mut settings = config();
    settings.idle_timeout = Some(30);
    let bad = b"GET / HTTP/1.1\r\n\r\n";
    for width in [1, bad.len()] {
        for refusals in 0..=U - 6 {
            let mut server = Box::new(
                Http1::<Buf, Parts, HEAD, LINES, P, U, W, AppKnowledge, NoClock>::new(
                    Time::ZERO,
                    settings,
                    true,
                    AppKnowledge,
                    NoClock,
                )
                .unwrap(),
            );
            for _ in 0..refusals {
                assert!(server.take_above(Time::ZERO, Command::Finish).is_ok());
            }
            for bytes in bad.chunks(width) {
                let data = StreamEvent::Data {
                    span: Octets::new(Buf::of(bytes)),
                };
                assert!(server.take_below(Time::from_micros(1), data).is_ok());
            }
            assert!(server.holds_down());
            assert_eq!(server.wake(), Some(Time::from_micros(31)));
            assert!(server.step(Time::from_micros(31)));
            assert!(!server.live());
            assert!(!server.overrun());
            assert!(matches!(
                server.give_below(),
                Some(StreamCommand::Write { .. })
            ));
            for _ in 0..refusals {
                assert!(server.give_above().is_some());
            }
            assert!(matches!(
                server.give_above(),
                Some(Event::RequestRejected { status: 400, .. })
            ));
        }
    }
}

#[test]
fn an_error_goes_out_without_pulling_events() {
    error_without_pulls::<1, 6, 6>();
    error_without_pulls::<PENDING, USER, WIRE>();
}
