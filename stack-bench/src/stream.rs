//! HTTP/1 over the owned byte stream.
//!
//! A client host and a server host, each `Stack<StreamEnd, Http1>`, their
//! two ends one core byte-stream pipe. The pipe stands where TCP, IP, the
//! link and the network will be.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_codec::parse::Span;
use fictionet_core::byte_stream::pipe::{First, Pipe, Second};
use fictionet_core::{Down, Holds, Room, SM, Source, Stack, Time, Up, Wake};
use fictionet_engine_http1::{
    BodyKind, Command, Config, Event, Field, Head, Http1, Limits, NoClock, Octets, RequestContext,
    ResponseContext, StreamCommand, StreamEvent, Version,
};
use fictionet_proto_http1::http1 as proto;

use crate::{Boxed, Counted, Queued};

/// Owned bytes: a body, a head's room, or a piece of the stream.
#[derive(Clone)]
pub struct Buf(Rc<[u8]>);

impl Buf {
    /// Takes `bytes` as shared, owned bytes.
    #[must_use]
    pub fn new(bytes: Vec<u8>) -> Self {
        Self(Rc::from(bytes))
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

/// A head's words and fields, made once and sent many times.
#[derive(Clone)]
pub struct Shared(Rc<Parts>);

/// What a [`Shared`] head holds: its octets, and the spans of its fields
/// and start-line words in them.
pub struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
    words: Vec<Span>,
}

impl Shared {
    /// A head with these start-line `words` and `fields` (name, value),
    /// their octets laid end to end.
    #[must_use]
    pub fn new(words: &[&[u8]], fields: &[(&str, &str)]) -> Self {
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
            octets.extend_from_slice(name.as_bytes());
            let middle = octets.len();
            octets.extend_from_slice(value.as_bytes());
            lines.push(Field {
                name: Span { start, end: middle },
                value: Span {
                    start: middle,
                    end: octets.len(),
                },
            });
        }
        Self(Rc::new(Parts {
            octets,
            fields: lines,
            words: spans,
        }))
    }
}

impl Head for Shared {
    fn octets(&self) -> &[u8] {
        &self.0.octets
    }

    fn fields(&self) -> usize {
        self.0.fields.len()
    }

    fn field(&self, index: usize) -> Option<Field> {
        self.0.fields.get(index).copied()
    }
}

/// Stream segments the pipe keeps at once, each way.
const SEGMENTS: usize = 64;
/// The largest piece the stream carries at once.
pub const PIECE: usize = 16384;

/// The HTTP/1 engine each host runs.
pub type Engine = Http1<Buf, Shared, 32768, 5500, 16, 32, 16, proto::Known, NoClock>;
type SharedPipe = Rc<RefCell<Pipe<Buf, SEGMENTS>>>;

const fn config() -> Config {
    Config {
        decoder: proto::Config {
            limits: Limits {
                max_target: 8000,
                max_header: 16384,
                max_method: 32,
                max_trailer: 4096,
                max_field_line: 8192,
            },
            max_content: u64::MAX,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: 1 << 20,
        transport_octets: 1 << 20,
        piece: PIECE,
        stream_segment: PIECE,
        stream_backing: 1 << 20,
        failed_pipeline: false,
    }
}

/// A client's or, with `server`, a server's HTTP/1 engine, on the heap.
#[allow(
    clippy::large_stack_frames,
    reason = "the engine's constructor returns it by value, so it passes through this \
              frame once on its way into the box; the engine has no in-place constructor"
)]
fn engine(server: bool) -> Box<Engine> {
    Box::new(Engine::new(config(), server, proto::Known, NoClock).expect("an engine"))
}

/// One end of the shared pipe, as the layer below HTTP/1.
///
/// It takes the engine's stream commands and gives it the stream's events.
/// Nothing comes to it from below; the other end's writes arrive through
/// the pipe.
pub struct StreamEnd {
    pipe: SharedPipe,
    second: bool,
}

/// Nothing: what reaches a stream end from below.
pub enum Nothing {}

impl SM<Up<Nothing>> for StreamEnd {
    fn step<I: Source<Up<Nothing>>>(&mut self, _: Time, _: &mut I) -> Option<Time> {
        self.pipe.borrow().wake()
    }
}

impl SM<Down<StreamCommand<Buf>>> for StreamEnd {
    fn step<I: Source<Down<StreamCommand<Buf>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut pipe = self.pipe.borrow_mut();
        if self.second {
            SM::<Down<Second<StreamCommand<Buf>>>>::step(&mut *pipe, now, &mut AsSecond(inputs))
        } else {
            SM::<Down<First<StreamCommand<Buf>>>>::step(&mut *pipe, now, &mut AsFirst(inputs))
        }
    }
}

struct AsFirst<'a, I>(&'a mut I);

impl<C, I: Source<Down<C>>> Source<Down<First<C>>> for AsFirst<'_, I> {
    fn next(&mut self) -> Option<Down<First<C>>> {
        self.0.next().map(|Down(c)| Down(First(c)))
    }
}

struct AsSecond<'a, I>(&'a mut I);

impl<C, I: Source<Down<C>>> Source<Down<Second<C>>> for AsSecond<'_, I> {
    fn next(&mut self) -> Option<Down<Second<C>>> {
        self.0.next().map(|Down(c)| Down(Second(c)))
    }
}

impl Room<Down<StreamCommand<Buf>>> for StreamEnd {
    fn room(&self) -> bool {
        self.pipe.borrow().command_room(self.second)
    }
}

impl Room<Up<Nothing>> for StreamEnd {
    fn room(&self) -> bool {
        false
    }
}

impl Source<Up<StreamEvent<Buf>>> for StreamEnd {
    fn next(&mut self) -> Option<Up<StreamEvent<Buf>>> {
        self.pipe.borrow_mut().give(self.second).map(Up)
    }
}

impl Holds<Up<StreamEvent<Buf>>> for StreamEnd {
    fn holds(&self) -> bool {
        self.pipe.borrow().holds(self.second)
    }
}

/// The stream end gives nothing down: below it is the pipe itself.
impl Source<Down<Nothing>> for StreamEnd {
    fn next(&mut self) -> Option<Down<Nothing>> {
        None
    }
}

impl Holds<Down<Nothing>> for StreamEnd {
    fn holds(&self) -> bool {
        false
    }
}

impl Wake for StreamEnd {
    fn wake(&self) -> Option<Time> {
        self.pipe.borrow().wake()
    }
}

/// One host: HTTP/1 on its end of the stream, each layer counted or not.
pub type Host = Stack<
    Counted<StreamEnd>,
    Counted<Boxed<Engine>>,
    fictionet_core::Convert<
        StreamEvent<Buf>,
        StreamEvent<Buf>,
        StreamCommand<Buf>,
        StreamCommand<Buf>,
    >,
>;

/// Which way the message of a size goes: in the request (an upload) or in
/// the response (a download).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Way {
    /// The client sends the message in its request.
    Upload,
    /// The server sends the message in its response.
    Download,
}

/// A client and a server host and their applications.
pub struct World {
    /// The client's host.
    pub client: Host,
    /// The server's host.
    pub server: Host,
    to_client: VecDeque<Down<Command<Buf, Shared>>>,
    to_server: VecDeque<Down<Command<Buf, Shared>>>,
    pipe: SharedPipe,
    way: Way,
    request: Shared,
    response: Shared,
    /// The message, in pieces no longer than the engine takes at once.
    body: Vec<Buf>,
    size: usize,
    /// Exchanges whose response the client's application read to its end.
    pub done: u64,
    /// Body octets the receiving application read.
    pub delivered: u64,
    /// Whether every body octet read was the octet sent.
    pub intact: bool,
    /// Check every body octet, not only the ends of each piece.
    pub verify: bool,
}

impl World {
    /// Hosts that exchange `size`-octet bodies the `way` given. With
    /// `counting`, each layer counts its instructions.
    ///
    /// # Panics
    ///
    /// If the fixed settings here do not make a pipe and engines.
    #[must_use]
    pub fn new(size: usize, way: Way, counting: bool) -> Self {
        let pipe = Rc::new(RefCell::new(
            Pipe::new(1 << 20, PIECE, 1 << 20).expect("a pipe"),
        ));
        let layer = |end: StreamEnd, server: bool| {
            let engine = Boxed(engine(server));
            let wrap_end = if counting {
                Counted::counting(end)
            } else {
                Counted::plain(end)
            };
            let wrap_engine = if counting {
                Counted::counting(engine)
            } else {
                Counted::plain(engine)
            };
            Stack::new(wrap_end, wrap_engine)
        };
        let client = layer(
            StreamEnd {
                pipe: pipe.clone(),
                second: false,
            },
            false,
        );
        let server = layer(
            StreamEnd {
                pipe: pipe.clone(),
                second: true,
            },
            true,
        );
        let length = size.to_string();
        let (request, response) = match way {
            Way::Upload => (
                Shared::new(
                    &[b"PUT", b"/upload", b"http://example.test/upload"],
                    &[("Host", "example.test"), ("Content-Length", &length)],
                ),
                Shared::new(&[b"OK"], &[("Content-Length", "0")]),
            ),
            Way::Download => (
                Shared::new(
                    &[b"GET", b"/file", b"http://example.test/file"],
                    &[("Host", "example.test")],
                ),
                Shared::new(&[b"OK"], &[("Content-Length", &length)]),
            ),
        };
        Self {
            client,
            server,
            to_client: VecDeque::new(),
            to_server: VecDeque::new(),
            pipe,
            way,
            request,
            response,
            body: (0..=250)
                .cycle()
                .take(size)
                .collect::<Vec<_>>()
                .chunks(PIECE)
                .map(|piece| Buf::new(piece.to_vec()))
                .collect(),
            size,
            done: 0,
            delivered: 0,
            intact: true,
            verify: false,
        }
    }

    /// One exchange: the client's application asks, the server's answers,
    /// and the world steps until the client has read the response.
    pub fn exchange(&mut self) {
        let upload = self.way == Way::Upload;
        let words = &self.request.0.words;
        self.to_client.push_back(Down(Command::Request {
            head: self.request.clone(),
            context: RequestContext {
                target_uri: words[2],
                to_proxy: false,
                server_wide: false,
                server_rejected_higher_version: false,
            },
            method: words[0],
            target: words[1],
            version: Version::HTTP_11,
            room: Buf::new(vec![0; 512]),
            kind: if upload {
                BodyKind::Length(self.size as u64)
            } else {
                BodyKind::None
            },
            wait: false,
        }));
        if upload {
            for piece in &self.body {
                self.to_client
                    .push_back(Down(Command::Content(Octets::new(piece.clone()))));
            }
        }
        let target = self.done + 1;
        while self.done < target {
            self.settle();
        }
    }

    /// Steps both hosts, and hands their applications what came up, until
    /// nothing moves.
    fn settle(&mut self) {
        let now = Time(0);
        loop {
            let mut moved = false;
            moved |= SM::<Down<Command<Buf, Shared>>>::step(
                &mut self.client,
                now,
                &mut Queued(&mut self.to_client),
            ) == Some(now);
            moved |= SM::<Up<Nothing>>::step(&mut self.client, now, &mut Empty) == Some(now);
            while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(&mut self.client) {
                moved = true;
                self.client_event(event);
            }
            moved |= SM::<Down<Command<Buf, Shared>>>::step(
                &mut self.server,
                now,
                &mut Queued(&mut self.to_server),
            ) == Some(now);
            moved |= SM::<Up<Nothing>>::step(&mut self.server, now, &mut Empty) == Some(now);
            while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(&mut self.server) {
                moved = true;
                self.server_event(event);
            }
            if !moved {
                return;
            }
        }
    }

    /// The receiving application reads `bytes`. Bodies arrive in order, and
    /// the octet at body offset `k` is `k mod 251`: a verified world checks
    /// every octet, any other the first and last of each piece, so that the
    /// check does not add a loop over the body to the cost measured.
    fn read(&mut self, bytes: &[u8]) {
        let size = self.size;
        let offset = usize::try_from(self.delivered % size as u64).expect("below size, a usize");
        let expected =
            |index: usize| u8::try_from((offset + index) % size % 251).expect("below 251");
        if self.verify {
            for (index, byte) in bytes.iter().enumerate() {
                self.intact &= *byte == expected(index);
            }
        } else if let (Some(first), Some(last)) = (bytes.first(), bytes.last()) {
            self.intact &= *first == expected(0) && *last == expected(bytes.len() - 1);
        }
        self.delivered += bytes.len() as u64;
    }

    fn client_event(&mut self, event: Event<Buf>) {
        match event {
            Event::Content { bytes, .. } => {
                if self.way == Way::Download {
                    self.read(bytes.bytes());
                }
            }
            Event::EndMessage { .. } => self.done += 1,
            Event::Refused { .. } => panic!("the client refused a command"),
            _ => {}
        }
    }

    fn server_event(&mut self, event: Event<Buf>) {
        match event {
            Event::Content { bytes, .. } => {
                if self.way == Way::Upload {
                    self.read(bytes.bytes());
                }
            }
            Event::EndMessage { .. } => {
                let download = self.way == Way::Download;
                self.to_server.push_back(Down(Command::Response {
                    head: self.response.clone(),
                    context: ResponseContext {
                        get_length: None,
                        upgrade_acceptable: Span { start: 0, end: 0 },
                        client_needs_downgrade: false,
                    },
                    version: Version::HTTP_11,
                    status: 200,
                    reason: self.response.0.words[0],
                    room: Buf::new(vec![0; 512]),
                    kind: if download {
                        BodyKind::Length(self.size as u64)
                    } else {
                        BodyKind::Length(0)
                    },
                    drain: true,
                }));
                if download {
                    for piece in &self.body {
                        self.to_server
                            .push_back(Down(Command::Content(Octets::new(piece.clone()))));
                    }
                }
            }
            Event::Refused { .. } => panic!("the server refused a command"),
            _ => {}
        }
    }

    /// Instructions the two HTTP/1 engines and the two stream ends ran,
    /// when the world counts, each counter start and stop taken off at
    /// `toggle` instructions.
    pub fn shares(&self, toggle: f64) -> Option<(f64, f64)> {
        let http1 =
            self.client.upper().instructions(toggle)? + self.server.upper().instructions(toggle)?;
        let stream =
            self.client.lower().instructions(toggle)? + self.server.lower().instructions(toggle)?;
        Some((http1, stream))
    }

    /// Allocations the two HTTP/1 engines and the two stream ends made,
    /// when the world counts.
    pub fn allocation_shares(&self) -> Option<(u64, u64)> {
        let http1 = self.client.upper().allocations()? + self.server.upper().allocations()?;
        let stream = self.client.lower().allocations()? + self.server.lower().allocations()?;
        Some((http1, stream))
    }

    /// Checks that neither engine overran and the pipe saw only valid
    /// commands.
    ///
    /// # Panics
    ///
    /// If either did.
    pub fn check(&self) {
        assert!(!self.client.upper().layer.overrun() & !self.server.upper().layer.overrun());
        assert!(!self.pipe.borrow().invalid_input());
    }
}

/// No items.
struct Empty;

impl<T> Source<T> for Empty {
    fn next(&mut self) -> Option<T> {
        None
    }
}
