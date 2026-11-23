//! What an exchange costs through a client engine, the memory pipe and a
//! server engine. One call is one exchange, or eight pipelined ones; the
//! engines, the pipe and their buffers last across calls.
//!
//! The counts include this driver: the two applications (a request built
//! per exchange, an answer per request, one allocated room per head) and
//! the loop that moves items between the engines and the pipe.

use std::collections::VecDeque;
use std::rc::Rc;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::parse::Span;
use fictionet_codec::{Down, SM, Source, Up};
use fictionet_core::Time;
use fictionet_engine_http1::{
    BodyKind, Command, Config, Event, Field, Head, Http1, Limits, NoClock, Octets, RequestContext,
    ResponseContext, StreamCommand, StreamEvent, Version,
};
use fictionet_interface_byte_stream::pipe::Pipe;
use fictionet_proto_http1::http1 as proto;

#[derive(Clone)]
struct Buf(Rc<[u8]>);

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

/// A room for one head. The engine writes the head into it and passes it
/// down, so each head gets its own.
fn room() -> Buf {
    Buf(Rc::from(vec![0u8; 512]))
}

struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
    words: Vec<Span>,
}

/// A head's parts, shared: the same head is sent many times.
#[derive(Clone)]
struct Shared(Rc<Parts>);

impl Shared {
    fn new(words: &[&[u8]], fields: &[(&str, &str)]) -> Self {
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

const HEAD: usize = 32768;
const LINES: usize = 8200;
const PIECE: usize = 16384;

type Engine = Http1<Buf, Shared, HEAD, LINES, 16, 32, 16, proto::Known, NoClock>;
type Cmd = Command<Buf, Shared>;

const fn config() -> Config {
    Config {
        decoder: proto::Config {
            limits: Limits {
                max_target: 8000,
                max_header: 16384,
                max_method: 32,
                max_trailer: 4096,
                max_field_line: 8192,
                max_status_line: 8042,
            },
            max_content: u64::MAX,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: 65536,
        transport_octets: 65536,
        piece: PIECE,
        stream_segment: PIECE,
        stream_backing: 65536,
        failed_pipeline: false,
    }
}

/// The events the pipe has for one end.
struct Gives<'a>(&'a mut Pipe<Buf, 16>, bool);

impl Source<Up<StreamEvent<Buf>>> for Gives<'_> {
    fn next(&mut self) -> Option<Up<StreamEvent<Buf>>> {
        self.0.give(self.1).map(Up)
    }
}

struct Commands(VecDeque<Cmd>);

impl Source<Down<Cmd>> for Commands {
    fn next(&mut self) -> Option<Down<Cmd>> {
        self.0.pop_front().map(Down)
    }
}

struct World {
    client: Box<Engine>,
    server: Box<Engine>,
    pipe: Pipe<Buf, 16>,
    to_client: Commands,
    to_server: Commands,
    answer: Shared,
    hello: Buf,
    /// Responses the client's application has seen the end of.
    done: u64,
    /// Content octets the two applications received.
    octets: u64,
}

// `Http1::new` returns the engine by value, so it is on the stack before it
// is boxed: with the bench's limits its row tables hold the field lines of
// any response head a client reads (`LINES`), past clippy's frame limit.
#[allow(clippy::large_stack_frames)]
fn new_engine(config: Config, server: bool) -> Box<Engine> {
    Engine::new(config, server, proto::Known, NoClock)
        .map(Box::new)
        .expect("the engine configuration fits")
}

impl World {
    fn new(limit: usize) -> Self {
        let mut config = config();
        config.stream_segment = limit.min(65536);
        Self {
            client: new_engine(config, false),
            server: new_engine(config, true),
            pipe: Pipe::new(65536, config.stream_segment, config.stream_backing).expect("a pipe"),
            to_client: Commands(VecDeque::new()),
            to_server: Commands(VecDeque::new()),
            answer: Shared::new(
                &[b"OK"],
                &[("Content-Length", "5"), ("Content-Type", "text/plain")],
            ),
            hello: Buf(Rc::from(&b"hello"[..])),
            done: 0,
            octets: 0,
        }
    }

    fn round(&mut self) {
        let now = Time(0);
        let _ = SM::<Down<Cmd>>::step(&mut *self.client, now, &mut self.to_client);
        while self.pipe.command_room(false) {
            let Some(Down(command)) = Source::<Down<StreamCommand<Buf>>>::next(&mut *self.client)
            else {
                break;
            };
            assert!(self.pipe.take(false, command).is_ok());
        }
        let mut events = Gives(&mut self.pipe, false);
        let _ = SM::<Up<StreamEvent<Buf>>>::step(&mut *self.client, now, &mut events);
        while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(&mut *self.client) {
            match event {
                Event::Content { bytes, .. } => self.octets += bytes.len() as u64,
                Event::EndMessage { .. } => self.done += 1,
                Event::Refused { .. } => panic!("the client refused a command"),
                _ => {}
            }
        }
        let _ = SM::<Down<Cmd>>::step(&mut *self.server, now, &mut self.to_server);
        while self.pipe.command_room(true) {
            let Some(Down(command)) = Source::<Down<StreamCommand<Buf>>>::next(&mut *self.server)
            else {
                break;
            };
            assert!(self.pipe.take(true, command).is_ok());
        }
        let mut events = Gives(&mut self.pipe, true);
        let _ = SM::<Up<StreamEvent<Buf>>>::step(&mut *self.server, now, &mut events);
        while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(&mut *self.server) {
            match event {
                Event::Content { bytes, .. } => self.octets += bytes.len() as u64,
                Event::EndMessage { .. } => {
                    let room = room();
                    self.to_server.0.push_back(Command::Response {
                        head: self.answer.clone(),
                        context: ResponseContext {
                            get_length: None,
                            upgrade_acceptable: Span { start: 0, end: 0 },
                            client_needs_downgrade: false,
                        },
                        version: Version::HTTP_11,
                        status: 200,
                        reason: self.answer.0.words[0],
                        room,
                        kind: BodyKind::Length(5),
                        drain: true,
                    });
                    self.to_server
                        .0
                        .push_back(Command::Content(Octets::new(self.hello.clone())));
                }
                Event::Refused { .. } => panic!("the server refused a command"),
                _ => {}
            }
        }
    }

    fn ask(&mut self, head: &Shared, kind: BodyKind) {
        let room = room();
        self.to_client.0.push_back(Command::Request {
            head: head.clone(),
            context: RequestContext {
                target_uri: head.0.words[2],
                to_proxy: false,
                server_wide: false,
                server_rejected_higher_version: false,
            },
            method: head.0.words[0],
            target: head.0.words[1],
            version: Version::HTTP_11,
            room,
            kind,
            wait: false,
        });
    }

    fn until(&mut self, done: u64) {
        while self.done < done {
            self.round();
        }
    }

    /// Neither engine overran and the pipe saw only valid commands.
    fn check(&self) {
        assert!(!self.client.overrun() & !self.server.overrun());
        assert!(!self.pipe.invalid_input());
    }
}

fn main() {
    fictionet_bench_support::main();
}

fn get() -> Shared {
    Shared::new(
        &[b"GET", b"/index.html", b"http://example.test/index.html"],
        &[
            ("Host", "example.test"),
            ("User-Agent", "bench"),
            ("Accept", "*/*"),
        ],
    )
}

/// One GET and its five-octet response at a time: with the pipe passing
/// whole segments (`whole`), or one octet per segment (`octet`).
#[divan::bench(args = ["whole", "octet"])]
fn exchange(bencher: Bencher<'_, '_>, segments: &str) {
    let get = get();
    let mut world = World::new(if segments == "octet" { 1 } else { usize::MAX });
    let calls = Bench::new(bencher).case(segments).run(|| {
        world.ask(&get, BodyKind::None);
        world.until(world.done + 1);
    });
    assert_eq!(world.done, calls, "every request had its response");
    assert_eq!(world.octets, 5 * calls, "every response carried its body");
    world.check();
}

/// Eight GETs sent before the first response is read.
#[divan::bench]
fn pipeline(bencher: Bencher<'_, '_>) {
    let get = get();
    let mut world = World::new(usize::MAX);
    let calls = Bench::new(bencher).items(8).run(|| {
        for _ in 0..8 {
            world.ask(&get, BodyKind::None);
        }
        world.until(world.done + 8);
    });
    assert_eq!(world.done, 8 * calls, "every request had its response");
    assert_eq!(world.octets, 5 * 8 * calls);
    world.check();
}

/// A PUT whose body is `pieces` pieces of 16 KiB: 64 is 1 MiB, 640 is
/// 10 MiB. The cost per piece should be the same.
#[divan::bench(args = [64, 640])]
fn body(bencher: Bencher<'_, '_>, pieces: u64) {
    let length = pieces * PIECE as u64;
    let text = length.to_string();
    let put = Shared::new(
        &[b"PUT", b"/upload", b"http://example.test/upload"],
        &[("Host", "example.test"), ("Content-Length", &text)],
    );
    let piece = Buf(Rc::from(vec![b'x'; PIECE]));
    let mut world = World::new(usize::MAX);
    let calls = Bench::new(bencher)
        .case(pieces)
        .bytes(usize::try_from(length).expect("benchmark length fits usize"))
        .run(|| {
            world.ask(&put, BodyKind::Length(length));
            for _ in 0..pieces {
                world
                    .to_client
                    .0
                    .push_back(Command::Content(Octets::new(piece.clone())));
            }
            world.until(world.done + 1);
        });
    assert_eq!(world.done, calls, "every upload had its response");
    assert_eq!(
        world.octets,
        (length + 5) * calls,
        "the server read every body octet"
    );
    world.check();
}
