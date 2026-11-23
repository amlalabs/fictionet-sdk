//! An HTTP/1 client and server application on `engines/http1`, as its own
//! tests write them: buffers the world makes, head parts, knowledge.
#![allow(dead_code, missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_codec::parse::Span;
use fictionet_codec::{Down, SM, Source, Up};
use fictionet_core::Time;
use fictionet_engine_http1::{
    BodyKind, Command, Config, Event, Field, Head, Http1, Limits, NoClock, Octets, RequestContext,
    ResponseContext, Version,
};
use fictionet_interface_streams::over::Make;
use fictionet_proto_http1::http1 as proto;

/// A buffer the world made: written while it has one owner, shared after.
#[derive(Clone)]
pub struct Buf(pub Rc<[u8]>);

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

/// The world's buffers, made on the heap.
pub struct Heap;

impl Make<Buf> for Heap {
    fn make(&mut self, first: &[u8], second: &[u8]) -> Option<Buf> {
        let mut all = Vec::with_capacity(first.len() + second.len());
        all.extend_from_slice(first);
        all.extend_from_slice(second);
        Some(Buf(Rc::from(all)))
    }
}

/// The parts of a head an application sends.
pub struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

impl Parts {
    fn new(words: &[&[u8]], fields: &[(&[u8], &[u8])]) -> (Self, Vec<Span>) {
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

pub struct Knowledge;

impl proto::Knowledge for Knowledge {
    fn list_based(&self, _: &[u8]) -> bool {
        false
    }
    fn connection_specific(&self, _: &[u8]) -> bool {
        false
    }
    fn end_to_end(&self, _: &[u8]) -> bool {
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

pub type Engine = Http1<Buf, Parts, 1024, 270, 4, 12, 6, Knowledge, NoClock>;
pub type Cmd = Command<Buf, Parts>;

pub const SEGMENT: usize = 1460;

pub fn config() -> Config {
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
        user_octets: 8192,
        transport_octets: 8192,
        piece: 1024,
        stream_segment: SEGMENT,
        stream_backing: 4096,
        failed_pipeline: false,
    }
}

pub fn engine(server: bool) -> Engine {
    Engine::new(config(), server, Knowledge, NoClock).expect("the configuration fits")
}

struct Commands(VecDeque<Cmd>);

impl Source<Down<Cmd>> for Commands {
    fn next(&mut self) -> Option<Down<Cmd>> {
        self.0.pop_front().map(Down)
    }
}

/// `GET /` to `example.test`.
pub fn get() -> Cmd {
    let (head, spans) = Parts::new(
        &[b"GET", b"/", b"http://example.test/"],
        &[(b"Host", b"example.test")],
    );
    Command::Request {
        head,
        context: RequestContext {
            target_uri: spans[2],
            to_proxy: false,
            server_wide: false,
            server_rejected_higher_version: false,
        },
        method: spans[0],
        target: spans[1],
        version: Version::HTTP_11,
        room: Buf(Rc::from(vec![0u8; 1024])),
        kind: BodyKind::None,
        wait: false,
    }
}

/// `200 OK` with `body`.
pub fn ok(body: &[u8]) -> Vec<Cmd> {
    let length = format!("{}", body.len()).into_bytes();
    let (head, spans) = Parts::new(&[b"OK"], &[(b"Content-Length", &length)]);
    vec![
        Command::Response {
            head,
            context: ResponseContext {
                get_length: Some(body.len() as u64),
                upgrade_acceptable: Span { start: 0, end: 0 },
                client_needs_downgrade: false,
            },
            version: Version::HTTP_11,
            status: 200,
            reason: spans[0],
            room: Buf(Rc::from(vec![0u8; 1024])),
            kind: BodyKind::Length(body.len() as u64),
            drain: true,
        },
        Command::Content(Octets::new(Buf(Rc::from(body)))),
        Command::Finish,
    ]
}

/// Gives `engine` the application's commands it takes now; the rest wait.
pub fn command(engine: &mut Engine, now: u64, pending: &mut VecDeque<Cmd>) {
    let mut source = Commands(std::mem::take(pending));
    let _ = SM::<Down<Cmd>>::step(engine, Time(now), &mut source);
    *pending = source.0;
}

/// What an application saw.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Seen {
    pub requests: Vec<(Vec<u8>, Vec<u8>)>,
    pub statuses: Vec<u16>,
    pub content: Vec<u8>,
    pub ends: usize,
}

/// Pulls every event `engine` has for its application.
pub fn pull(engine: &mut Engine, seen: &mut Seen) {
    while let Some(Up(event)) = Source::<Up<Event<Buf>>>::next(engine) {
        match event {
            Event::RequestHead { .. } => {
                let head = *engine.request();
                let octets = engine.octets();
                seen.requests.push((
                    octets[head.method.start..head.method.end].to_vec(),
                    octets[head.target.start..head.target.end].to_vec(),
                ));
            }
            Event::ResponseHead { status, .. } => seen.statuses.push(status),
            Event::Content { bytes, .. } => seen.content.extend_from_slice(bytes.bytes()),
            Event::EndMessage { .. } => seen.ends += 1,
            _ => {}
        }
    }
}
