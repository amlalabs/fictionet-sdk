//! Fictionet's engine with small buffers, and what an application on it does
//! in both roles.

use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_codec::parse::Span;
use fictionet_core::Time;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_engine_http1::{Config, Head, Http1, NoClock};
use fictionet_interface_byte_stream::{Command as StreamCommand, Event as StreamEvent};
use fictionet_proto_http1::http1::{self as proto, Field, Known, Limits};

use super::seen::Line;

/// A buffer: written while it has one owner, shared after.
#[derive(Clone)]
pub struct Buffer(pub Rc<[u8]>);

impl AsRef<[u8]> for Buffer {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buffer {
    fn as_mut(&mut self) -> &mut [u8] {
        Rc::get_mut(&mut self.0).unwrap_or_default()
    }
}

/// The parts of a head that the application sends.
pub struct Parts {
    octets: Vec<u8>,
    fields: Vec<Field>,
}

impl Parts {
    /// The words of the first line, and the fields.
    #[must_use]
    pub fn new<const N: usize>(words: [&[u8]; N], fields: &[Line]) -> (Self, [Span; N]) {
        let mut octets = Vec::new();
        let mut put = |part: &[u8]| {
            let start = octets.len();
            octets.extend_from_slice(part);
            Span {
                start,
                end: octets.len(),
            }
        };
        let words = words.map(&mut put);
        let lines = fields.iter().map(|(name, value)| Field {
            name: put(name),
            value: put(value),
        });
        let fields = lines.collect();
        (Self { octets, fields }, words)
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

/// The largest segment and piece of content. They are small, so that a run
/// fills them.
pub const SEGMENT: usize = 256;
/// The largest header section: `seen` says all of a request in one line.
pub const HEADER: usize = 6144;
const HEAD: usize = HEADER + 4096;
const LINES: usize = HEAD / 3;

/// The engine with the sizes above.
pub type Engine = Http1<Buffer, Parts, HEAD, LINES, 4, 12, 8, Known, NoClock>;

fn engine(server: bool) -> Box<Engine> {
    let limits = Limits {
        max_target: 2048,
        max_header: HEADER,
        max_method: 32,
        max_trailer: HEADER,
        max_field_line: HEADER,
        max_status_line: 256,
    };
    let config = Config {
        decoder: proto::Config {
            limits,
            max_content: 1 << 20,
        },
        idle_timeout: None,
        continue_wait: 1000,
        peer_known_11: true,
        user_octets: SEGMENT / 2,
        transport_octets: 2 * SEGMENT,
        piece: SEGMENT,
        stream_segment: SEGMENT,
        stream_backing: SEGMENT,
        failed_pipeline: false,
    };
    let engine = Engine::new(Time::ZERO, config, server, Known, NoClock).map(Box::new);
    engine.expect("the configuration fits")
}

/// A command of the application.
pub type Command = fictionet_engine_http1::Command<Buffer, Parts>;

/// Content as commands.
pub fn content(octets: &[u8]) -> impl Iterator<Item = Command> {
    let pieces = octets.chunks(SEGMENT);
    pieces.map(|piece| Command::Content(Octets::new(Buffer(piece.into()))))
}

/// An engine, the commands that wait for it, and what it sent.
pub struct Port {
    /// The engine.
    pub engine: Box<Engine>,
    /// The commands that it has not taken yet.
    pub commands: VecDeque<Command>,
    /// Everything it sent.
    pub output: Vec<u8>,
    /// It has ended its side of the stream.
    pub closed: bool,
}

impl Port {
    /// The end of a connection that just opened.
    #[must_use]
    pub fn new(server: bool) -> Self {
        Self {
            engine: engine(server),
            commands: VecDeque::new(),
            output: Vec::new(),
            closed: false,
        }
    }

    /// Octets of the current head.
    #[must_use]
    pub fn part(&self, span: Span) -> Vec<u8> {
        self.engine.octets()[span.start..span.end].to_vec()
    }

    /// The first `count` fields of the current head or trailers.
    #[must_use]
    pub fn fields(&self, count: usize) -> Vec<Line> {
        let fields = (0..count).filter_map(|i| self.engine.field(i));
        fields
            .map(|field| (self.part(field.name), self.part(field.value)))
            .collect()
    }

    /// Gives the engine one command, if it takes one.
    ///
    /// # Panics
    ///
    /// When the engine refuses a command that it had room for.
    pub fn command(&mut self) -> bool {
        if self.commands.is_empty() || !self.engine.room_above() {
            return false;
        }
        let command = self.commands.pop_front().expect("there is one");
        let taken = self.engine.take_above(Time::ZERO, command);
        assert!(taken.is_ok(), "the engine had room");
        true
    }

    /// Passes on one thing that the engine sends, if there is one.
    ///
    /// # Panics
    ///
    /// When the engine writes after its end.
    pub fn write(&mut self) -> bool {
        match self.engine.give_below() {
            Some(StreamCommand::Write { span }) => {
                assert!(!self.closed, "the engine writes after its end");
                self.output.extend_from_slice(span.bytes());
            }
            Some(StreamCommand::FinishWrite | StreamCommand::Close | StreamCommand::Abort) => {
                self.closed = true;
            }
            None => return false,
        }
        true
    }

    /// Gives the engine what came, if it still lives. The caller has seen to
    /// the room.
    ///
    /// # Panics
    ///
    /// When the engine does not take it.
    pub fn receive(&mut self, event: StreamEvent<Buffer>) {
        if self.engine.live() {
            let taken = self.engine.take_below(Time::ZERO, event);
            assert!(taken.is_ok(), "the engine takes nothing more");
        }
    }
}

/// Octets that came, in segments.
pub fn segments(octets: &[u8]) -> impl Iterator<Item = StreamEvent<Buffer>> {
    let pieces = octets.chunks(SEGMENT);
    pieces.map(|piece| StreamEvent::Data {
        span: Octets::new(Buffer(piece.into())),
    })
}
