//! Fictionet's server engine with the common application on it.

use std::collections::VecDeque;

use fictionet_codec::parse::Span;
use fictionet_core::Time;
use fictionet_engine_http1::{Event, ResponseContext};
use fictionet_interface_byte_stream::{Event as StreamEvent, ReceiveEnd};
use fictionet_proto_http1::http1::{BodyKind, Version};

use super::engine::{self, Buffer, Command, HEADER, Parts, Port};
use super::link::Link;
use super::reply::{Framing, Reply};
use super::seen::{self, Fields, Seen, add};
use super::uri;

/// The engine as a server on a connection.
pub struct Server {
    port: Port,
    arriving: Seen,
    /// Requests without an answer, in their order.
    asked: VecDeque<Seen>,
    /// The request whose answer ends with the connection.
    last: Option<Seen>,
    /// The engine refused that answer.
    refused: bool,
    late: bool,
}

impl Server {
    /// A connection that just opened. With `late`, the application answers
    /// only when nothing else can happen.
    #[must_use]
    pub fn new(late: bool) -> Self {
        Self {
            port: Port::new(true),
            arriving: Seen::default(),
            asked: VecDeque::new(),
            last: None,
            refused: false,
            late,
        }
    }

    /// Takes one event of the engine, if there is one.
    fn event(&mut self) -> bool {
        let Some(event) = self.port.engine.give_above() else {
            return false;
        };
        match event {
            Event::RequestHead { .. } => {
                let head = *self.port.engine.request();
                let lines = self.port.fields(self.port.engine.fields());
                let mut fields = Fields::new();
                for (name, value) in &lines {
                    add(&mut fields, name, value);
                }
                let target = self.port.part(head.target);
                // The engine leaves Host out where the target has its value.
                let authority = fields.remove(&b"host"[..]);
                self.arriving = Seen {
                    method: self.port.part(head.method),
                    authority: authority.unwrap_or_else(|| uri::authority(&target)),
                    target,
                    version: format!("{}.{}", head.version.major, head.version.minor).into(),
                    fields,
                    ..Seen::default()
                };
            }
            Event::Content { bytes, .. } => {
                self.arriving.content.extend_from_slice(bytes.bytes());
            }
            Event::EndMessage { trailers, .. } => {
                let mut seen = std::mem::take(&mut self.arriving);
                for (name, value) in self.port.fields(trailers) {
                    add(&mut seen.trailers, &name, &value);
                }
                self.asked.push_back(seen);
            }
            Event::Refused { reason } => {
                assert!(self.last.is_some(), "refused a response: {reason:?}");
                self.refused = true;
            }
            _ => {}
        }
        true
    }

    /// Answers the next request, and gives the engine one command.
    fn command(&mut self) -> bool {
        if self.port.commands.is_empty()
            && self.last.is_none()
            && let Some(seen) = self.asked.pop_front()
        {
            let reply = Reply::to(&seen.target);
            self.port.commands.extend(respond(&seen, reply));
            if ends(&seen, reply) {
                self.last = Some(seen);
            }
        }
        self.port.command()
    }

    /// Gives the length of an answer that was to end with the connection. The
    /// engine refuses such an end when it still owes a later request an error.
    fn answer_again(&mut self) -> bool {
        if !std::mem::take(&mut self.refused) {
            return false;
        }
        let seen = self.last.take().expect("only such an answer is refused");
        let reply = Reply {
            framing: Framing::Length,
            ..Reply::to(&seen.target)
        };
        self.port.commands.extend(respond(&seen, reply));
        true
    }

    /// Moves everything once. Gives whether anything moved. A late
    /// application does nothing while the engine still can, and answers
    /// nothing while there is something to read.
    fn turn(&mut self) -> bool {
        let moved = self.port.write() | self.port.engine.step(Time::ZERO);
        if moved && self.late {
            return true;
        }
        let read = self.event();
        let answered = !(read && self.late) && self.command();
        moved || read || answered || self.answer_again()
    }

    /// Runs everything until nothing moves.
    fn settle(&mut self) {
        while self.turn() {}
        assert!(!self.port.engine.overrun(), "the engine overran its queues");
    }

    /// Gives the engine what came, when it has room and, unless the
    /// application is late, when everything before that is done.
    fn receive(&mut self, event: StreamEvent<Buffer>) {
        while self.port.engine.live()
            && !(self.late && self.port.engine.room_below())
            && self.turn()
        {}
        self.port.receive(event);
    }
}

/// Whether the content of the answer ends with the connection.
fn ends(seen: &Seen, reply: Reply) -> bool {
    let by_close = match reply.framing {
        Framing::Length => false,
        Framing::Chunked => seen.version == b"1.0",
        Framing::Close => true,
    };
    by_close && !reply.empty() && seen.method != b"HEAD"
}

/// The commands that answer a request.
fn respond(seen: &Seen, reply: Reply) -> Vec<Command> {
    let head = seen.method == b"HEAD";
    let chunked = reply.framing == Framing::Chunked && seen.version != b"1.0";
    let sized = reply.framing == Framing::Length && !reply.empty();
    let mut fields = vec![(seen::FIELD.into(), seen.write().into_bytes())];
    if sized {
        fields.push((b"Content-Length".to_vec(), reply.length.to_string().into()));
    } else if chunked && !reply.empty() {
        fields.push((b"Transfer-Encoding".to_vec(), b"chunked".to_vec()));
    }
    let kind = if head || reply.empty() {
        BodyKind::None
    } else if sized {
        BodyKind::Length(reply.length as u64)
    } else if chunked {
        BodyKind::Chunked
    } else {
        BodyKind::UntilClose
    };
    let (parts, [reason]) = Parts::new([b"Answer"], &fields);
    let mut commands = vec![Command::Response {
        head: parts,
        context: ResponseContext {
            get_length: Some(reply.length as u64),
            upgrade_acceptable: Span { start: 0, end: 0 },
            client_needs_downgrade: false,
        },
        version: Version::HTTP_11,
        status: reply.status,
        reason,
        room: Buffer(vec![0; HEADER + 256].into()),
        kind,
        drain: true,
    }];
    commands.extend(engine::content(&reply.content(head)));
    if matches!(kind, BodyKind::Chunked | BodyKind::UntilClose) {
        commands.push(Command::Finish);
    }
    commands
}

impl Link for Server {
    fn send(&mut self, octets: &[u8]) {
        for segment in engine::segments(octets) {
            self.receive(segment);
        }
        self.settle();
    }

    fn finish(&mut self) {
        self.receive(StreamEvent::Ended(ReceiveEnd::Normal));
        self.settle();
    }

    fn wait(&mut self, _: &dyn Fn(&[u8]) -> bool) {}

    fn output(&self) -> &[u8] {
        &self.port.output
    }

    fn closed(&self) -> bool {
        self.port.closed
    }
}
