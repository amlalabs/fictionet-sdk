//! Fictionet's client engine with an application that has requests to send.

use std::collections::VecDeque;

use fictionet_core::Time;
use fictionet_engine_http1::{Event, RequestContext};
use fictionet_interface_byte_stream::{Event as StreamEvent, ReceiveEnd};
use fictionet_proto_http1::http1::{BodyKind, Version};

use super::ask::{AUTHORITY, Ask, Got, said};
use super::engine::{self, Buffer, Command, HEADER, Parts, Port, segments};
use super::link::Link;
use super::talk::Talk;

struct Client<'a> {
    port: Port,
    asks: &'a [Ask],
    /// How many requests the engine has got.
    sent: usize,
    /// Content that waits for a 100 (Continue).
    held: VecDeque<Command>,
    arriving: Got,
    got: Vec<Got>,
    /// Sends the next request before the last one is answered.
    pipelines: bool,
    /// The connection ends, and the engine refuses more requests.
    ends: bool,
}

/// Sends requests to a server until all have an answer or the connection
/// ends. The responses come to the engine in pieces of `piece` octets. Gives
/// the whole answers, and what went over the connection.
pub fn talk(link: &mut dyn Link, asks: &[Ask], pipelines: bool, piece: usize) -> (Vec<Got>, Talk) {
    let mut client = Client {
        port: Port::new(false),
        asks,
        sent: 0,
        held: VecDeque::new(),
        arriving: Got::default(),
        got: Vec::new(),
        pipelines,
        ends: false,
    };
    let (mut sent, mut read) = (0, 0);
    let mut finished = false;
    loop {
        client.settle();
        if sent < client.port.output.len() {
            link.send(&client.port.output[sent..]);
            sent = client.port.output.len();
        }
        if client.port.closed && !finished {
            link.finish();
            finished = true;
        }
        if !client.port.engine.live() {
            break;
        }
        if link.output().len() == read {
            link.wait(&|output| output.len() > read);
        }
        let news = &link.output()[read..];
        if !news.is_empty() {
            let length = news.len().min(piece);
            let news = news[..length].to_vec();
            segments(&news).for_each(|segment| client.receive(segment));
            read += length;
        } else if link.closed() {
            client.receive(StreamEvent::Ended(ReceiveEnd::Normal));
            client.settle();
            break;
        } else {
            // The server is quiet.
            break;
        }
    }
    (client.got, Talk::new(client.port.output, link.output()))
}

impl Client<'_> {
    /// Takes one event of the engine, if there is one.
    fn event(&mut self) -> bool {
        let Some(event) = self.port.engine.give_above() else {
            return false;
        };
        match event {
            Event::ResponseHead { status, .. } => {
                let lines = self.port.fields(self.port.engine.fields());
                self.arriving = Got {
                    status,
                    seen: said(&lines),
                    content: Vec::new(),
                };
            }
            Event::Content { bytes, .. } => {
                self.arriving.content.extend_from_slice(bytes.bytes());
            }
            Event::EndMessage { .. } => self.got.push(std::mem::take(&mut self.arriving)),
            Event::BodyMayProceed { .. } => self.port.commands.append(&mut self.held),
            Event::Recovery { from, .. } => {
                assert_eq!(from, self.got.len() as u64, "the first without an answer");
                self.ends = true;
            }
            _ => {}
        }
        true
    }

    /// Asks for the next request, or for the end when all are answered.
    fn ask(&mut self) -> bool {
        let answered = self.got.len() == self.sent;
        let idempotent = |ask: &Ask| {
            let method = &ask.seen.method[..];
            matches!(method, b"GET" | b"HEAD" | b"PUT" | b"DELETE")
        };
        // RFC 9112 9.3.2 lets a client pipeline after idempotent requests.
        let next = answered || (self.pipelines && idempotent(&self.asks[self.sent - 1]));
        if self.ends || !next || !self.held.is_empty() || !self.port.commands.is_empty() {
            return false;
        }
        if let Some(ask) = self.asks.get(self.sent) {
            self.sent += 1;
            let mut commands = request(ask);
            self.port.commands.extend(commands.pop_front());
            if ask.waits {
                self.held = commands;
            } else {
                self.port.commands.append(&mut commands);
            }
        } else if answered {
            self.port.commands.push_back(Command::Close);
            self.ends = true;
        } else {
            return false;
        }
        true
    }

    fn turn(&mut self) -> bool {
        self.port.write()
            | self.port.engine.step(Time::ZERO)
            | self.event()
            | self.port.command()
            | self.ask()
    }

    fn settle(&mut self) {
        while self.turn() {}
        assert!(!self.port.engine.overrun(), "the engine overran its queues");
    }

    fn receive(&mut self, event: StreamEvent<Buffer>) {
        while !self.port.engine.room_below() && self.turn() {}
        self.port.receive(event);
    }
}

/// The commands that send a request.
fn request(ask: &Ask) -> VecDeque<Command> {
    let seen = &ask.seen;
    let length = seen.content.len();
    let (framing, kind) = if ask.chunked {
        let line = (b"Transfer-Encoding".to_vec(), b"chunked".to_vec());
        (Some(line), BodyKind::Chunked)
    } else if length > 0 {
        let line = (b"Content-Length".to_vec(), length.to_string().into());
        (Some(line), BodyKind::Length(length as u64))
    } else {
        (None, BodyKind::None)
    };
    let mut lines = vec![(b"Host".to_vec(), seen.authority.clone())];
    lines.extend(ask.lines());
    lines.extend(framing);
    let uri = [b"http://", AUTHORITY.as_bytes(), &seen.target].concat();
    let (head, [method, target, target_uri]) =
        Parts::new([&seen.method, &seen.target, &uri], &lines);
    let request = Command::Request {
        head,
        context: RequestContext {
            target_uri,
            to_proxy: false,
            server_wide: false,
            server_rejected_higher_version: false,
        },
        method,
        target,
        version: Version::HTTP_11,
        room: Buffer(vec![0; HEADER + 256].into()),
        kind,
        wait: ask.waits,
    };
    let mut commands = VecDeque::from([request]);
    commands.extend(engine::content(&seen.content));
    if ask.chunked {
        commands.push_back(Command::Finish);
    }
    commands
}
