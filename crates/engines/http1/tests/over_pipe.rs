//! HTTP/1.1 over one stream of the streams interface: a client engine at
//! end `A` and a server engine at end `B` of the in-memory pipe
//! (`fictionet_interface_streams::pipe`), each moved by
//! `fictionet_interface_streams::over::Over`. The engine speaks the
//! byte-stream interface, and `Over` turns its events and commands into the
//! stream's calls.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod common;

use std::collections::VecDeque;

use common::{Buf, Cmd, Engine, Heap, SEGMENT, Seen, command, engine, get, ok, pull};
use fictionet_core::Time;
use fictionet_interface_byte_stream::Event as StreamEvent;
use fictionet_interface_streams::over::Over;
use fictionet_interface_streams::pipe::{End, Pipe};

const BODY: &[u8] = b"hello over the pipe";

/// One end: its engine, what moves it over the stream, its application's
/// commands, and what the application saw.
struct Side {
    engine: Engine,
    over: Over<End, Buf>,
    pending: VecDeque<Cmd>,
    seen: Seen,
}

impl Side {
    fn new(end: End, server: bool) -> Self {
        Self {
            engine: engine(server),
            over: Over::new(end, SEGMENT),
            pending: VecDeque::new(),
            seen: Seen::default(),
        }
    }

    /// The application's commands, what the stream has for the engine
    /// while it has room, the engine's commands down, the events, and a
    /// step of the engine when its wake is due (it has work it could not do
    /// while its application had not pulled its events).
    fn turn(&mut self, pipe: &mut Pipe<4096>, now: u64) -> bool {
        command(&mut self.engine, now, &mut self.pending);
        let before = self.progress(pipe);
        let mut taken = 0;
        while self.engine.room_below() {
            let Some(event) = self.over.up(pipe, &mut Heap, Time(now)) else {
                break;
            };
            if let StreamEvent::Data { span } = &event {
                taken += span.bytes().len();
            }
            self.engine.take_event(Time(now), event);
        }
        self.over
            .down(pipe, Time(now), &mut || self.engine.stream_command());
        pull(&mut self.engine, &mut self.seen);
        if self.engine.wake().is_some_and(|due| due.0 <= now) {
            self.engine.step(Time(now));
            pull(&mut self.engine, &mut self.seen);
        }
        taken != 0 || before != self.progress(pipe)
    }

    fn progress(&self, pipe: &Pipe<4096>) -> (u64, u64, usize, usize, usize, usize) {
        let (a, b) = pipe_ready(pipe);
        (
            a,
            b,
            self.seen.requests.len(),
            self.seen.statuses.len(),
            self.seen.content.len(),
            self.seen.ends,
        )
    }
}

fn pipe_ready(pipe: &Pipe<4096>) -> (u64, u64) {
    use fictionet_interface_streams::InPlace;
    (pipe.ready(&End::A), pipe.ready(&End::B))
}

/// Turns both ends until neither moves.
fn settle(client: &mut Side, server: &mut Side, pipe: &mut Pipe<4096>, now: u64) {
    for _ in 0..64 {
        let a = client.turn(pipe, now);
        let b = server.turn(pipe, now);
        if !a && !b {
            return;
        }
    }
    panic!("the two ends did not settle");
}

fn exchange(client: &mut Side, server: &mut Side, pipe: &mut Pipe<4096>, now: u64) {
    client.pending.push_back(get());
    settle(client, server, pipe, now);
    server.pending.extend(ok(BODY));
    settle(client, server, pipe, now);
}

#[test]
fn request_and_response_over_the_pipe() {
    let mut pipe = Pipe::<4096>::new();
    let mut client = Side::new(End::A, false);
    let mut server = Side::new(End::B, true);
    exchange(&mut client, &mut server, &mut pipe, 1);
    assert_eq!(server.seen.requests, vec![(b"GET".to_vec(), b"/".to_vec())]);
    assert_eq!(client.seen.statuses, vec![200]);
    assert_eq!(client.seen.content, BODY);
    assert_eq!(client.seen.ends, 1);
    // A second exchange on the same connection.
    exchange(&mut client, &mut server, &mut pipe, 2);
    assert_eq!(server.seen.requests.len(), 2);
    assert_eq!(client.seen.statuses, vec![200, 200]);
    assert_eq!(client.seen.ends, 2);
    assert!(!client.engine.overrun() && !server.engine.overrun());
}

#[test]
fn pieces_smaller_than_a_message() {
    // A segment of 7 octets: every message crosses in several pieces.
    let mut pipe = Pipe::<4096>::new();
    let mut client = Side::new(End::A, false);
    let mut server = Side::new(End::B, true);
    client.over = Over::new(End::A, 7);
    server.over = Over::new(End::B, 7);
    exchange(&mut client, &mut server, &mut pipe, 1);
    assert_eq!(server.seen.requests, vec![(b"GET".to_vec(), b"/".to_vec())]);
    assert_eq!(client.seen.content, BODY);
    assert_eq!(client.seen.ends, 1);
}
