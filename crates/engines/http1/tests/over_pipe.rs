//! HTTP/1.1 over one stream of the streams interface: a client engine at
//! end `A` and a server engine at end `B` of the in-memory pipe
//! (`fictionet_interface_streams::pipe`), each moved by
//! `fictionet_interface_streams::over::Over`. The engine speaks the
//! byte-stream interface, and `Over` turns its events and commands into the
//! stream's calls.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod common;

use std::collections::VecDeque;
use std::rc::Rc;

use common::{Buf, Cmd, Engine, Heap, Parts, SEGMENT, Seen, command, engine, get, ok, pull};
use fictionet_codec::parse::Span;
use fictionet_core::Time;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_engine_http1::{Command, ResponseContext};
use fictionet_interface_byte_stream::{Event as StreamEvent, ReceiveEnd};
use fictionet_interface_streams::over::Over;
use fictionet_interface_streams::pipe::{End, Pipe};
use fictionet_proto_http1::http1::{BodyKind, Version};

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
            let Some(event) = self.over.up(pipe, &mut Heap, Time::from_micros(now)) else {
                break;
            };
            if let StreamEvent::Data { span } = &event {
                taken += span.bytes().len();
            }
            assert!(
                self.engine
                    .take_below(Time::from_micros(now), event)
                    .is_ok()
            );
        }
        self.over.down(pipe, Time::from_micros(now), &mut || {
            self.engine.give_below()
        });
        pull(&mut self.engine, &mut self.seen);
        if self.engine.wake().is_some_and(|due| due.as_micros() <= now) {
            self.engine.step(Time::from_micros(now));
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

#[test]
fn a_valid_request_with_short_room_is_retryable() {
    use fictionet_engine_http1::{Command, CommandRefused};
    use std::rc::Rc;

    for spare in [0, 1] {
        let mut config = common::config();
        config.idle_timeout = Some(50);
        let mut client = Engine::new(
            Time::ZERO,
            config,
            false,
            common::Knowledge,
            fictionet_engine_http1::NoClock,
        )
        .expect("the configuration fits");
        let mut request = get();
        let Command::Request { room, .. } = &mut request else {
            panic!("expected a request");
        };
        let original = Rc::from([0xa5u8; 1]);
        *room = Buf(Rc::clone(&original));
        let wake = client.wake();
        assert!(client.room_above());
        let Err(CommandRefused::Room {
            mut command,
            needed,
        }) = client.take_above(Time::from_micros(100), request)
        else {
            panic!("a valid request needs a larger buffer");
        };
        assert_eq!(client.wake(), wake);
        assert!(client.give_above().is_none());
        assert!(client.give_below().is_none());
        let Command::Request { room, .. } = &mut command else {
            panic!("expected the original request");
        };
        assert!(Rc::ptr_eq(&room.0, &original));
        assert_eq!(room.0.as_ref(), &[0xa5]);
        *room = Buf(Rc::from(vec![0; needed + spare]));
        assert!(client.take_above(Time::from_micros(1), command).is_ok());
        let Some(fictionet_interface_byte_stream::Command::Write { span }) = client.give_below()
        else {
            panic!("expected the encoded request");
        };
        assert_eq!(span.len(), needed);
        assert!(span.bytes().starts_with(b"GET / HTTP/1.1\r\n"));
        assert_eq!(client.wake(), Some(Time::from_micros(51)));
    }
}

#[test]
fn a_response_and_its_trailers_report_the_exact_room() {
    use common::Parts;
    use fictionet_codec::parse::Span;
    use fictionet_core::byte_stream::octets::Octets;
    use fictionet_engine_http1::{Command, CommandRefused, ResponseContext};
    use fictionet_interface_byte_stream::Command as StreamCommand;
    use fictionet_proto_http1::http1::{BodyKind, Version};
    use std::rc::Rc;

    let mut server = engine(true);
    let request = b"GET / HTTP/1.1\r\nHost: example.test\r\nConnection: close\r\n\r\n";
    let data = StreamEvent::Data {
        span: Octets::new(Buf(Rc::from(&request[..]))),
    };
    assert!(server.take_below(Time::from_micros(1), data).is_ok());
    while server.give_above().is_some() {}
    let _ = server.step(Time::from_micros(1));
    while server.give_above().is_some() {}

    let (head, spans) = Parts::new(&[b"OK"], &[(b"Transfer-Encoding", b"chunked")]);
    let response = Command::Response {
        head,
        context: ResponseContext {
            get_length: None,
            upgrade_acceptable: Span { start: 0, end: 0 },
            client_needs_downgrade: false,
        },
        version: Version::HTTP_11,
        status: 200,
        reason: spans[0],
        room: Buf(Rc::from([])),
        kind: BodyKind::Chunked,
        drain: true,
    };
    let Err(CommandRefused::Room {
        mut command,
        needed,
    }) = server.take_above(Time::from_micros(2), response)
    else {
        panic!("response should ask for more room");
    };
    let response_wire =
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n";
    assert_eq!(needed, response_wire.len());
    assert!(server.give_below().is_none());
    let Command::Response { room, .. } = &mut command else {
        panic!("expected the original response");
    };
    *room = Buf(Rc::from(vec![0; needed]));
    assert!(server.take_above(Time::from_micros(2), command).is_ok());
    assert!(
        matches!(server.give_below(), Some(StreamCommand::Write { span })
        if span.bytes() == response_wire)
    );

    let (trailers, _) = Parts::new(&[], &[]);
    let finish = Command::FinishWith {
        trailers,
        room: Buf(Rc::from([0; 4])),
    };
    let Err(CommandRefused::Room {
        mut command,
        needed,
    }) = server.take_above(Time::from_micros(3), finish)
    else {
        panic!("final chunk should ask for more room");
    };
    assert_eq!(needed, 5);
    assert!(server.give_below().is_none());
    let Command::FinishWith { room, .. } = &mut command else {
        panic!("expected the original final chunk");
    };
    *room = Buf(Rc::from(vec![0; needed]));
    assert!(server.take_above(Time::from_micros(3), command).is_ok());
    assert!(
        matches!(server.give_below(), Some(StreamCommand::Write { span })
        if span.bytes() == b"0\r\n\r\n")
    );
}

#[test]
fn the_first_idle_timeout_starts_when_the_connection_opens() {
    let mut config = common::config();
    config.idle_timeout = Some(30);
    let opened = Time::from_micros(10_000);
    let mut server = Engine::new(
        opened,
        config,
        true,
        common::Knowledge,
        fictionet_engine_http1::NoClock,
    )
    .expect("the configuration fits");

    assert_eq!(server.wake(), Some(Time::from_micros(10_030)));
    assert!(!server.step(opened));
    assert!(!server.step(Time::from_micros(1)));
    let due = server.wake().expect("the connection has an idle timeout");
    assert_eq!(due, Time::from_micros(10_030));
    assert!(!server.step(Time::from_micros(due.as_micros() - 1)));
    assert!(server.give_below().is_none());
    assert_eq!(server.wake(), Some(due));
    assert!(server.step(due));
    assert!(matches!(
        server.give_below(),
        Some(fictionet_interface_byte_stream::Command::FinishWrite)
    ));

    // Finishing the write side starts one last wait for the peer.
    let close = server.wake().expect("the peer has not closed");
    assert_eq!(close, Time::from_micros(10_060));
    assert!(!server.step(due));
    assert!(!server.step(Time::from_micros(close.as_micros() - 1)));
    assert!(server.live());
    assert!(server.step(close));
    assert!(!server.live());
    assert_eq!(server.wake(), None);
}

#[test]
fn an_idle_deadline_at_the_last_tick_does_not_wrap() {
    let mut config = common::config();
    config.idle_timeout = Some(30);
    let server = |now| {
        Engine::new(
            now,
            config,
            true,
            common::Knowledge,
            fictionet_engine_http1::NoClock,
        )
        .expect("the configuration fits")
    };
    let mut last = server(Time::from_micros(u64::MAX - 30));
    let at = last.wake().expect("the last tick is representable");
    assert_eq!(at, Time::LAST);
    assert!(last.step(at));
    assert!(last.holds_down());
    assert_eq!(last.wake(), None);

    let mut later = server(Time::from_micros(u64::MAX - 29));
    assert_eq!(later.wake(), None);
    assert!(!later.step(Time::LAST));
}

/// A server closes with its answer (RFC 9112 9.6) while it holds the first
/// lines of a next request, which it then never answers. The end of the
/// stream after that is an end like any other.
#[test]
fn a_cut_request_after_the_close_ends_the_connection() {
    let mut server = engine(true);
    let octets = b"GET / HTTP/1.1\r\nHost: a\r\n\r\nGET / HTTP/1.1\r\nHost : b\r\n";
    let span = Octets::new(Buf(Rc::from(&octets[..])));
    let taken = server.take_below(Time::ZERO, StreamEvent::Data { span });
    assert!(taken.is_ok());
    while server.step(Time::ZERO) {}
    pull(&mut server, &mut Seen::default());
    // The next request is read up to where it is cut off.
    while server.step(Time::ZERO) {}

    let (head, spans) = Parts::new(
        &[b"OK"],
        &[(b"Content-Length", b"0"), (b"Connection", b"close")],
    );
    let answer = Command::Response {
        head,
        context: ResponseContext {
            get_length: Some(0),
            upgrade_acceptable: Span { start: 0, end: 0 },
            client_needs_downgrade: false,
        },
        version: Version::HTTP_11,
        status: 200,
        reason: spans[0],
        room: Buf(Rc::from(vec![0u8; 1024])),
        kind: BodyKind::Length(0),
        drain: true,
    };
    command(&mut server, 0, &mut VecDeque::from([answer]));
    while server.step(Time::ZERO) || server.give_below().is_some() {}
    assert!(!server.overrun());

    let end = StreamEvent::Ended(ReceiveEnd::Normal);
    assert!(server.take_below(Time::ZERO, end).is_ok());
    while server.step(Time::ZERO) || server.give_below().is_some() {}
    assert!(!server.live());
    assert!(!server.overrun(), "a rule found no room");
}

#[test]
fn field_lookup_uses_the_visible_lines_in_wire_order() {
    use fictionet_engine_http1::Event;
    let request = b"GET http://origin.test/a HTTP/1.1\r\nHost: ignored.test\r\nX-Note:  One \t\r\nx-note: Two\r\nX-Empty:\r\n\r\n";
    for width in [1, request.len()] {
        let mut server = engine(true);
        for bytes in request.chunks(width) {
            let event = StreamEvent::Data {
                span: Octets::new(Buf(Rc::from(bytes))),
            };
            assert!(server.take_below(Time::from_micros(1), event).is_ok());
        }
        assert!(matches!(
            server.give_above(),
            Some(Event::RequestHead { .. })
        ));
        assert_eq!(server.field_value(b"x-nOtE"), Some(&b"One"[..]));
        assert_eq!(server.field_value(b"X-EMPTY"), Some(&b""[..]));
        assert_eq!(server.field_value(b"Host"), None);
        assert_eq!(server.field_value(b"X-No"), None);
        assert_eq!(server.field_value(b"X-Note:"), None);
        let second = server.field(1).unwrap().value;
        assert_eq!(&server.octets()[second.start..second.end], b"Two");
    }
}

#[test]
fn response_length_matches_a_long_redirect_and_only_sending_reads_the_clock() {
    use fictionet_engine_http1::{Clock, Http1};
    use fictionet_interface_byte_stream::Command as StreamCommand;
    use std::cell::Cell;

    struct Utc<'a>(&'a Cell<usize>);
    impl Clock for Utc<'_> {
        fn date(&self, _: Time) -> Option<[u8; 29]> {
            self.0.set(self.0.get() + 1);
            fictionet_engine_http1::http_date(784111777)
        }
    }
    type Server<'a> = Http1<Buf, Parts, 2048, 512, 4, 12, 6, common::Knowledge, Utc<'a>>;
    let long = format!("https://example.test/{}", "a".repeat(680));
    let date = b"Sun, 06 Nov 1994 08:49:37 GMT";
    for (requested, supplied) in [(false, false), (true, false), (true, true)] {
        let calls = Cell::new(0);
        let mut config = common::config();
        config.decoder.limits.max_header = 1024;
        config.decoder.limits.max_field_line = 960;
        let mut server = Server::new(
            Time::from_micros(1),
            config,
            true,
            common::Knowledge,
            Utc(&calls),
        )
        .unwrap();
        let extra = if requested {
            "Connection: close\r\n"
        } else {
            ""
        };
        let request = format!("GET / HTTP/1.1\r\nHost: example.test\r\n{extra}\r\n");
        let data = StreamEvent::Data {
            span: Octets::new(Buf(Rc::from(request.as_bytes()))),
        };
        assert!(server.take_below(Time::from_micros(1), data).is_ok());
        while server.give_above().is_some() {}
        let _ = server.step(Time::from_micros(1));
        while server.give_above().is_some() {}
        let mut lines: Vec<(&[u8], &[u8])> = vec![
            (b"Location", long.as_bytes()),
            (b"Date", date),
            (b"Content-Length", b"0"),
        ];
        if supplied {
            lines.push((b"Connection", b"close"));
        }
        let (head, spans) = Parts::new(&[b"Found"], &lines);
        let kind = BodyKind::Length(0);
        let before = calls.get();
        let length = server
            .response_length(&head, Version::HTTP_11, 302, spans[0], kind, true)
            .unwrap();
        assert_eq!(calls.get(), before);
        let expected = format!(
            "HTTP/1.1 302 Found\r\nLocation: {long}\r\nDate: Sun, 06 Nov 1994 08:49:37 GMT\r\nContent-Length: 0\r\n{extra}\r\n"
        );
        assert_eq!(length, expected.len());
        assert!(length > 512);
        let command = Command::Response {
            head,
            context: ResponseContext {
                get_length: Some(0),
                upgrade_acceptable: Span { start: 0, end: 0 },
                client_needs_downgrade: false,
            },
            version: Version::HTTP_11,
            status: 302,
            reason: spans[0],
            room: Buf(Rc::from(vec![0; length])),
            kind,
            drain: true,
        };
        assert!(server.take_above(Time::from_micros(2), command).is_ok());
        assert_eq!(calls.get(), before + 1);
        assert!(
            matches!(server.give_below(), Some(StreamCommand::Write { span }) if span.bytes() == expected.as_bytes())
        );
    }
}

#[test]
fn http_dates_cover_the_calendar_the_encoder_accepts() {
    use fictionet_engine_http1::http_date;
    for (seconds, expected) in [
        (-2_208_988_800, b"Mon, 01 Jan 1900 00:00:00 GMT"),
        (-1, b"Wed, 31 Dec 1969 23:59:59 GMT"),
        (0, b"Thu, 01 Jan 1970 00:00:00 GMT"),
        (784_111_777, b"Sun, 06 Nov 1994 08:49:37 GMT"),
        (951_782_400, b"Tue, 29 Feb 2000 00:00:00 GMT"),
        (4_107_542_400, b"Mon, 01 Mar 2100 00:00:00 GMT"),
        (253_402_300_799, b"Fri, 31 Dec 9999 23:59:59 GMT"),
    ] {
        assert_eq!(http_date(seconds), Some(*expected));
    }
    for outside in [i64::MIN, -2_208_988_801, 253_402_300_800, i64::MAX] {
        assert_eq!(http_date(outside), None);
    }
    for day in 0..146_097 {
        let date = http_date(day * 86400).unwrap();
        assert!(fictionet_proto_http1::http1::imf_fixdate(&date));
    }
}
