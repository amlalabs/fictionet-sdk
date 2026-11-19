//! Local HEADERS (`sendHeaders`), each property against the rule of
//! `SendHeaders`, `FrameError` or `admitted` it comes from.

use super::tests::{config, drain, engine};
use super::*;
use std::vec::Vec;

/// A field list as the input takes it.
fn list(fields: &[(&str, &str)]) -> (Vec<u8>, Vec<FieldLengths>) {
    let mut octets = Vec::new();
    let mut lengths = Vec::new();
    for (name, value) in fields {
        octets.extend_from_slice(name.as_bytes());
        octets.extend_from_slice(value.as_bytes());
        lengths.push(FieldLengths {
            name: name.len() as u32,
            value: value.len() as u32,
        });
    }
    (octets, lengths)
}

fn get(authority: &str) -> (Vec<u8>, Vec<FieldLengths>) {
    list(&[
        (":method", "GET"),
        (":scheme", "https"),
        (":authority", authority),
        (":path", "/"),
    ])
}

fn send(
    engine: &mut Http2<()>,
    stream: u32,
    end_stream: bool,
    fields: &(Vec<u8>, Vec<FieldLengths>),
) -> bool {
    engine.step(Input::SendHeaders {
        stream,
        end_stream,
        octets: &fields.0,
        lengths: &fields.1,
    })
}

/// The field list the queued HEADERS carry, read back from the wire's
/// field storage.
fn carried(
    engine: &Http2<()>,
    first: usize,
    count: usize,
    skip: usize,
) -> (Vec<u8>, Vec<FieldLengths>) {
    let mut lengths = Vec::new();
    let mut total = 0;
    for at in first..first + count {
        let field = engine.wire_field(at).expect("a carried field");
        total += (field.name + field.value) as usize;
        lengths.push(field);
    }
    let mut octets = Vec::new();
    while octets.len() < total {
        let run = engine.wire_octets(skip + octets.len());
        assert!(!run.is_empty());
        let take = run.len().min(total - octets.len());
        octets.extend_from_slice(&run[..take]);
    }
    (octets, lengths)
}

fn same(a: &(Vec<u8>, Vec<FieldLengths>), b: &(Vec<u8>, Vec<FieldLengths>)) -> bool {
    a.0 == b.0
        && a.1.len() == b.1.len()
        && a.1
            .iter()
            .zip(&b.1)
            .all(|(x, y)| x.name == y.name && x.value == y.value)
}

/// What a refused call must leave as it was.
fn snapshot(engine: &Http2<()>) -> (usize, u64, usize, u32, u32) {
    (
        engine.output_work(),
        engine.queued_bytes,
        engine.stored(),
        engine.local_high,
        engine.remote_high,
    )
}

/// RFC 9113 sections 5.1 and 8.1: a client's request opens its stream;
/// the HEADERS carries the field list as given, charged as `fieldBytes`,
/// and the application hears `Opened`.
#[test]
fn a_request_opens_its_stream() {
    let mut engine = engine(Role::Client);
    let request = get("example.com");
    let before = engine.queued_bytes;
    assert!(send(&mut engine, 1, true, &request));
    let field_bytes: u64 = request
        .1
        .iter()
        .map(|f| (f.name + f.value + 32) as u64)
        .sum();
    assert_eq!(engine.queued_bytes, before + field_bytes);
    assert!(matches!(engine.event(), Some(Event::Opened(1))));
    let stream = engine.stream(1);
    assert!(matches!(stream.state, State::HalfClosedLocal));
    assert!(matches!(stream.send_phase, streams::Phase::Ended));
    assert!(stream.requested);
    assert_eq!(engine.marks().0, 1);
    assert_eq!(engine.stored(), 1);
    assert!(same(&carried(&engine, 0, request.1.len(), 0), &request));
    let sent = drain(&mut engine);
    assert!(matches!(
        sent[1],
        Transmission::Headers {
            stream: 1,
            end: true,
            ..
        }
    ));
    // Taken by the transport, the fields leave the storage.
    assert_eq!(engine.wire_octets(0).len(), 0);
    assert!(engine.wire_field(0).is_none());
    assert_eq!(engine.queued_bytes, 0);
}

/// Two requests queue their lists in order; draining the first leaves the
/// second's.
#[test]
fn queued_lists_stay_in_order() {
    let mut engine = engine(Role::Client);
    let _ = drain(&mut engine);
    let first = get("a.example");
    let second = get("bb.example");
    assert!(send(&mut engine, 1, false, &first));
    assert!(send(&mut engine, 3, false, &second));
    assert!(same(&carried(&engine, 0, 4, 0), &first));
    assert!(same(&carried(&engine, 4, 4, first.0.len()), &second));
    assert!(engine.step(Input::DrainWire));
    assert!(same(&carried(&engine, 0, 4, 0), &second));
    assert!(matches!(engine.stream(3).state, State::Opened));
    assert_eq!(engine.marks().0, 3);
}

/// RFC 9113 section 8.1.1: a declared content-length is kept for the
/// DATA that follows; a request that ends here declares none, or zero.
#[test]
fn a_declared_length_is_kept() {
    let mut engine = engine(Role::Client);
    let mut fields = std::vec![
        (":method", "POST"),
        (":scheme", "https"),
        (":authority", "example.com"),
        (":path", "/"),
        ("content-length", "5"),
    ];
    let post = list(&fields);
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 1, true, &post));
    assert_eq!(snapshot(&engine), before);
    assert!(send(&mut engine, 1, false, &post));
    assert!(matches!(
        engine.stream(1).send_declared,
        fields::Declared::Exactly(5)
    ));
    // 2^64: refused with END_STREAM (not zero); without, kept as `Beyond`
    // (the spec's `capLength`), and trailers cannot end the message, since
    // no content was sent.
    fields[4] = ("content-length", "18446744073709551616");
    let huge = list(&fields);
    assert!(!send(&mut engine, 3, true, &huge));
    assert!(send(&mut engine, 3, false, &huge));
    assert!(matches!(
        engine.stream(3).send_declared,
        fields::Declared::Beyond
    ));
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 3, true, &list(&[("x-checksum", "1")])));
    assert_eq!(snapshot(&engine), before);
    fields[4] = ("content-length", "0");
    assert!(send(&mut engine, 5, true, &list(&fields)));
}

/// Calls the spec sends no frame for change nothing (`localReady`).
#[test]
fn refused_calls_change_nothing() {
    let mut engine = engine(Role::Client);
    let request = get("example.com");
    let before = snapshot(&engine);
    // A client opens odd streams only, above its high-water mark (5.1.1).
    assert!(!send(&mut engine, 2, true, &request));
    assert!(!send(&mut engine, 0, true, &request));
    assert!(!send(&mut engine, MAX_WINDOW + 2, true, &request));
    // Malformed: no :path (8.3.1); Host disagreeing with :authority.
    let no_path = list(&[
        (":method", "GET"),
        (":scheme", "https"),
        (":authority", "a"),
    ]);
    assert!(!send(&mut engine, 1, true, &no_path));
    let mut other_host = get("a.example");
    let (mut octets, mut lengths) = (other_host.0.clone(), other_host.1.clone());
    octets.extend_from_slice(b"hostb.example");
    lengths.push(FieldLengths { name: 4, value: 9 });
    other_host = (octets, lengths);
    assert!(!send(&mut engine, 1, true, &other_host));
    assert_eq!(snapshot(&engine), before);
    assert!(send(&mut engine, 3, true, &request));
    // Stream 1 is now below the mark: skipped, so closed (5.1.1).
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 1, true, &request));
    assert!(!send(&mut engine, 3, true, &request));
    assert_eq!(snapshot(&engine), before);
}

/// A server sends no request, and has no stream to answer on yet.
#[test]
fn a_server_sends_no_request() {
    let mut engine = engine(Role::Server);
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 2, false, &get("example.com")));
    assert!(!send(&mut engine, 1, false, &list(&[(":status", "200")])));
    assert!(!send(&mut engine, 1, false, &list(&[(":status", "103")])));
    assert_eq!(snapshot(&engine), before);
}

/// RFC 9113 sections 6.5.2 and 10.5: a list larger than the output budget,
/// or a call whose effects do not fit, is refused.
#[test]
fn calls_wait_for_room() {
    let mut small = config(Role::Client);
    small.queued_output_byte_limit = 200;
    let Some(mut engine) = Http2::new(small) else {
        panic!("valid")
    };
    let long = get(&"a".repeat(100));
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 1, true, &long));
    assert_eq!(snapshot(&engine), before);
    let mut few = config(Role::Client);
    few.queued_output_limit = 2;
    let Some(mut engine) = Http2::new(few) else {
        panic!("valid")
    };
    // SETTINGS, HEADERS and `Opened` are three descriptors.
    assert!(!send(&mut engine, 1, true, &get("example.com")));
    assert!(engine.step(Input::DrainWire));
    assert!(send(&mut engine, 1, true, &get("example.com")));
}

/// RFC 9113 sections 5.1.2 and 6.5.2: no stream opens at the peer's
/// concurrency limit.
#[test]
fn the_peers_limit_holds() {
    let mut engine = engine(Role::Client);
    engine.peer.max_concurrent_streams = Some(1);
    assert!(send(&mut engine, 1, false, &get("example.com")));
    let before = snapshot(&engine);
    assert!(!send(&mut engine, 3, false, &get("example.com")));
    assert_eq!(snapshot(&engine), before);
}

/// RFC 9113 section 6.8: after the peer's GOAWAY no stream opens.
#[test]
fn no_stream_opens_after_goaway() {
    let mut engine = engine(Role::Client);
    engine.goaway_received = Some(0);
    assert!(!send(&mut engine, 1, true, &get("example.com")));
}

/// A connection error drops the unsent HEADERS and their fields; the
/// preface SETTINGS, not yet started, stays (`enqueue`).
#[test]
fn failure_drops_queued_fields() {
    let mut engine = engine(Role::Client);
    assert!(send(&mut engine, 1, true, &get("example.com")));
    assert!(engine.step(Input::DecoderError(ErrorCode::ProtocolError)));
    assert!(engine.wire_field(0).is_none());
    assert_eq!(engine.wire_octets(0).len(), 0);
    let sent = drain(&mut engine);
    assert!(matches!(sent[0], Transmission::Settings(_)));
    assert!(
        sent.iter()
            .all(|t| !matches!(t, Transmission::Headers { .. }))
    );
    assert!(!send(&mut engine, 3, true, &get("example.com")));
}

/// Trailers end a message that has sent all it declared (8.1, 8.1.1).
#[test]
fn trailers_end_the_message() {
    let mut engine = engine(Role::Client);
    assert!(send(&mut engine, 1, false, &get("example.com")));
    let trailers = list(&[("x-checksum", "1")]);
    assert!(!send(&mut engine, 1, false, &trailers));
    assert!(send(&mut engine, 1, true, &trailers));
    assert!(matches!(engine.stream(1).state, State::HalfClosedLocal));
    assert!(!send(&mut engine, 1, true, &trailers));
}

/// `ReceiveRoom`: room under our limit in effect, or under any limit of
/// ours not yet acknowledged, whether it is the first, the last, or none.
#[test]
fn receive_room_reads_each_unacknowledged_limit() {
    let limit = |n| Settings {
        max_concurrent_streams: Some(n),
        ..Settings::initial()
    };
    let mut engine = engine(Role::Server);
    engine.local = limit(2);
    while engine.unacked.pop().is_some() {}
    assert!(engine.receive_room(1));
    assert!(!engine.receive_room(2));
    for n in [5, 1, 1] {
        assert!(engine.unacked.push(limit(n)));
    }
    assert!(engine.receive_room(4));
    assert!(!engine.receive_room(5));
    while engine.unacked.pop().is_some() {}
    for n in [1, 1, 5] {
        assert!(engine.unacked.push(limit(n)));
    }
    assert!(engine.receive_room(4));
    assert!(!engine.receive_room(5));
    engine.local = Settings::initial();
    assert!(engine.receive_room(5));
}
