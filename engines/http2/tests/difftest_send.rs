//! Differential test: the request heads the h2 crate's client tests send
//! or refuse (`tests/h2-tests/tests/client_request.rs`, `server.rs`,
//! `trailers.rs`), and the h2spec "http2" 8.1 and 8.2 cases turned around
//! to the sending side, run on our engine's local HEADERS input.
//!
//! RFC 9113 puts every rule here on the endpoint that generates the
//! message: "An endpoint MUST NOT generate an HTTP/2 message containing
//! connection-specific header fields" (section 8.2.2), "a field name MUST
//! NOT contain characters in the ranges ... uppercase" (section 8.2.1),
//! "All pseudo-header fields MUST appear in a field block before all
//! regular field lines" (section 8.3), and so on. So a field list the RFC
//! makes malformed must be refused by `Input::SendHeaders` and change
//! nothing, and a list the RFC allows must be queued as a HEADERS frame on
//! its stream, opening it.
//!
//! What is checked is only that: the call's answer, the HEADERS frame's
//! stream and END_STREAM flag, the `Opened` notice, and the stream state
//! RFC 9113 section 5.1 fixes. The field octets are the caller's and are
//! not re-checked here.

use fictionet_engine_http2::{
    Config, Event, FieldLengths, Http2, Input, Role, Settings, State, Transmission,
};

fn config(role: Role) -> Config<()> {
    Config {
        role,
        ours: Settings::initial(),
        authorities: Vec::new(),
        rtt_milliseconds: 100,
        settings_processing_milliseconds: 5000,
        reserved_stream_limit: 100,
        queued_output_limit: 64,
        outstanding_settings_limit: 4,
        field_block_limit: 1 << 16,
        stored_stream_limit: 64,
        receive_buffer_limit: 1 << 20,
        queued_output_byte_limit: 1 << 20,
    }
}

/// A client whose preface SETTINGS has gone out, with nothing queued.
fn client() -> Http2<()> {
    let Some(mut engine) = Http2::new(config(Role::Client)) else {
        panic!("a valid configuration starts")
    };
    assert!(matches!(
        engine.transmission(),
        Some(Transmission::Settings(_))
    ));
    assert!(engine.step(Input::DrainWire));
    assert!(engine.transmission().is_none());
    engine
}

/// A field list as the input takes it.
struct List {
    octets: Vec<u8>,
    lengths: Vec<FieldLengths>,
}

fn list(fields: &[(&[u8], &[u8])]) -> List {
    let mut octets = Vec::new();
    let mut lengths = Vec::new();
    for (name, value) in fields {
        octets.extend_from_slice(name);
        octets.extend_from_slice(value);
        lengths.push(FieldLengths {
            name: name.len() as u32,
            value: value.len() as u32,
        });
    }
    List { octets, lengths }
}

/// The request h2's tests build from `https://example.com/`, with `extra`
/// regular fields after the pseudo-header fields.
fn get_with(extra: &[(&[u8], &[u8])]) -> List {
    let mut fields: Vec<(&[u8], &[u8])> = vec![
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
    ];
    fields.extend_from_slice(extra);
    list(&fields)
}

fn send(engine: &mut Http2<()>, stream: u32, end_stream: bool, fields: &List) -> bool {
    engine.step(Input::SendHeaders {
        stream,
        end_stream,
        octets: &fields.octets,
        lengths: &fields.lengths,
    })
}

/// What a refused call must leave as it was: the head of the wire, the
/// next notice, the stored records and the high-water marks.
fn snapshot(engine: &Http2<()>) -> (Option<(u32, bool)>, bool, usize, u32, u32) {
    let head = match engine.transmission() {
        Some(Transmission::Headers { stream, end, .. }) => Some((*stream, *end)),
        Some(_) => Some((0, false)),
        None => None,
    };
    let marks = engine.marks();
    (
        head,
        engine.event().is_some(),
        engine.stored(),
        marks.0,
        marks.1,
    )
}

/// The call must be accepted: HEADERS on `stream` with END_STREAM as
/// given is queued, the application hears `Opened`, and the stream is in
/// the state RFC 9113 section 5.1 gives a sent HEADERS.
fn accepted(engine: &mut Http2<()>, stream: u32, end_stream: bool, fields: &List) {
    assert!(
        send(engine, stream, end_stream, fields),
        "refused a request the RFC allows"
    );
    match engine.transmission() {
        Some(Transmission::Headers {
            stream: sent, end, ..
        }) => {
            assert_eq!(*sent, stream);
            assert_eq!(*end, end_stream);
        }
        _ => panic!("no HEADERS queued"),
    }
    assert!(matches!(engine.event(), Some(Event::Opened(id)) if id == stream));
    let state = engine.stream(stream).state;
    if end_stream {
        assert!(matches!(state, State::HalfClosedLocal));
    } else {
        assert!(matches!(state, State::Opened));
    }
    assert_eq!(engine.marks().0, stream);
    assert!(engine.step(Input::DrainWire));
    assert!(engine.step(Input::DrainEvent));
}

/// The call must be refused and change nothing.
fn refused(engine: &mut Http2<()>, stream: u32, end_stream: bool, fields: &List, why: &str) {
    let before = snapshot(engine);
    assert!(
        !send(engine, stream, end_stream, fields),
        "sent a malformed request: {why}"
    );
    assert_eq!(
        snapshot(engine),
        before,
        "a refused call changed the engine: {why}"
    );
}

// ===== RFC 9113 section 8.3.1: request pseudo-header fields =====

// h2 client_request.rs serve_request and every handshake: the plain GET.
#[test]
fn a_full_request_is_sent() {
    let mut engine = client();
    accepted(&mut engine, 1, true, &get_with(&[]));
}

// h2 request_options_with_star: "*" is the :path of a server-wide OPTIONS
// (section 8.3.1: "an OPTIONS request that does not include a path
// component ... MUST include the value '*'").
#[test]
fn options_star_is_sent() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"OPTIONS"),
        (b":scheme", b"http"),
        (b":authority", b"example.com"),
        (b":path", b"*"),
    ]);
    accepted(&mut engine, 1, true, &fields);
}

// "*" is only for OPTIONS: for http and https, ":path" is "origin-form"
// otherwise (section 8.3.1).
#[test]
fn star_is_refused_for_other_methods() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"*"),
    ]);
    refused(&mut engine, 1, true, &fields, "GET *");
}

// h2 request_without_path: h2 fills in "/"; a list with an empty :path is
// what our caller would give, and "This pseudo-header field MUST NOT be
// empty for 'http' or 'https' URIs" (section 8.3.1).
#[test]
fn an_empty_path_is_refused() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b""),
    ]);
    refused(&mut engine, 1, true, &fields, "empty :path");
}

// Section 8.3.1: "All HTTP/2 requests MUST include exactly one valid value
// for the ':method', ':scheme', and ':path' pseudo-header fields, unless
// they are CONNECT requests."
#[test]
fn each_required_pseudo_header_is_required() {
    let all: [(&[u8], &[u8]); 4] = [
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
    ];
    for missing in [b":method".as_slice(), b":scheme", b":path"] {
        let mut engine = client();
        let fields: Vec<(&[u8], &[u8])> = all
            .iter()
            .copied()
            .filter(|(name, _)| *name != missing)
            .collect();
        refused(
            &mut engine,
            1,
            true,
            &list(&fields),
            core::str::from_utf8(missing).unwrap_or("?"),
        );
    }
}

// h2 http_2_request_without_scheme_or_authority: only :path is a user
// error. Section 8.3.1: "If the ':scheme' pseudo-header field identifies a
// scheme that has a mandatory authority component (including 'http' and
// 'https'), the request MUST contain either an ':authority' pseudo-header
// field or a 'Host' header field."
//
// h2's own http_11_request_without_scheme_or_authority sends
// `:method GET`, `:scheme http`, `:path /` with neither: that request is
// malformed under this rule (a reference finding in the lane's file).
#[test]
#[ignore = "difftest finding H2-2, see http2-findings.md"]
fn an_http_request_without_authority_or_host_is_refused() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"http"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, true, &fields, "http without authority");
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, true, &fields, "https without authority");
}

// h2 http_2_request_without_scheme_or_authority, as h2 builds it: only
// :method and :path.
#[test]
fn a_request_of_method_and_path_only_is_refused() {
    let mut engine = client();
    let fields = list(&[(b":method", b"GET"), (b":path", b"/")]);
    refused(&mut engine, 1, true, &fields, "only :method and :path");
}

// Section 8.3.1: duplicates. "exactly one valid value".
#[test]
fn a_repeated_pseudo_header_is_refused() {
    let mut engine = client();
    let fields = get_with(&[]);
    let mut doubled = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
        (b":path", b"/again"),
    ]);
    refused(&mut engine, 1, true, &doubled, "two :path");
    doubled = list(&[
        (b":method", b"GET"),
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, true, &doubled, "two :method");
    accepted(&mut engine, 1, true, &fields);
}

// Section 8.3: "Pseudo-header fields defined for responses MUST NOT appear
// in requests" (h2 server_error_on_status_in_request, from the sending
// side), and "Endpoints MUST NOT generate pseudo-header fields other than
// those defined in this document".
#[test]
fn response_and_unknown_pseudo_headers_are_refused() {
    let mut engine = client();
    let status = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
        (b":status", b"200"),
    ]);
    refused(&mut engine, 1, true, &status, ":status in a request");
    let unknown = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
        (b":foo", b"bar"),
    ]);
    refused(&mut engine, 1, true, &unknown, "undefined pseudo-header");
}

// Section 8.3: "All pseudo-header fields MUST appear in a field block
// before all regular field lines" (h2spec http2/8.1.2.1/3, turned around).
#[test]
fn a_pseudo_header_after_a_regular_field_is_refused() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b"accept", b"*/*"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, true, &fields, "pseudo after regular");
}

// Section 8.3.1: "Clients MUST NOT generate a request with a Host header
// field that differs from the ':authority' pseudo-header field." The same
// value is allowed.
#[test]
fn host_must_match_authority() {
    let mut engine = client();
    refused(
        &mut engine,
        1,
        true,
        &get_with(&[(b"host", b"other.example")]),
        "host differs from :authority",
    );
    accepted(
        &mut engine,
        1,
        true,
        &get_with(&[(b"host", b"example.com")]),
    );
}

// Section 8.3.1: ":authority MUST NOT include the deprecated userinfo
// subcomponent for 'http' or 'https' schemed URIs."
#[test]
fn userinfo_in_authority_is_refused() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"GET"),
        (b":scheme", b"https"),
        (b":authority", b"user@example.com"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, true, &fields, "userinfo");
}

// ===== RFC 9113 section 8.5: CONNECT =====

// h2 http_2_connect_request_omit_scheme_and_path_fields: ":method" CONNECT
// and ":authority" only ("The ':scheme' and ':path' pseudo-header fields
// MUST be omitted").
#[test]
fn connect_sends_method_and_authority_only() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"CONNECT"),
        (b":authority", b"tunnel.example.com:8443"),
    ]);
    accepted(&mut engine, 1, false, &fields);
}

#[test]
fn connect_with_scheme_or_path_or_without_authority_is_refused() {
    let mut engine = client();
    let with_scheme = list(&[
        (b":method", b"CONNECT"),
        (b":scheme", b"https"),
        (b":authority", b"tunnel.example.com:8443"),
    ]);
    refused(&mut engine, 1, false, &with_scheme, "CONNECT with :scheme");
    let with_path = list(&[
        (b":method", b"CONNECT"),
        (b":authority", b"tunnel.example.com:8443"),
        (b":path", b"/"),
    ]);
    refused(&mut engine, 1, false, &with_path, "CONNECT with :path");
    let without_authority = list(&[(b":method", b"CONNECT")]);
    refused(
        &mut engine,
        1,
        false,
        &without_authority,
        "CONNECT without :authority",
    );
}

// h2 extended_connect_protocol_disabled_by_default: RFC 8441 section 4, "A
// client MUST NOT send a ':protocol' pseudo-header field unless the server
// has sent SETTINGS_ENABLE_CONNECT_PROTOCOL"; this client has received no
// SETTINGS at all.
#[test]
fn extended_connect_is_refused_without_the_setting() {
    let mut engine = client();
    let fields = list(&[
        (b":method", b"CONNECT"),
        (b":protocol", b"websocket"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/chat"),
    ]);
    refused(
        &mut engine,
        1,
        false,
        &fields,
        ":protocol without the setting",
    );
}

// ===== RFC 9113 section 8.2: field validity =====

// h2 request_with_connection_headers: each of these is a user error.
// Section 8.2.2: "An endpoint MUST NOT generate an HTTP/2 message containing
// connection-specific header fields ... Connection, Proxy-Connection,
// Keep-Alive, Transfer-Encoding, and Upgrade", and "The only exception to
// this is the TE header field ... it MUST NOT contain any value other than
// 'trailers'".
#[test]
fn connection_specific_fields_are_refused() {
    let cases: [(&[u8], &[u8]); 6] = [
        (b"connection", b"foo"),
        (b"keep-alive", b"5"),
        (b"proxy-connection", b"bar"),
        (b"transfer-encoding", b"chunked"),
        (b"upgrade", b"HTTP/2"),
        (b"te", b"boom"),
    ];
    let mut engine = client();
    for (name, value) in cases {
        refused(
            &mut engine,
            1,
            true,
            &get_with(&[(name, value)]),
            core::str::from_utf8(name).unwrap_or("?"),
        );
    }
    accepted(&mut engine, 1, true, &get_with(&[(b"te", b"trailers")]));
}

// Section 8.2.1: "A field name MUST NOT contain characters in the ranges
// 0x00-0x20, 0x41-0x5a, or 0x7f-0xff (all ranges inclusive)", "With the
// exception of pseudo-header fields ... field names MUST NOT include a
// colon", "A field value MUST NOT contain the zero value (ASCII NUL), line
// feed (ASCII LF), or carriage return (ASCII CR) at any position", "A field
// value MUST NOT start or end with an ASCII whitespace character". h2spec
// http2/8.1.2/1 checks the uppercase case on receipt.
#[test]
fn invalid_names_and_values_are_refused() {
    let names: [&[u8]; 7] = [
        b"Accept",
        b"x-UPPER",
        b"with space",
        b"tab\tname",
        b"del\x7f",
        b"high\xc3\xa9",
        b"co:lon",
    ];
    let mut engine = client();
    for name in names {
        refused(
            &mut engine,
            1,
            true,
            &get_with(&[(name, b"v")]),
            "invalid name",
        );
    }
    refused(
        &mut engine,
        1,
        true,
        &get_with(&[(b"", b"v")]),
        "empty name",
    );
    let values: [&[u8]; 6] = [b"a\x00b", b"a\nb", b"a\rb", b" lead", b"trail\t", b"trail "];
    for value in values {
        refused(
            &mut engine,
            1,
            true,
            &get_with(&[(b"x-v", value)]),
            "invalid value",
        );
    }
    // Whitespace inside a value, and an empty value, are allowed.
    accepted(
        &mut engine,
        1,
        true,
        &get_with(&[(b"x-v", b"a b\tc"), (b"x-empty", b"")]),
    );
}

// ===== RFC 9113 section 8.1.1: content-length =====

// h2 reject_none_zero_content_length_header_with_end_stream (from the
// sending side): a message that ends with its HEADERS has no content, so a
// content-length other than 0 does not equal the content sent ("A request
// or response is also malformed if the value of a content-length header
// field does not equal the sum of the DATA frame payload lengths").
#[test]
fn a_content_length_must_match_an_ended_message() {
    let mut engine = client();
    refused(
        &mut engine,
        1,
        true,
        &get_with(&[(b"content-length", b"100")]),
        "content-length 100 with END_STREAM",
    );
    accepted(
        &mut engine,
        1,
        true,
        &get_with(&[(b"content-length", b"0")]),
    );
    // A message that goes on may declare content to come.
    let post = list(&[
        (b":method", b"POST"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/upload"),
        (b"content-length", b"100"),
    ]);
    accepted(&mut engine, 3, false, &post);
}

// RFC 9110 section 8.6: "Content-Length = 1*DIGIT". A value that is not a
// number cannot be sent.
#[test]
fn a_content_length_that_is_not_a_number_is_refused() {
    let mut engine = client();
    for value in [b"-1".as_slice(), b"ten", b"", b"1 0", b"0x10"] {
        refused(
            &mut engine,
            1,
            false,
            &get_with(&[(b"content-length", value)]),
            "content-length not a number",
        );
    }
}

// ===== RFC 9113 section 8.1: trailers =====

// h2 trailers.rs send_trailers_immediately: a request that goes on, then a
// trailer section that ends it. Section 8.1: trailers carry no
// pseudo-header fields ("Pseudo-header fields MUST NOT appear in a trailer
// section"), and the HEADERS that carries them ends the stream.
#[test]
fn trailers_end_the_request_and_carry_no_pseudo_headers() {
    let mut engine = client();
    let post = list(&[
        (b":method", b"POST"),
        (b":scheme", b"https"),
        (b":authority", b"example.com"),
        (b":path", b"/"),
    ]);
    accepted(&mut engine, 1, false, &post);
    let pseudo = list(&[(b":path", b"/"), (b"grpc-status", b"0")]);
    refused(&mut engine, 1, true, &pseudo, "pseudo-header in trailers");
    let trailers = list(&[(b"grpc-status", b"0")]);
    refused(
        &mut engine,
        1,
        false,
        &trailers,
        "trailers without END_STREAM",
    );
    assert!(send(&mut engine, 1, true, &trailers));
    match engine.transmission() {
        Some(Transmission::Headers { stream, end, .. }) => {
            assert_eq!(*stream, 1);
            assert!(*end);
        }
        _ => panic!("no trailers queued"),
    }
    assert!(matches!(engine.stream(1).state, State::HalfClosedLocal));
    // Nothing more may be sent on the stream (section 5.1, half-closed
    // (local)).
    assert!(engine.step(Input::DrainWire));
    refused(&mut engine, 1, true, &trailers, "HEADERS after the end");
}

// ===== RFC 9113 section 5.1.1: stream identifiers =====

// h2 client_request.rs: a client's streams are 1, 3, 5, ... ("Streams
// initiated by a client MUST use odd-numbered stream identifiers"; "The
// identifier of a newly established stream MUST be numerically greater
// than all streams that the initiating endpoint has opened").
#[test]
fn client_stream_identifiers_are_odd_and_increasing() {
    let mut engine = client();
    let request = get_with(&[]);
    refused(&mut engine, 0, true, &request, "stream 0");
    refused(&mut engine, 2, true, &request, "even stream");
    accepted(&mut engine, 1, true, &request);
    accepted(&mut engine, 5, true, &request);
    // Skipping 3 closed it (section 5.1.1: "all streams in the 'idle'
    // state that might have been opened ... with a lower-valued stream
    // identifier" are closed).
    refused(&mut engine, 3, true, &request, "stream below the last");
    assert!(matches!(engine.stream(3).state, State::Closed));
    refused(&mut engine, 5, true, &request, "stream already half-closed");
    accepted(&mut engine, 7, true, &request);
}

// h2 request_stream_id_overflows: the largest identifier is 2^31 - 1
// (section 5.1.1: "Stream identifiers cannot be reused").
#[test]
fn identifiers_stop_at_two_to_the_thirty_one_less_one() {
    let mut engine = client();
    let request = get_with(&[]);
    accepted(&mut engine, 0x7fff_fffd, true, &request);
    accepted(&mut engine, 0x7fff_ffff, true, &request);
    refused(
        &mut engine,
        0x8000_0001,
        true,
        &request,
        "identifier past 2^31 - 1",
    );
    refused(&mut engine, u32::MAX, true, &request, "identifier 2^32 - 1");
}

// A server cannot open a stream with HEADERS (section 8.4: a server opens
// streams only by PUSH_PROMISE), and sends no request.
#[test]
fn a_server_opens_no_stream_with_headers() {
    let Some(mut engine) = Http2::new(config(Role::Server)) else {
        panic!("a valid configuration starts")
    };
    assert!(engine.step(Input::DrainWire));
    let response = list(&[(b":status", b"200")]);
    refused(
        &mut engine,
        2,
        true,
        &response,
        "server HEADERS on an idle stream",
    );
    refused(&mut engine, 2, true, &get_with(&[]), "server request");
}
