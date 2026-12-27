//! Parsed-event scenarios derived independently from pinned upstream tests.
//! h3spec v0.1.15, quiche 0.24.6, and h3 h3-v0.0.8 remain outside this tree.
//! Byte parsing and unavailable message inputs are explicitly left incomplete.

use fictionet_engine_http3::{
    Capacity, CloseCause, Config, Critical, DecoderInstruction, Direction, EncoderInstruction,
    Error, Event, Http3, Lower, OpenRequest, PeerFrame, PeerSettings, Refusal, Role, SettingsFrame,
    Setup, Upper,
};
use fictionet_proto_qpack::qpack::Prefix;

type Engine = Http3<160, 64, 128>;

const DEFAULTS: PeerSettings = PeerSettings {
    fields: None,
    table: 0,
    blocked: 0,
};

fn config(role: Role) -> Config {
    Config {
        role,
        decoder_required: true,
        settings_count: 3,
        field_max: 100,
        capacity: Capacity {
            lower: 40,
            upper: 128,
            outstanding: 0,
            mandatory: 24,
            lower_items: 40,
            upper_items: 128,
        },
        max_bidirectional: 100,
        bidirectional_credit: 100,
        max_unidirectional: 8,
        unidirectional_credit: 1024,
        push_wait: 1000,
        idle_timeout: 30_000,
        maximum_remembered_pushes: 16,
        maximum_unknown_bytes: 100_000,
        maximum_local_streams: 32,
        idempotent_empty: false,
        table_capacity_bytes: 4096,
        blocked_streams_max: 1,
    }
}

fn configured(config: Config) -> Engine {
    Engine::new(
        config,
        Setup {
            early_attempted: false,
            early_accepted: false,
            remembered: DEFAULTS,
        },
    )
    .expect("valid scenario configuration")
}

fn engine(role: Role) -> Engine {
    configured(config(role))
}

fn take(engine: &mut Engine, event: Event) {
    assert_eq!(engine.handle(event), Ok(()), "event {event:?}");
}

fn commands(engine: &mut Engine) -> Vec<Lower> {
    std::iter::from_fn(|| engine.pop_lower()).collect()
}

fn notices(engine: &mut Engine) -> Vec<Upper> {
    std::iter::from_fn(|| engine.pop_upper()).collect()
}

fn open_request(engine: &mut Engine) -> OpenRequest {
    commands(engine)
        .into_iter()
        .find_map(|command| match command {
            Lower::RequestOpen(request) => Some(request),
            _ => None,
        })
        .expect("provider receives a stream allocation")
}

fn started(role: Role) -> Engine {
    started_with(config(role))
}

fn started_with(config: Config) -> Engine {
    let role = config.role;
    let mut engine = configured(config);
    take(&mut engine, Event::SendOpportunity);
    let request = open_request(&mut engine);
    let stream = match role {
        Role::Client => 2,
        Role::Server => 3,
    };
    take(&mut engine, Event::Opened { request, stream });
    // The startup SETTINGS must follow the control stream type.
    let output = commands(&mut engine);
    let prefix = output.iter().position(|command| {
        matches!(command, Lower::Prefix { stream: id, critical: Critical::Control } if *id == stream)
    });
    let settings = output
        .iter()
        .position(|command| matches!(command, Lower::Settings { stream: id } if *id == stream));
    assert!(matches!((prefix, settings), (Some(p), Some(s)) if p < s));
    assert!(!engine.is_closed());
    engine
}

fn peer_uni(engine: &mut Engine, stream: u64, kind: u64) {
    take(engine, Event::PeerOpen(stream));
    take(
        engine,
        Event::Prefix {
            stream,
            kind,
            stop_unknown: false,
        },
    );
}

fn encoder(engine: &mut Engine, stream: u64, instruction: EncoderInstruction) {
    take(
        engine,
        Event::Encoder {
            stream,
            instruction,
        },
    );
}

fn frame(engine: &mut Engine, stream: u64, frame: PeerFrame) {
    take(
        engine,
        Event::Frame {
            stream,
            frame,
            reject_duplicates: true,
        },
    );
}

fn settings(engine: &mut Engine, stream: u64) {
    frame(
        engine,
        stream,
        PeerFrame::Settings(SettingsFrame {
            values: DEFAULTS,
            reserved: false,
            distinct: true,
        }),
    );
}

fn controlled(role: Role) -> (Engine, u64) {
    let mut engine = started(role);
    let control = match role {
        Role::Server => 2,
        Role::Client => 3,
    };
    peer_uni(&mut engine, control, 0);
    settings(&mut engine, control);
    assert!(!engine.is_closed());
    (engine, control)
}

fn request(engine: &mut Engine, stream: u64) {
    take(engine, Event::PeerOpen(stream));
}

fn required(engine: &mut Engine, stream: u64, encoded: u64) {
    take(
        engine,
        Event::SectionRequired {
            stream,
            push: None,
            encoded,
        },
    );
}

fn prefix(engine: &mut Engine, stream: u64, encoded: u64, sign: bool, delta_base: u64) {
    take(
        engine,
        Event::SectionPrefix {
            stream,
            push: None,
            prefix: Prefix {
                insert_count: encoded,
                sign,
                delta_base,
            },
        },
    );
}

fn static_section(engine: &mut Engine, stream: u64) {
    required(engine, stream, 0);
    prefix(engine, stream, 0, false, 0);
    assert!(!engine.is_closed());
}

fn closed(engine: &mut Engine, expected: Error) {
    assert!(engine.is_closed());
    assert!(
        commands(engine).iter().any(
            |command| matches!(command, Lower::Close(error) if error.code() == expected.code())
        )
    );
    assert!(notices(engine).iter().any(|notice| {
        matches!(notice, Upper::Closed(CloseCause::Application(code)) if *code == expected.code())
    }));
}

fn duplicate_stream(kind: u64) {
    for role in [Role::Client, Role::Server] {
        let mut engine = engine(role);
        let first = match role {
            Role::Client => 3,
            Role::Server => 2,
        };
        peer_uni(&mut engine, first, kind);
        assert!(!engine.is_closed());
        peer_uni(&mut engine, first + 4, kind);
        closed(&mut engine, Error::StreamCreation);
    }
}

fn critical_end(kind: u64, reset: bool, after_settings: bool) {
    for role in [Role::Client, Role::Server] {
        let mut engine = engine(role);
        let stream = match role {
            Role::Client => 3,
            Role::Server => 2,
        };
        peer_uni(&mut engine, stream, kind);
        if after_settings {
            settings(&mut engine, stream);
            if matches!(role, Role::Server) {
                frame(&mut engine, stream, PeerFrame::MaxPushId(1));
            }
        }
        let end = if reset {
            Event::Reset {
                stream,
                error: Error::NoError,
            }
        } else {
            Event::Finish(stream)
        };
        take(&mut engine, end);
        closed(&mut engine, Error::ClosedCritical);
    }
}

// Source: h3spec HTTP3Error.hs; MUST send H3_MISSING_SETTINGS if the first control frame is not SETTINGS [HTTP/3 6.2.1].
// RFC 9114 section 6.2.1.
#[test]
fn h3spec_start_with_non_settings() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    frame(&mut engine, 2, PeerFrame::MaxPushId(1));
    closed(&mut engine, Error::MissingSettings);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if a HEADERS frame is received on a control stream [HTTP/3 7.2.2].
// RFC 9114 section 7.2.2.
#[test]
fn h3spec_control_headers() {
    let (mut engine, control) = controlled(Role::Server);
    required(&mut engine, control, 0);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if a second SETTINGS frame is received [HTTP/3 7.2.4].
// RFC 9114 section 7.2.4.
#[test]
fn h3spec_double_settings() {
    let (mut engine, control) = controlled(Role::Server);
    settings(&mut engine, control);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_SETTINGS_ERROR if HTTP/2 settings are included [HTTP/3 7.2.4.1].
// RFC 9114 section 7.2.4.1.
#[test]
fn h3spec_illegal_settings() {
    for role in [Role::Client, Role::Server] {
        let mut engine = engine(role);
        let control = if matches!(role, Role::Client) { 3 } else { 2 };
        peer_uni(&mut engine, control, 0);
        frame(
            &mut engine,
            control,
            PeerFrame::Settings(SettingsFrame {
                values: DEFAULTS,
                reserved: true,
                distinct: true,
            }),
        );
        closed(&mut engine, Error::Settings);
    }
}

// Source: h3spec HTTP3Error.hs; MUST NOT stop reading settings at a reserved identifier [HTTP/3 7.2.4.1].
// RFC 9114 section 7.2.4.1.
#[test]
#[ignore = "needs SETTINGS entries: add a byte reader that scans past unknown identifiers"]
fn h3spec_grease_then_http2_setting() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    // The reader must report the prohibited setting after the unknown one.
    frame(
        &mut engine,
        2,
        PeerFrame::Settings(SettingsFrame {
            values: DEFAULTS,
            reserved: true,
            distinct: true,
        }),
    );
    closed(&mut engine, Error::Settings);
}

// Source: h3spec HTTP3Error.hs; treats a repeated setting identifier as an error whatever its value [HTTP/3 7.2.4].
// RFC 9114 section 7.2.4.
#[test]
fn h3spec_duplicate_large_setting() {
    for reject_duplicates in [false, true] {
        let mut engine = engine(Role::Server);
        peer_uni(&mut engine, 2, 0);
        take(
            &mut engine,
            Event::Frame {
                stream: 2,
                frame: PeerFrame::Settings(SettingsFrame {
                    values: PeerSettings {
                        fields: Some(1 << 40),
                        ..DEFAULTS
                    },
                    reserved: false,
                    distinct: false,
                }),
                reject_duplicates,
            },
        );
        if reject_duplicates {
            closed(&mut engine, Error::Settings);
        } else {
            assert!(!engine.is_closed());
        }
    }
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if CANCEL_PUSH is received in a request stream [HTTP/3 7.2.3].
// RFC 9114 section 7.2.3.
#[test]
fn h3spec_request_cancel_push() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(&mut engine, 0, PeerFrame::CancelPush(0));
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if PUSH_PROMISE is received [HTTP/3 7.2.5].
// RFC 9114 section 7.2.5.
#[test]
fn h3spec_request_push_promise() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    take(
        &mut engine,
        Event::SectionRequired {
            stream: 0,
            push: Some(0),
            encoded: 0,
        },
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_ID_ERROR if CANCEL_PUSH names a push ID not allowed [HTTP/3 7.2.3].
// RFC 9114 section 7.2.3.
#[test]
fn h3spec_cancel_push_not_allowed() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::CancelPush(0));
    closed(&mut engine, Error::Id);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_ID_ERROR if MAX_PUSH_ID goes down [HTTP/3 7.2.7].
// RFC 9114 section 7.2.7.
#[test]
fn h3spec_max_push_id_down() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::MaxPushId(5));
    assert!(!engine.is_closed());
    frame(&mut engine, control, PeerFrame::MaxPushId(3));
    closed(&mut engine, Error::Id);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_ID_ERROR if GOAWAY goes up [HTTP/3 5.2].
// RFC 9114 section 5.2.
#[test]
fn h3spec_goaway_up() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::Goaway(0));
    assert!(!engine.is_closed());
    frame(&mut engine, control, PeerFrame::Goaway(4));
    closed(&mut engine, Error::Id);
}

// Source: h3spec HTTP3Error.hs; MUST ignore a frame of unknown type, however long [HTTP/3 7.2.8].
// RFC 9114 sections 7.2.8 and 10.5.
#[test]
fn h3spec_long_unknown_frame() {
    let (mut engine, control) = controlled(Role::Server);
    frame(
        &mut engine,
        control,
        PeerFrame::Unknown {
            kind: 0x21,
            length: 40_000,
        },
    );
    assert!(!engine.is_closed());
    // A following valid frame still has its control semantics.
    frame(&mut engine, control, PeerFrame::MaxPushId(5));
    frame(&mut engine, control, PeerFrame::MaxPushId(3));
    closed(&mut engine, Error::Id);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_CLOSED_CRITICAL_STREAM if a control stream is closed [HTTP/3 6.2.1].
// RFC 9114 section 6.2.1.
#[test]
fn h3spec_close_control_stream() {
    critical_end(0, false, false);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_STREAM_CREATION_ERROR if a second control stream is opened [HTTP/3 6.2.1].
// RFC 9114 section 6.2.1.
#[test]
fn h3spec_second_control_stream() {
    duplicate_stream(0);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_STREAM_CREATION_ERROR if a client opens a push stream [HTTP/3 6.2.2].
// RFC 9114 section 6.2.2.
#[test]
fn h3spec_client_push_stream() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 1);
    closed(&mut engine, Error::StreamCreation);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_STREAM_CREATION_ERROR if a second encoder stream is opened [QPACK 4.2].
// RFC 9204 section 4.2.
#[test]
fn h3spec_second_encoder_stream() {
    duplicate_stream(2);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_STREAM_CREATION_ERROR if a second decoder stream is opened [QPACK 4.2].
// RFC 9204 section 4.2.
#[test]
fn h3spec_second_decoder_stream() {
    duplicate_stream(3);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_CLOSED_CRITICAL_STREAM if an encoder stream is closed [QPACK 4.2].
// RFC 9204 section 4.2.
#[test]
fn h3spec_close_encoder_stream() {
    critical_end(2, false, false);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_CLOSED_CRITICAL_STREAM if a decoder stream is closed [QPACK 4.2].
// RFC 9204 section 4.2.
#[test]
fn h3spec_close_decoder_stream() {
    critical_end(3, false, false);
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_DECODER_STREAM_ERROR if Insert Count Increment is 0 [QPACK 4.4.3].
// RFC 9204 section 4.4.3.
#[test]
fn h3spec_zero_insert_count_increment() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 3);
    take(
        &mut engine,
        Event::Decoder {
            stream: 2,
            instruction: DecoderInstruction::InsertCountIncrement(0),
        },
    );
    closed(&mut engine, Error::DecoderStream);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if DATA is received before HEADERS [HTTP/3 4.1].
// RFC 9114 section 4.1.
#[test]
fn h3spec_request_illegal_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    assert!(!engine.is_closed());
    take(
        &mut engine,
        Event::DataChunk {
            stream: 0,
            length: 4,
        },
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_MESSAGE_ERROR if a pseudo-header is duplicated [HTTP/3 4.3.1].
// RFC 9114 sections 4.3 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_duplicate_pseudo_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Repeat a pseudo header and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST send H3_MESSAGE_ERROR if mandatory pseudo-header fields are absent [HTTP/3 4.3.1].
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_missing_mandatory_pseudo_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Complete the section without mandatory pseudo headers and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST send H3_MESSAGE_ERROR if prohibited pseudo-header fields are present [HTTP/3 4.3].
// RFC 9114 section 4.3.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_prohibited_pseudo_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Include a response pseudo header in a request and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST send H3_MESSAGE_ERROR if pseudo-header fields exist after fields [HTTP/3 4.3].
// RFC 9114 section 4.3.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_pseudo_header_after_regular_field() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Place a pseudo header after a regular field and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST accept TE with trailers [HTTP/3 4.2].
// RFC 9114 section 4.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_te_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Complete a valid request containing TE trailers and allow it.
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_UNEXPECTED if a DATA frame is received on a control stream [HTTP/3 7.2.1].
// RFC 9114 section 7.2.1.
#[test]
fn h3spec_control_data() {
    let (mut engine, control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    take(
        &mut engine,
        Event::DataChunk {
            stream: control,
            length: 4,
        },
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_ERROR if a SETTINGS frame stops mid-parameter [HTTP/3 7.1].
// RFC 9114 section 7.1.
#[test]
#[ignore = "needs partial frame: add frame reader and frame progress"]
fn h3spec_truncated_settings() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    assert!(!engine.is_closed());
    // End a SETTINGS frame inside its parameter and require H3_FRAME_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST send H3_FRAME_ERROR if MAX_PUSH_ID has octets after its push ID [HTTP/3 7.1].
// RFC 9114 section 7.1.
#[test]
#[ignore = "needs raw frame payload: add MAX_PUSH_ID reader"]
fn h3spec_max_push_id_trailing() {
    let (engine, _control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    // Read an extra octet after the push identifier and require H3_FRAME_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_DECOMPRESSION_FAILED if an invalid static table index exists in a field line representation [QPACK 3.1].
// RFC 9204 sections 3.1 and 2.2.3.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3spec_invalid_static_index() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Reference static index beyond the table and require QPACK_DECOMPRESSION_FAILED.
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_DECOMPRESSION_FAILED if a field line references a dynamic table entry that is not there [QPACK 2.2.3].
// RFC 9204 section 2.2.3.
#[test]
#[ignore = "needs field representations: add dynamic field lookup"]
fn h3spec_missing_dynamic_entry() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Reference an absent dynamic entry and require QPACK_DECOMPRESSION_FAILED.
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_DECOMPRESSION_FAILED if a field line is cut short [QPACK 2.2.3].
// RFC 9204 section 2.2.3.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3spec_truncated_field_line() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // End the field section inside a representation and require QPACK_DECOMPRESSION_FAILED.
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_DECOMPRESSION_FAILED if a Huffman string is badly padded [QPACK 4.1.2].
// RFC 9204 section 4.1.2.
#[test]
#[ignore = "needs field strings: add Huffman field decoding"]
fn h3spec_bad_huffman_padding() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Decode the badly padded string and require QPACK_DECOMPRESSION_FAILED.
}

// Source: h3spec HTTP3Error.hs; MUST NOT buffer an over-long frame on a control stream [HTTP/3 7.1].
// RFC 9114 sections 7.1 and 10.5.
#[test]
#[ignore = "needs frame header: add incremental frame size admission"]
fn h3spec_over_long_frame() {
    let (engine, _control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    // Report an excessive declared frame length before buffering its payload.
}

// Source: h3spec HTTP3Error.hs; MUST send QPACK_ENCODER_STREAM_ERROR if a new dynamic table capacity value exceeds the limit [QPACK 4.3.1].
// RFC 9204 section 4.3.1.
#[test]
fn h3spec_large_table_capacity() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    assert!(!engine.is_closed());
    // The advertised maximum is 4096 (`config`).
    encoder(&mut engine, 2, EncoderInstruction::SetCapacity(4097));
    closed(&mut engine, Error::EncoderStream);
}

// Source: h3spec HTTP3Error.hs; MUST send H3_CLOSED_CRITICAL_STREAM if an encoder stream ends inside an instruction [QPACK 4.2].
// RFC 9204 section 4.2.
#[test]
#[ignore = "needs partial encoder instruction: add encoder reader progress"]
fn h3spec_encoder_ends_inside_instruction() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    assert!(!engine.is_closed());
    // Read an incomplete capacity instruction then FIN and require H3_CLOSED_CRITICAL_STREAM.
}

// Source: h3spec HTTP3Error.hs; MUST treat content that does not match content-length as malformed [HTTP/3 4.1.2].
// RFC 9114 section 4.1.2.
#[test]
#[ignore = "needs field lines and DATA: add message completion"]
fn h3spec_content_length_mismatch() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Supply content length five with no content and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request whose trailers carry connection as malformed [HTTP/3 4.2].
// RFC 9114 section 4.2.
#[test]
#[ignore = "needs trailer field lines: add DATA and trailer completion"]
fn h3spec_connection_trailer() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    assert!(!engine.is_closed());
    // Complete initial fields and body then a connection trailer and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with connection as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_connection() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing connection and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with keep-alive as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_keep_alive() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing keep-alive and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with proxy-connection as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_proxy_connection() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing proxy-connection and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with transfer-encoding as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_transfer_encoding() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing transfer-encoding and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with upgrade as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_upgrade() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing upgrade and require H3_MESSAGE_ERROR.
}

// Source: h3spec HTTP3Error.hs; MUST treat a request with te as malformed [HTTP/3 4.2].
// RFC 9114 sections 4.2 and 4.1.2.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn h3spec_connection_specific_te() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete fields containing te and require H3_MESSAGE_ERROR.
}

// Source: quiche quiche/src/h3/mod.rs; max_push_id_from_client_good.
// RFC 9114 section 7.2.7.
#[test]
fn quiche_max_push_id_from_client_good() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::MaxPushId(1));
    assert!(!engine.is_closed());
    frame(&mut engine, control, PeerFrame::MaxPushId(0));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; max_push_id_from_client_bad_stream.
// RFC 9114 section 7.2.7.
#[test]
fn quiche_max_push_id_from_client_bad_stream() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(&mut engine, 0, PeerFrame::MaxPushId(2));
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/mod.rs; max_push_id_from_client_limit_reduction.
// RFC 9114 section 7.2.7.
#[test]
fn quiche_max_push_id_from_client_limit_reduction() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::MaxPushId(2));
    assert!(!engine.is_closed());
    frame(&mut engine, control, PeerFrame::MaxPushId(1));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; max_push_id_from_server.
// RFC 9114 section 7.2.7.
#[test]
fn quiche_max_push_id_from_server() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::MaxPushId(1));
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/mod.rs; push_promise_from_client.
// RFC 9114 section 7.2.5.
#[test]
fn quiche_push_promise_from_client() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    take(
        &mut engine,
        Event::SectionRequired {
            stream: 0,
            push: Some(1),
            encoded: 0,
        },
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/mod.rs; cancel_push_from_client.
// RFC 9114 section 7.2.3.
#[test]
fn quiche_cancel_push_from_client() {
    let (mut engine, control) = controlled(Role::Server);
    // No push has been promised; the reference accepts this invalid cancellation.
    frame(&mut engine, control, PeerFrame::CancelPush(1));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; cancel_push_from_client_bad_stream.
// RFC 9114 section 7.2.3.
#[test]
fn quiche_cancel_push_from_client_bad_stream() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(&mut engine, 0, PeerFrame::CancelPush(2));
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/mod.rs; cancel_push_from_server.
// RFC 9114 section 7.2.3.
#[test]
fn quiche_cancel_push_from_server() {
    let (mut engine, control) = controlled(Role::Client);
    // No MAX_PUSH_ID has allowed this identifier.
    frame(&mut engine, control, PeerFrame::CancelPush(1));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; goaway_from_client_good.
// RFC 9114 sections 5.2 and 7.2.6.
#[test]
fn quiche_goaway_from_client_good() {
    let (mut engine, control) = controlled(Role::Server);
    frame(&mut engine, control, PeerFrame::Goaway(100));
    assert!(!engine.is_closed());
    assert!(
        notices(&mut engine)
            .iter()
            .any(|notice| matches!(notice, Upper::Goaway(100)))
    );
}

// Source: quiche quiche/src/h3/mod.rs; goaway_from_server_good.
// RFC 9114 sections 5.2 and 7.2.6.
#[test]
fn quiche_goaway_from_server_good() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(4000));
    assert!(!engine.is_closed());
    assert!(
        notices(&mut engine)
            .iter()
            .any(|notice| matches!(notice, Upper::Goaway(4000)))
    );
}

// Source: quiche quiche/src/h3/mod.rs; client_request_after_goaway.
// RFC 9114 section 5.2.
#[test]
fn quiche_client_request_after_goaway() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(4000));
    assert_eq!(
        engine.handle(Event::Allocate(Direction::Bidi)),
        Err(Refusal::Invalid)
    );
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; goaway_from_server_invalid_id.
// RFC 9114 section 7.2.6.
#[test]
fn quiche_goaway_from_server_invalid_id() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(1));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; goaway_from_server_increase_id.
// RFC 9114 section 5.2.
#[test]
fn quiche_goaway_from_server_increase_id() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(0));
    assert!(!engine.is_closed());
    frame(&mut engine, control, PeerFrame::Goaway(4));
    closed(&mut engine, Error::Id);
}

// Source: quiche quiche/src/h3/mod.rs; open_multiple_control_streams.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_open_multiple_control_streams() {
    duplicate_stream(0);
}

// Source: quiche quiche/src/h3/mod.rs; close_control_stream_after_type.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_close_control_stream_after_type() {
    critical_end(0, false, false);
}

// Source: quiche quiche/src/h3/mod.rs; close_control_stream_after_frame.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_close_control_stream_after_frame() {
    critical_end(0, false, true);
}

// Source: quiche quiche/src/h3/mod.rs; reset_control_stream_after_type.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_reset_control_stream_after_type() {
    critical_end(0, true, false);
}

// Source: quiche quiche/src/h3/mod.rs; reset_control_stream_after_frame.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_reset_control_stream_after_frame() {
    critical_end(0, true, true);
}

// Source: quiche quiche/src/h3/mod.rs; close_qpack_stream_after_type.
// RFC 9204 section 4.2.
#[test]
fn quiche_close_qpack_stream_after_type() {
    critical_end(2, false, false);
}

// Source: quiche quiche/src/h3/mod.rs; reset_qpack_stream_after_type.
// RFC 9204 section 4.2.
#[test]
fn quiche_reset_qpack_stream_after_type() {
    critical_end(2, true, false);
}

// Source: quiche quiche/src/h3/mod.rs; empty_settings.
// RFC 9114 section 7.2.4.
#[test]
fn quiche_empty_settings() {
    for role in [Role::Server, Role::Client] {
        let (mut engine, control) = controlled(role);
        // A following duplicate proves that the empty SETTINGS was recognized.
        settings(&mut engine, control);
        closed(&mut engine, Error::FrameUnexpected);
    }
}

// Source: quiche quiche/src/h3/mod.rs; settings_h2_prohibited.
// RFC 9114 section 7.2.4.1.
#[test]
fn quiche_settings_h2_prohibited() {
    for role in [Role::Client, Role::Server] {
        let mut engine = engine(role);
        let control = if matches!(role, Role::Client) { 3 } else { 2 };
        peer_uni(&mut engine, control, 0);
        frame(
            &mut engine,
            control,
            PeerFrame::Settings(SettingsFrame {
                values: DEFAULTS,
                reserved: true,
                distinct: true,
            }),
        );
        closed(&mut engine, Error::Settings);
    }
}

// Source: quiche quiche/src/h3/mod.rs; request_max_header_size_limit.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
fn quiche_request_max_header_size_limit() {
    let mut config = config(Role::Server);
    config.field_max = 65;
    let mut engine = started_with(config);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    take(
        &mut engine,
        Event::SectionTooLarge {
            stream: 0,
            minimum: 226,
        },
    );
    // A server may respond with 431 or refuse with an excessive load error.
    let output = commands(&mut engine);
    assert!(
        output.iter().any(|command| matches!(
            command,
            Lower::Status {
                stream: 0,
                status: fictionet_engine_http3::Status::FieldsTooLarge
            }
        )) || output
            .iter()
            .any(|command| matches!(command, Lower::Close(Error::ExcessiveLoad)))
    );
}

// Source: quiche quiche/src/h3/mod.rs; poll_after_error.
// RFC 9114 section 10.5.
#[test]
fn quiche_poll_after_error() {
    let mut config = config(Role::Server);
    config.maximum_unknown_bytes = 1024;
    let mut engine = configured(config);
    request(&mut engine, 0);
    frame(
        &mut engine,
        0,
        PeerFrame::Unknown {
            kind: 148_764_065_110_560_899,
            length: 1 << 24,
        },
    );
    closed(&mut engine, Error::ExcessiveLoad);
    assert!(engine.handle(Event::PeerOpen(4)).is_err());
    assert!(engine.is_closed());
}

// Source: quiche quiche/src/h3/stream.rs; control_good.
// RFC 9114 sections 6.2.1 and 7.2.4.
#[test]
fn quiche_stream_control_good() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    frame(
        &mut engine,
        2,
        PeerFrame::Settings(SettingsFrame {
            values: PeerSettings {
                fields: Some(0),
                table: 0,
                blocked: 0,
            },
            reserved: false,
            distinct: true,
        }),
    );
    assert!(!engine.is_closed());
    settings(&mut engine, 2);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/stream.rs; control_empty_settings.
// RFC 9114 section 7.2.4.
#[test]
fn quiche_stream_control_empty_settings() {
    let (mut engine, control) = controlled(Role::Server);
    settings(&mut engine, control);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/stream.rs; control_bad_multiple_settings.
// RFC 9114 section 7.2.4.
#[test]
fn quiche_stream_control_bad_multiple_settings() {
    let (mut engine, control) = controlled(Role::Server);
    settings(&mut engine, control);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/stream.rs; control_bad_late_settings.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_stream_control_bad_late_settings() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    frame(&mut engine, 2, PeerFrame::Goaway(0));
    closed(&mut engine, Error::MissingSettings);
}

// Source: quiche quiche/src/h3/stream.rs; control_bad_frame.
// RFC 9114 section 7.2.2.
#[test]
fn quiche_stream_control_bad_frame() {
    let (mut engine, control) = controlled(Role::Server);
    required(&mut engine, control, 0);
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche quiche/src/h3/stream.rs; grease.
// RFC 9114 sections 6.2 and 6.2.3.
#[test]
fn quiche_stream_grease() {
    for stop_unknown in [false, true] {
        let mut engine = engine(Role::Server);
        take(&mut engine, Event::PeerOpen(2));
        take(
            &mut engine,
            Event::Prefix {
                stream: 2,
                kind: 33,
                stop_unknown,
            },
        );
        if stop_unknown {
            assert!(
                commands(&mut engine)
                    .iter()
                    .any(|command| matches!(command, Lower::Stop { stream: 2, .. }))
            );
        } else {
            take(
                &mut engine,
                Event::UnknownData {
                    stream: 2,
                    length: 19,
                },
            );
        }
        take(&mut engine, Event::Finish(2));
        assert!(!engine.is_closed());
        peer_uni(&mut engine, 6, 0);
        settings(&mut engine, 6);
        assert!(!engine.is_closed());
    }
}

// Source: h3 h3/src/tests/connection.rs; settings_exchange_client.
// RFC 9114 sections 3.2 and 7.2.4.
#[test]
fn h3_settings_exchange_client() {
    let (mut engine, control) = controlled(Role::Client);
    frame(
        &mut engine,
        control,
        PeerFrame::Settings(SettingsFrame {
            values: PeerSettings {
                fields: Some(12),
                ..DEFAULTS
            },
            reserved: false,
            distinct: true,
        }),
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3 h3/src/tests/connection.rs; settings_exchange_server.
// RFC 9114 sections 3.2 and 7.2.4.
#[test]
fn h3_settings_exchange_server() {
    let (mut engine, control) = controlled(Role::Server);
    frame(
        &mut engine,
        control,
        PeerFrame::Settings(SettingsFrame {
            values: PeerSettings {
                fields: Some(12),
                ..DEFAULTS
            },
            reserved: false,
            distinct: true,
        }),
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: h3 h3/src/tests/connection.rs; client_error_on_bidi_recv.
// RFC 9114 section 6.1.
#[test]
fn h3_client_error_on_bidi_recv() {
    let mut engine = engine(Role::Client);
    take(&mut engine, Event::PeerOpen(1));
    closed(&mut engine, Error::StreamCreation);
}

// Source: h3 h3/src/tests/connection.rs; two_control_streams.
// RFC 9114 section 6.2.1.
#[test]
fn h3_two_control_streams() {
    duplicate_stream(0);
}

// Source: h3 h3/src/tests/connection.rs; control_close_send_error.
// RFC 9114 section 6.2.1.
#[test]
fn h3_control_close_send_error() {
    critical_end(0, false, false);
}

// Source: h3 h3/src/tests/connection.rs; missing_settings.
// RFC 9114 section 6.2.1.
#[test]
fn h3_missing_settings() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 0);
    frame(&mut engine, 2, PeerFrame::CancelPush(0));
    closed(&mut engine, Error::MissingSettings);
}

// Source: h3 h3/src/tests/connection.rs; goaway_from_server_not_request_id.
// RFC 9114 section 7.2.6.
#[test]
fn h3_goaway_from_server_not_request_id() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(1));
    closed(&mut engine, Error::Id);
}

// Source: h3 h3/src/tests/connection.rs; graceful_shutdown_server_rejects.
// RFC 9114 section 5.2.
#[test]
fn h3_graceful_shutdown_server_rejects() {
    let mut engine = started(Role::Server);
    take(&mut engine, Event::SendGoaway(4));
    request(&mut engine, 4);
    let output = commands(&mut engine);
    assert!(output.iter().any(|command| matches!(
        command,
        Lower::Reset {
            stream: 4,
            error: Error::RequestRejected
        }
    )));
    assert!(output.iter().any(|command| matches!(
        command,
        Lower::Stop {
            stream: 4,
            error: Error::RequestRejected
        }
    )));
    assert!(notices(&mut engine).iter().any(|notice| matches!(
        notice,
        Upper::Cancelled {
            stream: 4,
            error: Error::RequestRejected,
            retry: true
        }
    )));
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; graceful_shutdown_client.
// RFC 9114 section 5.2.
#[test]
fn h3_graceful_shutdown_client() {
    let (mut engine, control) = controlled(Role::Client);
    frame(&mut engine, control, PeerFrame::Goaway(4));
    assert_eq!(
        engine.handle(Event::Allocate(Direction::Bidi)),
        Err(Refusal::Invalid)
    );
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; graceful_shutdown_closes_when_idle.
// RFC 9114 sections 5.2 and 8.
#[test]
fn h3_graceful_shutdown_closes_when_idle() {
    let mut engine = started(Role::Server);
    take(&mut engine, Event::SendGoaway(0));
    commands(&mut engine);
    take(&mut engine, Event::GracefulClose);
    closed(&mut engine, Error::NoError);
}

// Source: h3 h3/src/qpack/tests.rs; blocked_header.
// RFC 9204 sections 2.1.2 and 2.2.1.
#[test]
fn h3_qpack_tests_blocked_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 2);
    assert_eq!(
        engine.handle(Event::SectionPrefix {
            stream: 0,
            push: None,
            prefix: Prefix {
                insert_count: 2,
                sign: true,
                delta_base: 0
            }
        }),
        Err(Refusal::Pending)
    );
    assert!(!engine.is_closed());
    // Resetting a blocked request must still be processed.
    take(
        &mut engine,
        Event::Reset {
            stream: 0,
            error: Error::RequestCancelled,
        },
    );
    assert!(
        notices(&mut engine)
            .iter()
            .any(|notice| matches!(notice, Upper::RequestAborted(0)))
    );
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/qpack/decoder.rs; largest_ref_too_big.
// RFC 9204 section 2.2.1.
#[test]
fn h3_qpack_decoder_largest_ref_too_big() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 9);
    assert_eq!(
        engine.handle(Event::SectionPrefix {
            stream: 0,
            push: None,
            prefix: Prefix {
                insert_count: 9,
                sign: false,
                delta_base: 0
            }
        }),
        Err(Refusal::Pending)
    );
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/qpack/block.rs; header_prefix_table_size_0.
// RFC 9204 sections 4.5.1.1 and 4.5.1.2.
#[test]
fn h3_qpack_block_header_prefix_table_size_0() {
    let mut config = config(Role::Server);
    config.decoder_required = false;
    config.table_capacity_bytes = 0;
    let mut engine = configured(config);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
}

// Source: h3 h3/src/qpack/encoder.rs; decoder_unknown_stream.
// RFC 9204 section 4.4.1.
#[test]
fn h3_qpack_encoder_decoder_unknown_stream() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 3);
    take(
        &mut engine,
        Event::Decoder {
            stream: 2,
            instruction: DecoderInstruction::SectionAck(4),
        },
    );
    closed(&mut engine, Error::DecoderStream);
}

// Source: h3 h3/src/qpack/encoder.rs; insert_count.
// RFC 9204 section 4.4.3.
#[test]
fn h3_qpack_encoder_insert_count() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 3);
    take(
        &mut engine,
        Event::Decoder {
            stream: 2,
            instruction: DecoderInstruction::InsertCountIncrement(4),
        },
    );
    closed(&mut engine, Error::DecoderStream);
}

// Source: quiche quiche/src/h3/mod.rs; h3_handshake_0rtt.
// RFC 9114 section 3.2; RFC 9001 section 4.6.
#[test]
#[ignore = "needs QUIC handshake progress and early stream bytes: add provider handshake adapter"]
fn quiche_h3_handshake_0rtt() {
    let engine = Engine::new(
        config(Role::Client),
        Setup {
            early_attempted: true,
            early_accepted: false,
            remembered: DEFAULTS,
        },
    )
    .unwrap();
    // Provider handshake progress and raw early stream six are unavailable.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; request_no_body_response_no_body.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_no_body_response_no_body() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_no_body_response_one_chunk.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_no_body_response_one_chunk() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_no_body_response_many_chunks.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_no_body_response_many_chunks() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_one_chunk_response_no_body.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_one_chunk_response_no_body() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_many_chunks_response_no_body.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_many_chunks_response_no_body() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; many_requests_many_chunks_response_one_chunk.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_many_requests_many_chunks_response_one_chunk() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_no_body_response_one_chunk_empty_fin.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_no_body_response_one_chunk_empty_fin() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; request_no_body_response_no_body_with_grease.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_request_no_body_response_no_body_with_grease() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; body_response_before_headers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs response DATA: add application send content"]
fn quiche_body_response_before_headers() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; send_body_invalid_client_stream.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs application DATA send: add stream write input"]
fn quiche_send_body_invalid_client_stream() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; send_body_invalid_server_stream.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs application DATA send: add stream write input"]
fn quiche_send_body_invalid_server_stream() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; trailers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs trailer fields: add message phase completion"]
fn quiche_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; informational_response.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs response fields: add informational message input"]
fn quiche_informational_response() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; no_multiple_response.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs response fields: add response phase completion"]
fn quiche_no_multiple_response() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; no_send_additional_before_initial_response.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs response fields: add application response input"]
fn quiche_no_send_additional_before_initial_response() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; additional_headers_before_data_client.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs response fields and DATA: add response receive path"]
fn quiche_additional_headers_before_data_client() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; data_after_trailers_client.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs trailer fields and DATA: add response receive path"]
fn quiche_data_after_trailers_client() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_single_stream_rearm.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_single_stream_rearm() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_multiple_stream_arm_multiple_flights.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_multiple_stream_arm_multiple_flights() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_multiple_stream_arm_single_flight.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_multiple_stream_arm_single_flight() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_collected_completed.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_collected_completed() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_collected_stopped.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_collected_stopped() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_push.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_push() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_bad_stream.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_bad_stream() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_push_bad_stream.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_push_bad_stream() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_request_from_server.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_request_from_server() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; priority_update_push_from_server.
// RFC 9218 section 7.
#[test]
#[ignore = "needs priority updates: add priority extension input"]
fn quiche_priority_update_push_from_server() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; uni_stream_local_counting.
// RFC 9114 section 6.2; RFC 9000 section 4.6.
#[test]
#[ignore = "needs application unidirectional stream contents: add provider credit reporting"]
fn quiche_uni_stream_local_counting() {
    let engine = started(Role::Server);
    assert!(!engine.is_closed());
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; close_qpack_stream_after_data.
// RFC 9204 section 4.2.
#[test]
fn quiche_close_qpack_stream_after_data() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // The source's encoder octet 0x00 is Duplicate 0 on an empty table. The
    // reference does not decode encoder instructions and waits for FIN; RFC
    // 9204 sections 2.2.3 and 4.3.4 make a reference to a missing entry a
    // QPACK_ENCODER_STREAM_ERROR at once.
    encoder(&mut engine, 2, EncoderInstruction::Duplicate(0));
    closed(&mut engine, Error::EncoderStream);
}

// Source: quiche quiche/src/h3/mod.rs; reset_qpack_stream_after_data.
// RFC 9204 section 4.2.
#[test]
fn quiche_reset_qpack_stream_after_data() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // As in `quiche_close_qpack_stream_after_data`: the source's octet 0x00
    // is Duplicate 0 on an empty table, which the reference does not decode.
    // RFC 9204 sections 2.2.3 and 4.3.4 close the connection with
    // QPACK_ENCODER_STREAM_ERROR before the reset arrives.
    encoder(&mut engine, 2, EncoderInstruction::Duplicate(0));
    closed(&mut engine, Error::EncoderStream);
}

// Source: quiche quiche/src/h3/mod.rs; qpack_data.
// RFC 9204 sections 4.3.4 and 4.4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn quiche_qpack_data() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    peer_uni(&mut engine, 6, 3);
    // The encoder half has no input. The decoder zero increment is invalid.
    take(
        &mut engine,
        Event::Decoder {
            stream: 6,
            instruction: DecoderInstruction::InsertCountIncrement(0),
        },
    );
    closed(&mut engine, Error::DecoderStream);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; max_state_buf_size.
// RFC 9114 sections 7.1 and 10.5.
#[test]
#[ignore = "needs declared frame length: add incremental frame admission"]
fn quiche_max_state_buf_size() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; stream_backpressure.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_stream_backpressure() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; transport_error.
// RFC 9000 section 4.6.
#[test]
#[ignore = "needs request sending and stream credit: add message send path"]
fn quiche_transport_error() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; data_before_headers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs DATA frame: add receive content input"]
fn quiche_data_before_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; headers_blocked.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_headers_blocked() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; headers_blocked_on_conn.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_headers_blocked_on_conn() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; send_body_truncation_stream_blocked.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_send_body_truncation_stream_blocked() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; send_body_stream_blocked_by_small_cwnd.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_send_body_stream_blocked_by_small_cwnd() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; send_body_stream_blocked_zero_length.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_send_body_stream_blocked_zero_length() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; zero_length_data.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_zero_length_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; zero_length_data_blocked.
// RFC 9114 section 4.1; RFC 9000 section 4.
#[test]
#[ignore = "needs outbound HEADERS and DATA with provider write credit: add message send path"]
fn quiche_zero_length_data_blocked() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    let request = open_request(&mut engine);
    take(&mut engine, Event::Opened { request, stream: 0 });
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; dgram_setting.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_dgram_setting() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; dgram_setting_no_tp.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_dgram_setting_no_tp() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; set_prohibited_additional_settings.
// RFC 9114 sections 7.2.4 and 7.2.4.1.
#[test]
#[ignore = "needs local SETTINGS entries: add settings configuration input"]
fn quiche_set_prohibited_additional_settings() {
    let engine = started(Role::Server);
    assert!(!engine.is_closed());
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; set_additional_settings.
// RFC 9114 sections 7.2.4 and 7.2.4.1.
#[test]
#[ignore = "needs local SETTINGS entries: add settings configuration input"]
fn quiche_set_additional_settings() {
    let engine = started(Role::Server);
    assert!(!engine.is_closed());
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; single_dgram.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_single_dgram() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; multiple_dgram.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_multiple_dgram() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; multiple_dgram_overflow.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_multiple_dgram_overflow() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; poll_datagram_cycling_no_read.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_poll_datagram_cycling_no_read() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; poll_datagram_single_read.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_poll_datagram_single_read() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; poll_datagram_multi_read.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_poll_datagram_multi_read() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; finished_is_for_requests.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_finished_is_for_requests() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; finished_once.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_finished_once() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; data_event_rearm.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add request and response completion"]
fn quiche_data_event_rearm() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; dgram_event_rearm.
// RFC 9297 section 2; RFC 9114 section 9.
#[test]
#[ignore = "needs datagrams and extension settings: add HTTP datagram input"]
fn quiche_dgram_event_rearm() {
    let (engine, _control) = controlled(Role::Server);
    // Continue with the unavailable source message input before checking its result.
    assert!(!engine.is_closed());
}

// Source: quiche quiche/src/h3/mod.rs; reset_stream.
// RFC 9114 section 4.1.2.
#[test]
#[ignore = "needs completed response and request fields: add message receive and send paths"]
fn quiche_reset_stream() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; reset_finished_at_server.
// RFC 9114 section 4.1.2.
#[test]
#[ignore = "needs completed response and request fields: add message receive and send paths"]
fn quiche_reset_finished_at_server() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; reset_finished_at_server_with_data_pending.
// RFC 9114 section 4.1.2.
#[test]
#[ignore = "needs completed response and request fields: add message receive and send paths"]
fn quiche_reset_finished_at_server_with_data_pending() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/mod.rs; reset_finished_at_client.
// RFC 9114 section 4.1.2.
#[test]
#[ignore = "needs completed response and request fields: add message receive and send paths"]
fn quiche_reset_finished_at_client() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue with the unavailable source message input before checking its result.
}

// Source: quiche quiche/src/h3/stream.rs; request_good.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive path"]
fn quiche_stream_request_good() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; push_good.
// RFC 9114 section 6.2.2.
#[test]
#[ignore = "needs push identifier and fields: add push stream receive path"]
fn quiche_stream_push_good() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::IncreasePush(0));
    peer_uni(&mut engine, 3, 1);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; data_before_headers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs DATA frame: add content input"]
fn quiche_stream_data_before_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; additional_headers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field completion and trailers: add message phases"]
fn quiche_stream_additional_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; zero_length_goaway.
// RFC 9114 sections 7.1 and 7.2.6.
#[test]
#[ignore = "needs raw frame payload: add frame length validation"]
fn quiche_stream_zero_length_goaway() {
    let (engine, _control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; zero_length_push_promise.
// RFC 9114 sections 7.1 and 7.2.5.
#[test]
#[ignore = "needs raw frame payload: add frame length validation"]
fn quiche_stream_zero_length_push_promise() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; zero_length_cancel_push.
// RFC 9114 sections 7.1 and 7.2.3.
#[test]
#[ignore = "needs raw frame payload: add frame length validation"]
fn quiche_stream_zero_length_cancel_push() {
    let (engine, _control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: quiche quiche/src/h3/stream.rs; zero_length_max_push_id.
// RFC 9114 sections 7.1 and 7.2.7.
#[test]
#[ignore = "needs raw frame payload: add frame length validation"]
fn quiche_stream_zero_length_max_push_id() {
    let (engine, _control) = controlled(Role::Server);
    assert!(!engine.is_closed());
    // Supply the missing frame contents to exercise the source transition.
}

// Source: h3 h3/src/tests/connection.rs; connect.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and responses: add message send and receive paths"]
fn h3_connect() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; accept_request_end_on_client_close.
// RFC 9114 sections 4.1.2 and 5.2.
#[test]
#[ignore = "needs application handle lifecycle and request completion: add application ownership input"]
fn h3_accept_request_end_on_client_close() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; server_drop_close.
// RFC 9114 sections 4.1.2 and 5.2.
#[test]
#[ignore = "needs application handle lifecycle and request completion: add application ownership input"]
fn h3_server_drop_close() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; server_send_data_without_finish.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and responses: add message send and receive paths"]
fn h3_server_send_data_without_finish() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; client_close_only_on_last_sender_drop.
// RFC 9114 sections 4.1.2 and 5.2.
#[test]
#[ignore = "needs application handle lifecycle and request completion: add application ownership input"]
fn h3_client_close_only_on_last_sender_drop() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; control_stream_frame_unexpected.
// RFC 9114 section 7.2.1.
#[test]
#[ignore = "needs DATA frame: add frame placement input"]
fn h3_control_stream_frame_unexpected() {
    let (engine, _control) = controlled(Role::Server);
    // Complete the source interaction when the missing input is available.
    assert!(!engine.is_closed());
}

// Source: h3 h3/src/tests/connection.rs; timeout_on_control_frame_read.
// RFC 9000 section 10.1.
#[test]
#[ignore = "needs provider timeout observation: add a transport adapter"]
fn h3_timeout_on_control_frame_read() {
    let (mut engine, _control) = controlled(Role::Server);
    take(&mut engine, Event::TransportClosed(CloseCause::IdleTimeout));
    assert!(
        notices(&mut engine)
            .iter()
            .any(|notice| matches!(notice, Upper::Closed(CloseCause::IdleTimeout)))
    );
    // Complete the source interaction when the missing input is available.
}

// Source: h3 h3/src/tests/connection.rs; graceful_shutdown_grace_interval.
// RFC 9114 section 5.2.
#[test]
#[ignore = "needs completed requests: add message receive and response paths"]
fn h3_graceful_shutdown_grace_interval() {
    let mut engine = started(Role::Server);
    take(&mut engine, Event::SendGoaway(8));
    request(&mut engine, 0);
    request(&mut engine, 4);
    // Complete the source interaction when the missing input is available.
}

// Source: h3 h3/src/tests/connection.rs; server_not_blocking_on_idle_request.
// RFC 9114 section 6.1.
#[test]
#[ignore = "needs field lines: add completion of the second request"]
fn h3_server_not_blocking_on_idle_request() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    request(&mut engine, 4);
    static_section(&mut engine, 4);
    // Complete the source interaction when the missing input is available.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_response_from_server.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
fn h3_header_too_big_response_from_server() {
    let mut config = config(Role::Server);
    config.field_max = 12;
    let mut engine = started_with(config);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    take(
        &mut engine,
        Event::SectionTooLarge {
            stream: 0,
            minimum: 42,
        },
    );
    // A server may respond with 431 or refuse with an excessive load error.
    let output = commands(&mut engine);
    assert!(
        output.iter().any(|command| matches!(
            command,
            Lower::Status {
                stream: 0,
                status: fictionet_engine_http3::Status::FieldsTooLarge
            }
        )) || output
            .iter()
            .any(|command| matches!(command, Lower::Close(Error::ExcessiveLoad)))
    );
}

// Source: h3 h3/src/tests/request.rs; get.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_get() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; get_with_trailers_unknown_content_type.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_get_with_trailers_unknown_content_type() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; get_with_trailers_known_content_type.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_get_with_trailers_known_content_type() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; post.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_post() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_response_from_server_trailers.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs trailer fields: add message completion and trailers"]
fn h3_header_too_big_response_from_server_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_client_error.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs outbound fields or client response fields: add field section input"]
fn h3_header_too_big_client_error() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_client_error_trailer.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs trailer fields: add message completion and trailers"]
fn h3_header_too_big_client_error_trailer() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_discard_from_client.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs outbound fields or client response fields: add field section input"]
fn h3_header_too_big_discard_from_client() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_discard_from_client_trailers.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs trailer fields: add message completion and trailers"]
fn h3_header_too_big_discard_from_client_trailers() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_server_error.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs outbound fields or client response fields: add field section input"]
fn h3_header_too_big_server_error() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; header_too_big_server_error_trailers.
// RFC 9114 sections 4.2.2 and 10.5.1.
#[test]
#[ignore = "needs trailer fields: add message completion and trailers"]
fn h3_header_too_big_server_error_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; get_timeout_client_recv_response.
// RFC 9114 section 4.1; RFC 9000 section 10.1.
#[test]
#[ignore = "needs message fields and provider timeout: add message receive path"]
fn h3_get_timeout_client_recv_response() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; get_timeout_client_recv_data.
// RFC 9114 section 4.1; RFC 9000 section 10.1.
#[test]
#[ignore = "needs message fields and provider timeout: add message receive path"]
fn h3_get_timeout_client_recv_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; get_timeout_server_accept.
// RFC 9114 section 4.1; RFC 9000 section 10.1.
#[test]
#[ignore = "needs message fields and provider timeout: add message receive path"]
fn h3_get_timeout_server_accept() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; post_timeout_server_recv_data.
// RFC 9114 section 4.1; RFC 9000 section 10.1.
#[test]
#[ignore = "needs message fields and provider timeout: add message receive path"]
fn h3_post_timeout_server_recv_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_one_header.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_request_valid_one_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_header_data.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_request_valid_header_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_header_data_trailer.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_request_valid_header_data_trailer() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_header_multiple_data_trailer.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_request_valid_header_multiple_data_trailer() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_header_trailer.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message receive and send paths"]
fn h3_request_valid_header_trailer() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_before.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs field lines: add completion of the valid request"]
fn h3_request_valid_unknown_frame_before() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(
        &mut engine,
        0,
        PeerFrame::Unknown {
            kind: 0x21,
            length: 4,
        },
    );
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_after_one_header.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_after_one_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_interleaved_after_header.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_interleaved_after_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_interleaved_between_data.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_interleaved_between_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_interleaved_after_data.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_interleaved_after_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_interleaved_before_trailers.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_interleaved_before_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_valid_unknown_frame_after_trailers.
// RFC 9114 sections 4.1 and 7.2.8.
#[test]
#[ignore = "needs message phases and unknown frame contents: add field and DATA completion"]
fn h3_request_valid_unknown_frame_after_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_frame_first.
// RFC 9114 sections 4.1 and 7.2.
#[test]
fn h3_request_invalid_frame_first() {
    for invalid in [
        PeerFrame::CancelPush(0),
        PeerFrame::Settings(SettingsFrame {
            values: DEFAULTS,
            reserved: false,
            distinct: true,
        }),
        PeerFrame::Goaway(1),
        PeerFrame::MaxPushId(1),
    ] {
        let mut engine = engine(Role::Server);
        request(&mut engine, 0);
        frame(&mut engine, 0, invalid);
        closed(&mut engine, Error::FrameUnexpected);
    }
}

// Source: h3 h3/src/tests/request.rs; request_invalid_frame_after_header.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_frame_after_header() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_frame_after_data.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_frame_after_data() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_frame_after_trailers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_frame_after_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_data_after_trailers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_data_after_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_data_first.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_data_first() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_two_trailers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs field lines and DATA: add message phase validation"]
fn h3_request_invalid_two_trailers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_trailing_byte.
// RFC 9114 section 7.1.
#[test]
#[ignore = "needs partial frame and DATA: add frame length and EOF validation"]
fn h3_request_invalid_trailing_byte() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_data_frame_length_too_large.
// RFC 9114 section 7.1.
#[test]
#[ignore = "needs partial frame and DATA: add frame length and EOF validation"]
fn h3_request_invalid_data_frame_length_too_large() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: h3 h3/src/tests/request.rs; request_invalid_data_frame_length_too_short.
// RFC 9114 section 7.1.
#[test]
#[ignore = "needs partial frame and DATA: add frame length and EOF validation"]
fn h3_request_invalid_data_frame_length_too_short() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Continue the named source sequence with the missing message input.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; frames_duplicate_settings.
// RFC 9114 section 7.2.4.
#[test]
fn quiche_httpbin_frames_duplicate_settings() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(
        &mut engine,
        0,
        PeerFrame::Settings(SettingsFrame {
            values: DEFAULTS,
            reserved: false,
            distinct: true,
        }),
    );
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; frames_max_push_on_request.
// RFC 9114 section 7.2.7.
#[test]
fn quiche_httpbin_frames_max_push_on_request() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    frame(&mut engine, 0, PeerFrame::MaxPushId(4));
    closed(&mut engine, Error::FrameUnexpected);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; stream_close_control.
// RFC 9114 section 6.2.1.
#[test]
fn quiche_httpbin_stream_close_control() {
    critical_end(0, false, false);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; stream_close_qpack_enc.
// RFC 9204 section 4.2.
#[test]
fn quiche_httpbin_stream_close_qpack_enc() {
    critical_end(2, false, false);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; stream_close_qpack_dec.
// RFC 9204 section 4.2.
#[test]
fn quiche_httpbin_stream_close_qpack_dec() {
    critical_end(3, false, false);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; frames_too_small_headers.
// RFC 9204 section 4.5.1.1.
#[test]
fn quiche_httpbin_frames_too_small_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 1);
    closed(&mut engine, Error::Decompression);
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_no_method.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_no_method() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_empty_method.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_empty_method() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_invalid_method.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_invalid_method() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_no_scheme.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_no_scheme() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_empty_scheme.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_empty_scheme() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_invalid_scheme.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_invalid_scheme() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_no_authority.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_no_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_empty_authority.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_empty_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_no_path.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_no_path() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_empty_path.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_empty_path() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_invalid_pseudoheader_name.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_invalid_pseudoheader_name() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_duplicate_pseudoheader_bad_order.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_duplicate_pseudoheader_bad_order() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; req_too_large_headers.
// RFC 9114 sections 4.2 and 4.3.1.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn quiche_httpbin_req_too_large_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields before applying its HTTP validity requirement.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; frames_data_on_control.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs DATA frame: add content receive input"]
fn quiche_httpbin_frames_data_on_control() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    // Deliver the source DATA frame before request HEADERS.
}

// Source: quiche tools/http3_test/tests/httpbin_tests.rs; frames_data_before_headers.
// RFC 9114 section 4.1.
#[test]
#[ignore = "needs DATA frame: add content receive input"]
fn quiche_httpbin_frames_data_before_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    // Deliver the source DATA frame before request HEADERS.
}

// Source: h3 h3/src/qpack/decoder.rs; test_header_too_long.
// RFC 9114 section 4.2.2.
#[test]
#[ignore = "needs field lines and their size: add field section decoding"]
fn h3_qpack_decoder_test_header_too_long() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_insert_field_with_name_ref_into_dynamic_table.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_test_insert_field_with_name_ref_into_dynamic_table() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_insert_field_with_wrong_name_index_from_static_table.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_test_insert_field_with_wrong_name_index_from_static_table() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_insert_field_with_wrong_name_index_from_dynamic_table.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_test_insert_field_with_wrong_name_index_from_dynamic_table() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_insert_field_without_name_ref.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_test_insert_field_without_name_ref() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_duplicate_field.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_test_duplicate_field() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; test_dynamic_table_size_update.
// RFC 9204 section 4.3.
#[test]
fn h3_qpack_decoder_test_dynamic_table_size_update() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    commands(&mut engine);
    encoder(&mut engine, 2, EncoderInstruction::SetCapacity(25));
    assert!(!engine.is_closed());
    // A capacity change sends no decoder instruction (RFC 9204 section 4.4).
    assert!(commands(&mut engine).is_empty());
}

// Source: h3 h3/src/qpack/decoder.rs; enc_recv_buf_too_short.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_enc_recv_buf_too_short() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; enc_recv_accepts_truncated_messages.
// RFC 9204 section 4.3.
#[test]
#[ignore = "needs encoder instructions: add encoder stream receive path"]
fn h3_qpack_decoder_enc_recv_accepts_truncated_messages() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_indexed_header_field.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_indexed_header_field() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_post_base_indexed.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_post_base_indexed() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_name_ref_header_field.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_name_ref_header_field() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_post_base_name_ref_header_field.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_post_base_name_ref_header_field() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_without_name_ref_header_field.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_without_name_ref_header_field() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; decode_single_pass_encoded.
// RFC 9204 section 4.5.
#[test]
#[ignore = "needs field representations: add field line decoding"]
fn h3_qpack_decoder_decode_single_pass_encoded() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/decoder.rs; largest_ref_greater_than_max_entries.
// RFC 9204 section 4.5.1.1.
#[test]
#[ignore = "needs encoder insertions and eviction: add dynamic table state"]
fn h3_qpack_decoder_largest_ref_greater_than_max_entries() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Apply the source representation or instruction when its input exists.
}

// Source: h3 h3/src/qpack/block.rs; header_prefix.
// RFC 9204 sections 4.5.1.1 and 4.5.1.2.
#[test]
#[ignore = "needs encoder insertions: add dynamic table state"]
fn h3_qpack_block_header_prefix() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Insert thirteen entries, then encoded count eleven and negative delta four.
}

// Source: h3 h3/src/qpack/block.rs; base_index_too_small.
// RFC 9204 section 4.5.1.2.
#[test]
#[ignore = "needs encoder insertions: add dynamic table state"]
fn h3_qpack_block_base_index_too_small() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 3);
    // Insert two entries, then supply sign one and delta two for a negative Base.
}

// Source: h3 h3/src/qpack/encoder.rs; decoder_block_ack.
// RFC 9204 sections 4.4.1 and 4.4.2.
#[test]
#[ignore = "needs outbound field sections and encoder insertions: add encoder send path"]
fn h3_qpack_encoder_decoder_block_ack() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Encode a section with dynamic references before receiving its feedback.
}

// Source: h3 h3/src/qpack/encoder.rs; decoder_stream_cacnceled.
// RFC 9204 sections 4.4.1 and 4.4.2.
#[test]
#[ignore = "needs outbound field sections and encoder insertions: add encoder send path"]
fn h3_qpack_encoder_decoder_stream_cacnceled() {
    let mut engine = started(Role::Client);
    take(&mut engine, Event::Allocate(Direction::Bidi));
    // Encode a section with dynamic references before receiving its feedback.
}

// Source: h3 h3/src/qpack/encoder.rs; decoder_accept_truncated.
// RFC 9204 section 4.4.
#[test]
#[ignore = "needs partial decoder instructions: add incremental instruction reader"]
fn h3_qpack_encoder_decoder_accept_truncated() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 3);
    // Supply the incomplete decoder instruction without treating it as FIN.
}

// Source: h3 h3/src/qpack/tests.rs; codec_basic_get.
// RFC 9204 sections 2 and 4.5.
#[test]
#[ignore = "needs field lines and encoder instructions: add field section completion and encoder stream input"]
fn h3_qpack_tests_codec_basic_get() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields and compare their meaning after decoding.
}

// Source: h3 h3/src/qpack/tests.rs; codec_table_size_0.
// RFC 9204 sections 2 and 4.5.
#[test]
#[ignore = "needs field lines and encoder instructions: add field section completion and encoder stream input"]
fn h3_qpack_tests_codec_table_size_0() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields and compare their meaning after decoding.
}

// Source: h3 h3/src/qpack/tests.rs; codec_table_full.
// RFC 9204 sections 2 and 4.5.
#[test]
#[ignore = "needs field lines and encoder instructions: add field section completion and encoder stream input"]
fn h3_qpack_tests_codec_table_full() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete the source fields and compare their meaning after decoding.
}

// Source: RFC rfc9204; Literal Field Line with Name Reference.
// RFC 9204 Appendix B.1 and section 4.5.4.
#[test]
#[ignore = "needs field lines: add field section completion"]
fn rfc_literal_field_line_with_name_reference() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Decode the static name reference for path and its literal value.
}

// Source: RFC rfc9204; Dynamic Table.
// RFC 9204 Appendix B.2 and sections 4.3.1, 4.3.2, and 4.5.3.
#[test]
#[ignore = "needs encoder instructions and field lines: add dynamic table insertion and section completion"]
fn rfc_dynamic_table() {
    let mut config = config(Role::Server);
    config.table_capacity_bytes = 220;
    let mut engine = configured(config);
    peer_uni(&mut engine, 2, 2);
    // Set capacity to 220 and insert the authority and path before stream four.
}

// Source: RFC rfc9204; Speculative Insert.
// RFC 9204 Appendix B.3 and sections 4.3.3 and 4.4.3.
#[test]
#[ignore = "needs encoder instructions: add dynamic insertion and insert count feedback"]
fn rfc_speculative_insert() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Continue the preceding example with a literal insertion and its feedback.
}

// Source: RFC rfc9204; Duplicate Instruction, Stream Cancellation.
// RFC 9204 Appendix B.4 and sections 4.3.4 and 4.4.2.
#[test]
#[ignore = "needs encoder instructions and field lines: add duplicate insertion and section completion"]
fn rfc_duplicate_instruction_stream_cancellation() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 2);
    // Continue the prior table, duplicate its entry, then cancel stream eight.
}

// Source: RFC rfc9204; Dynamic Table Insert, Eviction.
// RFC 9204 Appendix B.5 and sections 3.2.2 and 4.3.2.
#[test]
#[ignore = "needs encoder instructions: add insertion and FIFO eviction"]
fn rfc_dynamic_table_insert_eviction() {
    let mut config = config(Role::Server);
    config.table_capacity_bytes = 220;
    let mut engine = configured(config);
    peer_uni(&mut engine, 2, 2);
    // Continue the preceding table and insert the custom value that evicts the oldest entry.
}

// Source: RFC rfc9204; Required Insert Count example.
// RFC 9204 section 4.5.1.1.
#[test]
#[ignore = "needs encoder insertions: add decoder insert count state"]
fn rfc_required_insert_count_example() {
    let mut config = config(Role::Server);
    config.table_capacity_bytes = 100;
    let mut engine = configured(config);
    peer_uni(&mut engine, 2, 2);
    // Insert ten entries, then read encoded count four, which reconstructs to nine.
}

// Source: h3 h3/src/qpack/block.rs; base_index_too_small boundary variant.
// RFC 9204 section 4.5.1.2.
#[test]
fn h3_qpack_base_index_too_small_zero_count() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 0);
    prefix(&mut engine, 0, 0, true, 0);
    closed(&mut engine, Error::Decompression);
}

// Source: h3 h3/src/qpack/tests.rs; blocked_header boundary variant.
// RFC 9204 section 2.2.1.
#[test]
fn h3_qpack_blocked_header_exceeds_limit() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 2);
    request(&mut engine, 4);
    required(&mut engine, 4, 2);
    closed(&mut engine, Error::Decompression);
}

// Source: h3 h3/src/qpack/tests.rs; blocked_header boundary variant.
// RFC 9204 section 2.2.1.
#[test]
fn h3_qpack_blocked_header_with_zero_limit() {
    let mut config = config(Role::Server);
    config.blocked_streams_max = 0;
    let mut engine = configured(config);
    request(&mut engine, 0);
    required(&mut engine, 0, 2);
    closed(&mut engine, Error::Decompression);
}

// Source: h3 h3/src/qpack/block.rs; header_prefix_table_size_0 boundary variant.
// RFC 9204 section 4.5.1.1.
#[test]
fn h3_qpack_header_prefix_table_size_zero_nonzero_count() {
    for encoded in [1, 2, 256] {
        let mut config = config(Role::Server);
        config.decoder_required = false;
        config.table_capacity_bytes = 0;
        let mut engine = configured(config);
        request(&mut engine, 0);
        required(&mut engine, 0, encoded);
        closed(&mut engine, Error::Decompression);
    }
}

// Source: h3 h3/src/qpack/tests.rs; blocked_header boundary variant.
// RFC 9114 section 7.1; RFC 9204 section 2.2.1.
#[test]
fn h3_qpack_blocked_header_fin_is_truncated() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    required(&mut engine, 0, 2);
    take(&mut engine, Event::Finish(0));
    closed(&mut engine, Error::Frame);
}

// Source: h3 h3/src/qpack/block.rs; header_prefix_table_size_0 boundary variant.
// RFC 9204 section 4.5.1.1.
#[test]
fn h3_qpack_header_prefix_count_outside_full_range() {
    for encoded in [1, 257, u64::MAX] {
        let mut engine = engine(Role::Server);
        request(&mut engine, 0);
        required(&mut engine, 0, encoded);
        closed(&mut engine, Error::Decompression);
    }
}

// Source: h3 h3/src/qpack/stream.rs; stream_cancel boundary variant.
// RFC 9204 section 4.4.2.
#[test]
fn h3_qpack_stream_cancel_without_references() {
    let mut engine = engine(Role::Server);
    peer_uni(&mut engine, 2, 3);
    take(
        &mut engine,
        Event::Decoder {
            stream: 2,
            instruction: DecoderInstruction::StreamCancel(8),
        },
    );
    assert!(!engine.is_closed());
    // A following invalid increment still reaches the decoder instruction handler.
    take(
        &mut engine,
        Event::Decoder {
            stream: 2,
            instruction: DecoderInstruction::InsertCountIncrement(0),
        },
    );
    closed(&mut engine, Error::DecoderStream);
}

// Source: h3 h3/src/proto/headers.rs; request_has_no_authority_nor_host.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_no_authority_nor_host() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete method, scheme, and path without authority or Host and require a malformed request.
}

// Source: h3 h3/src/proto/headers.rs; request_has_empty_authority.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_empty_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete a request with empty authority and require a malformed request.
}

// Source: h3 h3/src/proto/headers.rs; request_has_empty_host.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_empty_host() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete a request with empty Host and require a malformed request.
}

// Source: h3 h3/src/proto/headers.rs; request_has_authority.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete a request with authority and preserve its target URI.
}

// Source: h3 h3/src/proto/headers.rs; request_has_host.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_host() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete a request with Host and reconstruct its target URI.
}

// Source: h3 h3/src/proto/headers.rs; request_has_same_host_and_authority.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_same_host_and_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete matching Host and authority fields and preserve their meaning.
}

// Source: h3 h3/src/proto/headers.rs; request_has_different_host_and_authority.
// RFC 9114 section 4.3.1.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_request_has_different_host_and_authority() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete different Host and authority fields and apply the RFC target authority requirement.
}

// Source: h3 h3/src/proto/headers.rs; preserves_duplicate_headers.
// RFC 9114 section 4.2.
#[test]
#[ignore = "needs field lines: add HTTP field section validation"]
fn h3_headers_preserves_duplicate_headers() {
    let mut engine = engine(Role::Server);
    request(&mut engine, 0);
    static_section(&mut engine, 0);
    // Complete repeated regular fields and preserve their order and values.
}
