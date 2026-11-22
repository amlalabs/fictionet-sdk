//! Differential test: the frame-level cases of h2spec (github.com/summerwind/h2spec,
//! sections "generic" 3 and 5 and "http2" 4 to 7) and of the h2 crate's
//! `codec_read` tests, run on our frame reader.
//!
//! Our engine has no frame input yet, so these cases stop at the layer that
//! decides them today: the frame parser. Each case is the frame h2spec or h2
//! sends, octet for octet, and the check is what RFC 9113 fixes for it:
//!
//! - frames the RFC requires a receiver to accept parse, with the numbers
//!   and spans the RFC defines (sections 4.1, 6.1 to 6.10), and the parser
//!   stops exactly at the frame's end, so the next frame reads from there;
//! - frames the RFC makes an error are refused, and the refusal names the
//!   rule broken (stream identifier, length, padding, setting value,
//!   window increment), which is what the reader needs to pick the code
//!   the RFC requires.
//!
//! Where h2spec checks the connection's answer (GOAWAY, `RST_STREAM`, a PING
//! acknowledgment), that part waits for the engine's frame input; the list
//! of those cases is in the lane's findings file.

use fictionet_codec::parse::Span;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_http2::http2::{
    DEFAULT_FRAME_SIZE, Error, Frame, MAX_FRAME_SIZE, Payload, Setting,
};

/// The PING h2spec sends after a frame to see the connection still reads.
const PING: [u8; 17] = [0, 0, 8, 6, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];

/// `SETTINGS_MAX_FRAME_SIZE` as h2spec leaves it: the initial value
/// (RFC 9113 section 6.5.2).
const LIMIT: u32 = DEFAULT_FRAME_SIZE as u32;

/// What one parser makes of the front of `bytes`, and the octets it took,
/// at the initial `SETTINGS_MAX_FRAME_SIZE`.
fn parse(bytes: &[u8]) -> (Option<Result<Frame, Error>>, usize) {
    parse_within(bytes, LIMIT)
}

/// What one parser with `SETTINGS_MAX_FRAME_SIZE` `limit` makes of the front
/// of `bytes`, and the octets it took.
fn parse_within(bytes: &[u8], limit: u32) -> (Option<Result<Frame, Error>>, usize) {
    let mut parser = Frame::parser(limit);
    let mut input = Piece::new(bytes);
    parser.step(Time(0), &mut input);
    let out = parser
        .next()
        .map(|fed| fed.map(fictionet_codec::Fed::found));
    (out, input.start())
}

/// The frame `bytes` holds, which must be accepted; then the PING after it
/// must parse from exactly where the frame ended.
fn accepted(frame: &[u8]) -> Frame {
    let mut bytes = frame.to_vec();
    bytes.extend_from_slice(&PING);
    let (out, used) = parse(&bytes);
    let frame_out = match out {
        Some(Ok(found)) => found,
        other => panic!("frame refused: {other:?}"),
    };
    assert_eq!(used, frame.len(), "the parser stops at the frame's end");
    let (next, rest) = parse(&bytes[used..]);
    match next {
        Some(Ok(Frame {
            payload: Payload::Ping(data),
            stream: 0,
            ..
        })) => assert_eq!(data, [1, 2, 3, 4, 5, 6, 7, 8]),
        other => panic!("the next frame did not parse: {other:?}"),
    }
    assert_eq!(rest, PING.len());
    frame_out
}

/// The frame `bytes` holds is refused; returns why.
fn refused(frame: &[u8]) -> Error {
    match parse(frame).0 {
        Some(Err(error)) => error,
        other => panic!("frame accepted, the RFC makes it an error: {other:?}"),
    }
}

/// A frame header and payload.
fn frame(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let length = u32::try_from(payload.len()).expect("a payload below 2^24 octets");
    let [_, high, middle, low] = length.to_be_bytes();
    let mut out = vec![high, middle, low, kind, flags];
    out.extend_from_slice(&stream.to_be_bytes());
    out.extend_from_slice(payload);
    out
}

fn span(frame: &[u8], span: Span) -> &[u8] {
    span.of(frame).expect("span inside the frame")
}

// ===== RFC 9113 section 4.1: frame format =====

// h2spec http2/4.1/1: a frame of unknown type is ignored (section 4.1,
// "Implementations MUST ignore and discard frames of unknown types").
#[test]
fn h2spec_4_1_unknown_type_is_read_and_skipped() {
    let bytes = frame(0x16, 0, 0, &[0; 8]);
    let found = accepted(&bytes);
    match found.payload {
        Payload::Unknown { kind, bytes: body } => {
            assert_eq!(kind, 0x16);
            assert_eq!(span(&bytes, body), &[0; 8]);
        }
        other => panic!("not an unknown frame: {other:?}"),
    }
}

// h2spec http2/4.1/2: undefined flags are ignored ("Flags that have no
// defined semantics for a particular frame type MUST be ignored").
#[test]
fn h2spec_4_1_undefined_flags_are_ignored() {
    let bytes = frame(6, 0x16, 0, &[0; 8]);
    let found = accepted(&bytes);
    assert!(matches!(found.payload, Payload::Ping(_)));
    assert_eq!(found.flags & 1, 0, "0x16 does not carry PING's ACK");
}

// h2spec http2/4.1/3: the reserved bit of the stream identifier is ignored
// ("MUST be ignored when receiving").
#[test]
fn h2spec_4_1_reserved_bit_is_ignored() {
    let mut bytes = frame(6, 0x16, 0, &[0; 8]);
    bytes[5] |= 0x80;
    let found = accepted(&bytes);
    assert_eq!(found.stream, 0);
    assert!(matches!(found.payload, Payload::Ping(_)));
}

// ===== RFC 9113 section 4.2: frame size =====

// h2spec http2/4.2/1: a DATA frame of 2^14 octets is within every peer's
// limit ("All implementations MUST be capable of receiving ... 2^14").
#[test]
fn h2spec_4_2_data_of_two_to_the_fourteen() {
    let body = vec![b'x'; 16384];
    let bytes = frame(0, 1, 1, &body);
    match accepted(&bytes).payload {
        Payload::Data { data, padding } => {
            assert_eq!(span(&bytes, data).len(), 16384);
            assert!(padding.is_none());
        }
        other => panic!("not DATA: {other:?}"),
    }
}

// h2spec http2/4.2/2 and 4.2/3: a DATA frame and a HEADERS frame of
// 2^14+1 octets exceed the initial SETTINGS_MAX_FRAME_SIZE, which section
// 4.2 makes a FRAME_SIZE_ERROR; the reader refuses them from the header.
#[test]
fn h2spec_4_2_frames_over_the_limit() {
    for kind in [0, 1] {
        let body = vec![b'x'; 16385];
        let bytes = frame(kind, 4, 1, &body);
        let (out, used) = parse(&bytes);
        assert!(matches!(out, Some(Err(Error::Length))), "type {kind}");
        assert_eq!(used, 9);
    }
}

// The 24-bit length field's largest value reads under the largest
// SETTINGS_MAX_FRAME_SIZE (sections 4.1, 6.5.2).
#[test]
fn the_largest_length_field_reads() {
    let body = vec![0u8; 0xff_ffff];
    let bytes = frame(0, 0, 1, &body);
    let (out, used) = parse_within(&bytes, MAX_FRAME_SIZE as u32);
    assert!(matches!(out, Some(Ok(_))));
    assert_eq!(used, bytes.len());
}

// ===== RFC 9113 section 6.1: DATA =====

// h2 codec_read: read_data_no_padding, read_data_empty_payload,
// read_data_end_stream.
#[test]
fn h2_data_without_padding() {
    for (flags, body) in [(0, &b"hello"[..]), (0, &b""[..]), (1, &b"hello"[..])] {
        let bytes = frame(0, flags, 1, body);
        let found = accepted(&bytes);
        assert_eq!(found.stream, 1);
        assert_eq!(found.flags & 1, flags, "END_STREAM as sent");
        match found.payload {
            Payload::Data { data, padding } => {
                assert_eq!(span(&bytes, data), body);
                assert!(padding.is_none());
            }
            other => panic!("not DATA: {other:?}"),
        }
    }
}

// h2 codec_read: read_data_padding; h2spec generic/3.1/3.
#[test]
fn h2_data_with_padding() {
    let mut body = vec![5];
    body.extend_from_slice(b"helloworld");
    body.extend_from_slice(&[0; 5]);
    let bytes = frame(0, 8, 1, &body);
    match accepted(&bytes).payload {
        Payload::Data { data, padding } => {
            assert_eq!(span(&bytes, data), b"helloworld");
            assert_eq!(span(&bytes, padding.expect("padding")).len(), 5);
        }
        other => panic!("not DATA: {other:?}"),
    }
}

// A pad length of the payload less one leaves no data and is allowed
// ("If the length of the padding is the length of the frame payload or
// greater" is the error).
#[test]
fn data_padding_up_to_the_payload_less_one() {
    let bytes = frame(0, 8, 1, &[4, 0, 0, 0, 0]);
    match accepted(&bytes).payload {
        Payload::Data { data, padding } => {
            assert_eq!(span(&bytes, data), b"");
            assert_eq!(span(&bytes, padding.expect("padding")).len(), 4);
        }
        other => panic!("not DATA: {other:?}"),
    }
}

// h2spec http2/6.1/1, h2 codec_read read_data_stream_id_zero: "If a DATA
// frame is received whose Stream Identifier field is 0x00, the recipient
// MUST respond with a connection error of type PROTOCOL_ERROR."
#[test]
fn h2spec_6_1_data_on_stream_zero() {
    assert_eq!(refused(&frame(0, 0, 0, b"hello")), Error::Stream);
}

// h2spec http2/6.1/3: frame length 5, pad length 6 ("the length of the
// padding is the length of the frame payload or greater ... PROTOCOL_ERROR").
#[test]
fn h2spec_6_1_data_pad_length_past_the_payload() {
    let bytes = frame(0, 9, 1, &[6, 0x54, 0x65, 0x73, 0x74]);
    assert_eq!(refused(&bytes), Error::Padding);
    // The pad length equal to the payload is the same error.
    assert_eq!(refused(&frame(0, 8, 1, &[5, 0, 0, 0, 0])), Error::Padding);
}

// A PADDED frame too short to hold its Pad Length field (section 4.2: too
// small to contain mandatory frame data).
#[test]
fn padded_data_without_room_for_the_pad_length() {
    assert_eq!(refused(&frame(0, 8, 1, &[])), Error::Length);
}

// ===== RFC 9113 section 6.2: HEADERS =====

// h2spec generic/3.2/1 to 3.2/3: HEADERS plain, padded, with priority.
#[test]
fn h2spec_generic_headers_plain_padded_and_prioritized() {
    let block = [0x82, 0x86, 0x84, 0x41, 0x09];
    let bytes = frame(1, 5, 1, &block);
    match accepted(&bytes).payload {
        Payload::Headers {
            fragment,
            priority,
            padding,
        } => {
            assert_eq!(span(&bytes, fragment), &block);
            assert!(priority.is_none() & padding.is_none());
        }
        other => panic!("not HEADERS: {other:?}"),
    }

    let mut body = vec![8];
    body.extend_from_slice(&block);
    body.extend_from_slice(&[0; 8]);
    let bytes = frame(1, 5 | 8, 1, &body);
    match accepted(&bytes).payload {
        Payload::Headers {
            fragment, padding, ..
        } => {
            assert_eq!(span(&bytes, fragment), &block);
            assert_eq!(span(&bytes, padding.expect("padding")).len(), 8);
        }
        other => panic!("not HEADERS: {other:?}"),
    }

    // PRIORITY flag: exclusive, depends on stream 0, weight 255 + 1.
    let mut body = vec![0x80, 0, 0, 0, 255];
    body.extend_from_slice(&block);
    let bytes = frame(1, 5 | 32, 1, &body);
    match accepted(&bytes).payload {
        Payload::Headers {
            fragment, priority, ..
        } => {
            assert_eq!(span(&bytes, fragment), &block);
            let priority = priority.expect("priority fields");
            assert_eq!(priority.exclusive(), 1);
            assert_eq!(priority.stream(), 0);
            assert_eq!(priority.weight, 255);
        }
        other => panic!("not HEADERS: {other:?}"),
    }

    // Both: Pad Length first, then the priority fields (section 6.2).
    let mut body = vec![2, 0, 0, 0, 3, 15];
    body.extend_from_slice(&block);
    body.extend_from_slice(&[0, 0]);
    let bytes = frame(1, 5 | 8 | 32, 1, &body);
    match accepted(&bytes).payload {
        Payload::Headers {
            fragment,
            priority,
            padding,
        } => {
            assert_eq!(span(&bytes, fragment), &block);
            let priority = priority.expect("priority fields");
            assert_eq!(
                (priority.exclusive(), priority.stream(), priority.weight),
                (0, 3, 15)
            );
            assert_eq!(span(&bytes, padding.expect("padding")).len(), 2);
        }
        other => panic!("not HEADERS: {other:?}"),
    }
}

// h2spec http2/6.2/3: "If a HEADERS frame is received whose Stream
// Identifier field is 0x00, the recipient MUST respond with a connection
// error of type PROTOCOL_ERROR."
#[test]
fn h2spec_6_2_headers_on_stream_zero() {
    assert_eq!(refused(&frame(1, 5, 0, &[0x82])), Error::Stream);
}

// h2spec http2/6.2/4: frame length = block + 1, pad length = block + 2
// ("Padding that exceeds the size remaining for the field block fragment
// MUST be treated as a PROTOCOL_ERROR").
#[test]
fn h2spec_6_2_headers_pad_length_past_the_payload() {
    let block = [0x82, 0x86, 0x84];
    let mut body = vec![u8::try_from(block.len()).expect("short block") + 2];
    body.extend_from_slice(&block);
    assert_eq!(refused(&frame(1, 0x0d, 1, &body)), Error::Padding);
    // With PRIORITY, the five priority octets count against the payload:
    // one octet of padding shorter than the payload, with the Pad Length
    // and priority octets, needs seven octets, so the frame of six is too
    // small to contain them (section 4.2, FRAME_SIZE_ERROR).
    assert_eq!(
        refused(&frame(1, 8 | 32 | 4, 1, &[1, 0, 0, 0, 0, 0])),
        Error::Length
    );
    // A pad length as long as that payload is the PROTOCOL_ERROR of 6.2.
    assert_eq!(
        refused(&frame(1, 8 | 32 | 4, 1, &[6, 0, 0, 0, 0, 0])),
        Error::Padding
    );
    // Padded with PRIORITY and three octets: the pad length decides.
    assert_eq!(
        refused(&frame(1, 8 | 32 | 4, 1, &[3, 0, 0])),
        Error::Padding
    );
    assert_eq!(refused(&frame(1, 8 | 32 | 4, 1, &[1, 0, 0])), Error::Length);
}

// HEADERS with PRIORITY too short for the priority fields (section 4.2).
#[test]
fn prioritized_headers_without_room_for_the_priority_fields() {
    assert_eq!(refused(&frame(1, 32 | 4, 1, &[0, 0, 0, 1])), Error::Length);
}

// ===== RFC 9113 section 6.3: PRIORITY =====

// h2spec generic/3.3/1 to 3.3/4: weights 1 and 256, a dependency, the
// exclusive bit.
#[test]
fn h2spec_generic_priority_frames() {
    for (first, weight, stream, exclusive) in [
        ([0u8, 0, 0, 0], 0u8, 0u32, 0u8),
        ([0, 0, 0, 0], 255, 0, 0),
        ([0, 0, 0, 3], 10, 3, 0),
        ([0x80, 0, 0, 3], 10, 3, 1),
    ] {
        let mut body = first.to_vec();
        body.push(weight);
        let bytes = frame(2, 0, 1, &body);
        match accepted(&bytes).payload {
            Payload::Priority(priority) => {
                assert_eq!(priority.weight, weight, "weight is the octet, one less");
                assert_eq!(priority.stream(), stream);
                assert_eq!(priority.exclusive(), exclusive);
            }
            other => panic!("not PRIORITY: {other:?}"),
        }
    }
}

// h2spec http2/6.3/1: "If a PRIORITY frame is received with a stream
// identifier of 0x00, the recipient MUST respond with a connection error
// of type PROTOCOL_ERROR."
#[test]
fn h2spec_6_3_priority_on_stream_zero() {
    assert_eq!(
        refused(&frame(2, 0, 0, &[0x80, 0, 0, 1, 10])),
        Error::Stream
    );
}

// h2spec http2/6.3/2: length 4 ("A PRIORITY frame with a length other
// than 5 octets MUST be treated as a stream error ... FRAME_SIZE_ERROR").
// A stream error leaves the connection reading: the frame's own header
// says where the next frame starts, and that frame must parse.
#[test]
fn h2spec_6_3_priority_of_four_octets() {
    let bytes = frame(2, 0, 1, &[0x80, 0, 0, 1]);
    assert_eq!(refused(&bytes), Error::Length);
    let mut next = bytes.clone();
    next.extend_from_slice(&PING);
    let (out, _) = parse(&next[bytes.len()..]);
    assert!(matches!(
        out,
        Some(Ok(Frame {
            payload: Payload::Ping(_),
            ..
        }))
    ));
    assert_eq!(refused(&frame(2, 0, 1, &[0; 6])), Error::Length);
}

// ===== RFC 9113 section 6.4: RST_STREAM =====

// h2spec http2/6.4/1 and 6.4/3, h2spec 7/2 (unknown code accepted).
#[test]
fn h2spec_6_4_rst_stream() {
    assert_eq!(refused(&frame(3, 0, 0, &[0, 0, 0, 8])), Error::Stream);
    assert_eq!(refused(&frame(3, 0, 1, &[0, 0, 0])), Error::Length);
    assert_eq!(refused(&frame(3, 0, 1, &[0, 0, 0, 0, 0])), Error::Length);
    // Section 7: "Unknown or unsupported error codes MUST NOT trigger any
    // special behavior."
    let bytes = frame(3, 0, 1, &[0, 0, 0, 0xff]);
    assert!(matches!(accepted(&bytes).payload, Payload::Reset(0xff)));
}

// ===== RFC 9113 section 6.5: SETTINGS =====

fn settings(bytes: &[u8]) -> Vec<(u16, u32)> {
    match accepted(bytes).payload {
        Payload::Settings(list) => list
            .span
            .of(bytes)
            .expect("settings span")
            .chunks(6)
            .map(|entry| {
                let (Setting { id, value }, _) = Setting::parse(entry).expect("setting");
                (id.get(), value.get())
            })
            .collect(),
        other => panic!("not SETTINGS: {other:?}"),
    }
}

// h2spec generic/3.5/1 and http2/6.5.2/5: known and unknown identifiers;
// "An endpoint that receives a SETTINGS frame with any unknown or
// unsupported identifier MUST ignore that setting."
#[test]
fn h2spec_settings_known_and_unknown_identifiers() {
    let body = [
        0, 3, 0, 0, 0, 100, // MAX_CONCURRENT_STREAMS
        0, 4, 0, 0, 0xff, 0xff, // INITIAL_WINDOW_SIZE 65535
        0xff, 0x00, 0, 0, 0, 1, // unknown
        0, 2, 0, 0, 0, 0, // ENABLE_PUSH 0
    ];
    assert_eq!(
        settings(&frame(4, 0, 0, &body)),
        [(3, 100), (4, 65535), (0xff00, 1), (2, 0)]
    );
    assert_eq!(settings(&frame(4, 0, 0, &[])), []);
    assert_eq!(settings(&frame(4, 1, 0, &[])), [], "an empty ACK");
}

// h2spec http2/6.5/1: "Receipt of a SETTINGS frame with the ACK flag set
// and a length field value other than 0 MUST be treated as a connection
// error ... FRAME_SIZE_ERROR."
#[test]
fn h2spec_6_5_ack_with_payload() {
    assert_eq!(
        refused(&frame(4, 1, 0, &[0, 3, 0, 0, 0, 100])),
        Error::Length
    );
}

// h2spec http2/6.5/2: SETTINGS on stream 1 is a connection PROTOCOL_ERROR.
#[test]
fn h2spec_6_5_settings_on_a_stream() {
    assert_eq!(
        refused(&frame(4, 0, 1, &[0, 3, 0, 0, 0, 100])),
        Error::Stream
    );
}

// h2spec http2/6.5/3: length 3 ("A SETTINGS frame with a length other than
// a multiple of 6 octets MUST be treated as a connection error ...
// FRAME_SIZE_ERROR").
#[test]
fn h2spec_6_5_length_not_a_multiple_of_six() {
    assert_eq!(refused(&frame(4, 0, 0, &[0, 3, 0])), Error::Length);
    assert_eq!(refused(&frame(4, 0, 0, &[0; 7])), Error::Length);
}

// h2spec http2/6.5.2/1 to 6.5.2/4 (section 6.5.2): ENABLE_PUSH other than
// 0 or 1, INITIAL_WINDOW_SIZE above 2^31-1, MAX_FRAME_SIZE outside
// 2^14..2^24-1 are refused; the edges of each range are accepted.
#[test]
fn h2spec_6_5_2_setting_values() {
    // INITIAL_WINDOW_SIZE has its own refusal (FLOW_CONTROL_ERROR); see
    // h2spec_6_5_2_window_size_refusal_is_told_apart.
    for (id, value, refusal) in [
        (2u16, 2u32, Error::Setting),
        (4, 0x8000_0000, Error::SettingWindow),
        (4, u32::MAX, Error::SettingWindow),
        (5, 16383, Error::Setting),
        (5, 0x0100_0000, Error::Setting),
        (5, 0, Error::Setting),
    ] {
        let mut body = id.to_be_bytes().to_vec();
        body.extend_from_slice(&value.to_be_bytes());
        assert_eq!(
            refused(&frame(4, 0, 0, &body)),
            refusal,
            "setting {id} = {value}"
        );
    }
    for (id, value) in [
        (2u16, 0u32),
        (2, 1),
        (4, 0x7fff_ffff),
        (5, 16384),
        (5, 0xff_ffff),
        (1, u32::MAX),
        (3, 0),
        (6, u32::MAX),
        (8, 1),
        // Unknown identifiers are ignored, whatever their value (6.5.2).
        (8, 2),
        (0xffff, u32::MAX),
    ] {
        let mut body = id.to_be_bytes().to_vec();
        body.extend_from_slice(&value.to_be_bytes());
        assert_eq!(settings(&frame(4, 0, 0, &body)), [(id, value)]);
    }
}

// h2spec http2/6.5.2/2 against 6.5.2/1 and 6.5.2/3: the two refusals need
// different connection error codes. Section 6.5.2: INITIAL_WINDOW_SIZE
// "Values above the maximum flow-control window size of 2^31-1 MUST be
// treated as a connection error of type FLOW_CONTROL_ERROR", while an
// ENABLE_PUSH other than 0 or 1 and a MAX_FRAME_SIZE out of range are
// PROTOCOL_ERROR. All three come in a SETTINGS frame on stream 0, so the
// frame header cannot tell them apart; the refusal has to.
#[test]
fn h2spec_6_5_2_window_size_refusal_is_told_apart() {
    let setting = |id: u16, value: u32| {
        let mut body = id.to_be_bytes().to_vec();
        body.extend_from_slice(&value.to_be_bytes());
        refused(&frame(4, 0, 0, &body))
    };
    let window = setting(4, 0x8000_0000);
    assert_ne!(
        window,
        setting(2, 2),
        "INITIAL_WINDOW_SIZE against ENABLE_PUSH"
    );
    assert_ne!(
        window,
        setting(5, 16383),
        "INITIAL_WINDOW_SIZE against MAX_FRAME_SIZE"
    );
}

// A refused value after valid ones: the whole frame is refused (section
// 6.5.2 makes it a connection error).
#[test]
fn a_bad_setting_after_good_ones() {
    let body = [0, 3, 0, 0, 0, 100, 0, 2, 0, 0, 0, 7];
    assert_eq!(refused(&frame(4, 0, 0, &body)), Error::Setting);
}

// ===== RFC 9113 section 6.6: PUSH_PROMISE =====

// h2 codec_read: read_push_promise.
#[test]
fn h2_push_promise() {
    let bytes = frame(5, 4, 1, &[0, 0, 0, 2, 0x82]);
    let found = accepted(&bytes);
    assert_eq!(found.stream, 1);
    match found.payload {
        Payload::PushPromise {
            promised,
            fragment,
            padding,
        } => {
            assert_eq!(promised, 2);
            assert_eq!(span(&bytes, fragment), &[0x82]);
            assert!(padding.is_none());
        }
        other => panic!("not PUSH_PROMISE: {other:?}"),
    }
    // Padded, and the promised identifier's reserved bit ignored.
    let bytes = frame(5, 4 | 8, 1, &[1, 0x80, 0, 0, 4, 0x82, 0]);
    match accepted(&bytes).payload {
        Payload::PushPromise {
            promised,
            fragment,
            padding,
        } => {
            assert_eq!(promised, 4);
            assert_eq!(span(&bytes, fragment), &[0x82]);
            assert_eq!(span(&bytes, padding.expect("padding")).len(), 1);
        }
        other => panic!("not PUSH_PROMISE: {other:?}"),
    }
}

// Section 6.6: "If the Stream Identifier field specifies the value 0x00, a
// recipient MUST respond with a connection error ... PROTOCOL_ERROR."
#[test]
fn push_promise_on_stream_zero() {
    assert_eq!(refused(&frame(5, 4, 0, &[0, 0, 0, 2, 0x82])), Error::Stream);
}

// ===== RFC 9113 section 6.7: PING =====

// h2spec http2/6.7/1, 6.7/2: PING and PING with ACK read their opaque data.
#[test]
fn h2spec_6_7_ping_and_ack() {
    for flags in [0, 1] {
        let bytes = frame(6, flags, 0, b"h2spec\0\0");
        let found = accepted(&bytes);
        assert_eq!(found.flags & 1, flags);
        assert!(matches!(found.payload, Payload::Ping(data) if &data == b"h2spec\0\0"));
    }
}

// h2spec http2/6.7/3: PING on stream 1 is a connection PROTOCOL_ERROR.
#[test]
fn h2spec_6_7_ping_on_a_stream() {
    assert_eq!(refused(&frame(6, 0, 1, &[0; 8])), Error::Stream);
}

// h2spec http2/6.7/4 and 5.4.1/1, 5.4.1/2: length 6 is a connection
// FRAME_SIZE_ERROR.
#[test]
fn h2spec_6_7_ping_of_six_octets() {
    assert_eq!(refused(&frame(6, 0, 0, &[0; 6])), Error::Length);
    assert_eq!(refused(&frame(6, 0, 0, &[0; 9])), Error::Length);
    assert_eq!(refused(&frame(6, 1, 0, &[0; 0])), Error::Length);
}

// ===== RFC 9113 section 6.8: GOAWAY =====

// h2 codec_read: read_goaway_with_debug_data; h2spec 7/1 (unknown code).
#[test]
fn h2_goaway_with_debug_data() {
    let mut body = vec![0, 0, 0, 1, 0, 0, 0, 11];
    body.extend_from_slice(b"too_many_pings");
    let bytes = frame(7, 0, 0, &body);
    match accepted(&bytes).payload {
        Payload::GoAway {
            last_stream,
            code,
            debug,
        } => {
            assert_eq!((last_stream, code), (1, 11));
            assert_eq!(span(&bytes, debug), b"too_many_pings");
        }
        other => panic!("not GOAWAY: {other:?}"),
    }
    let bytes = frame(7, 0, 0, &[0x80, 0, 0, 3, 0xff, 0xff, 0xff, 0xff]);
    match accepted(&bytes).payload {
        Payload::GoAway {
            last_stream, code, ..
        } => {
            assert_eq!(last_stream, 3, "the reserved bit is ignored");
            assert_eq!(code, u32::MAX);
        }
        other => panic!("not GOAWAY: {other:?}"),
    }
}

// h2spec http2/6.8/1: GOAWAY on stream 1 is a connection PROTOCOL_ERROR.
#[test]
fn h2spec_6_8_goaway_on_a_stream() {
    assert_eq!(refused(&frame(7, 0, 1, &[0; 8])), Error::Stream);
}

// GOAWAY shorter than its two fixed fields (section 4.2).
#[test]
fn goaway_without_its_fixed_fields() {
    assert_eq!(refused(&frame(7, 0, 0, &[0; 7])), Error::Length);
}

// ===== RFC 9113 section 6.9: WINDOW_UPDATE =====

// h2spec generic/3.9/1, 3.9/2: on the connection and on a stream; the
// reserved bit is ignored.
#[test]
fn h2spec_generic_window_updates() {
    for stream in [0, 1] {
        let bytes = frame(8, 0, stream, &[0x80, 0, 0, 1]);
        let found = accepted(&bytes);
        assert_eq!(found.stream, stream);
        assert!(matches!(found.payload, Payload::WindowUpdate(1)));
    }
    let bytes = frame(8, 0, 0, &[0x7f, 0xff, 0xff, 0xff]);
    assert!(matches!(
        accepted(&bytes).payload,
        Payload::WindowUpdate(0x7fff_ffff)
    ));
}

// h2spec http2/6.9/1 and 6.9/2: an increment of 0 is a PROTOCOL_ERROR, a
// connection error on stream 0 and a stream error otherwise.
#[test]
fn h2spec_6_9_zero_increment() {
    assert_eq!(refused(&frame(8, 0, 0, &[0; 4])), Error::Window);
    assert_eq!(refused(&frame(8, 0, 1, &[0; 4])), Error::Window);
    // Only the reserved bit set is still an increment of 0.
    assert_eq!(refused(&frame(8, 0, 1, &[0x80, 0, 0, 0])), Error::Window);
}

// A stream error leaves the connection reading: after a zero increment on
// a stream the whole frame has been taken and the next frame parses.
#[test]
fn a_zero_increment_on_a_stream_leaves_the_next_frame() {
    let mut bytes = frame(8, 0, 1, &[0; 4]);
    bytes.extend_from_slice(&PING);
    let (out, used) = parse(&bytes);
    assert!(matches!(out, Some(Err(Error::Window))));
    assert_eq!(used, 13, "the refused frame is taken whole");
    assert!(matches!(parse(&bytes[used..]).0, Some(Ok(_))));
}

// h2spec http2/6.9/3: length 3 is a connection FRAME_SIZE_ERROR.
#[test]
fn h2spec_6_9_window_update_of_three_octets() {
    assert_eq!(refused(&frame(8, 0, 0, &[0, 0, 1])), Error::Length);
    assert_eq!(refused(&frame(8, 0, 1, &[0, 0, 0, 0, 1])), Error::Length);
}

// ===== RFC 9113 section 6.10: CONTINUATION =====

// h2spec generic/3.10/1: a CONTINUATION frame reads its fragment.
#[test]
fn h2spec_generic_continuation() {
    let bytes = frame(9, 4, 1, &[0x41, 0x09]);
    match accepted(&bytes).payload {
        Payload::Continuation(fragment) => assert_eq!(span(&bytes, fragment), &[0x41, 0x09]),
        other => panic!("not CONTINUATION: {other:?}"),
    }
}

// h2spec http2/6.10/3: CONTINUATION on stream 0 is a connection
// PROTOCOL_ERROR.
#[test]
fn h2spec_6_10_continuation_on_stream_zero() {
    assert_eq!(refused(&frame(9, 4, 0, &[0x82])), Error::Stream);
}

// ===== RFC 9113 section 5.5: extensions =====

// h2spec http2/5.5/1: an unknown extension frame on a stream is ignored.
#[test]
fn h2spec_5_5_unknown_extension_frame() {
    let bytes = frame(0xff, 0xff, 1, b"unknown\0");
    assert!(matches!(
        accepted(&bytes).payload,
        Payload::Unknown { kind: 0xff, .. }
    ));
}

// ===== RFC 9113 section 3.4: the client preface =====

// h2spec http2/3.5/2: an invalid preface is a connection PROTOCOL_ERROR.
#[test]
fn h2spec_3_5_invalid_preface() {
    use fictionet_proto_http2::http2::{PREFACE, Preface};
    assert!(matches!(Preface::parse(PREFACE), Ok((_, []))));
    assert_eq!(
        Preface::parse(b"INVALID CONNECTION PREFACE\r\n\r\n"),
        Err(Error::Preface)
    );
    assert_eq!(Preface::parse(&PREFACE[..23]), Err(Error::Cut));
}

// Every frame above, cut at every octet, waits for more input and then
// gives the same answer (section 4.1 frames arrive as a byte stream).
#[test]
fn every_case_gives_the_same_answer_at_every_cut() {
    let cases = [
        frame(0, 8, 1, &[5, b'h', b'e', b'l', b'l', b'o', 0, 0, 0, 0, 0]),
        frame(1, 8 | 32 | 4, 1, &[1, 0, 0, 0, 3, 15, 0x82, 0]),
        frame(4, 0, 0, &[0, 3, 0, 0, 0, 100, 0, 2, 0, 0, 0, 7]),
        frame(8, 0, 1, &[0; 4]),
        frame(0, 9, 1, &[6, 0x54, 0x65, 0x73, 0x74]),
        frame(7, 0, 0, &[0, 0, 0, 1, 0, 0, 0, 11, b'x']),
    ];
    for bytes in &cases {
        let whole = parse(bytes).0;
        for cut in 0..bytes.len() {
            let mut parser = Frame::parser(LIMIT);
            let mut first = Piece::new(&bytes[..cut]);
            parser.step(Time(0), &mut first);
            let early = parser
                .next()
                .map(|fed| fed.map(fictionet_codec::Fed::found));
            let answer = early.or_else(|| {
                let mut second = Piece::new(&bytes[cut..]);
                parser.step(Time(0), &mut second);
                parser
                    .next()
                    .map(|fed| fed.map(fictionet_codec::Fed::found))
            });
            assert_eq!(format!("{answer:?}"), format!("{whole:?}"), "cut at {cut}");
        }
    }
}
