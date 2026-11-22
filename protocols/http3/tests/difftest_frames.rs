//! Differential test: the frame and stream-header tests of the h3 crate
//! (h3-v0.0.8: `h3/src/proto/frame.rs`, the `FrameDecoder` cases of
//! `h3/src/frame.rs` and the `WriteBuf` cases of `h3/src/stream.rs`), on
//! our readers and emitters.
//!
//! Each case is the octets h3 writes or reads. The check is what RFC 9114
//! fixes for them: the frame type and the fields of the payload (section
//! 7.2), that a reader stops exactly at a frame's end so the next frame
//! reads from there (section 7.1), that octets which end inside a frame
//! are not a frame, and that unknown and reserved types are kept for the
//! engine to skip (sections 7.2.8 and 9). Variable-length integers may be
//! written at any width (RFC 9000 section 16), so a value's width is part
//! of the value here: what our emitter writes for a frame read from h3's
//! octets is those octets.
//!
//! h3's `FrameStream` cases that hand out DATA payload before the frame
//! ends (`poll_data_split`, `poll_data_eos_but_buffered_data`) and that
//! skip unknown frames inside a request stream run on the engine, in
//! engines/http3/tests/difftest.rs; here the reader's side of them is
//! checked.

use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_http3::http3::{
    Error, Frame, Payload, Setting, StreamHeader, is_reserved, setting,
};

/// The octets of `value` as a QUIC variable-length integer of the
/// shortest width (RFC 9000 section 16).
fn varint(value: u64, out: &mut Vec<u8>) {
    let (width, tag) = match value {
        0..0x40 => (1, 0x00),
        0x40..0x4000 => (2, 0x40),
        0x4000..0x4000_0000 => (4, 0x80),
        _ => (8, 0xc0),
    };
    let octets = value.to_be_bytes();
    let start = out.len();
    out.extend_from_slice(&octets[8 - width..]);
    out[start] |= tag;
}

/// A frame: type, length and payload.
fn frame(kind: u64, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    varint(kind, &mut out);
    varint(payload.len() as u64, &mut out);
    out.extend_from_slice(payload);
    out
}

/// What one frame reader makes of `bytes` fed in two pieces cut at `cut`,
/// then the end of input: the frame, or the error, and the octets it
/// took. `None` when the input ends cleanly before a frame starts.
fn read_cut(bytes: &[u8], cut: usize) -> (Option<Result<Frame, Error>>, usize) {
    let mut parser = Frame::parser();
    let mut used = 0;
    for part in [&bytes[..cut], &bytes[cut..]] {
        let mut piece = Piece::new(part);
        parser.step(Time(0), &mut piece);
        used += piece.start();
        if let Some(out) = parser.next() {
            return (Some(out.map(Fed::found)), used);
        }
    }
    if let Err(error) = parser.end() {
        return (Some(Err(error)), used);
    }
    (parser.next().map(|out| out.map(Fed::found)), used)
}

/// The frame at the front of `bytes`, accepted whatever the cut, ending
/// at `length`.
fn accepted(bytes: &[u8], length: usize) -> Frame {
    let (first, used) = read_cut(bytes, bytes.len());
    let found = match first {
        Some(Ok(found)) => found,
        other => panic!("refused {bytes:02x?}: {other:?}"),
    };
    assert_eq!(used, length, "the reader stops at the frame's end");
    for cut in 0..=bytes.len() {
        let (again, used) = read_cut(bytes, cut);
        assert_eq!(again, Some(Ok(found)), "cut at {cut}");
        assert_eq!(used, length, "cut at {cut}");
    }
    found
}

/// Octets that end inside a frame: no frame comes out, and the end of
/// input is an error.
fn cut_short(bytes: &[u8]) {
    let mut parser = Frame::parser();
    let mut piece = Piece::new(bytes);
    parser.step(Time(0), &mut piece);
    assert!(parser.next().is_none(), "a frame from {bytes:02x?}");
    assert_eq!(piece.len(), 0, "the reader takes what it has");
    assert!(parser.end().is_err(), "{bytes:02x?} ended inside a frame");
}

/// What our emitter writes for a frame read from `wire`, into rooms of
/// `room` octets at a time.
fn emitted(found: &Frame, wire: &[u8], room: usize) -> Vec<u8> {
    let mut put = Frame::emitter(found, wire).expect("emitter");
    let mut out = Vec::new();
    let mut buffer = vec![0; room];
    loop {
        let (written, done) = put.emit(&mut buffer);
        out.extend_from_slice(&buffer[..written]);
        if done {
            return out;
        }
        assert!(
            written > 0,
            "an emitter that writes nothing and is not done"
        );
    }
}

/// h3's `codec_frame_check`: the frame reads from h3's octets, and what
/// our emitter writes for it is those octets, whatever room it is given.
fn round_trip(wire: &[u8]) -> Frame {
    let found = accepted(wire, wire.len());
    for room in [1, 2, 3, 64] {
        assert_eq!(emitted(&found, wire, room), wire, "room {room}");
    }
    found
}

fn bytes(wire: &[u8], span: Span) -> &[u8] {
    span.of(wire).expect("span inside the frame")
}

fn settings(wire: &[u8], found: &Frame) -> Vec<(u64, u64)> {
    let Payload::Settings(settings) = found.payload else {
        panic!("not SETTINGS: {found:?}");
    };
    settings
        .entries
        .items(wire)
        .map(|entry: Setting| (entry.id.value, entry.value.value))
        .collect()
}

// ===== proto/frame.rs =====

// h3 unknown_frame_type: type 22 with four octets, then CANCEL_PUSH 2.
// h3 reports UnknownFrame and reads on; section 9: unknown types MUST be
// ignored, so the reader keeps the frame for the engine to skip and the
// next frame reads from its end.
#[test]
fn an_unknown_frame_is_kept_and_the_next_one_reads() {
    let wire = [22, 4, 0, 255, 128, 0, 3, 1, 2];
    let found = accepted(&wire, 6);
    assert_eq!(found.header.kind.value, 22);
    let Payload::Unknown(span) = found.payload else {
        panic!("{found:?}");
    };
    assert_eq!(bytes(&wire, span), [0, 255, 128, 0]);
    let next = accepted(&wire[6..], 3);
    assert!(matches!(next.payload, Payload::CancelPush(id) if id.value == 2));
}

// h3 len_unexpected_end, type_unexpected_end, buffer_too_short: a length
// cut inside its integer, a type cut inside its integer, a SETTINGS frame
// with three of its four octets.
#[test]
fn octets_that_end_inside_a_frame() {
    cut_short(&[0, 255]);
    cut_short(&[255]);
    cut_short(&[4, 4, 0, 255, 128]);
}

// h3 settings_frame: three settings with four-octet values and the
// reserved setting 95 (0x21 + 2 * 0x1f). h3 drops the reserved one while
// reading; section 7.2.4.1 makes the receiver ignore it. The reader keeps
// all four, in wire order, for the engine to apply or ignore.
#[test]
fn settings_with_a_reserved_identifier() {
    let wire = [
        4, 18, 6, 128, 0, 250, 209, 1, 128, 0, 250, 210, 7, 128, 0, 250, 211, 64, 95, 0,
    ];
    let found = round_trip(&wire);
    assert_eq!(
        settings(&wire, &found),
        [
            (setting::MAX_FIELD_SECTION_SIZE, 0xfad1),
            (setting::QPACK_MAX_TABLE_CAPACITY, 0xfad2),
            (setting::QPACK_BLOCKED_STREAMS, 0xfad3),
            (95, 0),
        ]
    );
    assert!(is_reserved(95));
}

// h3 settings_frame_emtpy.
#[test]
fn empty_settings() {
    let found = round_trip(&[4, 0]);
    assert_eq!(settings(&[4, 0], &found), []);
}

// h3 data_frame.
#[test]
fn data() {
    let wire = [0, 7, 49, 50, 51, 52, 53, 54, 55];
    let found = round_trip(&wire);
    let Payload::Data(span) = found.payload else {
        panic!("{found:?}");
    };
    assert_eq!(bytes(&wire, span), b"1234567");
}

// h3 simple_frames: CANCEL_PUSH, GOAWAY and MAX_PUSH_ID of 2.
#[test]
fn cancel_push_goaway_max_push_id() {
    type Id = fn(&Payload) -> Option<u64>;
    let cases: [(&[u8], Id); 3] = [
        (&[3, 1, 2], |payload| match payload {
            Payload::CancelPush(id) => Some(id.value),
            _ => None,
        }),
        (&[7, 1, 2], |payload| match payload {
            Payload::Goaway(id) => Some(id.value),
            _ => None,
        }),
        (&[13, 1, 2], |payload| match payload {
            Payload::MaxPushId(id) => Some(id.value),
            _ => None,
        }),
    ];
    for (wire, id) in cases {
        let found = round_trip(wire);
        assert_eq!(id(&found.payload), Some(2), "{wire:?}");
    }
}

// h3 headers_frames: HEADERS and PUSH_PROMISE 134 (a two-octet integer)
// with the same ten octets of field section.
#[test]
fn headers_and_push_promise() {
    let wire = [1, 10, 84, 79, 68, 79, 32, 81, 80, 65, 67, 75];
    let found = round_trip(&wire);
    let Payload::Headers(span) = found.payload else {
        panic!("{found:?}");
    };
    assert_eq!(bytes(&wire, span), b"TODO QPACK");
    let wire = [5, 12, 64, 134, 84, 79, 68, 79, 32, 81, 80, 65, 67, 75];
    let found = round_trip(&wire);
    let Payload::PushPromise(promise) = found.payload else {
        panic!("{found:?}");
    };
    assert_eq!(promise.push_id.value, 134);
    assert_eq!(bytes(&wire, promise.field_section), b"TODO QPACK");
}

// h3 reserved_frame: frame type 95, a reserved type (section 7.2.8), with
// six octets. h3 reports it unknown; it is kept for the engine to skip.
#[test]
fn a_reserved_frame_type_is_kept() {
    let mut wire = Vec::new();
    varint(0x21 + 2 * 0x1f, &mut wire);
    wire.extend_from_slice(&[6, 0, 255, 128, 0, 250, 218]);
    let found = accepted(&wire, wire.len());
    assert_eq!(found.header.kind.value, 95);
    assert!(is_reserved(found.header.kind.value));
    assert!(matches!(found.payload, Payload::Unknown(span) if span.len() == 6));
}

// Section 7.2.8: the HTTP/2 frame types 0x02, 0x06, 0x08 and 0x09 have no
// HTTP/3 meaning and their receipt MUST be treated as H3_FRAME_UNEXPECTED.
// h3's reader refuses them too (proto/frame.rs, `FrameType` decoding).
#[test]
fn http2_frame_types_are_refused() {
    for kind in [2, 6, 8, 9] {
        let (out, _) = read_cut(&frame(kind, &[]), 2);
        assert_eq!(out, Some(Err(Error::Kind)), "type {kind}");
    }
}

// ===== frame.rs: FrameDecoder =====

// h3 one_frame, header_spread_multiple_buf: HEADERS "salut", cut at every
// octet, including between type and length.
#[test]
fn headers_cut_anywhere() {
    let wire = frame(1, b"salut");
    let found = accepted(&wire, wire.len());
    assert!(matches!(found.payload, Payload::Headers(span) if bytes(&wire, span) == b"salut"));
}

// h3 varint_spread_multiple_buf: a 5120-octet HEADERS payload, whose
// length takes two octets, cut inside the length and everywhere else.
#[test]
fn a_length_cut_inside_its_integer() {
    let payload = b"salut".repeat(1024);
    let wire = frame(1, &payload);
    assert_eq!(wire[1] >> 6, 1, "a two-octet length");
    let found = accepted(&wire, wire.len());
    assert_eq!(found.header.length.value, 5120);
    assert!(matches!(found.payload, Payload::Headers(span) if bytes(&wire, span) == payload));
}

// h3 incomplete_frame, poll_next_incomplete_frame, poll_data_unexpected_end:
// HEADERS one octet short, and DATA of length 4 with one octet.
#[test]
fn a_frame_one_octet_short() {
    let wire = frame(1, b"salut");
    cut_short(&wire[..wire.len() - 1]);
    let mut data = Vec::new();
    varint(0, &mut data);
    varint(4, &mut data);
    data.push(b'b');
    cut_short(&data);
}

/// Reads frames one after another from `wire`, resetting the reader
/// after each, until the octets end; gives each frame, and how the input
/// ended: `Ok` cleanly between frames, `Err` inside one.
fn frames(wire: &[u8]) -> (Vec<Frame>, Result<(), Error>) {
    let mut found = Vec::new();
    let mut parser = Frame::parser();
    let mut at = 0;
    loop {
        let mut piece = Piece::new(&wire[at..]);
        parser.step(Time(0), &mut piece);
        let used = piece.start();
        match parser.next() {
            Some(Ok(fed)) => {
                // Spans count from the first octet fed since the reset.
                found.push(Frame::shifted(fed.found(), at).expect("shifted"));
                at += used;
                parser.reset();
            }
            Some(Err(error)) => return (found, Err(error)),
            None => {
                assert_eq!(at + used, wire.len());
                return (found, parser.end());
            }
        }
    }
}

// h3 two_frames_then_incomplete, poll_full_request: HEADERS, DATA "body",
// then trailing HEADERS, whole and one octet short.
#[test]
fn a_request_stream_of_frames() {
    let mut wire = frame(1, b"header");
    wire.extend(frame(0, b"body"));
    wire.extend(frame(1, b"trailer"));
    let (found, end) = frames(&wire);
    assert_eq!(end, Ok(()));
    assert_eq!(found.len(), 3);
    assert!(matches!(found[0].payload, Payload::Headers(span) if bytes(&wire, span) == b"header"));
    assert!(matches!(found[1].payload, Payload::Data(span) if bytes(&wire, span) == b"body"));
    assert!(matches!(found[2].payload, Payload::Headers(span) if bytes(&wire, span) == b"trailer"));
    let (found, end) = frames(&wire[..wire.len() - 1]);
    assert_eq!(found.len(), 2);
    assert!(end.is_err());
}

// h3 poll_data_ignores_unknown_frames: two reserved-type frames (one
// empty, one of six octets) before DATA "body".
#[test]
fn reserved_frames_before_data() {
    let grease = 0x21 + 7 * 0x1f;
    let mut wire = frame(grease, &[]);
    wire.extend(frame(grease, b"grease"));
    wire.extend(frame(0, b"body"));
    let (found, end) = frames(&wire);
    assert_eq!(end, Ok(()));
    assert_eq!(found.len(), 3);
    for unknown in &found[..2] {
        assert!(is_reserved(unknown.header.kind.value));
        assert!(matches!(unknown.payload, Payload::Unknown(_)));
    }
    assert!(matches!(found[2].payload, Payload::Data(span) if bytes(&wire, span) == b"body"));
}

// ===== stream.rs: WriteBuf =====

fn stream_header(wire: &[u8]) -> (StreamHeader, usize) {
    let mut parser = StreamHeader::parser();
    let mut piece = Piece::new(wire);
    parser.step(Time(0), &mut piece);
    match parser.next() {
        Some(Ok(fed)) => (fed.found(), piece.start()),
        other => panic!("{wire:02x?}: {other:?}"),
    }
}

// h3 write_buf_encode_streamtype, write_buf_encode_frame,
// write_buf_encode_streamtype_then_frame: the encoder stream type (0x02,
// RFC 9204 section 4.2) and then GOAWAY 2.
#[test]
fn stream_type_then_goaway() {
    let wire = [2, 7, 1, 2];
    let (header, used) = stream_header(&wire);
    assert_eq!((header.kind.value, header.push_id, used), (2, None, 1));
    let found = round_trip(&wire[used..]);
    assert!(matches!(found.payload, Payload::Goaway(id) if id.value == 2));
}

// Section 6.2.2: a push stream's type is followed by its push ID. Section
// 6.2: other types, known or not, have none, so h3's WebTransport type
// (0x54, write_wt_uni_header) is a type to us and its session ID is the
// stream's data.
#[test]
fn push_and_unknown_stream_types() {
    let (push, used) = stream_header(&[1, 0x40, 0x86]);
    assert_eq!(push.kind.value, 1);
    assert_eq!(push.push_id.map(|id| id.value), Some(134));
    assert_eq!(used, 3);
    let (unknown, used) = stream_header(&[0x40, 0x54, 5]);
    assert_eq!((unknown.kind.value, unknown.push_id, used), (0x54, None, 2));
}

// h3 write_buf_advances and write_buf_advance_jumps_header_and_payload_start:
// the encoder stream type and DATA "hey" written in pieces of every size
// read back the same.
#[test]
fn data_written_in_pieces() {
    let wire = [2, 0, 3, b'h', b'e', b'y'];
    let (_, used) = stream_header(&wire);
    let found = round_trip(&wire[used..]);
    assert!(matches!(found.payload, Payload::Data(span) if bytes(&wire[used..], span) == b"hey"));
}
