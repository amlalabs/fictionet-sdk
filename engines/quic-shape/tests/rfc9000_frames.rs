//! RFC 9000 frames of 1-RTT packets beyond the quiche ports: CRYPTO after
//! the handshake, unknown frame types, and what STOP_SENDING, MAX_STREAMS,
//! PATH_CHALLENGE and CONNECTION_CLOSE leave behind.

mod support;

use fictionet_core::Time;
use fictionet_engine_quic_shape::*;
use support::*;

fn receive(
    receiver: &mut Conn,
    sender: &mut Conn,
    number: u8,
    frames: &[u8],
) -> Result<Received, ReceiveError> {
    let mut packet = protected_frames(sender, number, frames);
    receiver.receive(&mut packet, Time(100 + u64::from(number)))
}

fn crypto_frame(offset: u64, data: &[u8]) -> Vec<u8> {
    let mut bytes = frame(6, &[offset, data.len() as u64]);
    bytes.extend_from_slice(data);
    bytes
}

fn read_all_crypto(conn: &mut Conn) -> Vec<u8> {
    let mut out = [0; 2 * CRYPTO_BUFFER];
    let n = conn.read_crypto(&mut out);
    out[..n].to_vec()
}

/// RFC 9000 section 19.6 and RFC 9001 section 4.1.3: after the handshake a
/// server sends NewSessionTicket in CRYPTO frames of 1-RTT packets. The
/// client buffers them, out of order too, and TLS reads them in order.
#[test]
fn crypto_in_one_rtt_reaches_tls_in_order() {
    let (mut client, mut server) = pair();
    let ticket = b"new session ticket message";
    let received = receive(
        &mut client,
        &mut server,
        0,
        &crypto_frame(10, &ticket[10..]),
    );
    assert!(matches!(received, Ok(r) if r.summary.eliciting));
    assert!(matches!(client.phase, State::Confirmed));
    assert!(read_all_crypto(&mut client).is_empty());
    assert!(receive(&mut client, &mut server, 1, &crypto_frame(0, &ticket[..10])).is_ok());
    assert_eq!(read_all_crypto(&mut client), ticket);
    // RFC 9000 section 2.2: data TLS has read is a duplicate.
    assert!(receive(&mut client, &mut server, 2, &crypto_frame(0, b"different!")).is_ok());
    assert!(read_all_crypto(&mut client).is_empty());
}

/// RFC 9000 sections 2.2 and 19.6: the first copy of a CRYPTO byte is kept.
#[test]
fn crypto_overlap_keeps_the_first_copy() {
    let (mut client, mut server) = pair();
    let mut frames = crypto_frame(2, b"cdef");
    frames.extend(crypto_frame(0, b"abXXXXgh"));
    assert!(receive(&mut client, &mut server, 0, &frames).is_ok());
    assert_eq!(read_all_crypto(&mut client), b"abcdefgh");
}

/// RFC 9000 section 7.5: once the handshake is complete, a CRYPTO frame the
/// buffer cannot hold may be discarded with every later one, without
/// closing the connection. The bytes already held stay readable.
#[test]
fn crypto_beyond_the_buffer_is_discarded_after_the_handshake() {
    let (mut client, mut server) = pair();
    assert!(receive(&mut client, &mut server, 0, &crypto_frame(0, b"held")).is_ok());
    let far = crypto_frame(CRYPTO_BUFFER as u64, b"past the window");
    assert!(receive(&mut client, &mut server, 1, &far).is_ok());
    assert!(matches!(client.phase, State::Confirmed));
    assert!(receive(&mut client, &mut server, 2, &crypto_frame(4, b"later")).is_ok());
    assert_eq!(read_all_crypto(&mut client), b"held");
}

/// RFC 9000 section 19.6: a CRYPTO frame that ends at 2^62 or later, or
/// whose length runs past the packet, is FRAME_ENCODING_ERROR.
#[test]
fn crypto_extent_is_validated() {
    let (mut client, mut server) = pair();
    let past = crypto_frame((1 << 62) - 2, b"xyz");
    assert!(matches!(
        receive(&mut client, &mut server, 0, &past),
        Err(ReceiveError::Close(Error::FrameEncoding))
    ));
    let (mut client, mut server) = pair();
    let mut short = frame(6, &[0, 9]);
    short.extend_from_slice(b"four");
    assert!(matches!(
        receive(&mut client, &mut server, 0, &short),
        Err(ReceiveError::Close(Error::FrameEncoding))
    ));
}

/// RFC 9000 section 12.4: "An endpoint MUST treat the receipt of a frame of
/// unknown type as a connection error of type FRAME_ENCODING_ERROR." Frame
/// types are variable-length integers, so unknown types also come in longer
/// encodings; a defined type in a longer encoding than necessary MAY be
/// PROTOCOL_VIOLATION.
#[test]
fn unknown_frame_types_are_frame_encoding_errors() {
    for bytes in [
        vec![0x1f],
        vec![0x3f],
        vec![0x40, 0x21],
        vec![0x80, 0, 0x01, 0],
    ] {
        let (mut client, mut server) = pair();
        assert!(matches!(
            receive(&mut server, &mut client, 0, &bytes),
            Err(ReceiveError::Close(Error::FrameEncoding))
        ));
        assert!(matches!(server.close_error, Some(Error::FrameEncoding)));
    }
    let (mut client, mut server) = pair();
    assert!(matches!(
        receive(&mut server, &mut client, 0, &[0x40, 0x01]),
        Err(ReceiveError::Close(Error::ProtocolViolation))
    ));
}

/// RFC 9000 sections 3.3 and 3.5: a STOP_SENDING owes a RESET_STREAM with
/// its code, and the stream sends no more STREAM frames.
#[test]
fn stop_sending_owes_a_reset_and_ends_stream_data() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut stream = send_at(&mut client, row, b"before", Time(10));
    assert!(server.receive(&mut stream, Time(11)).is_ok());
    assert!(receive(&mut client, &mut server, 0, &frame(5, &[0, 77])).is_ok());
    assert!(client.streams.reset_owed[row]);
    assert_eq!(client.streams.reset_code[row], 77);
    assert!(matches!(
        client.send_stream(&mut [0; 1452], row, b"after", false, Time(12)),
        Err(SendRefusal::Reset)
    ));
}

/// RFC 9000 sections 3.5 and 19.5: STOP_SENDING for a receive-only stream,
/// or for a local stream not yet opened, is STREAM_STATE_ERROR.
#[test]
fn stop_sending_needs_a_sending_part() {
    for id in [3, 4] {
        let (mut client, mut server) = pair();
        if id == 3 {
            let mut uni =
                protected_frames(&mut server, 0, &stream_frame(3, 0, b"to client", false));
            assert!(client.receive(&mut uni, Time(10)).is_ok());
        }
        assert!(matches!(
            receive(&mut client, &mut server, 1, &frame(5, &[id, 0])),
            Err(ReceiveError::Close(Error::StreamState))
        ));
    }
}

/// RFC 9000 sections 4.6 and 19.11: the peer's MAX_STREAMS raises the
/// count of streams this endpoint may open, and a smaller one is ignored.
#[test]
fn max_streams_raises_the_local_open_limit() {
    let (mut client, mut server) = pair_with(|c| c.local_bidi_limit = 1, |_| {});
    assert!(client.streams.open_local(0).is_some());
    assert!(client.streams.open_local(4).is_none());
    assert!(receive(&mut client, &mut server, 0, &frame(0x12, &[2])).is_ok());
    assert!(receive(&mut client, &mut server, 1, &frame(0x12, &[1])).is_ok());
    assert!(client.streams.open_local(4).is_some());
    assert!(client.streams.open_local(8).is_none());
}

/// RFC 9000 sections 2.1 and 3.2: a frame naming a stream creates it and
/// every lower stream of its type.
#[test]
fn naming_a_stream_creates_the_lower_ones() {
    let (mut client, mut server) = pair();
    assert!(receive(&mut server, &mut client, 0, &frame(0x15, &[8, 0])).is_ok());
    for id in [0, 4, 8] {
        assert!(server.streams.find(id) < STREAMS);
    }
    assert_eq!(server.streams.find(12), STREAMS);
}

/// RFC 9000 sections 8.2.2 and 19.17: each PATH_CHALLENGE owes one
/// PATH_RESPONSE with its data. A packet that would owe more than the
/// connection holds is discarded unprocessed and unacknowledged.
#[test]
fn path_challenges_owe_responses_with_their_data() {
    let (mut client, mut server) = pair();
    for number in 0..PATH_RESPONSES as u8 {
        let mut bytes = vec![0x1a];
        bytes.extend_from_slice(&[number; 8]);
        assert!(receive(&mut server, &mut client, number, &bytes).is_ok());
    }
    let mut over = vec![0x1a];
    over.extend_from_slice(&[0xee; 8]);
    over.extend(stream_frame(0, 0, b"dropped", false));
    let number = PATH_RESPONSES as u8;
    assert!(matches!(
        receive(&mut server, &mut client, number, &over),
        Err(ReceiveError::Discard(Discard::Responses))
    ));
    assert!(!server.application.is_duplicate(u64::from(number)));
    assert_eq!(server.streams.find(0), STREAMS);
    for number in 0..PATH_RESPONSES as u8 {
        assert_eq!(server.take_path_response(), Some([number; 8]));
    }
    assert_eq!(server.take_path_response(), None);
}

/// RFC 9000 section 10.2.2 and the connection spec's `Frames.stop`: after
/// CONNECTION_CLOSE the connection drains, the frames after it are not
/// processed, and nothing more is sent or received.
#[test]
fn connection_close_drains_and_ends_the_packet() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut frames = frame(0x1d, &[7, 0]);
    // Past this endpoint's stream limit: an error if it were processed.
    frames.extend(stream_frame(64, 0, b"after close", false));
    // RFC 9000 section 10.2: three times the PTO of the open connection.
    let pto = client.pto();
    assert!(receive(&mut client, &mut server, 0, &frames).is_ok());
    assert!(matches!(client.phase, State::Draining));
    assert!(client.close_error.is_none());
    assert_eq!(client.timers.deadline(ACK_TIMER), None);
    assert_eq!(client.timers.deadline(LOSS_TIMER), None);
    assert_eq!(
        client.timers.deadline(IDLE_TIMER),
        Some(Time(100 + 3 * pto))
    );
    assert!(matches!(
        client.send_stream(&mut [0; 1452], row, b"x", false, Time(101)),
        Err(SendRefusal::Closed)
    ));
    assert!(matches!(
        receive(&mut client, &mut server, 1, &[1]),
        Err(ReceiveError::Discard(Discard::Closed))
    ));
}

/// RFC 9000 section 19.16: retiring a sequence number never issued is
/// PROTOCOL_VIOLATION, and so is retiring the connection ID the packet
/// arrived with (sequence 0 here).
#[test]
fn retire_connection_id_cannot_retire_the_current_or_unissued_id() {
    for sequence in [0, 1] {
        let (mut client, mut server) = pair();
        assert!(matches!(
            receive(&mut client, &mut server, 0, &frame(0x19, &[sequence])),
            Err(ReceiveError::Close(Error::ProtocolViolation))
        ));
    }
}
