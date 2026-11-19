mod support;

use fictionet_core::Time;
use fictionet_engine_quic_shape::*;
use support::*;

fn accepted(receiver: &mut Conn, sender: &mut Conn, number: u8, frames: &[u8]) {
    let mut packet = protected_frames(sender, number, frames);
    assert!(
        receiver
            .receive(&mut packet, Time(100 + u64::from(number)))
            .is_ok()
    );
    assert!(matches!(receiver.phase, State::Confirmed));
}

fn closes(receiver: &mut Conn, sender: &mut Conn, number: u8, frames: &[u8], expected: Error) {
    let mut packet = protected_frames(sender, number, frames);
    match receiver.receive(&mut packet, Time(100 + u64::from(number))) {
        Err(ReceiveError::Close(actual)) => assert_eq!(
            std::mem::discriminant(&actual),
            std::mem::discriminant(&expected)
        ),
        _ => panic!("expected the required transport error"),
    }
    assert!(matches!(receiver.phase, State::Closing));
}

/// Ports quiche tests.rs streamio and stream_send_on_32bit_arch.
/// RFC 9000 sections 2.2, 4.1 and 19.8 require the transmitted data and final offset.
#[test]
fn stream_data_and_fin_survive_protected_transmission() {
    let (mut client, mut server) = pair();
    client.streams.max_data_peer = (1_u64 << 32) + 5;
    let row = client.streams.open_local(4).unwrap();
    let data = b"a stream payload";
    let mut packet = vec![0; 1452];
    let length = client
        .send_stream(&mut packet, row, data, true, Time(1))
        .ok()
        .unwrap();
    packet.truncate(length);
    let mut plaintext = packet.clone();
    let opened = open_packet(
        server.application_read.as_ref().unwrap(),
        &mut plaintext,
        9,
        None,
        false,
    )
    .ok()
    .unwrap();
    let payload = &plaintext[opened.start..opened.start + opened.payload];
    let mut at = 0;
    let mut recovered = vec![None; data.len()];
    let mut saw_fin = false;
    while at < payload.len() {
        let (kind, next) = read_varint(payload, at).unwrap();
        at = next;
        match kind {
            0 | 1 => {}
            8..=15 => {
                let (id, next) = read_varint(payload, at).unwrap();
                at = next;
                assert_eq!(id, 4);
                let offset = if kind & 4 != 0 {
                    let (offset, next) = read_varint(payload, at).unwrap();
                    at = next;
                    offset as usize
                } else {
                    0
                };
                let size = if kind & 2 != 0 {
                    let (size, next) = read_varint(payload, at).unwrap();
                    at = next;
                    size as usize
                } else {
                    payload.len() - at
                };
                assert!(offset + size <= data.len());
                for index in 0..size {
                    assert_eq!(payload[at + index], data[offset + index]);
                    recovered[offset + index] = Some(payload[at + index]);
                }
                at += size;
                if kind & 1 != 0 {
                    assert_eq!(offset + size, data.len());
                    saw_fin = true;
                }
            }
            _ => panic!("unexpected frame in fresh stream send"),
        }
    }
    assert_eq!(
        recovered.into_iter().collect::<Option<Vec<_>>>().unwrap(),
        data
    );
    assert!(saw_fin);
    assert!(server.receive(&mut packet, Time(2)).is_ok());
    let received = server.streams.find(4);
    assert!(server.streams.fin_known[received]);
    assert_eq!(server.streams.final_size[received], data.len() as u64);
    assert_eq!(client.streams.send_high[row], data.len() as u64);
}

/// Ports quiche tests.rs empty_stream_frame; RFC 9000 sections 4.5 and 19.8.
#[test]
fn empty_fin_locks_the_final_offset() {
    let (mut client, mut server) = pair();
    accepted(
        &mut server,
        &mut client,
        0,
        &stream_frame(4, 0, b"abcde", false),
    );
    accepted(&mut server, &mut client, 1, &stream_frame(4, 5, b"", true));
    let row = server.streams.find(4);
    assert!(server.streams.fin_known[row]);
    assert_eq!(server.streams.final_size[row], 5);
    let mut packet = protected_frames(&mut client, 2, &stream_frame(4, 15, b"", true));
    assert!(matches!(
        server.receive(&mut packet, Time(102)),
        Ok(_) | Err(ReceiveError::Close(Error::FinalSize))
    ));
    assert_eq!(server.streams.final_size[row], 5);
}

/// Ports quiche tests.rs max_stream_data_receive_uni; RFC 9000 section 19.10.
#[test]
#[ignore = "difftest finding PENDING: MAX_STREAM_DATA on a receive only stream is accepted"]
fn max_stream_data_cannot_grant_sending_on_a_receive_only_stream() {
    let (mut client, mut server) = pair();
    accepted(
        &mut server,
        &mut client,
        0,
        &stream_frame(2, 0, b"hello", false),
    );
    closes(
        &mut server,
        &mut client,
        1,
        &frame(0x11, &[2, 1024]),
        Error::StreamState,
    );
}

/// Ports quiche tests.rs empty_payload; RFC 9000 section 12.4.
#[test]
fn authenticated_packet_requires_a_frame() {
    let (mut client, mut server) = pair();
    let mut packet = vec![0; 1 + 8 + 4 + TAG];
    packet[0] = 0x43;
    packet[1..9].copy_from_slice(&server.local_cid[..8]);
    assert!(matches!(
        seal_packet(
            client.application_write.as_mut().unwrap(),
            &mut packet,
            9,
            4,
            0,
            0
        ),
        Sealed::Done
    ));
    assert!(matches!(
        server.receive(&mut packet, Time(1)),
        Err(ReceiveError::Close(Error::ProtocolViolation))
    ));
}

/// Ports quiche tests.rs flow_control_limit; RFC 9000 sections 4.1 and 19.8.
#[test]
fn separate_streams_share_connection_credit() {
    let (mut client, mut server) = pair();
    server.streams.max_data_local = 30;
    server.streams.initial_recv_max = 15;
    let mut frames = stream_frame(0, 0, &[9; 15], false);
    frames.extend(stream_frame(4, 0, &[8; 15], false));
    accepted(&mut server, &mut client, 0, &frames);
    assert_eq!(server.streams.recv_high[server.streams.find(4)], 15);
    closes(
        &mut server,
        &mut client,
        1,
        &stream_frame(8, 0, b"x", false),
        Error::FlowControl,
    );
}

/// Ports quiche tests.rs flow_control_limit_dup; RFC 9000 section 4.1.
#[test]
fn overlapping_frames_charge_only_the_highest_offset() {
    let (mut client, mut server) = pair();
    server.streams.max_data_local = 30;
    server.streams.initial_recv_max = 15;
    let mut frames = stream_frame(0, 0, &[1; 14], false);
    frames.extend(stream_frame(0, 0, &[1; 15], false));
    frames.extend(stream_frame(8, 0, &[2; 15], false));
    accepted(&mut server, &mut client, 0, &frames);
    assert_eq!(server.streams.recv_high[server.streams.find(0)], 15);
    assert_eq!(server.streams.recv_high[server.streams.find(8)], 15);
    closes(
        &mut server,
        &mut client,
        1,
        &stream_frame(4, 0, b"x", false),
        Error::FlowControl,
    );
}

/// Ports quiche tests.rs stream_flow_control_limit_bidi and stream_flow_control_limit_uni.
/// RFC 9000 section 4.1 requires FLOW_CONTROL_ERROR for exceeding stream credit.
#[test]
fn both_stream_directions_enforce_receive_credit() {
    for (id, limit) in [(4, 15), (2, 10)] {
        let (mut client, mut server) = pair();
        server.streams.initial_recv_max = limit;
        closes(
            &mut server,
            &mut client,
            0,
            &stream_frame(id, 0, &vec![3; limit as usize + 1], true),
            Error::FlowControl,
        );
    }
}

/// Ports quiche tests.rs stream_limit_bidi and stream_limit_uni; RFC 9000 section 4.6.
#[test]
fn peer_stream_ids_cannot_exceed_advertised_counts() {
    for kind in [0, 2] {
        let (mut client, mut server) = pair();
        accepted(
            &mut server,
            &mut client,
            0,
            &stream_frame(12 + kind, 0, b"in range", false),
        );
        assert!(server.streams.find(12 + kind) < STREAMS);
        closes(
            &mut server,
            &mut client,
            1,
            &stream_frame(16 + kind, 0, b"exceeds", false),
            Error::StreamLimit,
        );
    }
}

/// Ports quiche tests.rs stream_limit_max_bidi and stream_limit_max_uni.
/// RFC 9000 section 19.11 permits 2 to the power 60 streams and rejects larger counts.
#[test]
#[ignore = "difftest finding PENDING: MAX_STREAMS frames are unsupported"]
fn max_streams_wire_boundary_is_validated() {
    for kind in [0x12, 0x13] {
        let (mut client, mut server) = pair();
        accepted(&mut server, &mut client, 0, &frame(kind, &[1 << 60]));
        closes(
            &mut server,
            &mut client,
            1,
            &frame(kind, &[(1 << 60) + 1]),
            Error::FrameEncoding,
        );
    }
}

/// Ports quiche tests.rs streams_blocked_max_bidi and streams_blocked_max_uni.
/// RFC 9000 section 19.14 permits two errors above 2 to the power 60.
#[test]
#[ignore = "difftest finding PENDING: STREAMS_BLOCKED frames are unsupported"]
fn streams_blocked_wire_boundary_is_validated() {
    for kind in [0x16, 0x17] {
        let (mut client, mut server) = pair();
        accepted(&mut server, &mut client, 0, &frame(kind, &[1 << 60]));
        let mut packet = protected_frames(&mut client, 1, &frame(kind, &[(1 << 60) + 1]));
        assert!(matches!(
            server.receive(&mut packet, Time(101)),
            Err(ReceiveError::Close(
                Error::FrameEncoding | Error::StreamLimit
            ))
        ));
    }
}

/// Ports quiche tests.rs stream_data_overlap and stream_data_overlap_with_reordering.
/// RFC 9000 sections 2.2 and 4.1 allow duplicate bytes without spending credit twice.
#[test]
fn reordered_overlap_preserves_the_stream_extent() {
    for offsets in [[0, 3, 6], [0, 6, 3]] {
        let (mut client, mut server) = pair();
        server.streams.initial_recv_max = 11;
        server.streams.max_data_local = 11;
        for (number, offset) in offsets.into_iter().enumerate() {
            accepted(
                &mut server,
                &mut client,
                number as u8,
                &stream_frame(0, offset, b"aaaaa", false),
            );
        }
        let row = server.streams.find(0);
        assert_eq!(server.streams.recv_high[row], 11);
        accepted(&mut server, &mut client, 3, &stream_frame(0, 11, b"", true));
        assert!(server.streams.fin_known[row]);
        assert_eq!(server.streams.final_size[row], 11);
    }
}

/// Ports quiche tests.rs reset_stream_flow_control; RFC 9000 sections 4.4 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM final size is not charged to connection credit"]
fn reset_final_size_consumes_connection_credit() {
    let (mut client, mut server) = pair();
    server.streams.max_data_local = 30;
    server.streams.initial_recv_max = 100;
    accepted(
        &mut server,
        &mut client,
        0,
        &stream_frame(0, 0, &[1; 15], false),
    );
    closes(
        &mut server,
        &mut client,
        1,
        &frame(4, &[4, 42, 16]),
        Error::FlowControl,
    );
}

/// Ports quiche tests.rs reset_stream_flow_control_stream; RFC 9000 sections 4.4 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM final size is not checked against stream credit"]
fn reset_final_size_cannot_exceed_stream_credit() {
    let (mut client, mut server) = pair();
    server.streams.initial_recv_max = 15;
    closes(
        &mut server,
        &mut client,
        0,
        &frame(4, &[4, 42, 16]),
        Error::FlowControl,
    );
}

fn reset_after_received_prefix(prefix: &[u8]) {
    let (mut client, mut server) = pair();
    client.streams.open_local(0).unwrap();
    accepted(
        &mut server,
        &mut client,
        0,
        &stream_frame(0, 0, prefix, false),
    );
    let row = server.streams.find(0);
    let mut packet = [0; 1452];
    let length = server
        .send_stream(&mut packet, row, b"", true, Time(101))
        .ok()
        .unwrap();
    assert!(client.receive(&mut packet[..length], Time(102)).is_ok());
    assert!(server.streams.send_fin_known[row]);
    for number in [1, 2] {
        accepted(&mut server, &mut client, number, &frame(4, &[0, 42, 5]));
        assert_eq!(server.streams.recv_high[row], 5);
        assert_eq!(server.streams.final_size[row], 5);
        assert!(server.streams.fin_known[row]);
        assert_eq!(server.streams.data_received, 5);
        assert_eq!(server.streams.send_high[row], 0);
        assert!(server.streams.send_fin_known[row]);
    }
}

/// Ports quiche tests.rs reset_stream_data_recvd; RFC 9000 sections 3.2, 4.4 and 19.4.
/// Covers received offsets and duplicate reset accounting; application read notifications need an API.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM after all stream bytes closes Unsupported"]
fn reset_after_all_bytes_preserves_final_size_and_opposite_fin() {
    reset_after_received_prefix(b"hello");
}

/// Ports quiche tests.rs reset_stream_data_not_recvd; RFC 9000 sections 3.2, 4.4 and 19.4.
/// Covers a reset that accounts for missing bytes; application reset delivery needs an API.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM accounting for missing bytes closes Unsupported"]
fn reset_after_partial_data_accounts_for_missing_bytes_once() {
    reset_after_received_prefix(b"h");
}

/// Ports quiche tests.rs invalid_packet; RFC 9000 section 12.2 and RFC 9001 section 5.5.
#[test]
fn unauthenticated_packets_leave_the_connection_usable() {
    let (mut client, mut server) = pair();
    let mut packet = protected_frames(&mut client, 0, &[1]);
    *packet.last_mut().unwrap() ^= 1;
    assert!(matches!(
        server.receive(&mut packet, Time(1)),
        Err(ReceiveError::Discard(Discard::Authentication))
    ));
    assert!(matches!(server.phase, State::Confirmed));
    assert!(!server.application.received_any);
    accepted(
        &mut server,
        &mut client,
        1,
        &stream_frame(0, 0, b"valid", true),
    );
    assert_eq!(server.streams.final_size[server.streams.find(0)], 5);
}

/// Ports quiche tests.rs recv_empty_buffer; RFC 9000 section 12.2.
#[test]
fn empty_datagram_is_discarded_without_a_close() {
    let (_, mut server) = pair();
    assert!(matches!(
        server.receive(&mut [], Time(1)),
        Err(ReceiveError::Discard(Discard::Short))
    ));
    assert!(matches!(server.phase, State::Confirmed));
    assert!(!server.application.received_any);
}

/// Ports quiche tests.rs flow_control_limit_send; RFC 9000 section 4.1.
#[test]
fn sending_cannot_exceed_connection_credit() {
    let (mut client, mut server) = pair();
    client.streams.max_data_peer = 30;
    client.streams.initial_send_max = 15;
    for id in [0, 4] {
        let row = client.streams.open_local(id).unwrap();
        let mut packet = send_at(&mut client, row, &[9; 15], Time(1));
        assert!(server.receive(&mut packet, Time(2)).is_ok());
        assert_eq!(server.streams.recv_high[server.streams.find(id)], 15);
    }
    let row = client.streams.open_local(8).unwrap();
    assert!(matches!(
        client.send_stream(&mut [0; 1452], row, b"x", false, Time(3)),
        Err(SendRefusal::Blocked)
    ));
    assert_eq!(client.streams.send_high[row], 0);
}

/// Ports quiche tests.rs stream_zero_length_fin and stream_zero_length_fin_deferred_collection.
/// RFC 9000 sections 3.1, 3.2 and 19.8 permit empty FINs independently in each direction.
#[test]
fn zero_length_fin_closes_each_direction_independently() {
    for prefix in [b"".as_slice(), b"fifteen letters"] {
        let (mut client, mut server) = pair();
        let client_row = client.streams.open_local(4).unwrap();
        if !prefix.is_empty() {
            let mut packet = send_at(&mut client, client_row, prefix, Time(0));
            assert!(server.receive(&mut packet, Time(1)).is_ok());
        }
        let mut out = [0; 1452];
        let length = client
            .send_stream(&mut out, client_row, b"", true, Time(1))
            .ok()
            .unwrap();
        assert!(server.receive(&mut out[..length], Time(2)).is_ok());
        let server_row = server.streams.find(4);
        assert!(server.streams.fin_known[server_row]);
        assert_eq!(server.streams.final_size[server_row], prefix.len() as u64);
        let length = server
            .send_stream(&mut out, server_row, b"", true, Time(3))
            .ok()
            .unwrap();
        assert!(client.receive(&mut out[..length], Time(4)).is_ok());
        assert!(client.streams.fin_known[client_row]);
        assert_eq!(client.streams.final_size[client_row], 0);
        let duplicate_number = client.application.next as u8;
        accepted(
            &mut server,
            &mut client,
            duplicate_number,
            &stream_frame(4, prefix.len() as u64, b"", true),
        );
        assert!(server.streams.fin_known[server_row]);
    }
}
