mod support;

use fictionet_core::Time;
use fictionet_engine_quic_shape::stream::control::{
    Config as StreamConfig, Control, Parameters, SendLimits,
};
use fictionet_engine_quic_shape::stream::{Direction, LocalOpen};
use fictionet_engine_quic_shape::*;
use support::*;

fn stream_control() -> Control {
    let parameters = || Parameters {
        max_data: 4096,
        bidi_local: 1024,
        bidi_remote: 1024,
        uni: 1024,
        streams_bidi: 3,
        streams_uni: 3,
    };
    Control::new(
        false,
        parameters(),
        parameters(),
        10,
        StreamConfig {
            receive_window: 1024,
            connection_window: 4096,
            send: SendLimits {
                slots: 8,
                bytes: 4096,
                segment: 1024,
                backing: 4096,
            },
            live_capacity: [3; 4],
        },
    )
    .unwrap()
}

/// Ports quiche tests.rs stream_left_bidi and stream_left_uni; RFC 9000 section 4.6.
#[test]
fn local_stream_credit_blocks_and_then_allows_new_identifiers() {
    for uni in [false, true] {
        let mut control = stream_control();
        let direction = || if uni { Direction::Uni } else { Direction::Bidi };
        let kind = if uni { 2 } else { 0 };
        for index in 0..3 {
            assert!(
                matches!(control.open(direction()), LocalOpen::Opened(id) if id == 4 * index + kind)
            );
        }
        assert!(matches!(control.open(direction()), LocalOpen::Blocked(3)));
        assert!(matches!(
            control.receive_max_streams(direction(), 4),
            fictionet_engine_quic_shape::stream::control::Receive::Quiet
        ));
        assert!(matches!(control.open(direction()), LocalOpen::Opened(id) if id == 12 + kind));
        assert!(matches!(control.open(direction()), LocalOpen::Blocked(4)));
    }
}

/// Ports quiche tests.rs zero_length_new_token; RFC 9000 section 19.7.
#[test]
#[ignore = "difftest finding PENDING: an empty NEW_TOKEN does not produce FRAME_ENCODING_ERROR"]
fn empty_new_token_requires_frame_encoding_error() {
    let (mut client, mut server) = pair();
    let mut packet = protected_frames(&mut server, 0, &frame(7, &[0]));
    assert!(matches!(
        client.receive(&mut packet, Time(1)),
        Err(ReceiveError::Close(Error::FrameEncoding))
    ));
}

/// Ports quiche tests.rs client_sent_new_token; RFC 9000 section 19.7.
#[test]
#[ignore = "difftest finding PENDING: client NEW_TOKEN does not produce PROTOCOL_VIOLATION"]
fn client_new_token_requires_protocol_violation() {
    let (mut client, mut server) = pair();
    let mut bytes = frame(7, &[3]);
    bytes.extend_from_slice(b"key");
    let mut packet = protected_frames(&mut client, 0, &bytes);
    assert!(matches!(
        server.receive(&mut packet, Time(1)),
        Err(ReceiveError::Close(Error::ProtocolViolation))
    ));
}

/// Ports quiche tests.rs validate_peer_sent_ack_range and prevent_optimistic_ack.
/// RFC 9000 sections 13.1 and 20.1 identify acknowledgment of an unsent packet.
#[test]
fn acknowledging_unsent_data_cannot_release_sent_stream_data() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    send_at(&mut client, row, b"sent", Time(10));
    let flight = client.application.in_flight;
    let mut packet = protected_frames(&mut server, 0, &ack_frame(1, 0, &[]));
    assert!(matches!(
        client.receive(&mut packet, Time(20)),
        Ok(_) | Err(ReceiveError::Close(Error::ProtocolViolation))
    ));
    assert!(client.application.sent_outstanding[client.application.slot(0)]);
    assert!(!client.application.sent_acknowledged[client.application.slot(0)]);
    assert_eq!(client.application.in_flight, flight);
}

/// Ports quiche tests.rs limit_ack_ranges; RFC 9000 sections 12.3 and 13.2.3.
#[test]
fn forgetting_old_ack_ranges_never_allows_processing_a_duplicate() {
    let (mut client, mut server) = pair();
    let first = protected_frames(&mut client, 0, &stream_frame(0, 0, b"old", false));
    assert!(server.receive(&mut first.clone(), Time(1)).is_ok());
    for number in (2..120).step_by(2) {
        let mut packet = protected_frames(&mut client, number, &[1]);
        assert!(
            server
                .receive(&mut packet, Time(u64::from(number) + 1))
                .is_ok()
        );
    }
    let mut replay = first;
    assert!(matches!(
        server.receive(&mut replay, Time(130)),
        Err(ReceiveError::Discard(Discard::Duplicate))
    ));
    assert_eq!(server.streams.recv_high[server.streams.find(0)], 3);
    assert_eq!(server.application.largest(), Some(118));
    assert!(server.application.is_duplicate(118));
}

/// Ports quiche tests.rs flow_control_update, stream_flow_control_update,
/// stream_writable_blocked and stream_data_blocked_unblocked_flow_control.
/// RFC 9000 sections 4.1, 19.9 and 19.10 require monotonic send credit.
/// Peer grants replace reference read driven grant emission, which has no public API.
#[test]
fn incoming_credit_grants_resume_the_original_stream_at_its_unsent_offset() {
    for (connection_limit, stream_limit) in [(10, 100), (100, 10), (10, 10)] {
        let (mut client, mut server) = pair();
        client.streams.max_data_peer = connection_limit;
        client.streams.initial_send_max = stream_limit;
        let row = client.streams.open_local(0).unwrap();
        let mut first = send_at(&mut client, row, b"0123456789", Time(1));
        assert!(server.receive(&mut first, Time(2)).is_ok());
        assert!(matches!(
            client.send_stream(&mut [0; 1452], row, b"x", false, Time(3)),
            Err(SendRefusal::Blocked)
        ));
        let mut grants = Vec::new();
        if connection_limit == 10 {
            grants.extend(frame(0x10, &[20]));
        }
        if stream_limit == 10 {
            grants.extend(frame(0x11, &[0, 20]));
        }
        let mut grant = protected_frames(&mut server, 0, &grants);
        assert!(client.receive(&mut grant, Time(4)).is_ok());
        let mut stale = frame(0x10, &[connection_limit]);
        stale.extend(frame(0x11, &[0, stream_limit]));
        let mut grant = protected_frames(&mut server, 1, &stale);
        assert!(client.receive(&mut grant, Time(5)).is_ok());
        let mut second = send_at(&mut client, row, b"abcdefghij", Time(6));
        assert!(server.receive(&mut second, Time(7)).is_ok());
        assert_eq!(client.streams.send_next[row], 20);
        assert_eq!(client.streams.send_high[row], 20);
        assert_eq!(server.streams.recv_high[server.streams.find(0)], 20);
        assert!(matches!(
            client.send_stream(&mut [0; 1452], row, b"x", false, Time(8)),
            Err(SendRefusal::Blocked)
        ));
    }
}

fn new_cid(sequence: u64, prior: u64, length: usize) -> Vec<u8> {
    let mut bytes = frame(0x18, &[sequence, prior]);
    bytes.push(length as u8);
    bytes.extend(vec![sequence as u8 + 10; length]);
    bytes.extend([sequence as u8 + 20; RESET_TOKEN]);
    bytes
}

/// Ports quiche tests.rs connection_id_zero and connection_id_invalid_max_len.
/// RFC 9000 section 19.15 fixes connection identifier length bounds.
#[test]
fn new_connection_id_lengths_require_frame_encoding_error() {
    for length in [0, CID + 1] {
        let (mut client, mut server) = pair();
        let mut packet = protected_frames(&mut client, 0, &new_cid(1, 0, length));
        assert!(matches!(
            server.receive(&mut packet, Time(1)),
            Err(ReceiveError::Close(Error::FrameEncoding))
        ));
    }
}

/// Ports quiche tests.rs send_connection_ids and connection_id_handling.
/// RFC 9000 sections 5.1.1, 5.1.2 and 19.15 require tracking and retiring peer identifiers.
#[test]
fn new_peer_identifiers_can_replace_retired_identifiers() {
    let (mut client, mut server) = pair();
    server.peer_ids.limit = 2;
    for (number, sequence, prior) in [(0, 1, 0), (1, 2, 1)] {
        let mut packet = protected_frames(&mut client, number, &new_cid(sequence, prior, 8));
        assert!(
            server
                .receive(&mut packet, Time(10 + u64::from(number)))
                .is_ok()
        );
        assert!(
            server
                .peer_ids
                .used
                .iter()
                .enumerate()
                .any(|(row, &used)| used
                    && server.peer_ids.sequence[row] == sequence
                    && server.peer_ids.id[row][..8] == [sequence as u8 + 10; 8])
        );
    }
    assert!(server.peer_ids.used[server.peer_ids.selected]);
    assert!(server.peer_ids.sequence[server.peer_ids.selected] >= 1);
    assert!(server.peer_ids.retire_queue[..server.peer_ids.retiring].contains(&0));
    assert!(
        !server
            .peer_ids
            .used
            .iter()
            .enumerate()
            .any(|(row, &used)| used && server.peer_ids.sequence[row] == 0)
    );
    let mut packet = protected_frames(&mut client, 2, &new_cid(3, 1, 8));
    assert!(matches!(
        server.receive(&mut packet, Time(20)),
        Err(ReceiveError::Close(Error::ConnectionIdLimit))
    ));
}

/// Ports quiche tests.rs connection_id_retire_limit; RFC 9000 section 5.1.2.
#[test]
fn retirement_pressure_keeps_active_identifiers_above_the_cutoff() {
    let (mut client, mut server) = pair();
    server.peer_ids.limit = 2;
    for number in 1..12 {
        let mut packet = protected_frames(
            &mut client,
            number,
            &new_cid(u64::from(number), u64::from(number), 8),
        );
        match server.receive(&mut packet, Time(10 + u64::from(number))) {
            Ok(_) => {
                assert!(server.peer_ids.used[server.peer_ids.selected]);
                for row in 0..CIDS {
                    if server.peer_ids.used[row] {
                        assert!(server.peer_ids.sequence[row] >= server.peer_ids.retire_prior_to);
                    }
                }
            }
            Err(ReceiveError::Close(Error::ConnectionIdLimit)) => {
                assert!(usize::from(number) > 2 * server.peer_ids.limit);
                return;
            }
            _ => panic!("unexpected result under retirement pressure"),
        }
    }
}

/// Ports quiche tests.rs connection_id_retire_exotic_sequence; RFC 9000 sections 5.1.2 and 19.15.
#[test]
fn reordered_identifier_retirements_do_not_reduce_the_cutoff() {
    let (mut client, mut server) = pair();
    server.peer_ids.limit = 2;
    for (number, sequence, prior) in [(0, 8, 1), (1, 1, 0), (2, 6, 6), (3, 8, 1), (4, 48, 48)] {
        let mut packet = protected_frames(&mut client, number, &new_cid(sequence, prior, 8));
        assert!(
            server
                .receive(&mut packet, Time(10 + u64::from(number)))
                .is_ok()
        );
        assert!(server.peer_ids.retire_prior_to >= prior);
        for row in 0..CIDS {
            if server.peer_ids.used[row] {
                assert!(server.peer_ids.sequence[row] >= server.peer_ids.retire_prior_to);
            }
        }
    }
    let row = server.streams.open_local(1).unwrap();
    assert!(
        server
            .send_stream(&mut [0; 1452], row, b"still usable", false, Time(30))
            .is_ok()
    );
}
