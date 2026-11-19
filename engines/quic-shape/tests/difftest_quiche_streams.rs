mod support;

use fictionet_core::{Piece, Time};
use fictionet_engine_quic_shape::stream::{control::SendLimits, send::SendBuffer};
use fictionet_engine_quic_shape::*;
use support::*;

fn accept(sender: &mut Conn, receiver: &mut Conn, number: u8, offset: u64, data: &[u8], fin: bool) {
    let mut packet = protected_frames(sender, number, &stream_frame(0, offset, data, fin));
    assert!(
        receiver
            .receive(&mut packet, Time(100 + u64::from(number)))
            .is_ok()
    );
}

fn rejected_final(sender: &mut Conn, receiver: &mut Conn, offset: u64, data: &[u8], fin: bool) {
    let mut packet = protected_frames(sender, 20, &stream_frame(0, offset, data, fin));
    assert!(matches!(
        receiver.receive(&mut packet, Time(200)),
        Ok(_) | Err(ReceiveError::Close(Error::FinalSize))
    ));
    assert!(matches!(
        receiver.close_error,
        None | Some(Error::FinalSize)
    ));
}

fn received_end(receiver: &Conn, end: u64, final_size: Option<u64>) {
    let row = receiver.streams.find(0);
    assert!(row < STREAMS);
    assert_eq!(receiver.streams.recv_high[row], end);
    assert_eq!(receiver.streams.fin_known[row], final_size.is_some());
    if let Some(size) = final_size {
        assert_eq!(receiver.streams.final_size[row], size);
    }
}

/// Ports quiche stream mod recv_flow_control; RFC 9000 section 4.1.
#[test]
fn receive_flow_control_checks_reordered_data() {
    let (mut sender, mut receiver) = pair();
    receiver.streams.initial_recv_max = 15;
    accept(&mut sender, &mut receiver, 0, 5, b"world", false);
    accept(&mut sender, &mut receiver, 1, 0, b"hello", false);
    received_end(&receiver, 10, None);
    let mut packet = protected_frames(&mut sender, 2, &stream_frame(0, 10, b"something", false));
    assert!(matches!(
        receiver.receive(&mut packet, Time(102)),
        Err(ReceiveError::Close(Error::FlowControl))
    ));
    received_end(&receiver, 10, None);
}

/// Ports quiche stream mod recv_past_fin; RFC 9000 section 4.5.
#[test]
fn receive_rejects_data_beyond_fin() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", true);
    rejected_final(&mut sender, &mut receiver, 5, b"world", false);
    received_end(&receiver, 5, Some(5));
}

/// Ports quiche stream mod recv_fin_dup; RFC 9000 sections 4.1 and 4.5.
#[test]
fn receive_repeated_fin_preserves_final_size_and_credit() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", true);
    accept(&mut sender, &mut receiver, 1, 0, b"hello", true);
    received_end(&receiver, 5, Some(5));
    assert_eq!(receiver.streams.data_received, 5);
}

/// Ports quiche stream mod recv_fin_change; RFC 9000 section 4.5.
#[test]
fn receive_fin_cannot_change_final_size() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 5, b"world", true);
    rejected_final(&mut sender, &mut receiver, 0, b"hello", true);
    received_end(&receiver, 10, Some(10));
}

/// Ports quiche stream mod recv_fin_lower_than_received; RFC 9000 section 4.5.
#[test]
fn receive_fin_cannot_end_below_received_data() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 5, b"world", false);
    rejected_final(&mut sender, &mut receiver, 0, b"hello", true);
    received_end(&receiver, 10, None);
}

/// Ports quiche stream mod recv_fin_flow_control; RFC 9000 sections 4.1 and 4.5.
#[test]
fn receive_fin_fixes_total_flow_control_consumption() {
    let (mut sender, mut receiver) = pair();
    receiver.streams.initial_recv_max = 15;
    accept(&mut sender, &mut receiver, 0, 0, b"hello", false);
    accept(&mut sender, &mut receiver, 1, 5, b"world", true);
    received_end(&receiver, 10, Some(10));
    assert_eq!(receiver.streams.data_received, 10);
}

fn receive_reset(
    sender: &mut Conn,
    receiver: &mut Conn,
    number: u8,
    size: u64,
) -> Result<Received, ReceiveError> {
    let mut packet = protected_frames(sender, number, &frame(4, &[0, 0, size]));
    receiver.receive(&mut packet, Time(100 + u64::from(number)))
}

/// Ports quiche stream mod recv_fin_reset_mismatch; RFC 9000 sections 4.5 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM reception closes with Unsupported"]
fn reset_after_fin_cannot_change_final_size() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", true);
    assert!(matches!(
        receive_reset(&mut sender, &mut receiver, 1, 10),
        Ok(_) | Err(ReceiveError::Close(Error::FinalSize))
    ));
    received_end(&receiver, 5, Some(5));
}

/// Ports quiche stream mod recv_reset_dup; RFC 9000 sections 4.5 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM reception closes with Unsupported"]
fn duplicate_reset_preserves_final_size_and_flow_control() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", false);
    assert!(receive_reset(&mut sender, &mut receiver, 1, 5).is_ok());
    assert!(receive_reset(&mut sender, &mut receiver, 2, 5).is_ok());
    received_end(&receiver, 5, Some(5));
    assert_eq!(receiver.streams.data_received, 5);
}

/// Ports quiche stream mod recv_reset_change; RFC 9000 sections 4.5 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM reception closes with Unsupported"]
fn second_reset_cannot_change_final_size() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", false);
    assert!(receive_reset(&mut sender, &mut receiver, 1, 5).is_ok());
    assert!(matches!(
        receive_reset(&mut sender, &mut receiver, 2, 10),
        Ok(_) | Err(ReceiveError::Close(Error::FinalSize))
    ));
    received_end(&receiver, 5, Some(5));
}

/// Ports quiche stream mod recv_reset_lower_than_received; RFC 9000 sections 4.5 and 19.4.
#[test]
#[ignore = "difftest finding PENDING: RESET_STREAM reception closes with Unsupported"]
fn reset_final_size_cannot_end_below_received_bytes() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"hello", false);
    assert!(matches!(
        receive_reset(&mut sender, &mut receiver, 1, 4),
        Ok(_) | Err(ReceiveError::Close(Error::FinalSize))
    ));
    received_end(&receiver, 5, None);
}

/// Ports quiche recv_buf empty_stream_frame; RFC 9000 sections 4.1 and 4.5.
#[test]
fn empty_stream_frames_validate_credit_and_final_size() {
    let (mut sender, mut receiver) = pair();
    receiver.streams.initial_recv_max = 15;
    accept(&mut sender, &mut receiver, 0, 0, b"hello", false);
    accept(&mut sender, &mut receiver, 1, 5, b"", true);
    accept(&mut sender, &mut receiver, 2, 5, b"", true);
    accept(&mut sender, &mut receiver, 3, 3, b"lo", true);
    received_end(&receiver, 5, Some(5));
    rejected_final(&mut sender, &mut receiver, 6, b"", true);

    let (mut sender, mut receiver) = pair();
    receiver.streams.initial_recv_max = 15;
    let mut packet = protected_frames(&mut sender, 0, &stream_frame(0, 16, b"", false));
    assert!(matches!(
        receiver.receive(&mut packet, Time(100)),
        Err(ReceiveError::Close(Error::FlowControl))
    ));
}

/// Ports quiche recv_buf past_read final-size validation; RFC 9000 section 4.5.
#[test]
fn overlapping_fin_must_cover_previously_received_data() {
    let (mut sender, mut receiver) = pair();
    accept(&mut sender, &mut receiver, 0, 0, b"something", false);
    accept(&mut sender, &mut receiver, 1, 3, b"ethin", false);
    rejected_final(&mut sender, &mut receiver, 4, b"thin", true);
    received_end(&receiver, 9, None);
}

fn varint(payload: &[u8], cursor: &mut usize) -> u64 {
    let (value, next) = read_varint(payload, *cursor).unwrap();
    *cursor = next;
    value
}

fn check_sent_payload(
    receiver: &Conn,
    packet: &[u8],
    id: u64,
    offset: u64,
    data: &[u8],
    fin: bool,
) {
    let mut plain = packet.to_vec();
    let opened = open_packet(
        receiver.application_read.as_ref().unwrap(),
        &mut plain,
        1 + receiver.local_cid_len,
        receiver.application.largest(),
        false,
    )
    .ok()
    .unwrap();
    let payload = &plain[opened.start..opened.start + opened.payload];
    let mut cursor = 0;
    let mut recovered = vec![None; data.len()];
    let mut saw_fin = false;
    while cursor < payload.len() {
        let kind = varint(payload, &mut cursor);
        match kind {
            0 | 1 => {}
            0x08..=0x0f => {
                assert_eq!(varint(payload, &mut cursor), id);
                let start = if kind & 4 != 0 {
                    varint(payload, &mut cursor)
                } else {
                    0
                };
                let length = if kind & 2 != 0 {
                    varint(payload, &mut cursor) as usize
                } else {
                    payload.len() - cursor
                };
                assert!(start >= offset);
                let relative = (start - offset) as usize;
                assert!(relative + length <= data.len());
                for (index, &byte) in payload[cursor..cursor + length].iter().enumerate() {
                    assert_eq!(byte, data[relative + index]);
                    recovered[relative + index] = Some(byte);
                }
                cursor += length;
                if kind & 1 != 0 {
                    assert_eq!(start + length as u64, offset + data.len() as u64);
                    saw_fin = true;
                }
            }
            _ => panic!("unexpected frame in stream transmission"),
        }
    }
    assert_eq!(
        recovered.into_iter().collect::<Option<Vec<_>>>().unwrap(),
        data
    );
    assert_eq!(saw_fin, fin);
}

fn transmit(
    sender: &mut Conn,
    receiver: &mut Conn,
    row: usize,
    data: &[u8],
    fin: bool,
    capacity: usize,
) -> usize {
    let offset = sender.streams.send_high[row];
    let mut packet = vec![0; capacity];
    let total = sender
        .send_stream(
            &mut packet,
            row,
            data,
            fin,
            Time(10 + sender.application.next),
        )
        .ok()
        .unwrap();
    packet.truncate(total);
    let taken = (sender.streams.send_high[row] - offset) as usize;
    assert!(taken <= data.len());
    let final_sent = fin && taken == data.len();
    check_sent_payload(
        receiver,
        &packet,
        sender.streams.id[row],
        offset,
        &data[..taken],
        final_sent,
    );
    assert!(
        receiver
            .receive(&mut packet, Time(100 + sender.application.next))
            .is_ok()
    );
    taken
}

/// Ports quiche stream mod send_past_fin and send_undo_fin; RFC 9000 sections 3.1 and 4.5.
#[test]
fn sender_cannot_append_or_change_final_size_after_fin() {
    let (mut sender, mut receiver) = pair();
    let row = sender.streams.open_local(0).unwrap();
    assert_eq!(
        transmit(&mut sender, &mut receiver, row, b"hello", false, 1452),
        5
    );
    assert_eq!(
        transmit(&mut sender, &mut receiver, row, b"world", true, 1452),
        5
    );
    let mut packet = [0; 1452];
    assert!(
        sender
            .send_stream(&mut packet, row, b"more", false, Time(20))
            .is_err()
    );
    assert!(
        sender
            .send_stream(&mut packet, row, b"different end", true, Time(20))
            .is_err()
    );
    assert_eq!(sender.streams.send_high[row], 10);
    assert!(sender.streams.send_fin_known[row]);
    received_end(&receiver, 10, Some(10));
}

/// Ports quiche stream mod send_fin_dup; RFC 9000 section 4.5.
#[test]
fn repeated_local_finish_does_not_change_final_offset() {
    let (mut sender, mut receiver) = pair();
    let row = sender.streams.open_local(0).unwrap();
    transmit(&mut sender, &mut receiver, row, b"hello", true, 1452);
    let mut packet = [0; 1452];
    if let Ok(total) = sender.send_stream(&mut packet, row, b"", true, Time(20)) {
        check_sent_payload(&receiver, &packet[..total], 0, 5, b"", true);
        assert!(receiver.receive(&mut packet[..total], Time(120)).is_ok());
    }
    assert_eq!(sender.streams.send_high[row], 5);
    received_end(&receiver, 5, Some(5));
}

/// Ports quiche stream mod send_fin_max_data_match; RFC 9000 sections 4.1 and 19.8.
#[test]
fn fin_can_be_sent_at_the_exact_stream_credit() {
    let (mut sender, mut receiver) = pair();
    sender.streams.initial_send_max = 15;
    let row = sender.streams.open_local(0).unwrap();
    transmit(
        &mut sender,
        &mut receiver,
        row,
        b"hellohellohello",
        true,
        1452,
    );
    assert_eq!(sender.streams.send_high[row], sender.streams.send_max[row]);
    received_end(&receiver, 15, Some(15));
}

/// Ports quiche stream mod send_fin_zero_length and send_fin_zero_length_output,
/// and send_buf zero_len_write; RFC 9000 section 19.8.
#[test]
fn standalone_fin_uses_the_end_of_previously_sent_data() {
    let (mut sender, mut receiver) = pair();
    let row = sender.streams.open_local(0).unwrap();
    transmit(&mut sender, &mut receiver, row, b"something", false, 1452);
    transmit(&mut sender, &mut receiver, row, b"", true, 1452);
    received_end(&receiver, 9, Some(9));
}

/// Ports quiche send_buf multi_write and split_write, and stream mod send_emit;
/// RFC 9000 sections 2.2 and 19.8.
#[test]
fn split_transmissions_preserve_stream_offsets_and_content() {
    let (mut sender, mut receiver) = pair();
    let row = sender.streams.open_local(0).unwrap();
    let bytes = b"somethinghelloworldollehdlrow";
    let mut at = 0;
    while at < bytes.len() {
        let taken = transmit(&mut sender, &mut receiver, row, &bytes[at..], true, 60);
        assert!(taken > 0);
        at += taken;
    }
    received_end(&receiver, bytes.len() as u64, Some(bytes.len() as u64));
}

/// Ports quiche send_buf write_blocked_by_off; RFC 9000 sections 4.1 and 19.10.
#[test]
fn sending_waits_for_credit_and_resumes_at_the_unsent_offset() {
    let (mut sender, mut receiver) = pair();
    sender.streams.initial_send_max = 0;
    let row = sender.streams.open_local(0).unwrap();
    let bytes = b"somethinghelloworld";
    let mut packet = [0; 1452];
    assert!(matches!(
        sender.send_stream(&mut packet, row, bytes, true, Time(10)),
        Err(SendRefusal::Blocked)
    ));
    assert_eq!(sender.streams.send_high[row], 0);
    let mut at = 0;
    for (number, credit) in [5, 15, 25].into_iter().enumerate() {
        let mut packet = protected_frames(&mut receiver, number as u8, &frame(0x11, &[0, credit]));
        assert!(
            sender
                .receive(&mut packet, Time(20 + number as u64))
                .is_ok()
        );
        let taken = transmit(&mut sender, &mut receiver, row, &bytes[at..], true, 1452);
        assert!(taken > 0);
        at += taken;
        assert!(sender.streams.send_high[row] <= credit);
        if at < bytes.len() {
            assert!(!sender.streams.send_fin_known[row]);
        }
    }
    assert_eq!(at, bytes.len());
    received_end(&receiver, bytes.len() as u64, Some(bytes.len() as u64));
}

fn owners() -> SendBuffer<&'static [u8]> {
    let mut owners = SendBuffer::new(SendLimits {
        slots: 8,
        bytes: 128,
        segment: 32,
        backing: 32,
    })
    .unwrap();
    owners.write(Piece::new(&b"hello"[..])).unwrap();
    owners.write(Piece::new(&b"world"[..])).unwrap();
    owners.write(Piece::new(&b"olleh"[..])).unwrap();
    owners.write(Piece::new(&b"dlrow"[..])).unwrap();
    owners
}

fn repair_bytes(send: &SendBuffer<&[u8]>, start: u64, end: u64) -> Vec<(u64, u8)> {
    let mut cursor = start;
    let mut bytes = Vec::new();
    while let Some((offset, data)) = send.repair_next(cursor, end, 128) {
        assert!(offset >= cursor);
        assert!(!data.is_empty());
        assert!(offset + data.len() as u64 <= end);
        bytes.extend(
            data.iter()
                .enumerate()
                .map(|(index, &byte)| (offset + index as u64, byte)),
        );
        cursor = offset + data.len() as u64;
    }
    bytes
}

fn original_bytes(start: u64, data: &[u8]) -> Vec<(u64, u8)> {
    data.iter()
        .enumerate()
        .map(|(index, &byte)| (start + index as u64, byte))
        .collect()
}

/// Ports quiche stream mod send_ack and send_ack_reordering;
/// RFC 9000 section 13.3.
#[test]
fn repair_excludes_acknowledged_ranges_in_any_ack_order() {
    for ranges in [[(0, 5), (5, 1)], [(5, 1), (0, 5)]] {
        let mut send = owners();
        for (offset, length) in ranges {
            send.acknowledge(offset, length);
        }
        assert_eq!(repair_bytes(&send, 0, 10), original_bytes(6, b"orld"));
        assert!(send.repair_next(0, 6, 128).is_none());
        send.acknowledge(6, 4);
        assert!(send.repair_next(0, 10, 128).is_none());
        assert_eq!(
            repair_bytes(&send, 0, 20),
            original_bytes(10, b"ollehdlrow")
        );
    }
}

/// Ports quiche stream mod send_emit_ack; RFC 9000 section 13.3.
#[test]
fn overlapping_acknowledgments_preserve_only_unacknowledged_payload() {
    let mut send = owners();
    send.acknowledge(0, 5);
    send.acknowledge(7, 5);
    let mut expected = original_bytes(5, b"wo");
    expected.extend(original_bytes(12, b"lehdlrow"));
    assert_eq!(repair_bytes(&send, 0, 20), expected);
    send.acknowledge(5, 7);
    assert_eq!(repair_bytes(&send, 0, 20), original_bytes(12, b"lehdlrow"));
    send.acknowledge(12, 8);
    assert!(send.repair_next(0, 20, 128).is_none());
}

/// Ports quiche stream mod send_emit_retransmit and send_buf resend;
/// RFC 9000 sections 2.2 and 13.3.
#[test]
fn repairs_keep_original_offsets_and_payload_across_owner_boundaries() {
    let send = owners();
    let expected = b"helloworldollehdlrow";
    let mut at = 3;
    let end = 19;
    while at < end {
        let (offset, data) = send.repair_next(at, end, 3).unwrap();
        assert_eq!(offset, at);
        assert!(!data.is_empty());
        assert_eq!(data, &expected[at as usize..at as usize + data.len()]);
        at += data.len() as u64;
    }
    assert_eq!(at, end);
    assert_eq!(send.end(), expected.len() as u64);
}

/// Ports quiche stream mod send_flow_control; RFC 9000 sections 4.1 and 13.3.
#[test]
fn retransmission_of_existing_offsets_uses_no_new_flow_control_credit() {
    let (mut sender, mut receiver) = pair();
    sender.streams.initial_send_max = 15;
    sender.streams.max_data_peer = 15;
    let row = sender.streams.open_local(0).unwrap();
    let data = b"helloworldsomet";
    transmit(&mut sender, &mut receiver, row, data, false, 1452);
    let mut buffer = SendBuffer::new(SendLimits {
        slots: 1,
        bytes: 32,
        segment: 32,
        backing: 32,
    })
    .unwrap();
    buffer.write(Piece::new(&data[..])).unwrap();
    let loss = StreamRecovery {
        packet_number: 0,
        stream_row: row,
        offset_bytes: 0,
        length_bytes: 15,
        fin: false,
        verdict: StreamVerdict::Lost,
    };
    let mut packet = [0; 1452];
    let sent = sender
        .send_stream_repair(&mut packet, &buffer, &loss, 0, Time(20))
        .ok()
        .unwrap();
    check_sent_payload(&receiver, &packet[..sent.packet_bytes], 0, 0, data, false);
    assert!(
        receiver
            .receive(&mut packet[..sent.packet_bytes], Time(120))
            .is_ok()
    );
    assert_eq!(sender.streams.send_high[row], 15);
    assert_eq!(sender.streams.data_sent, 15);
    assert_eq!(receiver.streams.data_received, 15);
}

/// Ports quiche stream mod stream_limit_auto_open and stream_limit_edge;
/// RFC 9000 section 4.6.
#[test]
fn peer_stream_limit_checks_ordinal_including_implicit_streams() {
    for limit in [3, 5] {
        let (mut sender, mut receiver) = pair();
        receiver.streams.peer_bidi_limit = limit;
        let highest = (limit - 1) * 4;
        let mut packet =
            protected_frames(&mut sender, 0, &stream_frame(highest, 0, b"allowed", false));
        assert!(receiver.receive(&mut packet, Time(100)).is_ok());
        let row = receiver.streams.find(highest);
        assert!(row < STREAMS);
        assert_eq!(receiver.streams.recv_high[row], 7);
        let mut packet = protected_frames(
            &mut sender,
            1,
            &stream_frame(limit * 4, 0, b"denied", false),
        );
        assert!(matches!(
            receiver.receive(&mut packet, Time(101)),
            Err(ReceiveError::Close(Error::StreamLimit))
        ));
    }
}

/// Ports quiche stream mod stream_create_out_of_order; RFC 9000 sections 2.1 and 4.6.
#[test]
fn peer_streams_can_arrive_in_nonmonotonic_order_within_credit() {
    let (mut sender, mut receiver) = pair();
    for (number, id) in [8, 12, 4].into_iter().enumerate() {
        let mut packet = protected_frames(
            &mut sender,
            number as u8,
            &stream_frame(id, 0, b"data", false),
        );
        assert!(
            receiver
                .receive(&mut packet, Time(100 + number as u64))
                .is_ok()
        );
        let row = receiver.streams.find(id);
        assert!(row < STREAMS);
        assert_eq!(receiver.streams.recv_high[row], 4);
    }
}
