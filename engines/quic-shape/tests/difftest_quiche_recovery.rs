mod support;

use fictionet_core::{Piece, Time};
use fictionet_engine_quic_shape::stream::{control::SendLimits, send::SendBuffer};
use fictionet_engine_quic_shape::*;
use support::*;

struct Owner {
    data: SendBuffer<Vec<u8>>,
    verdicts: Vec<StreamRecovery>,
}

impl Owner {
    fn new(bytes: &[u8]) -> Self {
        let mut data = SendBuffer::new(SendLimits {
            slots: 1,
            bytes: bytes.len(),
            segment: bytes.len(),
            backing: bytes.len(),
        })
        .unwrap();
        data.write(Piece::new(bytes.to_vec())).unwrap();
        Self {
            data,
            verdicts: Vec::new(),
        }
    }
}

impl StreamRecoverySink for Owner {
    fn stream_recovery(&mut self, event: StreamRecovery) {
        if event.verdict == StreamVerdict::Acknowledged {
            self.data
                .acknowledge(event.offset_bytes, event.length_bytes);
        }
        self.verdicts.push(event);
    }
}

fn acknowledge(
    client: &mut Conn,
    server: &mut Conn,
    pn: u8,
    largest: u64,
    first: u64,
    at: u64,
    owner: &mut Owner,
) {
    let mut packet = protected_frames(server, pn, &ack_frame(largest, first, &[]));
    assert!(
        client
            .receive_with_recovery(&mut packet, Time(at), owner)
            .is_ok()
    );
}

/// Ports quiche recovery/mod.rs loss_on_reordering and checks RFC 9000 section 13.3 and RFC 9002 section 6.1.
#[test]
fn reordered_acknowledgments_release_the_original_stream_ranges() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let bytes = b"aaaabbbbccccdddd";
    let mut owner = Owner::new(bytes);
    for chunk in bytes.chunks(4) {
        send_at(&mut client, row, chunk, Time(10));
    }
    acknowledge(&mut client, &mut server, 0, 3, 1, 20, &mut owner);
    assert_eq!(owner.data.repair(0, 16, 16), b"aaaabbbb");
    assert!(owner.data.repair(8, 16, 16).is_empty());
    for event in &owner.verdicts {
        if event.verdict == StreamVerdict::Acknowledged {
            assert!(event.packet_number == 2 || event.packet_number == 3);
            assert_eq!(event.offset_bytes, event.packet_number * 4);
            assert_eq!(event.length_bytes, 4);
        } else {
            assert!(event.packet_number < 2);
        }
    }
    acknowledge(&mut client, &mut server, 1, 1, 1, 30, &mut owner);
    assert!(owner.data.repair_next(0, 16, 16).is_none());
    assert_eq!(client.application.in_flight, 0);
    assert_eq!(client.streams.send_high[row], 16);
    assert_eq!(client.streams.data_sent, 16);
    assert!(matches!(client.phase, State::Confirmed));
    let old = owner.verdicts.clone();
    acknowledge(&mut client, &mut server, 2, 3, 3, 40, &mut owner);
    assert_eq!(owner.verdicts, old);
    assert!(owner.data.repair_next(0, 16, 16).is_none());
}

fn late_ack_round(
    client: &mut Conn,
    server: &mut Conn,
    row: usize,
    first_packet: u64,
    first_ack: u8,
    send_time: u64,
    owner: &mut Owner,
) {
    send_at(client, row, b"left", Time(send_time));
    send_at(client, row, b"right", Time(send_time + 10));
    acknowledge(
        client,
        server,
        first_ack,
        first_packet + 1,
        0,
        send_time + 40,
        owner,
    );
    let latest = client.application.slot(first_packet + 1);
    assert!(client.application.sent_acknowledged[latest]);
    assert!(!client.application.sent_outstanding[latest]);
    acknowledge(
        client,
        server,
        first_ack + 1,
        first_packet,
        0,
        send_time + 50,
        owner,
    );
    assert_eq!(client.application.in_flight, 0);
    assert!(
        owner
            .data
            .repair_next(0, client.streams.send_high[row], 64)
            .is_none()
    );
}

/// Ports quiche recovery/mod.rs time_thresholds_on_reordering and checks RFC 9002 sections 4.4 and 6.1.2.
#[test]
fn late_acknowledgment_after_a_time_gap_settles_the_original_data() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut owner = Owner::new(b"leftright");
    late_ack_round(&mut client, &mut server, row, 0, 0, 10, &mut owner);
    assert_eq!(client.application.largest_acked, 1);
    assert_eq!(client.streams.send_high[row], 9);
    let old = owner.verdicts.clone();
    acknowledge(&mut client, &mut server, 2, 1, 1, 500, &mut owner);
    assert_eq!(owner.verdicts, old);
    assert!(owner.data.repair_next(0, 9, 9).is_none());
}

/// Ports quiche recovery/mod.rs relaxed_thresholds_on_reordering and checks RFC 9002 sections 4.4 and 6.1.
#[test]
fn repeated_reordering_does_not_renege_on_earlier_acknowledgments() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut owner = Owner::new(b"leftrightleftright");
    late_ack_round(&mut client, &mut server, row, 0, 0, 10, &mut owner);
    late_ack_round(&mut client, &mut server, row, 2, 2, 200, &mut owner);
    assert_eq!(client.application.largest_acked, 3);
    assert_eq!(client.streams.send_high[row], 18);
    assert!(owner.data.repair_next(0, 18, 18).is_none());
    let old = owner.verdicts.clone();
    acknowledge(&mut client, &mut server, 4, 3, 3, 900, &mut owner);
    assert_eq!(owner.verdicts, old);
    assert!(matches!(client.phase, State::Confirmed));
}

/// Ports quiche recovery/mod.rs validate_ack_range_on_ack_received and checks RFC 9000 sections 13.1 and 20.1.
#[test]
fn acknowledgment_of_a_never_sent_packet_cannot_acknowledge_real_data() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    for chunk in [b"one", b"two", b"tri", b"for"] {
        send_at(&mut client, row, chunk, Time(10));
    }
    let mut valid = protected_frames(&mut server, 0, &ack_frame(1, 1, &[]));
    assert!(client.receive(&mut valid, Time(20)).is_ok());
    assert_eq!(client.application.largest_acked, 1);
    let remaining = client.application.in_flight;
    let mut impossible = protected_frames(&mut server, 1, &ack_frame(9, 0, &[]));
    match client.receive(&mut impossible, Time(30)) {
        Ok(_) => assert!(matches!(client.phase, State::Confirmed)),
        Err(ReceiveError::Close(Error::ProtocolViolation)) => {
            assert!(matches!(client.phase, State::Closing));
            assert!(matches!(client.close_error, Some(Error::ProtocolViolation)));
        }
        Err(_) => panic!("an unsent ACK can be ignored or cause PROTOCOL_VIOLATION"),
    }
    assert_eq!(client.application.in_flight, remaining);
    assert_eq!(client.application.largest_acked, 1);
}

/// Ports quiche recovery/bytes_in_flight.rs bytes_in_flight_basic and checks RFC 9002 section 7 and Appendix A.1.1.
#[test]
fn flight_charge_tracks_packet_bytes_and_releases_only_acknowledged_packets() {
    let (mut client, mut server) = pair();
    let row = client.streams.open_local(0).unwrap();
    let mut packets = Vec::new();
    for bytes in [b"a".as_slice(), b"second", b"third payload"] {
        packets.push(send_at(&mut client, row, bytes, Time(10)));
    }
    let charge: u64 = packets.iter().map(|packet| packet.len() as u64).sum();
    assert_eq!(client.application.in_flight, charge);
    assert!(charge > client.streams.data_sent);
    for (number, packet) in packets.iter_mut().enumerate() {
        assert!(
            matches!(server.receive(packet, Time(11)), Ok(received) if received.number == number as u64)
        );
    }
    let received_row = server.streams.find(0);
    assert_eq!(server.streams.recv_high[received_row], 20);
    let mut first = protected_frames(&mut server, 0, &ack_frame(0, 0, &[]));
    assert!(client.receive(&mut first, Time(20)).is_ok());
    assert_eq!(
        client.application.in_flight,
        charge - packets[0].len() as u64
    );
    assert!(client.application.sent_outstanding[client.application.slot(1)]);
    assert!(client.application.sent_outstanding[client.application.slot(2)]);
    let mut rest = protected_frames(&mut server, 1, &ack_frame(2, 1, &[]));
    assert!(client.receive(&mut rest, Time(21)).is_ok());
    assert_eq!(client.application.in_flight, 0);
    assert_eq!(client.timers.deadline(LOSS_TIMER), None);
    let mut next = send_at(&mut client, row, b"after", Time(30));
    assert!(matches!(server.receive(&mut next, Time(31)), Ok(received) if received.number == 3));
    assert_eq!(server.streams.recv_high[received_row], 25);
    assert_eq!(client.application.in_flight, next.len() as u64);
}
